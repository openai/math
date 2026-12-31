module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.ViewOmega
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.StencilCode

/-!
# Descending stencil presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites Global Via Filter Topology

variable {k : Type} [Field k] {R : CommAlgCat.{0} k}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Oculus

lemma sees_color (c : Complexes R) : ∀ᶠ v in views R, ∃ a, glaze v.f a = c := by
  filter_upwards [sees_continuous c]
  rintro v ⟨a,h⟩
  exact ⟨a,ContinuousMap.ext h⟩

lemma norm_eq (v : Oculus R) (a : Complexes v.A) : ‖glaze v.f a‖ = ‖a‖ := by
  refine le_antisymm (norm_glaze ..) ((a.norm_le (norm_nonneg _)).mpr ?_)
  intro z
  refine v.dense_comap.induction_on z
    (isClosed_le a.continuous.norm continuous_const) (fun i => ?_)
  exact (glaze v.f a).norm_coe_le_norm i

lemma iso (v : Oculus R) : Isometry (glaze v.f) :=
  AddMonoidHomClass.isometry_of_norm _ v.norm_eq

lemma sees_step (c : Step R) :
    ∀ᶠ v in views R, ∃ a, Steps.map (loc v.f) a = c := by
  obtain ⟨x,hx,h⟩ := mem_closure_iff_seq_limit.mp ((Steps.mem_iff _).mp c.property)
  change ∀ n, IsLocallyConstant (x n) at hx
  filter_upwards [sees_color c.val,countably (fun n => sees_lc (hx n))]
  rintro v ⟨a,ha⟩ H
  choose g hg e using H
  refine ⟨⟨a, (Steps.mem_iff a).mpr (mem_closure_iff_seq_limit.mpr
    ⟨fun n => ⟨g n,(hg n).continuous⟩,hg,?_⟩)⟩,Subtype.ext ha⟩
  rw [v.iso.isEmbedding.isInducing.tendsto_nhds_iff,ha]
  exact h.congr (fun n => (ContinuousMap.ext (e n)).symm)

lemma sees_cuff (u : Cuff ι R) :
    ∀ᶠ v in views R, ∃ w, cuff v.f w = u := by
  filter_upwards [countably fun i => countably fun j => sees_step (u.val i j)] with v H
  choose a ha using H
  let l : Matrix ι ι (Step v.A) →+* Matrix ι ι (Step R) :=
    (Steps.map (loc v.f)).toAlgHom.mapMatrix.toRingHom
  have hinj : Function.Injective l := by
    intro x y e
    exact Matrix.ext fun i j => Subtype.ext (v.iso.injective
      (congrArg (fun z => (z i j).val) e))
  have hs x : l (star x) = star (l x) :=
    Matrix.ext fun i j => map_star (Steps.map (loc v.f)) (x j i)
  have e : l (Matrix.of a) = u.val := Matrix.ext ha
  refine ⟨⟨Matrix.of a,hinj ?_,hinj ?_⟩,Subtype.ext e⟩
  · rw [map_mul,map_one,hs,e,u.property.1]
  · rw [map_mul,map_one,hs,e,u.property.2]

end Oculus

namespace Rooted

open Oculus

variable [Points k] [Points.AccessAPI k] [HaveComponent k]
variable {d : Deco R} {r : Rooted d} {n m : ℕ}

omit [DecidableEq ι] in
lemma sees_ink (r : Rooted d) (p : Ink d ι n) :
    ∀ᶠ v in views R, ∀ w : r.Lift v, ∃ q, Ink.map w.hom q = p := by
  cases p with
  | mk x a h =>
    filter_upwards [countably fun i => countably fun j => sees_symbol r (x i j),
      countably fun i => countably fun j => sees_color (a i j)] with v H J w
    choose y hy using fun i j => H i j w
    choose b hb using J
    refine ⟨⟨y,b,fun i j => by rw [← v.norm_eq,hb]; exact h ..⟩,?_⟩
    simp only [Ink.map,hy,hb]

variable [HaveOmega k]

lemma sees_print {z : Col ι r.o.O} {u : Cuff ι R} {p : Ink d ι n}
    (s : paint u (cols r.hom.omap z) = p.val) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) u', cuff v.f u' = u →
      ∃ q, Ink.map w.hom q = p ∧ paint u' (cols w.arrow.omap z) = q.val := by
  have h i : Expr.realize (p.code u⁻¹ i) = r.hom.omap (z i) := by
    rw [Ink.realize_code, ← paint_iff.mp s]
    rfl
  filter_upwards [sees_ink r p,countably fun i => descending (h i)] with v H J w u' hu'
  obtain ⟨q,rfl⟩ := H w
  refine ⟨q,rfl,paint_iff.mpr (PiLp.ext fun i => ?_)⟩
  rw [← Ink.realize_code]
  exact (J i w _ (by rw [← Ink.code_map,map_inv,hu'])).symm

end Rooted

section
variable {S T : CommAlgCat.{0} k}

lemma cuff_comp (f : R ⟶ S) (g : S ⟶ T) (u : Cuff ι R) :
    cuff (f ≫ g) u = cuff g (cuff f u) := rfl

variable [Points k]

lemma local_paint {d : Deco R} {d' : Deco S} {f : R ⟶ S}
    (h : d.Hom d' f) (z : Col ι d.O) (u : Cuff ι S) (x : S) :
    cols (d'.ores x) (paint u (cols h.omap z)) =
      paint (cuff (toAway S x) u) (cols (h.comp (d'.hom_push _)).omap z) := by
  rw [Deco.ores,paint_map]
  exact congrArg _ (PiLp.ext fun i => (Deco.Hom.omap_comp h _ (z i)).symm)

end

namespace Rooted

open Oculus

variable [Points k] [Points.AccessAPI k] [HaveComponent k] [HaveOmega k]
variable {d : Deco R} {r : Rooted d} {n m : ℕ}

lemma sees_stencil {z : Col ι r.o.O} {p : Stencil d ι n m}
    (s : p.Show (cols r.hom.omap z)) :
    ∀ᶠ v in views R, ∀ w : r.Lift v,
      ∃ q, Stencil.map w.hom q = p ∧ q.Show (cols w.arrow.omap z) := by
  rcases p with ⟨x,hx,p⟩
  rcases s with ⟨u,h⟩
  have J t : paint (cuff (toAway R (x t)) u) (cols (r.localize (x t)).hom.omap z) = (p t).val :=
    (local_paint r.hom z u (x t)).symm.trans (h t)
  filter_upwards [around hx fun t => sees_print (J t),sees_cuff u]
  rintro v ⟨a,ea,ha,H⟩ ⟨u',hu⟩ w
  have e : (fun t => v.f (a t)) = x := funext ea
  subst x
  have K t : ∃ q : Ink (Patch w.dec (a t)) ι n, q.map (w.hom.away _) = p t ∧
      cols (w.dec.ores (a t)) (paint u' (cols w.arrow.omap z)) = q.val := by
    rw [local_paint]
    exact H t (w.localize _ _) (cuff _ u')
      (by rw [← cuff_comp,v.localView_comm,cuff_comp,hu])
  choose q eq hq using K
  exact ⟨⟨a,ha,q⟩,by simp only [Stencil.map,eq],u',hq⟩

end Rooted
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
