module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.ScalingImages
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Samples
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Pullback

/-!
# Jacobi descent
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]
open AG
variable {S} {s : System} (T : Setup S s)

lemma dense_cm {V : Set T.X} [Fact (ZLC V)] (hv : ZO V) :
    zcl {x : V | S.jac.CM x.val} = univ := by
  change zcl (Subtype.val ⁻¹' {x : T.X | S.jac.CM x}) = _
  rw [← hv.openImm_val.preimage_zcl,DomainLaws.cm_dense,preimage_univ]

namespace Frame

variable {T} [QForm T.Y] (F : T.Frame)

include F

lemma cm_base {x : T.X} (hx : S.jac.CM x) : QPt (T.R x) := by
  obtain ⟨a,rfl⟩ := T.π_surj x
  rw [T.Rπ]
  exact F.cm _ ((DomainLaws.cm_proj ..).mpr (S.cm_r ((DomainLaws.cm_proj ..).mp hx)))
lemma cm_eval (i) {x} (hx : x ∈ F.U) (hc : S.jac.CM x) : QPt (F.g i x) := by
  have h : IsAlgebraic (fld (T.R x)) (F.g i x) := by
    obtain ⟨a,rfl⟩ := T.π_surj x
    obtain ⟨j,hj,hl,e⟩ := S.cm_rational ((DomainLaws.cm_proj ..).mp hc)
    rw [T.Rπ,F.gep i hx]
    have := F.good.algebraic i (F.mem.mp hx) j hj hl
    rwa [← e] at this
  have fin := orbitOver_finite h
  have hd : Defined (orbitOver (T.R x) (F.g i x)) := by
    rintro σ _ ⟨τ,-,rfl⟩
    exact ⟨σ * τ, F.cm_base hc _, qconj_mul ..⟩
  exact qpt_of_countable (zc_finite fin).zk hd fin.countable
    ⟨1,F.cm_base hc _,qconj_one _⟩

lemma map_cm (B : Set F.I) [Finite B] (x : F.U) (h : S.jac.CM x.val) :
    QPt (F.map B x) :=
  qpt_prod_iff.mpr ⟨F.cm_base h, qpt_pi_iff.mpr (fun _ => F.cm_eval _ x.prop h)⟩
variable [Coning.Compactifications]

lemma finite_separates : ∃ B : Set F.I, B.Finite ∧ F.Separates B := by
  obtain ⟨b,h⟩ := zc_finite_test (P := fun i (p : F.U × F.U) => F.g i p.1 = F.g i p.2)
    (fun i => zc_eq ((F.morph i).comp morph_fst) ((F.morph i).comp morph_snd))
  exact ⟨_,b.finite_toSet,fun x hx y hy e k =>
    F.separates x hx y hy e (fun i _ => h (⟨x,hx⟩,⟨y,hy⟩) k i)⟩

lemma morph_map (B : Set F.I) [Finite B] : Morph (F.map B) :=
  (T.morph.comp morph_val).prodMk (Morph.pi (fun i => F.morph i))

lemma map_image {B : Set F.I} [Finite B] (hB : F.Separates B) :
    ZLC (range (F.map B)) ∧ Defined (range (F.map B)) := by
  have e : range (F.map B) = zcl (range (F.map B)) ∩ F.target B := by
    apply Subset.antisymm
    · exact subset_inter subset_zcl (range_subset_iff.mpr (F.map_mem hB))
    · exact fun _ hp => F.mem_range hB hp.2 ((F.morph_map B).zk_range.closure_eq.ge hp.1)
  rw [e]
  refine ⟨zc_zcl.zlc.inter (F.zo_target B).zlc, Defined.inter ?_ (F.defined_target B)⟩
  rw [← image_univ, ← T.dense_cm F.zo,zcl_image_zcl (F.morph_map B)]
  exact (defined_of_qpt (by rintro _ ⟨x,h,rfl⟩; exact F.map_cm B x h)).zcl

lemma model :
    ∃ V : Set T.X, V.Nonempty ∧ ZO V ∧ V ⊆ F.U ∧
    ∃ (_ : Fact (ZLC V)) (_ : QForm V),
      (∀ x : V, S.jac.CM x.val → QPt x) ∧ QMorph (fun x : V => T.R x.val) ∧
      ∀ i, QMorph (fun x : V => F.g i x) := by
  obtain ⟨B,fin,hB⟩ := F.finite_separates
  have : Finite B := fin
  obtain ⟨l,d⟩ := F.map_image hB
  obtain ⟨V,v,_,hv,hne,j,e⟩ := cutback (DomainLaws.zi ..) F.zo F.nonempty
    (F.morph_map B) (F.map_injective hB) l d
  obtain ⟨_,q⟩ := j.exists_qform e
  have cm' (x : V) (hx : S.jac.CM x.val) : QPt x := by
    intro σ
    apply j.injective
    rw [← q.qconj_apply]
    exact F.map_cm B (inclusion v x) hx σ
  refine ⟨V,hne,hv,v,inferInstance,inferInstance,cm',q.fst,fun i => ?_⟩
  have mi : Morph (inclusion v) := morph_val.subtype_mk _
  exact qmorph_of_qpt_dense ((F.morph i).comp mi) (T.dense_cm hv)
    (fun x hx => ⟨cm' x hx,F.cm_eval i (v x.prop) hx⟩)

end Frame

lemma descends [Coning.Compactifications] : (S.cell T.k).Descends T.R := by
  intro _ h O I f good
  let F : T.Frame := ⟨O,I,f,h,good⟩
  obtain ⟨V,hne,hv,v,_,_,hc,qr,q⟩ := F.model
  exact ⟨V,hne,hv,v,inferInstance,inferInstance,hc,qr,
    fun i => ⟨_,q i,fun _ hx => F.gep i (v hx)⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed.Setup
