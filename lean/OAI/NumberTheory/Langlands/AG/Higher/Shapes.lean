module

public import OAI.NumberTheory.Langlands.AG.Higher.Plane
public import OAI.NumberTheory.Langlands.AG.Higher.Loculus
public import OAI.NumberTheory.Langlands.AG.ChowModel

/-! # Elementary affine geometry and weights -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher

open Langlands
open _root_.CategoryTheory Space

open _root_.Topology TopologicalSpace
open scoped RatTopology

variable {k : Type} [Field k] {X Y : Space k}
    {s : Set X.BasePts} {t : Set Y.BasePts}

variable (k) in
/-- Elementary affine geometry required in Higher. -/
class Shapes : Prop where
  point : QP (pt k)
  plane_qp (ι : Type) [Finite ι] : QP (plane k ι)
  axis_qp : QP (axis k)
  affine_qp (X : Space k) [QP X] (ι : Type) [Finite ι] : QP (AffSpace X ι)
  simplex_qp (n) : QP (simplex k n)
  pad_qp (X : Space k) [QP X] (n) : QP (pad X n)
  plane_dim (ι : Type) [Finite ι] : dim (plane k ι) = Nat.card ι
  plane_irred (ι : Type) [Finite ι] : IrreducibleSpace (plane k ι).Pt
  arrow_closed {n m} {e : Fin n → Fin m} :
    Function.Injective e → ClosedImm (simplex.arrow (k:=k) e)
  rush_closed {n m} (X : Space k) {e : Fin n → Fin m} :
    Function.Injective e → ClosedImm (rush X e)

namespace RatTopology
attribute [scoped instance low] Shapes.point Shapes.plane_qp Shapes.axis_qp Shapes.affine_qp
  Shapes.simplex_qp Shapes.pad_qp
end RatTopology

open scoped RatTopology

/-- k-points transported by isomorphism. -/
def move (e : X ≅ Y) : X.BasePts ≃ₜ Y.BasePts where
  toFun := e.hom.app
  invFun := e.inv.app
  left_inv x := congrArg (·.app x) e.hom_inv_id
  right_inv x := congrArg (·.app x) e.inv_hom_id
  continuous_toFun := rat_app _
  continuous_invFun := rat_app _

set_option backward.isDefEq.respectTransparency.types false in
lemma ir_cross (hs : IsPreirreducible s) (ht : IsPreirreducible t) :
    IsPreirreducible (cross s t) := by
  rintro U V o p ⟨⟨x,y⟩,⟨hx,hy⟩,hxy⟩ ⟨⟨u,v⟩,⟨hu,hv⟩,huv⟩
  obtain ⟨z,hz,hxz,huz⟩ := ht (part U x) (part V u)
    (by rw [shift]; exact o.preimage (rat_app _))
    (by rw [shift]; exact p.preimage (rat_app _))
    ⟨y,hy,hxy⟩ ⟨v,hv,huv⟩
  let f : X ⟶ X ×ₛ Y := prod.lift (𝟙 _) (baseConst _ z)
  have e (w : X.BasePts) : f.app w = (w,z) := by simp [f]
  obtain ⟨w,hw,h⟩ := hs _ _ (o.preimage (rat_app f)) (p.preimage (rat_app f))
    ⟨x,hx, show f.app x ∈ U by rw [e]; exact hxz⟩
    ⟨u,hu, show f.app u ∈ V by rw [e]; exact huz⟩
  exact ⟨f.app w, by rw [e]; exact ⟨hw,hz⟩, h⟩

lemma irr_cross (hs : IsIrreducible s) (ht : IsIrreducible t) :
    IsIrreducible (cross s t) :=
  ⟨hs.1.prod ht.1, ir_cross hs.2 ht.2⟩


/-- Irreducible geometry with specified weight. -/
structure Body (s : Set X.BasePts) (d : ℤ) : Prop where
  irr : IsIrreducible s
  eq : wt s = d

abbrev Whole (X : Space k) (d : ℤ) := Body (X:=X) Set.univ d

variable [BM (Space k)] [PlotAPI k]

section
variable [Good X] [Good Y] {d e : ℤ}

lemma wt_iso (e : X ≅ Y) (s : Set X.BasePts) : wt (e.hom.app '' s) = wt s :=
  (wt_image _ _).antisymm
    ((wt_mono (show s ⊆ e.inv.app '' (e.hom.app '' s) from fun x hx =>
      ⟨_,⟨x,hx,rfl⟩,(move e).left_inv x⟩)).trans (wt_image _ _))

lemma Body.iso (h : Body s d) (e : X ≅ Y) : Body (e.hom.app '' s) d :=
  ⟨h.irr.image _ (rat_app _).continuousOn, (wt_iso e s).trans h.eq⟩

lemma Whole.iso (h : Whole X d) (e : X ≅ Y) : Whole Y d := by
  have := Body.iso h e
  rwa [Set.image_univ,Set.range_eq_univ.mpr
    (show Function.Surjective e.hom.app from (move e).surjective)] at this

lemma Whole.prod (h : Whole X d) (g : Whole Y e) : Whole (X ×ₛ Y) (d+e) := by
  rw [Whole, show Set.univ = cross (X:=X) (Y:=Y) Set.univ Set.univ from Set.univ_prod_univ.symm]
  exact ⟨irr_cross h.irr g.irr, (wt_cross .univ .univ).trans (by rw [h.eq,g.eq,WithBot.coe_add])⟩

lemma irr_tr {S : Set X.Pt} (h : IsConstructible S) (hi : IsIrreducible S) :
    IsIrreducible (tr S) := by
  refine ⟨PlotAPI.enough h hi.1, ?_⟩
  rintro _ _ ⟨U,o,rfl⟩ ⟨V,p,rfl⟩ ⟨_,hx,xu⟩ ⟨_,hy,yv⟩
  exact PlotAPI.enough (h.inter (o.inter p).cstr) (hi.2 _ _ o p ⟨_,hx,xu⟩ ⟨_,hy,yv⟩)

end

variable [ChowModelAPI k] [Shapes k]

variable (k) in
lemma plane_body (ι : Type) [Finite ι] : Whole (plane k ι) (Nat.card ι) := by
  have := Shapes.plane_irred (k:=k) ι
  exact ⟨irr_tr .univ (IrreducibleSpace.isIrreducible_univ _),
    by rw [wt_univ,Shapes.plane_dim]; rfl⟩

omit [ChowModelAPI k] [Shapes k] in
lemma singleton_body {X : Space k} [Good X] (x : X.BasePts) :
    Body {x} 0 := ⟨isIrreducible_singleton, wt_singleton x⟩

variable (k)

lemma pt_body : Whole (pt k) 0 := by
  simpa using (plane_body k Empty).iso plane.empty

lemma axis_body : Whole (axis k) 1 := by
  simpa using (plane_body k Unit).iso (plane.single k).symm

lemma simplex_body (n : ℕ) : Whole (simplex k (n+1)) n := by
  simpa using (plane_body k (Fin n)).iso (simplex.chart k n).symm

lemma thin_simplex (n : ℕ) :
    Thin (X:=simplex k n) Set.univ (n-1) := by
  cases n with
  | zero =>
    have : IsEmpty (simplex k 0).BasePts := inferInstance
    rw [Set.univ_eq_empty_iff.mpr this]
    exact .empty _
  | succ n =>
    rw [Thin, (simplex_body k n).eq]; simp

variable {k}

omit [ChowModelAPI k] [Shapes k] in
lemma Body.goner [Good X] {d} (h : Body s d) {u} (hu : u ⊆ s) (hd : ¬ s ⊆ closure u) :
    Thin u (d-1) := by
  have he : wt u < (d : WithBot ℤ) :=
    lt_of_not_ge fun e => hd (wt_dense h.irr.2 hu (h.eq.le.trans e))
  rw [Thin]
  generalize wt u = z at *
  cases z
  · exact bot_le
  · rw [WithBot.coe_le_coe]
    exact Int.le_sub_one_of_lt (WithBot.coe_lt_coe.mp he)

lemma axis_finite {s : Set (axis k).BasePts} (h : ¬ Dense s) : s.Finite :=
  wt_finite.mp ((axis_body k).goner (Set.subset_univ _) (fun e => h fun _ => e trivial))
