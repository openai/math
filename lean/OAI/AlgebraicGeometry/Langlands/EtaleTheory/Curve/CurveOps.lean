module

public import OAI.NumberTheory.Langlands.AG.Diagonal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.NoetherianConnected

/-!
# Two consequences for the point divisor
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve

open NumberTheory.Langlands

set_option autoImplicit false

open _root_.CategoryTheory AG Space

variable {C : Space ℤ}

lemma order_general [CurveAPI] {K : Type} [Field K] [IsAlgClosed K]
    {f : C ⟶ spec K} (h : Curve f)
    {x : spec K ⟶ C} (hx : x ≫ f = 𝟙 _)
    {n a : ℕ} [NeZero n] {m : Pic C} (hm : a • ofDivisor x = n • m) :
    n ∣ a := by
  have := h.proper.finiteType.noetherian
  let p : (spec K).Pt := (ptSpec _).symm ⊥
  let s := connectedComponent (ptMap x p)
  let D := (C.onSet s).space
  let i : D ⟶ C := (C.onSet s).ι
  have oi : OpenImm i := openImm_onSet isOpen_connectedComponent
  have ci := oi.immersion.closedImm (by rw [range_ptMap_onSet]; exact isClosed_connectedComponent)
  have d := h.component oi ci
  obtain ⟨z,e⟩ := oi.exists_lift x (by
    have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
    rintro _ ⟨q,rfl⟩
    rw [range_ptMap_onSet,Subsingleton.elim q p]
    exact mem_connectedComponent)
  have hz : z ≫ i ≫ f = 𝟙 _ := by rw [← Category.assoc,e,hx]
  have cd : ConnectedSpace D.Pt :=
    { toNonempty := ⟨ptMap z p⟩
      isPreconnected_univ := oi.pt.isInducing.isPreconnected_image.mp (by
        rw [Set.image_univ,range_ptMap_onSet]
        exact isPreconnected_connectedComponent) }
  have := oi.mono
  have sq : IsPullback (𝟙 _) z x i := .of_horiz_isIso_mono ⟨by rw [e, Category.id_comp]⟩
  apply d.order cd hz (m := Pic.pull i m)
  rw [← h.pull hx d hz sq, ← map_nsmul,hm,map_nsmul]

variable {S T D : Space ℤ} {i : D ⟶ C} {f : C ⟶ S} {u : T ⟶ S} {g : D ⟶ T}

/-- Compatibility under change of base. -/
lemma diagonal_base [CurveAPI] [IsScheme C] [IsScheme D] (h : Curve f) (sq : IsPullback i g f u) :
    Pic.pull (diagMap sq.w) (ofDivisor (diagonal f)) = ofDivisor (diagonal g) :=
  (h.fst f).pull rfl ((h.base sq).fst g) rfl (diag_sq sq.w fun e => sq.app_ext e)

abbrev double (f : C ⟶ S) : pb f f ⟶ S := pb.fst f f ≫ f

lemma double_base (sq : IsPullback i g f u) :
    IsPullback (diagMap sq.w) (double g) (double f) u := by
  apply IsPullback.paste_vert _ sq
  refine IsPullback.of_right ?_ rfl (pb.isPullback f f).flip
  rw [sq.w]
  exact (pb.isPullback g g).flip.paste_horiz sq

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve
