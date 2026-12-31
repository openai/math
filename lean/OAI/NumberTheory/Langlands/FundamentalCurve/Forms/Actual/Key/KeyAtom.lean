module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Key
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Polar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Tuple

/-!
# Transporting atoms along a mirror
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

namespace Key
open ED

variable [Curve] [OriginData] [Algebra K0 k] [Algebra K0 l]
    {σ : l ≃+* k} (w : Key σ) {R S : CommAlgCat.{0} k}
    {n : ℕ} [IsAlgClosed l]

def atom (b : Atom l n) : Atom k n :=
  (b.polar.bc σ).arrow (b.u.baseChange σ.toRingHom ≫ w.iso.inv) (by
    intro A x y
    change (w.app A).symm (b.u.app (x+y)) = _
    erw [b.hom x y, map_add]
    rfl)

omit [OriginData] [Algebra K0 k] [IsAlgClosed l] in
private lemma liftAdd (b : Polar l n) (v : b.J.space ⟶ Ek l)
    (h : ∀ {A : CommAlgCat.{0} k} (x y : b.J.space (restrictAlg σ.toRingHom A)),
      v.app (x+y) = v.app x + v.app y) :
    ∀ {A} (x y : b.J.space A), v.app (x+y) = v.app x + v.app y := by
  intro A
  obtain ⟨A, rfl⟩ := onto_restrictAlg σ A
  exact h

lemma surjective_atom [IsAlgClosed k] : Function.Surjective (w.atom (n := n)) := by
  intro a
  obtain ⟨a,u,h,rfl⟩ := a.arrow_repr
  obtain ⟨b,rfl⟩ := Polar.surjective_bc σ a
  obtain ⟨v,hv⟩ := onto_baseChangeHom σ b.J.space (Ek l) (u ≫ w.iso.hom)
  have he : v.baseChange σ.toRingHom ≫ w.iso.inv = u := by
    change v.baseChange σ.toRingHom = _ at hv
    erw [hv, Category.assoc, w.iso.hom_inv_id, Category.comp_id]
  subst u
  exact ⟨b.arrow v (liftAdd (σ := σ) b v (by
    intro A x y
    apply (w.app A).symm.injective
    rw [map_add]
    exact h x y)), rfl⟩

lemma atom_coord (b : Atom l n) (f : R ⟶ S) (p u) :
    (w.atom b).Coord f p u ↔ b.Coord (restrictMap σ.toRingHom f) (w.pi R p) u := by
  have he x : RPt.of (b.u.app x) = w.pi R (RPt.of ((w.atom b).u.app x)) := by
    change RPt.of (b.u.app x) = w.pi R (RPt.of ((w.app R).symm (b.u.app x)))
    rw [pi_of, AddEquiv.apply_symm_apply]
  constructor
  · rintro ⟨x,y,rfl,hxy,t⟩
    exact ⟨x, y, he x, hxy, (tuple_baseChange σ b.L y u).mp t⟩
  · rintro ⟨x,y,hx,hxy,t⟩
    refine ⟨x, y, ?_, hxy, (tuple_baseChange σ b.L y u).mpr t⟩
    exact (w.pi R).injective ((he x).symm.trans hx)

end Key

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
