module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.EllPointBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic

/-!
# Line terms and theta lifts available from coordinates

Definitions for bills and equations (Paper 2 §§57,70); see `Points`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k] [Points k] {R S T R' S' : CommAlgCat.{0} k}

namespace BillAtom

variable {n : ℕ}

/-- Tropical term of the given coordinates of a point. -/
def Coord.term {a : BillAtom k n} {f : R ⟶ S} {p u} (h : a.Coord f p u) : Trop k S :=
  Trop.of_tuple k u h.spans

/-- That a term comes from coordinates. -/
def Term (a : BillAtom k n) (f : R ⟶ S) (p : Phi R) (D : Trop k S) : Prop :=
  ∃ u, ∃ h : a.Coord f p u, h.term = D

lemma term_zero (a : BillAtom k n) (f : R ⟶ S) : a.Term f 0 0 := by
  refine ⟨_, a.coord_zero f, Trop.ext_exp fun t => ?_⟩
  simp [Coord.term, Trop.exp_eval_of_tuple]
  exact Finset.sup_const Finset.univ_nonempty _

variable {a : BillAtom k n} {f : R ⟶ S} {p : Phi R} {D : Trop k S}

lemma Coord.isTerm {u} (h : a.Coord f p u) : a.Term f p h.term :=
  ⟨_, h, rfl⟩

lemma Coord.term_map {u} (h : a.Coord f p u) {g : R' ⟶ S'}
    (r : R ⟶ R') (s : S ⟶ S') (e : f ≫ s = r ≫ g) :
    (h.map r s e).term = Trop.map s.hom h.term :=
  (Trop.map_of_tuple _ _ h.spans).symm

namespace Term

lemma map (h : a.Term f p D) {g : R' ⟶ S'}
    (r : R ⟶ R') (s : S ⟶ S') (e : f ≫ s = r ≫ g) :
    a.Term g (Phi.map r p) (Trop.map s.hom D) := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨_, hu.map r s e, hu.term_map r s e⟩

lemma post (h : a.Term f p D) (s : S ⟶ T) :
    a.Term (f ≫ s) p (Trop.map s.hom D) := by
  simpa only [Phi.map_id] using h.map (𝟙 _) s (Category.id_comp _).symm

lemma apply (h : a.Term f p D) : a.Term (𝟙 _) (Phi.map f p) D := by
  obtain ⟨_, hu, rfl⟩ := h
  exact hu.apply.isTerm

lemma push {D : Trop k R} (h : a.Term (𝟙 _) p D) (g : R ⟶ T) :
    a.Term (𝟙 _) (Phi.map g p) (Trop.map g.hom D) := h.map g g (by simp)

lemma turn (h : a.Term f p D) : a.turn.Term f (Phi.i p) D := by
  obtain ⟨_, hu, rfl⟩ := h
  exact hu.turn.isTerm

end Term
end BillAtom

namespace Phi

/-- A choice of d(p): tropical twice-origin cost divided by twice
the squared denominator. Includes choice of trivialization. -/
def Lift (p : Phi R) (D : Trop k R) : Prop :=
  ∃ d : ℕ, 0 < d ∧
    (BillAtom.theta k).Term (𝟙 _) (d • p) ((2 * (d:ℚ)^2) • D)

lemma lift_zero : Lift (0 : Phi R) 0 :=
  ⟨1, by decide, by simpa only [smul_zero] using (BillAtom.theta k).term_zero (𝟙 R)⟩

lemma Lift.map {p : Phi R} {D : Trop k R} (h : Lift p D) (f : R ⟶ S) :
    Lift (Phi.map f p) (Trop.map f.hom D) := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, by simpa only [map_smul, map_nsmul] using h.push f⟩

lemma lift_of_term {p : Phi R} {D : Trop k R} {d : ℕ} (hd : 0 < d)
    (h : (BillAtom.theta k).Term (𝟙 _) (d • p) D) :
    Lift p ((2 * (d:ℚ)^2)⁻¹ • D) :=
  ⟨d, hd, by
    have hd' : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rwa [smul_inv_smul₀ (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd'))]⟩

end Phi

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
