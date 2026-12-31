module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Combine
public import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Approx
import OAI.NumberTheory.Langlands.MGL.BasicLemmas

/-!
# Scalar-cleared inclusion
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fr

open Matrix Matrix.GeneralLinearGroup

variable {p : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {d e : ℝ} {a b : (FrameC p)ˣ}
  {x y z : Fr p ι}

def Duo (d : ℝ) (a : (FrameC p)ˣ) (x y : Fr p ι) : Prop :=
  SubAt d (GeneralLinearGroup.scalar _ a * x) y ∧
    SubAt d (GeneralLinearGroup.scalar _ a * y) x

local notation "sc" => GeneralLinearGroup.scalar

lemma duo_one : Duo d 1 x y ↔ Mate d x y := by simp [Duo, Mate]

lemma Duo.trans (h : Duo d a x y) (g : Duo d b y z) :
    Duo d (a*b) x z := by
  constructor
  · rw [mul_comm a, map_mul, mul_assoc]; exact ((h.1).left _).trans g.1
  · rw [map_mul, mul_assoc]; exact ((g.2).left _).trans h.2

lemma Duo.symm (h : Duo d a x y) : Duo d a y x := ⟨h.2,h.1⟩

lemma Duo.mono (h : Duo d a x y) (hle : e ≤ d) : Duo e a x y :=
  ⟨h.1.mono hle, h.2.mono hle⟩

lemma Duo.right (h : Duo d a x y) (g : Mate d y z) :
    Duo d a x z := by simpa using h.trans (duo_one.mpr g)

lemma Duo.both (h : Duo d a x y) {x' y'} (g : Mate d x x') (k : Mate d y y') :
    Duo d a x' y' := (h.symm.right g).symm.right k

lemma Duo.left (h : Duo d a x y) (g : Fr p ι) :
    Duo d a (g*x) (g*y) := by
  rw [Duo, ← mul_assoc, ← mul_assoc, GeneralLinearGroup.scalar_commute _ g, mul_assoc, mul_assoc]
  exact ⟨h.1.left _,h.2.left _⟩

lemma scale_subAt :
    SubAt d (sc _ a * x) y ↔
      IntM d (a.val • (y⁻¹*x).val) := by
  rw [SubAt, ← mul_assoc, ← GeneralLinearGroup.scalar_commute _ y⁻¹, mul_assoc, Units.val_mul,
    Matrix.smul_eq_diagonal_mul]
  rfl

lemma Duo.other (h : Duo d a x y) : SubAt d y (sc _ a⁻¹ * x) := by
  simpa using h.2.left (sc _ a)⁻¹

lemma duo_self (ha : IsInt d a.val) (x : Fr p ι) :
    Duo d a x x := by
  rw [Duo, scale_subAt, inv_mul_cancel, and_self]
  exact fun _ _ ↦ ha.mul (intM_one _ _)

lemma Duo.more (h : Duo d a x y) (hle : IsInt d (b/a).val) :
    Duo d b x y := by simpa using (duo_self hle _).trans h

lemma contragredient_subAt {n} {x y : Fr p (Fin n)} (h : SubAt d x y) :
    SubAt d (MGL.contragredient y) (MGL.contragredient x) := by
  rw [SubAt, ← map_inv, ← map_mul, MGL.contragredient_apply, _root_.mul_inv_rev, inv_inv]
  exact fun i j ↦ h j i

lemma Duo.dual {n} {x y : Fr p (Fin n)} (h : Duo d a x y) :
    Duo d a (MGL.contragredient x) (MGL.contragredient y) := by
  constructor
  · simpa only [map_mul, MGL.contragredient_scalar, map_inv, inv_inv] using
      contragredient_subAt h.other
  · simpa only [map_mul, MGL.contragredient_scalar, map_inv, inv_inv] using
      contragredient_subAt h.symm.other

end OAI.NumberTheory.Langlands.Fr

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Fr FieldSetup.Coil

variable {p : Nat.Primes}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : ℝ} {a : (FrameC p)ˣ}

lemma duo_twist {x y : Fr p ι} (h : Duo d a x y) (k : ℤ) :
    Duo ((p.val : ℝ)^k*d) (ft p k a) (twist p k x) (twist p k y) := by
  rwa [Duo, ← twist_scalar, ← map_mul, ← map_mul, twist_subAt, twist_subAt]

variable {n : ℕ} {E B : Type}

private lemma fill_half (s : Shelf ι n E B) {x y : B → Gauge n E (FrameC p)}
    (ha : IsInt d a.val)
    (h : ∀ b e, SubAt d (GeneralLinearGroup.scalar _ a * x b e) (y b e)) :
    SubAt d (GeneralLinearGroup.scalar _ a * s.fill x) (s.fill y) := by
  rw [scale_subAt, ← map_inv, ← map_mul]
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  induction i,j using s.entry_induction

  case diag b e i j =>
    rw [Shelf.fill_diag]
    exact scale_subAt.mp (h b e) i j
  case row hi =>
    rw [Shelf.fill_row _ _ hi]
    split
    · rwa [mul_one]
    · rw [mul_zero]; exact isInt_zero
  case other hj =>
    rw [Shelf.fill_other _ _ hj, mul_zero]
    exact isInt_zero

lemma Shelf.duo_fill (s : Shelf ι n E B) {x y : B → Gauge n E (FrameC p)}
    (ha : IsInt d a.val) (h : ∀ b e, Duo d a (x b e) (y b e)) :
    Duo d a (s.fill x) (s.fill y) :=
  ⟨fill_half _ ha (fun b e ↦ (h b e).1),fill_half _ ha (fun b e ↦ (h b e).2)⟩

lemma FieldSetup.Scope.duo_combine {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {l : S.Scope p}
    (hb : Mate d l.Bf 1)
    {x x' y y'} (ha : IsInt d a.val)
    (h : ∀ e, Duo d a (x e) (y e))
    (h' : ∀ e, Duo d a (x' e) (y' e)) :
    Duo d a (l.combine (x,x')) (l.combine (y,y')) := by
  rw [combine_fill, combine_fill]
  exact ((S.shelf.duo_fill ha (by
    intro b e
    cases b
    · exact h e
    · exact (h' e).dual)).left _).both (hb.unit _).symm (hb.unit _).symm

end OAI.NumberTheory.Langlands.LatticeModifications
