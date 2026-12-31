module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorAlgebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MobilePP.NomEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutLift
public import OAI.NumberTheory.Langlands.BlochKato.Square.Post
public import OAI.NumberTheory.Langlands.BlochKato.Corner

/-!
# Spine divisors, and opening a corner
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections.Packet

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {F T : Space}

/-- Spine realization on axis divisors, additive and lattice on nonnegatives,
taking positive part on general inputs. -/
structure Spines (B : Surface G) (A : Slots G ι F) where
  axis : B.Axis → A.Divisor
  deg {x} : 0 ≤ x → (axis x).deg = B.mass x
  add {x y} : 0 ≤ x → 0 ≤ y → axis (x + y) = axis x + axis y
  inf (x y) : axis (x ⊓ y) = axis x ⊓ axis y
  pos (x) : axis (x ⊔ 0) = axis x

namespace Spines

open Analysis.Langlands

variable {B : Surface G} {A : Slots G ι F}
variable (S : Spines B A)

/-- Cylinder over the divisor kernel on one axis. -/
def cyl (P : Square.Post G ι) (i : Bool) (x : B.Axis) : Cut F :=
  P.cyl A i (S.axis x (P.get i))

/-- Strict rectangle contact at packet level. -/
def Contact (B : Surface G) (p : Nat.Primes) (C : Spines (B.corner p) A) : Prop :=
  ∀ (P : Square.Post G ι) (f : Age G), 0 ≤ f →
    ∀ {s t : Set (Phase G p)} (hs : MeasurableSet s) (ht : MeasurableSet t)
      {a b : ℝ}, 0 < a → 0 < b → StrictPatch B p f s t a b →
      C.cyl P false (B.patch hs a) ⊓ C.cyl P true (B.patch ht b) ≤
        P.triAge A f

/-- One-prime corner realization over a given spine realization.
Provides the target spines in a nominal slot extension, satisfying contact. -/
structure Opening (p : Nat.Primes) where
  target : Space
  inc : F.NomEmb target
  slots : Slots G ι target
  slots_eq : slots = A.map inc.toHom
  scene : slots.Scene
  spines : Spines (B.corner p) slots
  push (x : B.Axis) (P) :
    spines.axis (B.pushSide p x) P = (S.axis x P).map inc.toHom
  contact : Contact B p spines

variable [A.DivisorAlgebra]

@[simp]
lemma zero : S.axis 0 = 0 := by
  have := S.add (x := 0) (y := 0) le_rfl le_rfl
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

lemma mono : Monotone S.axis := fun x y h => by
  rw [← inf_eq_left]
  rw [← S.inf, inf_of_le_left h]

lemma sup_nn {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    S.axis (x ⊔ y) = S.axis x ⊔ S.axis y := by
  apply add_right_cancel (b := S.axis x ⊓ S.axis y)
  rw [Slots.Divisor.sup_add_inf, ← S.inf, ← S.add hx hy, ← S.add
      (hx.trans le_sup_left) (le_inf hx hy), add_comm (x ⊔ y), inf_add_sup]

lemma sup (x y) : S.axis (x ⊔ y) = S.axis x ⊔ S.axis y := by
  rw [← S.pos, ← S.pos x, ← S.pos y, ← S.sup_nn le_sup_right le_sup_right]
  congr 1
  rw [sup_sup_sup_comm x 0, sup_idem]

end Spines

namespace Surface

variable (B : Surface G) (p : Nat.Primes)

/-- Whole prime depth, parameterized in **mass** units. -/
def solid : LHom ℝ B.Axis where
  toFun a := B.prime p (Mask.const (a / logPrime p))
  map_add' x y := by simp [add_div]
  map_smul' t x := by
    rw [smul_eq_mul, mul_div_assoc, ← smul_eq_mul t, map_smul, map_smul, RingHom.id_apply]
  map_sup' x y := by
    rw [← map_sup, ← map_sup]
    congr 2
    exact (show Monotone (fun t : ℝ => t / logPrime p) from
      fun _ _ h => div_le_div_of_nonneg_right h (logPrime_pos p).le).map_sup x y
  map_inf' x y := by
    rw [← map_inf, ← map_inf]
    congr 2
    exact (show Monotone (fun t : ℝ => t / logPrime p) from
      fun _ _ h => div_le_div_of_nonneg_right h (logPrime_pos p).le).map_inf x y

lemma solid_def (a) : B.solid p a = B.prime p (Mask.const (a / logPrime p)) := rfl

@[simp]
lemma mass_solid (a) : B.mass (B.solid p a) = a := by
  simp [solid_def, mul_div_cancel₀ _ (logPrime_pos p).ne']

end Surface

namespace Spines

variable {B : Surface G} {A : Slots G ι F}
variable (S : Spines B A) (p : Nat.Primes)

/-- Whole prime divisor, mass parameter. -/
def solid (a : ℝ) : A.Divisor :=
  S.axis (B.solid p a)

@[simp]
lemma deg_solid {a} (ha : 0 ≤ a) : (S.solid p a).deg = a := by
  rw [solid, S.deg ((B.solid p).nonneg ha), B.mass_solid]

lemma solid_add {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S.solid p (a + b) = S.solid p a + S.solid p b := by
  rw [solid, map_add]
  exact S.add ((B.solid p).nonneg ha) ((B.solid p).nonneg hb)

variable [A.DivisorAlgebra]

@[simp]
lemma solid_zero : S.solid p 0 = 0 := by simp [solid]

lemma monotone_solid : Monotone (S.solid p) :=
  fun _ _ h => S.mono ((B.solid p).monotone h)

end Spines
end OAI.NumberTheory.Langlands.BlochKato
