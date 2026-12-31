module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Ballot
public import OAI.NumberTheory.Langlands.Digit.Catalyst
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair.Glass

/-! Every turn of the path reads the signal modulo depth. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair

open ArithmeticGeometry.Langlands

open LatticeModifications Period Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : GField}
  {L : Lines ι E} {i : ι}

open Digit Fr
variable {Λ : Period ι} {p : Nat.Primes}
local notation "Q" => ℚ_[p.val]
local notation "Ω" => Cp p.val
local notation "g" => Λ.fin p.val

variable {T : PlaceTower} {v : AbovePrime E p}
local notation "A" => AinfC p.val
local notation "R" => FrameC p.val

lemma words (l : T.Lens E v) (hs : L.Splits v g)
    (s : Scale Λ.rat L i) (κ : s.F →+* Ω)
    (hk : ∀ x, κ (GField.incl s.incl x) = algebraMap _ _ (T.cast E v x))
    (u : ℝ) (b : GL ι Q) (d : Rel g b →+ DepthRing p u)
    (hd : ∀ x, d (digit g b x) = depthMk p u (s.signal κ x)) :
    ∃ H : GL ι A,
      (∃ c, L.eye T v * Fr.rat g = gdiag c * GeneralLinearGroup.map (algebraMap A R) H) ∧
      ∀ n : ℤ, ∃ a : (DepthRing p u)ˣ,
        ∀ j, algebraMap A _ (boxPhi p (-n) (H.val ((L.perm (v.val.arFrob ℚ) ^ n) i) j)) =
          a.val * d (digit g b (ratCol g j)) := by
  obtain ⟨H, z, h⟩ := glass l hs
  refine ⟨H, glass_eye l H z h, fun n => ?_⟩
  let k := (L.perm (v.val.arFrob ℚ) ^ n) i
  let r := κ s.c * turn (-n) (up l (z k))
  have row (j : ι) : (s.col κ j).val = r * test (-n) (H.val k j) := by
    change s.wave κ (ratCol g j) = _
    unfold r
    rw [mul_assoc, ← turn_of, ← map_mul, ← h, s.wave_col, turn_chart]
    simp only [hk]
  obtain ⟨a, ha⟩ := s.of_row κ (GeneralLinearGroup.map (test (-n)) H) k r row
  refine ⟨Units.map (depthMk p u) a, fun j => ?_⟩
  rw [hd]
  change _ = depthMk p u a.val * _
  rw [← map_mul]
  exact congrArg (depthMk p u) (ha j)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Pair
