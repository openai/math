module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Branch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import Mathlib.Topology.Instances.ZMod
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia

/-!
# Sign bend and leading one-dimensional count
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Nat (Primes)
open Common Brand
variable {p : Primes}

def two : Primes := ⟨2, Nat.prime_two⟩
def S (p : Primes) (d : Bool) : Finset Primes := if d then {two, p} else {p}
theorem mem_S (p : Primes) (d : Bool) : p ∈ S p d := by cases d <;> simp [S]

def N (p : Primes) (d : Bool) : ℕ := p.val * (if d then 4 else 1)
theorem N_gt (p : Primes) (d : Bool) : 1 < N p d := by
  have := p.prop.one_lt
  cases d <;> simp only [N, Bool.false_eq_true, _root_.ite_false, _root_.ite_true] <;> omega

instance (p : Primes) (d : Bool) : NeZero (N p d) := ⟨(N_gt p d).bot_lt.ne'⟩

def tint (i : Branch p) : Bool := decide (sign i = -1)
theorem sign_tint (i : Branch p) : sign i = if tint i then -1 else 1 := by
  rcases sign_cases i with h|h <;> norm_num [tint,h]
theorem tint_neg (p : Primes) (t : ℕ) :
    tint (-(t : Branch p)) = decide (Odd t) := by
  have h := congrArg Units.val (turn_add (-(t : Branch p)) (t : Branch p) (-1))
  rw [neg_add_cancel, Units.val_mul, turn_neg_val, turn_neg_val, turn_neg_val,
      sign_nat, ← Int.cast_mul, Int.cast_inj, show sign (p:=p) 0 = 1 by simp [sign]] at h
  rcases Nat.even_or_odd t with u|u
  · rw [u.neg_one_pow,mul_one] at h
    norm_num [tint,← h,Nat.not_odd_iff_even.mpr u]
  · rw [u.neg_one_pow,mul_neg_one] at h
    simp [tint,u,show sign (-(t : Branch p)) = -1 by omega]

def χ (d : Bool) : GalAbs ℚ →* ℤ :=
  if d then (Units.coeHom ℤ).comp gaussChar else 1
theorem χ_true (g) : χ true g = (gaussChar g).val := rfl
theorem χ_false (g) : χ false g = 1 := rfl
theorem χ_conj (d) : χ d qbarConj = if d then -1 else 1 := by
  cases d <;> simp [χ_true,χ_false]
theorem χ_inv (d) (g) : χ d (g⁻¹) = χ d g := by
  cases d
  · rfl
  rw [χ_true,χ_true,map_inv]
  rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [h]

theorem χ_quiet (p d q) (hn : q ∉ S p d) (g) (hg : g ∈ (ratPlace q).inertia) :
    χ d g = 1 := by
  cases d
  · rfl
  rw [χ_true,gaussChar_inertia _ _ hg,Units.val_one]
  intro h
  rw [show q = two from Subtype.ext h] at hn
  simp [S] at hn

theorem gauss_inertia_two : ∃ g ∈ (ratPlace two).inertia, gaussChar g = -1 := by
  have h : Subgroup.map (cycMod ℚ 4) (ratPlace two).inertia = ⊤ :=
    inertia_cycMod_prime_pow (ratPlace two) 2
  obtain ⟨g,hg,e⟩ := h.ge (Subgroup.mem_top (-1))
  exact ⟨g,hg,Units.ext (by rw [val_gaussChar,e]; decide)⟩

section
variable (hp : p.val ≠ 2)
include hp

theorem depth : p.val = p.val ^ rad p := by simp [rad,hp]
def deltaP : (ZMod p.val)ˣ ≃* Δ p :=
  Units.mapEquiv (ZMod.ringEquivCongr (depth hp)).toMulEquiv
theorem deltaP_val (x) :
    (deltaP hp x).val = ZMod.ringEquivCongr (depth hp) x.val := rfl
theorem deltaP_neg (x) : deltaP hp (-x) = -deltaP hp x := Units.ext (by simp [deltaP_val])
theorem deltaP_cyc (g) :
    deltaP hp (cycMod ℚ p g) = reduce p (cyc ℚ p g) := by
  refine Units.ext (Eq.trans ?_ (cyc_toZModPow g p (rad p)).symm)
  rw [deltaP_val]
  generalize_proofs eq
  generalize hn : p.val ^ rad p = n at *
  cases eq
  simp
end

def θ (i : Branch p) : GalAbs ℚ →* ℤ_[p] :=
  ((Int.castRingHom _).toMonoidHom.comp (χ (tint i))) *
    ((Units.coeHom _).comp ((turn i).comp ((reduce p).comp (cyc ℚ p))))

theorem θ_apply (i : Branch p) (g) :
    θ i g = χ (tint i) g * (turn i (reduce p (cyc ℚ p g))).val := rfl

structure Beats (i : Branch p) (n : ℕ) (z : GalAbs ℚ → ZMod (p.val ^ n)) : Prop where
  law g h : z (g*h) = z g + PadicInt.toZModPow n ((cyc ℚ p g).val * θ i g) * z h
  continuous : Continuous z
  quiet q : q ∉ S p (tint i) → ∀ g ∈ (ratPlace q).inertia, z g = 0
  arch : z qbarConj = 0

def Primed (z : Branch p → GalAbs ℚ → ℤ_[p]) : Prop :=
  ∃ h n : ℕ, h < n ∧
    (p.val ^ n) ^ period p ≤ p.val ^ h * ∏ i, addOrderOf (PadicInt.toZModPow n ∘ z i) ∧
    ((∀ i : Branch p, Finite {f // Beats i n f}) →
      (p.val ^ n) ^ period p * p.val ^ h ≤ ∏ i : Branch p, Nat.card {f // Beats i n f})

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
