module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Vane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Bias
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.FurlAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass

/-!
# Actual mean of graded-line shifts

For flags (modulo p, one cutoff and letter at a time), we need
to keep track not just of the graded-line masses
but also the corresponding refined pins. For rational affinity
we'll use the group of shifts from tilt valuations. We call an
argument to this group "Tint" (the phase-dependent tilt unit).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Common.Hodge _root_.MeasureTheory MeasureTheory Filter
open scoped SharedCat.Cut

variable {p : Nat.Primes}

/-- Unary shifts generated via Teichmüller translation, parameterized
by simple tilt units (unit allowing denominators). -/
abbrev Tint (p : Nat.Primes) := Additive (SimpleFunc (Phase p) (Tilt p))ˣ

namespace Tint

theorem nz (x : Tint p) (q : Phase p) : x.toMul.val q ≠ 0 :=
  ((SimpleFunc.isUnit_iff _).mp x.toMul.isUnit q).ne_zero

def dur : Tint p →+ Duration p where
  toFun x := Duration.valuation x.toMul.val
  map_zero' := Duration.valuation_one
  map_add' x y := Duration.valuation_mul (Eventually.of_forall (nz x)) (Eventually.of_forall (nz y))

def pole : Tint p →+ RefinedPole p := RefinedPole.ofDuration.toAddMonoidHom.comp dur

theorem divide (x : Tint p) {n : ℕ} (hn : 0 < n) : ∃ y, n • y = x := by
  choose f hf using fun u : Tilt p => IsAlgClosed.exists_pow_nat_eq u hn
  let v := x.toMul.val.map f
  have hv : v ^ n = x.toMul.val := by ext; rw [SimpleFunc.pow_apply]; exact hf _
  have hu : IsUnit v := isUnit_of_dvd_one ((dvd_pow_self _ hn.ne').trans (hv.symm ▸ x.toMul.isUnit.dvd))
  exact ⟨Additive.ofMul hu.unit, Additive.toMul.injective (Units.ext hv)⟩

theorem mean_exists {ι : Type} [Fintype ι] (f : ι → Tint p) :
    ∃ y, Fintype.card ι • y = ∑ i, f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, by simp⟩
  · exact divide _ Fintype.card_pos

end Tint

/-- Choices of upper triangular flags. -/
structure Palette (p : Nat.Primes) where
  order (a : Letter) : LinearOrder a.ι
  change (a : Letter) (c : ℝ) : Furl.Change a p
  flag (a c) : letI := order a; Furl.Flag a p c (· < ·) (change a c)

instance : Nonempty (Palette p) := by
  let ord (a : Letter) : LinearOrder a.ι := IsWellOrder.linearOrder WellOrderingRel
  choose f hf using fun a c => Furl.exists_flag a p c
  exact ⟨⟨ord, f, hf⟩⟩

structure ShiftMass (a : Letter) (c : ℝ) (σ : a.ι → RefinedPole p) : Prop where
  lo (m : Furl.Margins p) (t) : m.lo a * Real.exp c ≤ mass (σ t)
  hi (m : Furl.Margins p) (t) : mass (σ t) ≤ m.hi a * Real.exp c
  mean : ∑ t, mass (σ t) = Fintype.card a.ι * (a.mean p * Real.exp c)

namespace Palette

section
variable (K : Palette p)
variable (a : Letter) (c : ℝ)

abbrev B := Furl.basis a p c (K.change a c)

lemma unit (t : a.ι) : IsUnit ((K.B a c).val t t) := by
  let := K.order a
  exact isUnit_iff_exists_inv.mpr ⟨_, upper_mul_inverse _ (fun _ _ => (K.flag a c).upper _ _) t⟩

def tint (t : a.ι) : Tint p :=
  let φ := SimpleFunc.mapRingHom (X := Phase p) (WLoc.red p 1);
  -Additive.ofMul ((K.unit a c t).map φ).unit

lemma pole_tint (t) :
    Tint.pole (K.tint a c t) = -vanePole ((K.B a c).val t t) := by
  unfold tint; dsimp only; rw [map_neg]; rfl

lemma shift : ShiftMass a c (fun t => Tint.pole (K.tint a c t)) := by
  constructor
  · intro m t
    rw [pole_tint, map_neg, vanePole, RefinedPole.mass_ofDuration]
    exact (K.flag a c).lo m t
  · intro m t
    rw [pole_tint, map_neg, vanePole, RefinedPole.mass_ofDuration]
    exact (K.flag a c).hi m t
  · simp only [pole_tint, map_neg, vanePole, RefinedPole.mass_ofDuration]
    exact (K.flag a c).mean

def mean : Tint p := (Tint.mean_exists (K.tint a c)).choose

theorem mean_spec :
    Fintype.card a.ι • K.mean a c = ∑ t, K.tint a c t :=
  (Tint.mean_exists _).choose_spec

theorem mass_mean (h : Fintype.card a.ι ≠ 0) :
    mass (Tint.pole (K.mean a c)) = a.mean p * Real.exp c := by
  apply mul_left_cancel₀ (show (Fintype.card a.ι : ℝ) ≠ 0 by exact_mod_cast h)
  rw [← nsmul_eq_mul, ← map_nsmul, ← map_nsmul, mean_spec, map_sum, map_sum]
  exact (K.shift a c).mean

end

variable (K : Palette p)
variable {I : Type} [DecidableEq I]

/-- The means add, as tensor coordinates form the product. -/
def ink (x : Wrd I) : I → RefinedPole p :=
  WW.ind (motive := fun _ : Wrd I => I → RefinedPole p) (fun _ => 0)
    (fun a t => Pi.single (M := fun _ => RefinedPole p) t.1 (Tint.pole (K.mean a t.2)))
    (fun _ _ => (· + ·)) x

@[simp] lemma ink_base (s : Shape) : K.ink (I := I) (.base s) = 0 := rfl
@[simp] lemma ink_one : K.ink (I := I) 1 = 0 := rfl
@[simp] lemma ink_mul (x y : Wrd I) : K.ink (x*y) = K.ink x + K.ink y := rfl
@[simp] lemma ink_ins (a : Letter) (i : I) (c : ℝ) :
    K.ink (Wrd.ins a i c) = Pi.single i (Tint.pole (K.mean a c)) := rfl

theorem mass_ink (x : Wrd I) (h : Fintype.card x.ι ≠ 0) (i : I) :
    mass (K.ink x i) = x.margin (fun a => a.mean p) i := by
  induction x with
  | base => simp
  | ins a j c =>
    by_cases he : i = j
    · simp [he]; exact K.mass_mean a c h
    · simp [he, Ne.symm he]
  | mul x y hx hy =>
    rw [show Fintype.card (x*y).ι = _ from Fintype.card_prod x.ι y.ι, mul_ne_zero_iff] at h
    simp [hx h.1, hy h.2]

end Palette
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
