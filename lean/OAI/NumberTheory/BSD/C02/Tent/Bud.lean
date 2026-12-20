module
public import OAI.NumberTheory.BSD.C02.Tent.Cloth
public import OAI.NumberTheory.BSD.C02.Tent.Flare
public import OAI.NumberTheory.BSD.C02.Entropy.Target
public import OAI.NumberTheory.BSD.C02.Courier.Forms

/-! # Box-chip convention

The `Bud` data specify a single-coordinate box chip as a family of
finite scored devices. At this interface we do not ask for correctness:
later there is an exact bell law in terms of `Cart`.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open Plane NumberField RankCircuits
open scoped Classical
variable {K : NF} {s : Scale}

namespace Bud

variable (T : Target K s)

abbrev row (N : Modulus) : Row ℕ+ := fun n => .of (T.F.Ix → ZMod (N.val n))

/-- Symbol: least nonnegative representatives in the integral basis. -/
def sym (N : Modulus) (n : ℕ+) (x : row T N n) : 𝓞 T.F :=
  ∑ i, ((x i).val : ℤ) • RingOfIntegers.basis T.F i

abbrev color (v : K.Pl) : FinEmb T.F v.1 := ((v.restrict T.le).twist T.σ).2

/-- Frequency endpoints inverse to those of the box band. -/
def a := T.B.band.upper⁻¹
def b := T.B.band.lower⁻¹

def order (n : ℕ+) : ℕ := ⌈(n : ℝ)*T.B.h⌉₊

def ψ (n : ℕ+) := flare (a T) (b T) n

/-- The branch request, expressed in a rotated frame. -/
def cart (N : Modulus) (v : K.Pl) (n d : ℕ+) (h : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (x : Plane := 0) : Cart v.1 (row T N n) :=
  branch x (color T v) 0 (sym T N n) (order T n)
    (fun q => n*h*ψ T n ((R.symm q).fst/d))

/-- Centering score. -/
def bonus (n d : ℕ+) (h : ℝ) :=
  -(order T n * ((n:ℝ)*h) * (∫ r, ψ T n r ∂rayLaw)) / (2*d)

def Room (N : Modulus) (v : K.Pl) : Prop :=
  ∀ n, v.1.val ^ order T n ∣ N.val n

@[simp] theorem repr_sym (N : Modulus) (n : ℕ+) (x : row T N n) (i : T.F.Ix) :
    (RingOfIntegers.basis T.F).repr (sym T N n x) i = (x i).val :=
  congrFun ((RingOfIntegers.basis T.F).repr_sum_self (fun i => (x i).val)) i

theorem full (N : Modulus) (n : ℕ+) :
    BoxFull (RingOfIntegers.basis T.F) (N.val n) (sym T N n) where
  fits i := ⟨0, fun x => by
    rw [repr_sym, zero_add]
    exact ⟨by positivity, by exact_mod_cast (x i).val_lt⟩⟩
  inj := by
    intro x y h
    funext i; apply ZMod.val_injective
    apply Int.ofNat_inj.mp
    rw [← repr_sym T N n x, ← repr_sym T N n y, h]
  card := by
    change Nat.card (T.F.Ix → ZMod (N.val n)) = _
    rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card]

abbrev pack (N : Modulus) (n : ℕ+) :
    (T.X n → row T N n) ≃ letter (T.lab N) n :=
  (Equiv.curry ..).symm

end Bud

structure Bud (T : Target K s) where
  chip (N : Modulus) (v : K.Pl) : Note v.1 (Bud.row T N)
  fits (N : Modulus) (v : K.Pl) : (chip N v).Fits

namespace Bud
variable {T : Target K s} (b : Bud T) (N : Modulus) (v : K.Pl)

/-- Single-layer box chip at height h, in frame R translated to x. -/
abbrev frame (n d : ℕ+) (h : ℝ) (R : Plane ≃ₗᵢ[ℝ] Plane)
    (x : Plane) (t : ℕ+) : Silk Plane (row T N n → Cp v.1) :=
  ((b.chip N v n d t).dilate h).send (fun s => R s + x)

/-- Correctness: physical and cart semantics coincide up to centering score.
Later used only with `Cart.run`. -/
def Displays
    (run : ∀ {p : Nat.Primes} {α : Type} [Finite α], Cart p α → Bell p (α → Cp p)) : Prop :=
  ∀ (N : Modulus) (v : K.Pl) (n d : ℕ+) (h : ℝ), 0 ≤ h → h ≤ n →
    ∀ R x, Silk.bell v.1 (b.frame N v n d h R x) =
      run (cart T N v n d h R x) * Bell.cash (bonus T n d h)

/-- X-ray unit-time tensor, taking a copy of the chip for each coordinate. -/
abbrev X : Note v.1 (letter (T.lab N)) :=
  fun n d t =>
    (Silk.kronPi fun _ : T.X n => b.chip N v n d t).reindex (pack T N n)

theorem X_dilate (n d t : ℕ+) (h : ℝ) :
    ((b.X N v).dilate h n d t) =
      (Silk.kronPi fun _ : T.X n => (b.chip N v n d t).dilate h).reindex (pack T N n) := by
  rw [← Silk.dilate_kronPi]

theorem fits_X : (b.X N v).Fits where
  free n d t := .reindex (.kronPi fun _ => (b.fits N v).free n d t) _
  holds n d t := .reindex (.kronPi fun _ => (b.fits N v).holds n d t) _
  small := by
    obtain ⟨C, h⟩ := (b.fits N v).small
    refine ⟨C, h.mono fun n hn d t s hs => ?_⟩
    obtain ⟨_, hs'⟩ := Set.mem_iUnion.mp
      (Transcendence.Tensor.Layout.supp_pi
        (fun _ : T.X n => (b.chip N v n d t).loc) hs)
    exact hn d t s hs'

end Bud
end OAI.NumberTheory.BSD.C02
