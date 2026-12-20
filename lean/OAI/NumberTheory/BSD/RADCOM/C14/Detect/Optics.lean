module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Readout
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.C14.Returns
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet

/-!
# Optics at a fixed width

Design of the lens and its numerical parameters, and interpolation task.

`Optics`: Given sensitivity-test width `f` and packet half-depth `h₀` from the
geometric stage, complete to fixed parameters ahead of choosing the
large-scale stage parameter P:

* rays indexed by `Arm` (`2*n` rays of depths `h`), summing to zero as
  integers
* probe packet used for interference suppression, of depth `r` on the
  multiple-by-`m` row; `m` clears ray differences
* ambient width `b` for the interference register
* output width `ω` for actual returns

Use two axes `v`, `y` apart from any of the posts for the sensitivity
test and the interference register, respectively, yielding the lens.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet

/-- Return precision, rational. -/
def ρ : ℚ := 1 / 10 ^ 300

theorem cast_ρ : (ρ : ℝ) = returnPrecision := by
  simp only [ρ, returnPrecision, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat]

theorem ρ_pos : 0 < ρ := by unfold ρ; positivity
theorem ρ_lt : ρ < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ (by norm_num) (by decide))

/-- Readout error constant. -/
def δ : ℝ := returnPrecision / 2

theorem δ_pos : 0 < δ := half_pos returnPrecision_pos

structure Optics where
  f : ℕ
  h₀ : ℚ
  n : ℕ
  ω : ℚ
  b : ℚ
  many : 10 ≤ n

namespace Optics

variable (o : Optics)

theorem n_pos : 0 < o.n := lt_of_lt_of_le (by decide) o.many

instance : NeZero o.n := ⟨o.n_pos.ne'⟩

abbrev Arm := Fin o.n × Bool

def ray (i : o.Arm) : ℤ :=
  if i.2 then (i.1.val : ℤ) + 1 else -((i.1.val : ℤ) + 1)

def h : ℚ := o.f / (2 * (o.n : ℚ))

def r : ℚ := 4 * (o.f : ℚ)

def m : ℤ := (2 * o.n).factorial

def g : ℚ := (o.m : ℚ)^2 * o.r

def crowd : ℚ := ∑ i : o.Arm, (o.ray i : ℚ)^2 * o.h

def fraction : ℝ := (o.h : ℝ) / o.b

structure Valid : Prop where
  h₀_pos : 0 < o.h₀
  width : 2 * o.h₀ < o.f
  h_le : o.h ≤ o.h₀
  ω_pos : 0 < o.ω
  ω_le : o.r + 2 ≤ ρ * o.ω
  room : o.crowd + o.g + o.h * 2 < o.b
  margin : 8 * o.ω * (o.m : ℚ)^2 ≤ o.b

theorem card_arm : Fintype.card o.Arm = 2 * o.n := by simp [Arm, mul_comm]

theorem ray_injective : Function.Injective o.ray := by
  rintro ⟨i, _|_⟩ ⟨j, _|_⟩ h <;> simp [ray] at h ⊢ <;> omega

theorem ray_le (i : o.Arm) : |o.ray i| ≤ o.n := by
  rw [abs_le, ray]
  split <;> omega

theorem sum_ray : ∑ i, o.ray i = 0 := by
  rw [Fintype.sum_prod_type]
  simp [ray]

theorem card_mul_h : Fintype.card o.Arm * o.h = (o.f : ℚ) := by
  rw [card_arm, h, Nat.cast_mul, Nat.cast_ofNat]
  have := o.n_pos
  exact mul_div_cancel₀ _ (by positivity)

theorem m_pos : 0 < o.m := Int.natCast_pos.mpr (Nat.factorial_pos _)

theorem dvd_m {i j : o.Arm} (hne : j ≠ i) : o.ray j - o.ray i ∣ o.m := by
  rw [m, ← Int.natAbs_dvd, Int.natCast_dvd_natCast]
  refine Nat.dvd_factorial (Int.natAbs_pos.mpr (sub_ne_zero.mpr (o.ray_injective.ne hne))) ?_
  have := abs_le.mp (o.ray_le i)
  have := abs_le.mp (o.ray_le j)
  omega

namespace Valid

variable {o} (ok : o.Valid)
include ok

theorem f_pos : 0 < (o.f : ℚ) := by linarith [ok.width, ok.h₀_pos]

theorem h_pos : 0 < o.h := div_pos ok.f_pos (by have := o.n_pos; positivity)
theorem r_pos : 0 < o.r := mul_pos (by norm_num) ok.f_pos
theorem g_pos : 0 < o.g :=
  mul_pos (pow_pos (by exact_mod_cast o.m_pos) _) ok.r_pos

theorem crowd_nonneg : 0 ≤ o.crowd :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) ok.h_pos.le

theorem h_lt_b : o.h < o.b := by
  linarith [ok.room, ok.crowd_nonneg, ok.g_pos, ok.h_pos]

theorem b_pos : 0 < o.b := ok.h_pos.trans ok.h_lt_b

theorem fraction_pos : 0 < o.fraction :=
  div_pos (by exact_mod_cast ok.h_pos) (by exact_mod_cast ok.b_pos)

end Valid

theorem exists_valid (f : ℕ) (h₀ : ℚ) (fpos : 0 < f) (range : h₀ ∈ Set.Ioo 0 0.01) :
    ∃ o : Optics, o.f = f ∧ o.h₀ = h₀ ∧ o.Valid := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 10 (f / (2 * h₀)))
  obtain ⟨many,nlarge⟩ := max_lt_iff.mp hn
  let ω : ℚ := (4 * f + 2) / ρ
  let o : Optics := ⟨f,h₀,n,ω,0, by exact_mod_cast many.le⟩
  obtain ⟨b,hb⟩ := exists_gt (max (o.crowd + o.g + o.h * 2) (8 * ω * (o.m : ℚ)^2))
  obtain ⟨room,margin⟩ := max_lt_iff.mp hb
  refine ⟨{o with b}, rfl, rfl, range.1, ?_, ?_, ?_, ?_, room, margin.le⟩
  · have : (1 : ℚ) ≤ f := by exact_mod_cast fpos
    change 2 * h₀ < (f : ℚ)
    linarith [range.2]
  · change f / (2 * (n : ℚ)) ≤ h₀
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ (by linarith [range.1])] at nlarge
    linarith
  · exact div_pos (by positivity) ρ_pos
  · exact (mul_div_cancel₀ _ ρ_pos.ne').ge

end Optics

variable {a : ℕ}

/-- Measurement axis. -/
def vIx : ℕ := 4
/-- Interference axis. -/
def yIx : ℕ := 6

theorem v_color : color vIx = .E := by decide
theorem y_color : color yIx = .E := by decide
theorem v_ne : vIx ≠ yIx := by decide

def pureFrame (k : ℕ) : Frame a := ⟨{k}, ∅⟩

def pureQ (k : ℕ) (r : ℚ) : HMat ℕ := r • (QMat.unitRow k).sq

abbrev vFrame : Frame a := pureFrame vIx
abbrev yFrame : Frame a := pureFrame yIx

namespace Optics

variable (o : Optics)

abbrev head := pureQ vIx o.f
abbrev foot := pureQ yIx o.b

/-- Row of the pocket wall. -/
def row : QRow ℕ := o.m • QMat.unitRow yIx

section

variable {T : Tower} {W : Coh}
variable (M : Mix T W a)

abbrev V := M.obj vFrame o.head
abbrev Y := M.obj yFrame o.foot

abbrev patch (g : T.E.dyadic) :=
  M.bpacket vFrame o.head vIx g ((2 * o.h₀ : ℚ) : ℝ)

abbrev jet (g : T.E.dyadic) :=
  M.bpacket yFrame o.foot yIx g o.h

abbrev pocket (t : T.E.dyadic) :=
  M.dualPacket yFrame o.foot o.row (-(o.m • t)) o.r

/-- Literal lens on the labels. -/
def lens {G : Type} (site : G → T.E.dyadic) : Lens W G where
  V := o.V M
  Y := o.Y M
  patch g := o.patch M (site g)
  jet g := o.jet M (site g)
  pocket t := o.pocket M (site t)

/-- Needed properties, uniform across dyadic sites. -/
structure Ready [W.Coords] : Prop where
  header : o.V M = W.unary vIx o.f
  patch_eq (g) : o.patch M g = (W.η.ob (W.unary vIx o.f)).perp
    (W.jet T.E vIx o.f g.val (2 * (o.h₀ : ℝ)))
  cost (g) : W.cost (o.Y M) (o.jet M g) = W.cost (o.Y M) (o.jet M 0)
  good {G : Type} [AddCommGroup G] (site : G →+ T.E.dyadic) :
    (o.lens M site).Good o.ray o.fraction

end

end Optics

class Interference : Prop where
  ready {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
    {o : Optics} (ok : o.Valid) : o.Ready M

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
