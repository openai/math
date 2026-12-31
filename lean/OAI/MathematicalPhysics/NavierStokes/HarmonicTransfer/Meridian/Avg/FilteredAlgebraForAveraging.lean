module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Avg.Statement
public import OAI.Analysis.AsymptoticField.StandardScale.Param
public import OAI.Analysis.AsymptoticField.Param
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# A filtered algebra for averaging

Stream symbols depend on two times modulo one, and two limited spatial
variables. Filtration by powers of the frequency parameter. All fixed
derivatives on ordinary scales.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Meridian.Avg
open NavierStokes Analysis.AsymptoticField Set Filter
open scoped FastNormed FastCol FastAv

variable [Scale]

/-- Parameters for one averaging problem. When `stationary` holds symbols
will not depend on the slow time. -/
structure Params where
  N : 𝓡
  pos : 0 < N
  int : N ∈ cInt
  low : clogN ≼ₐ N ^ 2
  stationary : Prop

abbrev Params.δ (p : Params) := p.N⁻¹

/-- Coordinates: ((slow, fast), (area, height)). -/
abbrev X := Pair × Pair
abbrev Symb := X → 𝓡
def Ω := {x : X | Limited x.2}

def timeVec (u : Pair) : X := (u, 0)
def spaceVec (v : Pair) : X := (0, v)

def eT := timeVec (1, 0)
def eS := timeVec (0, 1)
def eA := spaceVec (1, 0)
def eZ := spaceVec (0, 1)

def Period (p : Params) (u : Pair) := (u.1 ∈ cInt ∨ p.stationary) ∧ u.2 ∈ cInt

/-- Order `k` means periodic and of size O(δ^k), in any number of derivatives. -/
structure Order (p : Params) (k : ℕ) (f : Symb) : Prop where
  reg : RegularOn f Ω
  inv : ∀ {u}, Period p u → ∀ ⦃x⦄, x ∈ Ω → f (x + timeVec u) = f x
  bound : ∀ ⦃x⦄, x ∈ Ω → AvRegAt (fun y => p.N ^ k * f y) x

/-! ## The parameters and domain -/

namespace Params
variable (p : Params)

theorem ne : p.N ≠ 0 := p.pos.ne'

theorem big : 1 ≺ₐ p.N := by ctrop [p.low]

theorem δ_pos : 0 < p.δ := inv_pos.mpr p.pos

theorem small : p.δ ≺ₐ 1 := by unfold δ; ctrop [p.big]

theorem limited : Limited p.δ := limited_real.mpr (by ctrop [p.small])

theorem tiny (a : 𝓡) (ha : ∀ n : ℕ, Limited (p.N ^ n * a)) : a ≺ₚ 1 := by
  rintro ⟨k, hk⟩
  have hall := limited_real.mp (ha (2 * k + 1))
  rw [pow_succ, pow_mul] at hall
  exact p.big (by ctrop [Arch.pow p.low k, hall, hk])

end Params

@[simp] theorem ltT : Limited eT := by simp [eT, timeVec]
@[simp] theorem ltA : Limited eA := by simp [eA, spaceVec]
@[simp] theorem ltZ : Limited eZ := by simp [eZ, spaceVec]

variable {p : Params} {x : X}

theorem aΩ : AOpen Ω := by
  intro x hx
  exact (AvMapAt.id (x := x)).snd.tendsto (aopen_limited hx)

theorem oΩ : IsOpen Ω := aΩ.isOpen

theorem openΩ : OpenRep Ω :=
  (aopen_limited.openRep (fun _ h => h)).preimage (by fun_prop : NearlyInternal (Prod.snd : X → Pair))

theorem time_mem (hx : x ∈ Ω) (u) : x + timeVec u ∈ Ω := by
  simpa [Ω, timeVec] using hx

theorem space_av (hx : x ∈ Ω) : AvRegAt Prod.snd x := AvMapAt.id.snd.av hx

/-! ## Algebra -/

variable {f g : Symb} {j k : ℕ}

namespace Order

theorem regAt (hf : Order p k f) (hx : x ∈ Ω) : RegularAt f x :=
  hf.reg.regAt (oΩ.mem_nhds hx)

theorem lower (hf : Order p k f) (h : j ≤ k) : Order p j f := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨hf.reg, hf.inv, fun x hx =>
    ((AvRegAt.const (p.limited.pow i)).mul (hf.bound hx)).congr ?_⟩
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [pow_add, mul_comm (p.N ^ j) (p.N ^ i), mul_assoc, Params.δ, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ p.ne)]

theorem base (hf : Order p k f) : Order p 0 f := hf.lower (Nat.zero_le k)

theorem av (hf : Order p k f) (hx : x ∈ Ω) : AvRegAt f x := by
  simpa only [pow_zero, one_mul] using hf.base.bound hx

theorem limited (hf : Order p k f) (hx : x ∈ Ω) : Limited (f x) :=
  (hf.av hx).limited

theorem congr (hf : Order p k f) (h : ∀ x ∈ Ω, g x = f x) : Order p k g := by
  refine ⟨hf.reg.congr h, fun {u} hu x hx => ?_, fun x hx => (hf.bound hx).congr ?_⟩
  · rw [h _ (time_mem hx u), hf.inv hu hx, h _ hx]
  · filter_upwards [aΩ hx] with y hy
    rw [h y hy]

theorem zero : Order p k (fun _ => 0) :=
  ⟨by fun_prop, fun _ _ _ => rfl, fun _ _ => AvRegAt.const (by simp)⟩

theorem const {c} (hc : Limited c) : Order p 0 (fun _ => c) :=
  ⟨by fun_prop, fun _ _ _ => rfl, fun _ _ => AvRegAt.const (by simpa)⟩

theorem delta : Order p 1 (fun _ => p.δ) :=
  ⟨by fun_prop, fun _ _ _ => rfl, fun _ _ => AvRegAt.const (by simp [Params.δ, p.ne])⟩

theorem add (hf : Order p k f) (hg : Order p k g) : Order p k (fun x => f x + g x) :=
  ⟨hf.reg.add hg.reg, fun hu _ hx => by rw [hf.inv hu hx, hg.inv hu hx],
    fun _ hx => by simpa only [mul_add] using (hf.bound hx).add (hg.bound hx)⟩

theorem neg (hf : Order p k f) : Order p k (fun x => -f x) :=
  ⟨hf.reg.neg, fun hu _ hx => by rw [hf.inv hu hx],
    fun _ hx => by simpa only [mul_neg] using (hf.bound hx).neg⟩

theorem sub (hf : Order p k f) (hg : Order p k g) : Order p k (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Order p j f) (hg : Order p k g) : Order p (j + k) (fun x => f x * g x) := by
  refine ⟨hf.reg.mul hg.reg, fun hu _ hx => by rw [hf.inv hu hx, hg.inv hu hx],
    fun _ hx => ((hf.bound hx).mul (hg.bound hx)).congr ?_⟩
  exact Eventually.of_forall fun _ => by rw [pow_add]; exact mul_mul_mul_comm ..

theorem mul_left (hf : Order p 0 f) (hg : Order p k g) : Order p k (fun x => f x * g x) := by
  simpa only [zero_add] using hf.mul hg

theorem step (hf : Order p k f) : Order p (k + 1) (fun x => p.δ * f x) := by
  simpa only [Nat.add_comm 1 k] using delta.mul hf

theorem area : Order p 0 (fun x => x.2.1) :=
  ⟨by fun_prop, fun _ _ _ => by simp [timeVec],
    fun _ hx => by simpa using (space_av hx).fst⟩

theorem axial : Order p 0 (fun x => x.2.2) :=
  ⟨by fun_prop, fun _ _ _ => by simp [timeVec],
    fun _ hx => by simpa using (space_av hx).snd⟩

end Order

abbrev D (d : X) (f : Symb) : Symb := dirDerivWithin univ d f

theorem D_eq (d) (f : Symb) (x) : D d f x = fderiv 𝓡 f x d := dirDerivWithin_univ ..

theorem Order.diff (hf : Order p k f) {d} (hd : Limited d) : Order p k (D d f) := by
  constructor
  · exact (hf.reg.cd oΩ.uniqueDiffOn d).congr fun _ hx =>
      (cds_of_mem_nhds (f := f) (oΩ.mem_nhds hx) [d]).symm
  · intro u hu x hx
    have h : (fun y => f (y + timeVec u)) =ᶠ[nhds x] f :=
      mem_of_superset (oΩ.mem_nhds hx) (fun _ hy => hf.inv hu hy)
    rw [D_eq, D_eq, ← fderiv_comp_add_right, h.fderiv_eq]
  · intro x hx
    refine ((hf.bound hx).cd hd).congr ?_
    filter_upwards [aΩ hx] with y hy
    exact ((hf.regAt hy).cdr.dirDerivWithin_const_mul _ _).symm

/-! ## Finite differences -/

/-- Move in direction `d` by a symbol amount. -/
def push (d : X) (g : Symb) (x : X) := x + g x • d
def pull (d : X) (g f : Symb) : Symb := fun x => f (push d g x)

theorem step_mem (hx : x ∈ Ω) {d} (hd : Limited d) : x + d ∈ Ω :=
  Limited.add hx hd.snd

namespace Order

variable {d : X}

theorem push_mem (hg : Order p j g) (hd : Limited d) (hx : x ∈ Ω) :
    push d g x ∈ Ω :=
  step_mem hx ((hg.limited hx).smul hd)

theorem push_av (hg : Order p j g) (hd : Limited d) (hx : x ∈ Ω) :
    AvMapAt (push d g) x :=
  .add .id ((hg.av hx).smul (.const hd)).map

theorem push_reg (hg : Order p j g) (d) : RegularOn (push d g) Ω :=
  .add .id (hg.reg.smul (.const d))

theorem shift (hf : Order p k f) (hd : Limited d) (hg : Order p j g) :
    Order p k (pull d g f) := by
  refine ⟨hf.reg.comp (hg.push_reg d) (fun _ => hg.push_mem hd), ?_,
    fun _ hx => (hg.push_av hd hx).thenAv (hf.bound (hg.push_mem hd hx))⟩
  intro u hu x hx
  simp only [pull, push, hg.inv hu hx]
  rw [add_right_comm]
  exact hf.inv hu (hg.push_mem hd hx)

variable {r : Symb} {i m : ℕ}

/-- The key gain: difference between two shifts gains order
(at least) that of the difference of shift amounts. By expressing the
difference in terms of a chord average of the derivative. -/
theorem shift_pair (hf : Order p k f) (hd : Limited d)
    (hg : Order p i g) (hr : Order p m r) (he : Order p j (fun x => g x - r x)) :
    Order p (k + j) (fun x => pull d g f x - pull d r f x) := by
  have h0 := (hf.shift hd hg).sub (hf.shift hd hr)
  refine ⟨h0.reg, h0.inv, fun x hx => ?_⟩
  let F y := p.N ^ k * f y
  have hF : RegularOn F Ω := (.mul (.const _) hf.reg)
  have hl y (hy : y ∈ Ω) : Limited (push d g y - push d r y) := by
    rw [push, push, add_sub_add_left_eq_sub, ← sub_smul]
    exact (he.limited hy).smul hd
  have hseg y (hy : y ∈ Ω) t (ht : t ∈ uIcc (0 : 𝓡) 1) :=
    step_mem (hr.push_mem hd hy) ((limited_zero.uIcc limited_one ht).smul (hl y hy))
  refine (chordAvg_av (g := F) (hr.push_av hd hx) (hg.push_av hd hx) (hl x hx)
    ((he.bound hx).smul (.const hd))
    (fun t ht => (hf.bound (hseg x hx t ht)).map)).congr ?_
  filter_upwards [aΩ hx] with y hy
  rw [RegOn.chordAvg hF oΩ (hseg y hy) (p.N ^ j)]
  · rw [smul_eq_mul, pow_add]
    unfold pull F
    ring
  · rw [push, push, add_sub_add_left_eq_sub, ← sub_smul, mul_smul]

theorem difference (hf : Order p k f) (hd : Limited d) (hg : Order p j g) :
    Order p (k + j) (fun x => pull d g f x - f x) := by
  simpa [pull, push] using hf.shift_pair hd hg (zero (k := j)) (hg.sub zero)

/-- Second centered difference: twice the gain. -/
theorem centered (hf : Order p k f) (hd : Limited d) (hg : Order p j g) :
    Order p (k + (j + j)) (fun x =>
      (pull d g f x - f x) + (pull d (fun y => -g y) f x - f x)) := by
  -- Take a difference by g and then by -g. Their composition is still
  -- a shift; it is smaller, a difference of g itself, so either term
  -- in the resulting expression has the extra saving.
  have h1 := (hf.difference hd hg).difference hd hg.neg
  have h2 := hf.difference hd (hg.difference hd hg.neg)
  rw [add_assoc] at h1
  refine (h2.sub h1).congr fun x _ => ?_
  let r y := -g y
  let e y := pull d r g y - g y
  have he : push d g (push d r x) = push d e x := by
    change (x + (-g x) • d) + (pull d r g x) • d = x + (pull d r g x - g x) • d
    rw [sub_eq_add_neg, add_smul, add_assoc, add_comm ((-g x) • d)]
  simp only [pull]
  rw [he]
  unfold e pull r
  ring

end Order

/-! ## Periods and fast-time primitives -/

/-- Generator equalities for periodicity. -/
def Stable (p : Params) (f : Symb) :=
  (∀ x ∈ Ω, f ((x.1.1 + 1, x.1.2), x.2) = f x) ∧
  (∀ x ∈ Ω, f ((x.1.1, x.1.2 + 1), x.2) = f x) ∧
  (p.stationary → ∀ x ∈ Ω, f ((0, x.1.2), x.2) = f x)

theorem Order.translate (hf : Order p k f) {u v} (hu : u ∈ cInt ∨ p.stationary)
    (hv : v ∈ cInt) (hx : x ∈ Ω) :
    f ((x.1.1 + u, x.1.2 + v), x.2) = f x := by
  rcases x with ⟨⟨_, _⟩, _⟩
  simpa [timeVec, Prod.mk_add_mk] using hf.inv (u := (u, v)) ⟨hu, hv⟩ hx

theorem Order.stable (hf : Order p k f) : Stable p f :=
  ⟨fun _ hx => by simpa using hf.translate (.inl cInt.one_mem) cInt.zero_mem hx,
   fun _ hx => by simpa using hf.translate (.inl cInt.zero_mem) cInt.one_mem hx,
   fun h x hx => by simpa using hf.translate (u := -x.1.1) (.inr h) cInt.zero_mem hx⟩

theorem period_int {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y (fun _ => Y₀)] [ModelVectorSpace Y (fun _ => Y₀)] {g : 𝓡 → Y}
    (hg : NearlyInternal g) (hp : Function.Periodic g 1) {u} (hu : u ∈ cInt) :
    Function.Periodic g u := by simpa using periodic_cInt hg hp hu

theorem Stable.inv (hs : Stable p f) (hf : RegularOn f Ω)
    {u} (hu : Period p u) : ∀ ⦃x⦄, x ∈ Ω → f (x + timeVec u) = f x := by
  rcases u with ⟨u, v⟩
  rintro ⟨⟨t, s⟩, y⟩ hy
  simp only [timeVec, Prod.mk_add_mk, add_zero]
  trans f ((t + u, s), y)
  · exact period_int (hf.ni.comp (f := fun w => ((t + u, w), y)) (by fun_prop) (fun _ _ => hy))
      (fun w => hs.2.1 ((t + u, w), y) hy) hu.2 s
  rcases hu.1 with h | h
  · exact period_int (hf.ni.comp (f := fun w => ((w, s), y)) (by fun_prop) (fun _ _ => hy))
      (fun w => hs.1 ((w, s), y) hy) h t
  exact (hs.2.2 h ((t + u, s), y) hy).symm.trans (hs.2.2 h _ hy)

/-- Replace fast time. -/
def atS (x : X) (s : 𝓡) : X := ((x.1.1, s), x.2)

theorem at_mem (hx : x ∈ Ω) (s) : atS x s ∈ Ω := hx

def slice (f : Symb) (x : X) (s) := f (atS x s)
/-- Average over the fast phase. -/
def mean (f : Symb) (x : X) := intervalIntegral 0 1 (slice f x)
def primitive (f : Symb) (x : X) := intervalIntegral 0 x.1.2 (slice f x)

namespace Order

theorem slice_ni (hf : Order p k f) (hx : x ∈ Ω) : NearlyInternal (slice f x) :=
  hf.reg.ni.comp (f := atS x) (by unfold atS; fun_prop) (fun _ _ => hx)

theorem slice_on (hf : Order p k f) (hx : x ∈ Ω) {U} : NearlyInternalOn (slice f x) U :=
  (hf.slice_ni hx).mono (subset_univ _)

theorem slice_period (hf : Order p k f) (hx : x ∈ Ω) : Function.Periodic (slice f x) 1 :=
  fun s => hf.stable.2.1 _ (at_mem hx s)

private theorem integral_reg (hf : Order p k f) {b : X → 𝓡} (hb : RegularOn b Ω) :
    RegularOn (fun x => intervalIntegral 0 (b x) (slice f x)) Ω := by
  refine RegularOn.ci ?_ (.const _) hb (.of_isOpen oΩ) oΩ.uniqueDiffOn
  refine hf.reg.comp (f := fun w : X × 𝓡 => atS w.1 w.2) ?_ ?_
  · unfold atS; fun_prop
  · exact fun _ hw => hw.1

private theorem integral_av (hf : Order p k f) (hx : x ∈ Ω)
    {b : X → 𝓡} (hb : AvRegAt b x) :
    AvRegAt (fun y => p.N ^ k * intervalIntegral 0 (b y) (slice f y)) x := by
  have h (s) : AvRegAt (fun w : X × 𝓡 => p.N ^ k • slice f w.1 w.2) (x, s) :=
    (hf.bound (at_mem hx s)).comp_map (x := (x, s)) (f := fun w : X × 𝓡 => atS w.1 w.2)
      (by unfold atS; fun_prop)
  refine (AvRegAt.ci (f := fun y s => p.N ^ k • slice f y s)
    (.const limited_zero) hb (fun s _ => h s)).congr ?_
  filter_upwards [aΩ hx] with y hy
  exact (intervalIntegral_smul (hf.slice_on hy) _).symm

theorem average (hf : Order p k f) : Order p k (mean f) := by
  refine ⟨hf.integral_reg (.const _), fun {u} hu x hx => ?_,
    fun _ hx => hf.integral_av hx (.const limited_one)⟩
  apply intervalIntegral_congr
  intro s _
  simpa [slice, atS, timeVec] using hf.translate hu.1 cInt.zero_mem (at_mem hx s)

end Order

theorem shift_limited (t : 𝓡) : ∃ u ∈ cInt, Limited (t + u) := by
  refine ⟨-cfloor t, cInt.neg_mem (cfloor_mem _), limited_zero.uIcc limited_one ?_⟩
  rw [uIcc_of_le zero_le_one]
  constructor
  · exact sub_nonneg.mpr (cfloor_le t)
  · exact sub_le_iff_le_add'.mpr (lt_cfloor_add_one t).le

namespace Order

theorem integrate (hf : Order p k f) (hm : ∀ x ∈ Ω, mean f x = 0) :
    Order p k (primitive f) := by
  have hr : RegularOn (primitive f) Ω := hf.integral_reg (by fun_prop)
  have hs : Stable p (primitive f) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun h x hx => ?_⟩
    · exact intervalIntegral_congr (fun s _ => hf.stable.1 _ (at_mem hx s))
    · change intervalIntegral 0 (x.1.2 + 1) (slice f x) = intervalIntegral 0 x.1.2 (slice f x)
      rw [← intervalIntegral_add_adjacent (b := x.1.2) (hf.slice_on hx) (hf.slice_on hx),
        intervalIntegral_period (hf.slice_ni hx) (hf.slice_period hx)]
      exact add_eq_left.mpr (hm x hx)
    · exact intervalIntegral_congr (fun s _ => hf.stable.2.2 h _ (at_mem hx s))
  refine ⟨hr, hs.inv hr, fun x hx => ?_⟩
  obtain ⟨s, hs', hl⟩ := shift_limited x.1.2
  let u : Pair := (0, s)
  have ht : AvMapAt (fun y => y + timeVec u) x := by fun_prop
  have hb : AvRegAt (fun y => p.N ^ k * primitive f y) (x + timeVec u) :=
    hf.integral_av (time_mem hx _) (AvMapAt.id.fst.snd.av hl)
  refine (ht.thenAv hb).congr ?_
  have hu : Period p u := ⟨.inl cInt.zero_mem, hs'⟩
  filter_upwards [aΩ hx] with y hy
  rw [hs.inv hr hu hy]

theorem curve (hf : Order p k f) {c : 𝓡 → X} {d t}
    (hc : HasDerivAt c d t) (hx : c t ∈ Ω) :
    HasDerivAt (fun s => f (c s)) (D d f (c t)) t := by
  rw [D_eq]
  exact (hf.regAt hx).diff.hasFDerivAt.comp_hasDerivAt _ hc

theorem fast_primitive (hf : Order p k f) (hx : x ∈ Ω) :
    D eS (primitive f) x = f x := by
  have hr : RegularOn (primitive f) Ω := hf.integral_reg (by fun_prop)
  have h : HasDerivAt (atS x) eS x.1.2 :=
    ((hasDerivAt_const x.1.2 x.1.1).prodMk (hasDerivAt_id' _)).prodMk (hasDerivAt_const _ x.2)
  rw [D_eq]
  have hz := (hr.regAt (oΩ.mem_nhds (at_mem hx x.1.2))).diff.hasFDerivAt.comp_hasDerivAt _ h
  refine hz.unique ?_
  change HasDerivAt (fun s => intervalIntegral 0 s (slice f x)) (slice f x x.1.2) x.1.2
  exact hasDerivWithinAt_univ.mp (hasDerivWithinAt_intervalIntegral ordConnected_univ
    (hf.slice_ni hx) trivial trivial)

theorem mean_add (hf : Order p k f) (hg : Order p j g) (hx : x ∈ Ω) :
    mean (fun y => f y + g y) x = mean f x + mean g x :=
  intervalIntegral_add (hf.slice_on hx) (hg.slice_on hx)

theorem mean_sub (hf : Order p k f) (hg : Order p j g) (hx : x ∈ Ω) :
    mean (fun y => f y - g y) x = mean f x - mean g x :=
  intervalIntegral_sub (hf.slice_on hx) (hg.slice_on hx)

end Order

def Slow (f : Symb) : Prop := ∀ ⦃x⦄, x ∈ Ω → ∀ s, f (atS x s) = f x

theorem slow_mean (f) : Slow (mean f) := fun _ _ _ => rfl

theorem mean_slow (hf : Slow f) (hx : x ∈ Ω) : mean f x = f x := by
  have h : slice f x = fun _ => f x := funext (hf hx)
  simp [mean, h]

/-! ## Origin, seam and reflection -/

def Origin (f : Symb) : Prop := ∀ t, f (t, 0) = 0
def Seam (f : Symb) : Prop := ∀ x ∈ Ω, f (atS x 0) = 0

theorem origin_mem (t) : (t, 0) ∈ Ω := limited_zero

private theorem origin_slice (hf : Origin f) (t) : slice f (t, 0) = fun _ => 0 :=
  funext fun _ => hf _

theorem Origin.average (hf : Origin f) : Origin (mean f) :=
  fun t => by simp [mean, origin_slice hf t]

theorem Origin.integrate (hf : Origin f) : Origin (primitive f) :=
  fun t => by simp [primitive, origin_slice hf t]

theorem Origin.time (ho : Origin f) (hf : Order p k f) (v) :
    Origin (D (timeVec v) f) := by
  intro t
  have hl : HasDerivAt (fun s : 𝓡 => (t + s • v, (0 : Pair))) (timeVec v) 0 := by
    simpa [timeVec] using (((hasDerivAt_id' (0 : 𝓡)).smul_const v).const_add t).prodMk
      (hasDerivAt_const _ (0 : Pair))
  have h := hf.curve hl (origin_mem _)
  simp only [ho _, zero_smul, add_zero] at h
  exact h.unique (hasDerivAt_const _ _)

theorem primitive_seam (f) : Seam (primitive f) :=
  fun _ _ => intervalIntegral_same 0 _

theorem Seam.space (ho : Seam f) (hf : Order p k f) (v) :
    Seam (D (spaceVec v) f) := by
  intro x hx
  let c (s : 𝓡) : X := ((x.1.1, 0), x.2 + s • v)
  have hc : HasDerivAt c (spaceVec v) 0 := by
    apply (hasDerivAt_const _ _).prodMk
    simpa using ((hasDerivAt_id' (0 : 𝓡)).smul_const v).const_add x.2
  have hz : c 0 = atS x 0 := by simp [c, atS]
  have hh : c 0 ∈ Ω := hz.symm ▸ at_mem hx 0
  rw [← hz]
  refine (hf.curve hc hh).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq ?_)
  filter_upwards [hc.continuousAt (oΩ.mem_nhds hh)] with s hs
  exact ho _ hs

/-- Reverse fast time. -/
def mirror (x : X) := atS x (-x.1.2)

def EvenS (f : Symb) := ∀ x ∈ Ω, f (mirror x) = f x
def OddS (f : Symb) := ∀ x ∈ Ω, f (mirror x) = -f x

theorem mirror_mem (hx : x ∈ Ω) : mirror x ∈ Ω := hx

private theorem reflect_intervalIntegral (hf : Order p k f) (hx : x ∈ Ω) (s) :
    intervalIntegral 0 (-s) (slice f x) = -intervalIntegral 0 s (fun t => slice f x (-t)) := by
  simpa using (intervalIntegral_affine (a := 0) (b := s) (c := 0) (d := -1) (hf.slice_on hx)).symm

theorem Order.primitive_odd (hf : Order p k f) (he : EvenS f) :
    OddS (primitive f) := by
  intro x hx
  change intervalIntegral 0 (-x.1.2) (slice f x) = _
  rw [reflect_intervalIntegral hf hx, show (fun t => slice f x (-t)) = slice f x from
    funext (fun t => he _ (at_mem hx t))]
  rfl

theorem Order.mean_mirror (hf : Order p k f) (hx : x ∈ Ω) :
    mean (fun y => f (mirror y)) x = mean f x := by
  change intervalIntegral 0 1 (fun t => slice f x (-t)) = intervalIntegral 0 1 (slice f x)
  rw [← intervalIntegral_period (hf.slice_ni hx) (hf.slice_period hx) (-1), neg_add_cancel,
    intervalIntegral_symm (hf.slice_on hx), reflect_intervalIntegral hf hx, neg_neg]

/-- A symbol odd in fast time up to a given order has mean of that order. -/
theorem Order.by_parity (hf : Order p k f)
    (he : Order p j (fun x => f x + f (mirror x))) :
    Order p j (mean f) := by
  have hl : Limited ((2 : 𝓡)⁻¹) := (limited_real.mpr
    (VScale.arch.of_le (by norm_num) (by norm_num)))
  refine ((Order.const hl).mul_left he.average).congr fun x hx => ?_
  have hn : NearlyInternal (slice (fun y => f (mirror y)) x) :=
    (hf.slice_ni hx).comp (f := fun t => -t) (by fun_prop) (fun _ _ => trivial)
  have e : mean (fun y => f y + f (mirror y)) x =
      mean f x + mean (fun y => f (mirror y)) x :=
    intervalIntegral_add (hf.slice_on hx) (hn.mono (subset_univ _))
  rw [e, hf.mean_mirror hx]
  ring

theorem mirror_add (x d : X) (hd : d.1.2 = 0) :
    mirror (x + d) = mirror x + d := by
  simp [mirror, atS, Prod.ext_iff, hd]

theorem OddS.diff (ho : OddS f) (hf : Order p k f) {d : X} (hd : d.1.2 = 0) :
    OddS (D d f) := by
  have h (x : X) : HasDerivAt (fun t : 𝓡 => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : 𝓡)).smul_const d).const_add x
  have l (x) (hx : x ∈ Ω) : HasDerivAt (fun t : 𝓡 => f (x + t • d)) (D d f x) 0 := by
    simpa using hf.curve (h x) (by simpa)
  intro x hx
  refine (l _ (mirror_mem hx)).unique ((l x hx).neg.congr_of_eventuallyEq ?_)
  have ht : x + (0 : 𝓡) • d ∈ Ω := by simpa
  filter_upwards [(h x).continuousAt (oΩ.mem_nhds ht)] with t ht
  exact (congrArg f (mirror_add x (t • d) (by simp [hd])).symm).trans (ho _ ht)

end HarmonicTransfer.Meridian.Avg

end

end OAI.MathematicalPhysics.NavierStokes
