module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Splice.Profile
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.CapWindingAndTraversal
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.SingleProof
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic

/-!
# The cap: inventory, ambient, insertion

Part of the tail construction (Paper I). The fixed costs, including
the insertion and a few functions of the model, matter only at sharp
unit scale. Use slow diagonalization to obtain growing degree. Borrow
single-step arithmetic to operate the cap to any sharp depth.

Form the sharp gate, retaining the right to evaluate real formulas at
representatives of points in its scope. Run the insertion stage from a
straight gate. We are ready to access both ends of an expansion profile.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind.Upper

open Splice Taper Lower Set Filter
open GridCutoff
open scoped FastCol Topology
open scoped FastVector Hyper
open VortexWinding (Cap volumeCoordinates circZ)
variable [Scale]

/-! ## Inventory -/

def OrderOne (P : ℝ) (f : R3 → ℝ) := ∀ k, JetBoundOn k 2 P⁻¹ f univ P

/-- One instance of the real cap geometry with its insertion motion.
The integer d is odd; degree is d². All the costs of one step fit within P. -/
structure Receipt (W b L K : ℝ) (c : Cap) (T : Motion) (d : ℕ) (P : ℝ) : Prop where
  law : c.Law (W + 1) b L K d
  step : PotentialSynthesis.Device.Input P P c.M
  insert : PotentialSynthesis.Device.Input P P T
  feed {p : R3} : p ∈ Cap.source (W + 1) →
    T 1 (cyc3.symm p) = c.scale • VortexWinding.volumeCoordinates (c.feed p)
  speed : 3 ≤ d
  budget : (d : ℝ) ^ 2 ≤ P
  scale : Funds P c.scale
  η : Funds P c.η
  β : Funds P c.β
  gate : OrderOne P c.gate
  off : OrderOne P c.off
  fee : c.C ≤ P

/-- Inventory at our scale: instances of unbounded degree but with P slow.
Constants are fixed; L is the scale inflation, K an excess cost geometric base. -/
structure Stock where
  W : ℝ
  w : 1 ≤ W
  b : ℝ
  L : ℝ
  K : ℝ
  l : 10 ≤ L
  wide : 1 ≤ b
  volume : L ^ 3 = b ^ 2
  k : 1 ≤ K
  c : RepresentativeSequence Cap
  T : RepresentativeSequence Motion
  d : RepresentativeSequence ℕ
  P : RepresentativeSequence ℝ
  receipt (i) : Receipt W b L K (c i) (T i) (d i) (P i)
  slow : P ≼ 1
  high : (Hyper.mk d).Big

section

omit [Scale]

private theorem receipt {W b L K c} {d : ℕ}
    (D : 3 ≤ d) (h : Cap.Law c (W + 1) b L K d) :
    ∃ T P, Receipt W b L K c T d P := by
  obtain ⟨T, m, g, s, f⟩ := h.insertion _ det_cyc3_symm
  refine ⟨T, Eventually.exists (f := atTop) ?_⟩
  filter_upwards [cheap h.move h.gev h.supp, cheap m g s, eventually_ge_atTop ((d : ℝ) ^ 2),
    funds h.scale_pos, funds h.η_mem.1, funds h.β_mem.1, h.gev_gate.eventually_jetOn h.supp_gate,
    h.gev_off.eventually_jetOn h.supp_off, eventually_ge_atTop c.C]
    with P a t j v y z u w r
  exact ⟨h, a, t, fun hp => subset_of_mem_nhdsSet f hp, D, j, v, y, z, u, w, r⟩

end

theorem stock {W : ℝ} (w : 1 ≤ W) :
    ∃ s : Stock, s.W = W := by
  obtain ⟨b, L, u, v, eq, h, -⟩ := VortexWinding.exists_scale_pair VortexWinding.exists_caps
  obtain ⟨K, k, F⟩ := h _ v eq
  let d (n : ℕ) := 2 * n + 3
  have D (n) : 3 ≤ d n := by unfold d; omega
  choose c law using fun n =>
    F (d n) ⟨n + 1, by unfold d; omega⟩ (D n) (W + 1) (by linarith)
  choose T P r using fun n => receipt (D n) (law n)
  obtain ⟨j, g, s⟩ := slow_diagonal P
  exact ⟨⟨W, w, b, L, K, v, u, eq, k, c ∘ j, T ∘ j, d ∘ j, P ∘ j,
     fun _ => r _, s, fun n => (g n).trans (by transfer i; unfold Function.comp d; omega)⟩, rfl⟩

theorem size_represents {x : RepresentativeSequence ℝ} (h : x ≼ 1)
    (p : Ev i, 1 ≤ x i) : ∃ z, Represents x z ∧ Size z := by
  obtain ⟨z, a, l, u⟩ := unitRep h p
  exact ⟨z, a, one_pos.trans_le l, u⟩

namespace Stock

variable (s : Stock)

theorem one : 1 ≤ s.L := le_trans (by norm_num) s.l
theorem pos : 0 < s.L := one_pos.trans_le s.one
theorem bpos : 0 < s.b := one_pos.trans_le s.wide

theorem afford {x : RepresentativeSequence ℝ}
    (h : ∀ i, Funds (s.P i) (x i)) : ∃ z, Represents x z ∧ Size z := by
  obtain ⟨z, a, b, c⟩ := Lower.afford s.slow h
  exact ⟨z, a, b, c⟩

theorem dge (i) : 1 ≤ (s.d i : ℝ) := by
  exact_mod_cast le_trans (by decide : 1 ≤ 3) (s.receipt i).speed

def m (i : ℕ) : ℝ := (s.d i : ℝ) ^ 2

theorem mge (i) : 1 ≤ s.m i := one_le_pow₀ (s.dge i)

theorem slow_m : s.m ≼ 1 :=
  slow_mono s.slow (holds_of_all fun i => ⟨sq_nonneg _, (s.receipt i).budget⟩)

theorem high_m (x : ℝ) : Ev i, x < s.m i := by
  obtain ⟨n, h⟩ := exists_nat_gt x
  have r : Ev i, n ≤ s.d i := s.high n
  exact r.mono fun i hi =>
    h.trans_le ((Nat.cast_le.mpr hi).trans (le_self_pow₀ (s.dge i) (by decide)))

private theorem base : ((Hyper.mk s.d) ^ 2).up = Hyper.mk s.m := by
  transfer i; exact Nat.cast_pow ..

private theorem balance (i) :
    s.L ^ 3 * ((s.b * (s.d i : ℝ))⁻¹) ^ 2 * ((s.d i ^ 2 : ℕ) : ℝ) = 1 := by
  rw [s.volume, Nat.cast_pow, mul_right_comm, ← mul_pow, ← mul_pow,
    mul_inv_cancel₀ (mul_pos s.bpos (one_pos.trans_le (s.dge i))).ne', one_pow]

/-- Bookkeeping-only regular geometry corresponding to the fastest expansion. -/
def clock : Single where
  m := (Hyper.mk s.d) ^ 2
  σ := Hyper.std s.L
  α := Hyper.mk fun i => (s.b * (s.d i : ℝ))⁻¹
  c _ := 0
  m_small := by rw [Hyper.Small, s.base, Hyper.slow_mk]; exact s.slow_m
  m_big n := (s.high n).trans (by
    transfer i; exact le_self_pow₀ (le_trans (by decide) (s.receipt i).speed) (by decide))
  α_pos := by transfer i; exact inv_pos.mpr (mul_pos s.bpos (one_pos.trans_le (s.dge i)))
  det := by transfer i; exact s.balance _
  σ_ge := by transfer i; exact s.l
  σ_le n := by
    rw [s.base]
    have h := s.high_m (s.L ^ n)
    exact h.mono fun _ => le_of_lt
  regular_c := RegularOn.const _
  periodic_c _ _ := rfl
  jet_c _ := (JetBound.const 0).mono (by simp)

/-- A representative of an affordable length. -/
structure Slot (n : RepresentativeSequence ℕ) (j : Hyper ℕ) : Prop where
  eq : Hyper.mk n = j
  fit : s.clock.fits j

theorem seq {j : Hyper ℕ} (h : s.clock.fits j) : s.Slot j.seq j := ⟨j.mk_seq, h⟩

namespace Slot

variable {s} {n r : RepresentativeSequence ℕ} {j k : Hyper ℕ} (a : s.Slot n j)
include a

theorem add (b : s.Slot r k) : s.Slot (fun i => n i + r i) (j + k) :=
  ⟨by rw [← a.eq, ← b.eq]; rfl, a.fit.add b.fit⟩

theorem shorter {r} (d : Ev i, r i ≤ n i) : s.Slot r (Hyper.mk r) :=
  ⟨rfl, a.fit.mono (by rw [← a.eq]; exact d)⟩

theorem len : Represents (fun i => s.m i ^ n i) (s.clock.len j) :=
  s.clock.represents_len a.fit a.eq s.base.symm

theorem size : Represents (fun i => s.L ^ n i) (s.clock.size j) :=
  s.clock.represents_size a.fit a.eq rfl

theorem slow {x : ℝ} (p : 0 ≤ x) : (fun i => x ^ n i) ≼ 1 := by
  rw [← Hyper.slow_mk]
  change ((Hyper.std x).ipow (Hyper.mk n)).Slow
  rw [a.eq]
  exact a.fit.fixed_slow p

theorem factor {x} (p : 1 ≤ x) : ∃ z, Represents (fun i => x ^ n i) z ∧ Size z :=
  size_represents (a.slow (zero_le_one.trans p)) (holds_of_all fun _ => one_le_pow₀ p)

theorem ceiling :
    ∃ z : 𝓡, Represents (fun i => (s.K * s.m i) ^ n i) z ∧ ‖z‖ = ‖s.clock.len j‖ := by
  obtain ⟨_, b, c⟩ := a.factor s.k
  simp_rw [mul_pow]
  exact ⟨_, b.mul a.len, by rw [norm_mul, c.unit, one_mul]⟩

end Slot
end Stock

/-! ## The ambient show -/

omit [Scale] in
private theorem combine {l r K d : ℝ} {n : ℕ} (a : 1 ≤ l) (b : 1 ≤ r)
    (k : 1 ≤ K) (h : l * r ≤ (K * d ^ 3) ^ n) :
    (l * r) ^ 2 ≤ ((K * d ^ 2) ^ n) ^ 3 := by
  apply (pow_le_pow_left₀ (zero_le_one.trans (one_le_mul_of_one_le_of_one_le a b)) h 2).trans
  rw [pow_right_comm, pow_right_comm _ n 3, mul_pow, mul_pow K, pow_right_comm d]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ k (by decide)) (by positivity)) n

namespace Stock

variable (s : Stock) (i n : ℕ)

def roll := cycle ((s.c i).roll s.L n)
def act := cycle (s.c i).M
def price := (s.c i).C * s.K ^ n

theorem power : 0 < s.L ^ n := pow_pos s.pos n

theorem roll_next (x) :
    s.roll i (n + 1) 1 x = s.L ^ n • s.act i 1 ((s.L ^ n)⁻¹ • s.roll i n 1 x) := by
  simp [roll, cycle, Motion.conjOrtho_apply, Cap.roll, VortexWinding.rollPlain_succ,
    Motion.dilate_apply _ (s.power n).ne', act]

private theorem supp :
    ((s.c i).roll s.L n).SupportedIn (Metric.closedBall 0 (s.L ^ n * s.P i)) := by
  have k := (s.receipt i).step
  rw [mul_comm]
  exact VortexWinding.rollPlain_supp _ s.one k.bound.pos.le
    ((k.supp.mono Metric.ball_subset_closedBall).mono (Metric.closedBall_subset_closedBall
      (le_mul_of_one_le_right k.bound.pos.le s.one))) _

private theorem suit :
    Suit (s.roll i n) (s.L ^ n * s.P i) (s.price i n) ((s.K * s.m i) ^ n) where
  supp := (s.supp i n).conjOrtho_closedBall _
  rates x := by
    obtain ⟨_, _, a, b, c, -, w⟩ := (s.receipt i).law.warp n (cyc3.symm x)
    exact ⟨_, _, a, b, combine (w 1).one_le_l (w 1).one_le_n s.k c,
      by simpa using! (w 1).conjOrtho cyc3⟩

def play (n : RepresentativeSequence ℕ) : RepresentativeSequence Motion := fun i => s.roll i (n i)

variable {s} {n : RepresentativeSequence ℕ} {j : Hyper ℕ}

-- Extra geometric losses even compounded are slow.
theorem Slot.price (a : s.Slot n j) : (fun i => s.price i (n i)) ≼ 1 :=
  slow_mul (slow_mono s.slow (holds_of_all fun i =>
    ⟨zero_le_one.trans (s.receipt i).law.one_le_C, (s.receipt i).fee⟩))
    (a.slow (zero_le_one.trans s.k))

private theorem Slot.paid (a : s.Slot n j) :
    ∃ R P M z, Paid (s.play n) R P M z ∧ ‖z‖ = ‖s.clock.len j‖ :=
  let ⟨_, h, e⟩ := a.ceiling
  ⟨_, _, _, _, ⟨holds_of_all fun _ => s.suit _ _, slow_mul (a.slow s.pos.le) s.slow, a.price, h⟩, e⟩

end Stock

/-- A family E giving the cumulative ambient motion after each number of
steps, by descent of the roll motions. -/
def Series (s : Stock) (E : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3) :=
  Reel s.roll {j | s.clock.fits j} E

theorem series (s : Stock) : ∃ E, Series s E :=
  exists_reel fun _ h =>
    let ⟨_, _, _, _, p, _⟩ := (Stock.Slot.mk rfl h).paid
    p.exists_plays

theorem Stock.zero (s : Stock) : s.Slot (fun _ => 0) 0 := ⟨rfl, s.clock.fits_zero⟩
theorem Stock.second (s : Stock) : s.Slot (fun _ => 1) 1 := ⟨rfl, s.clock.fits_one⟩
theorem Stock.sz (s : Stock) {j} (h : s.clock.fits j) : Size (s.clock.size j) :=
  Splice.sz _ h

namespace Series

variable {s : Stock} {E} (w : Series s E) {n : RepresentativeSequence ℕ} {j : Hyper ℕ}
include w

theorem plays (a : s.Slot n j) : Plays (s.play n) (E j) :=
  w a.fit a.eq

theorem warp (h : s.clock.fits j) : Warp (E j) ‖s.clock.len j‖ := by
  obtain ⟨_, _, _, _, p, e⟩ := (s.seq h).paid
  rw [← e]
  exact (w.plays (s.seq h)).warp p

theorem base : E 0 = .refl _ := by
  refine Equiv.ext fun x => ?_
  obtain ⟨_, r⟩ := VRep.exists_rep x
  refine ((w.plays s.zero).endpoint r).eq_of_eq r (holds_of_all fun _ => ?_)
  simp [Stock.play, Stock.roll, cycle, Cap.roll, Motion.conjOrtho_apply]

theorem recur {d r} (b : Boards s.act s.P d r) (h : s.clock.fits j) (x) :
    E (j + 1) x = enlarge (s.clock.size j) d.f 1 (E j x) := by
  obtain ⟨_, y⟩ := VRep.exists_rep x
  have a := s.seq h
  have k := ((w.plays a).endpoint y).smul (a.size.inv (s.sz h).pos.ne')
  exact ((w.plays (a.add s.second)).endpoint y).eq_of_eq
    ((b.f Represents.one k).smul a.size) (holds_of_all fun _ => s.roll_next ..)

end Series

/-! ## Gates -/

/-- The gate for repeated winding. -/
structure Marquee (s : Stock) (A : Gate) : Prop where
  curved : A.curved
  go ⦃x p⦄ : VRep x p → p ∈ A.scope → Ev i, 0 < (s.c i).gate (volumeCoordinates (x i))
  return_core ⦃x p⦄ : VRep x p → (Ev i, (s.c i).gate (volumeCoordinates (x i)) = 1) → p ∈ A.core

/-! ## Marquee gate -/

-- Descend the warmth indicator, keeping it correct on the rim.
structure Temperature (s : Stock) (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular f
  jet (p) : JetBound (directions 1) f p 1
  repeats : Repeats f
  rep ⦃x p⦄ : VRep x p → p ∈ rim → Represents (fun i => (s.c i).gate (volumeCoordinates (x i))) (f p)

private theorem temperature (s : Stock) : ∃ f, Temperature s f := by
  obtain ⟨g, h, u⟩ := Lower.descend (X := CEu 3) (Y := 𝓡)
    (g := fun i x => (s.c i).gate (cyc3.symm x))
    s.slow (fun i => (s.receipt i).step.bound.pos) (fun i k x =>
      ((s.receipt i).gate k _ trivial).precomp
        cyc3.symm.toLinearIsometry.toContinuousLinearMap
        (by rw [LinearIsometry.norm_toContinuousLinearMap, one_mul, one_div]))
  have r := h.regOn.after CEu.ofVc_smooth.regOn
  refine ⟨fun p => g (.ofVc (ring p)), r.after ring_regular, fun p => ?_,
    fun _ hn _ => congrArg _ (ring_repeats _ hn _), ?_⟩
  · exact (ring_jet p).toOffset.feed
      ⟨r.regAt univ_mem, (u (.ofVc _)).bound⟩
  · intro x p xp hp
    simpa [VortexWinding.circZ] using h.repOn trivial
      (show Represents _ (CEu.ofVc (ring p)) from circum xp hp)

private theorem return_bounds (s : Stock) {x p} (xp : VRep x p)
    (h : Ev i, (s.c i).gate (volumeCoordinates (x i)) = 1) :
    |p 0| ≤ 8 ∧ |p 1| ≤ 2 := by
  have d := h.mono fun i e => (s.receipt i).law.bound (e.symm ▸ one_pos)
  exact ⟨(xp.comp 0).abs.le (Represents.natCast _) (d.mono fun _ => And.left),
     (xp.comp 1).abs.le (Represents.natCast _) (d.mono fun _ => And.right)⟩

/-- Make a sharp gate, with safety cutoff to stay in the rim. -/
theorem marquee (s : Stock) : ∃ A, Marquee s A := by
  obtain ⟨f, h⟩ := temperature s
  let A : Gate := {
    curved := True
    warmth := fun p => pane 9 2.5 p * f p
    reg := (regular_pane _ _).mul h.reg
    jet := fun _ => (jetNorm_pane _ _ _).mul_one_left (h.jet _)
    repeats := fun _ _ hn _ => by simp [h.repeats _ hn, pane, window]; simp [shift]
    rim := fun _ hp _ => pane_support (left_ne_zero_of_mul hp.ne')
    ball := fun _ _ k => (k trivial).elim
  }
  refine ⟨A, trivial, ?_, ?_⟩
  · intro x p xp hp
    by_contra! k
    have z := (h.rep xp (A.on_rim hp trivial)).eq_of_eq Represents.zero
      (k.mono fun i d => le_antisymm d ((s.receipt i).law.gate_mem _).1)
    exact (A.pos hp).ne' (mul_eq_zero_of_right _ z)
  · intro x p xp k
    obtain ⟨a, b⟩ := return_bounds s xp k
    have r : p ∈ rim := ⟨a.trans (by norm_num), b.trans (by norm_num)⟩
    have e := (h.rep xp r).eq_of_eq Represents.one k
    show 0.5 ≤ pane 9 2.5 p * f p
    rw [e, pane_one (a.trans (by norm_num)) (b.trans (by norm_num))]
    norm_num

/-! ## Straight gate -/

private structure Entry (s : Stock) (A : Gate) : Prop where
  straight : StraightIn A s.W
  source ⦃x p⦄ : VRep x p → p ∈ A.scope → Ev i, x i ∈ Cap.source (s.W + 1)

private theorem entry (s : Stock) : ∃ A, Entry s A := by
  let R := fixed (s.W + 1)
  let g := fun p : AsymptoticVector3 => pane R R p * window 2 2 p
  have p := one_pos.trans_le s.w
  have w : 0 ≤ fixed s.W := Represents.zero.le (represents_fixed _) (holds_of_all fun _ => p.le)
  have d : fixed s.W ≤ R - 0.01 := by
    rw [show R = fixed s.W + 1 by simp [R, fixed_add, fixed_one]]; linarith
  have small {y} (h : 0 < g y) : |y 0| < R ∧ |y 1| < R ∧ |y 2| < 2 :=
    let ⟨u, c⟩ := mul_ne_zero_iff.mp h.ne'
    let ⟨a, b⟩ := pane_lt u
    ⟨a, b, window_support c⟩
  have x {b a : 𝓡} (h : |a| < b) (e : ‖b‖ = 1) : ‖a‖ ≤ 1 :=
    (norm_le_of_abs_le h.le).trans_eq e
  let A : Gate := {
    curved := False
    warmth := g
    reg := (regular_pane _ _).mul (regular_window _ _)
    jet := fun _ => (jetNorm_pane _ _ _).mul_one_left (jetNorm_window _ _ _)
    repeats := nofun
    rim := fun _ _ => nofun
    ball := fun y h _ => by
      obtain ⟨a, b, c⟩ := small h
      have e : ‖R‖ = 1 := norm_fixed (by linarith : s.W + 1 ≠ 0)
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        (cases_fin_three (x a e) (x b e) (x c (by simp)))
  }
  refine ⟨A, ⟨w, id, ?_⟩, ?_⟩
  · rintro y ⟨⟨a, b⟩, c⟩
    show 0.5 ≤ g y
    unfold g
    have z : |y 2| ≤ 1.9 := abs_le.mpr c
    rw [pane_one (a.trans d) (b.trans d), window_one (z.trans (by norm_num))]
    norm_num
  · intro _ y e h
    obtain ⟨a, b, c⟩ := small (A.pos h)
    exact (((e.comp 0).abs.lt (represents_fixed _) a).and
      (((e.comp 1).abs.lt (represents_fixed _) b).and
        ((e.comp 2).abs.lt (Represents.natCast 2) c))).mono
        fun _ k => ⟨⟨k.1.le, k.2.1.le⟩, k.2.2.le⟩

/-! ## Insertion -/

structure Entrance (s : Stock) (A B : Gate) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  straight : StraightIn A s.W
  stage : Stage True A B F 1 1
  rep ⦃x p⦄ : VRep x p → p ∈ A.scope →
    VRep (fun i => (s.c i).feed (x i)) (F p) ∧
      (Ev i, x i ∈ Cap.source (s.W + 1))

variable {s : Stock} {A B : Gate}

private abbrev v : AsymptoticVector2 := ![2, 0]
private abbrev w : AsymptoticVector2 := ![fixed 1.124, 0]

private theorem drift (x : 𝓡) (h : ‖x‖ = 1) : ‖(![x, 0] : AsymptoticVector2)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr (cases_fin_two h.le (by simp))

private theorem feed {η β} (h : Represents (fun i => (s.c i).η) η)
    (k : Represents (fun i => (s.c i).β) β)
    {x p} (xp : VRep x p) :
    VRep (fun i => (s.c i).feed (x i)) (angl η β v w p) := by
  apply cases_fin_three
  · have a := ((Represents.natCast 2).add ((represents_fixed 1.124).mul (xp.comp 2))).add
      (h.mul (xp.comp 0))
    change Represents _ (η * p 0 + (2 + p 2 * fixed 1.124))
    rw [add_comm, mul_comm (p 2)]
    exact a
  · change Represents _ (η * p 1 + (0 + p 2 * 0))
    rw [mul_zero, add_zero, add_zero]
    exact h.mul (xp.comp 1)
  · exact k.mul (xp.comp 2)

theorem Marquee.enter (g : Marquee s B) : ∃ A F, Entrance s A B F := by
  obtain ⟨A, e⟩ := entry s
  obtain ⟨η, h, a⟩ := s.afford (fun i => (s.receipt i).η)
  obtain ⟨β, k, b⟩ := s.afford (fun i => (s.receipt i).β)
  obtain ⟨z, rz, c⟩ := s.afford (fun i => (s.receipt i).scale)
  have l : Light s.T s.P := ⟨holds_of_all fun i => (s.receipt i).insert, s.slow⟩
  have u : OnRamp A η β w :=
    ⟨a, b, drift _ (norm_fixed (by norm_num)), fun t => (e.straight.flat t).elim⟩
  have m : MapsTo (angl η β v w) A.scope B.core := by
    intro p hp
    obtain ⟨_, xp⟩ := VRep.exists_rep p
    exact g.return_core (feed h k xp)
      ((e.source xp hp).mono fun i => (s.receipt i).law.feed_gate)
  refine ⟨A, _, e.straight, u.cross (z := z) l.cycleLight g.curved m ?_,
    fun _ _ xp hp => ⟨feed h k xp, e.source xp hp⟩⟩
  intro E play
  refine ⟨c, fun p hp => ?_⟩
  rw [start, ite_eq_right e.straight.flat]
  obtain ⟨x, xp⟩ := VRep.exists_rep p
  have r := circum (feed h k xp) (B.on_rim (B.mem (m hp)) g.curved)
  refine (play.endpoint xp).eq_of_eq (r.smul rz) ?_
  exact (e.source xp hp).mono fun i y => by
    simp [cycle, Motion.conjOrtho_apply, (s.receipt i).feed y, VortexWinding.circZ]

/-! ## The target for the cap stage -/

/-- Stage accomplishing the nonuniform expansion in this gate. -/
structure Crook (s : Stock) (A : Gate)
    (F : AsymptoticVector3 → AsymptoticVector3) (D : ℝ) : Prop where
  stage : Stage False A A F 1 D
  slow ⦃x p⦄ : VRep x p → p ∈ A.scope →
    (Ev i, volumeCoordinates (x i) ∈ (s.c i).slow) → ‖stretch F p‖ = 1
  fast ⦃x p⦄ : VRep x p → p ∈ A.scope →
    (Ev i, volumeCoordinates (x i) ∈ (s.c i).fast) → ‖stretch F p‖ = D

private theorem high {z : 𝓡} (h : 0.895 ≤ |z|) :
    ∃ t, Represents t z ∧ ∀ i, 0.895 ≤ |t i| := by
  have b : Represents (fun _ => (0.895 : ℝ)) (0.895 : 𝓡) := Represents.ofScientific ..
  rcases le_max_iff.mp h with d | d
  · have e := b.max (represents_reprSeq z)
    rw [max_eq_right d] at e
    exact ⟨_, e, fun _ => (le_max_left ..).trans (le_abs_self _)⟩
  · have e := b.neg.min (represents_reprSeq z)
    rw [min_eq_right (le_neg.mpr d)] at e
    exact ⟨_, e, fun _ => (le_neg.mpr (min_le_left ..)).trans (neg_le_abs _)⟩

theorem reached (g : Marquee s B) {F D} (r : Crook s B F D) : Reached s.W B 1 D := by
  obtain ⟨A, G, e⟩ := g.enter
  have j := e.stage.join r.stage (Or.inl rfl)
  rw [one_mul, one_mul] at j
  have eq {z} (hz : z ∈ Root.Z) :
      ‖stretch (F ∘ G) (stem z)‖ = ‖stretch F (G (stem z))‖ := by
    have x := e.straight.axis_mem hz
    rw [e.stage.seam.stretch_comp r.stage.seam x, norm_mul,
      le_antisymm (e.stage.seam.upper _ x) (e.stage.seam.lower _ x), one_mul]
  have m {z} (hz : z ∈ Root.Z) := e.stage.seam.maps (e.straight.axis_mem hz)
  refine ⟨A, _, e.straight, j, ?_, ?_⟩
  · intro z hz h
    have b : Represents (fun _ => (0.88 : ℝ)) (0.88 : 𝓡) := Represents.ofScientific ..
    obtain ⟨_, tz, a⟩ := witness (by norm_num) b h
    obtain ⟨x, u⟩ := e.rep (axis tz) (e.straight.axis_mem hz)
    exact (eq hz).trans (r.slow x (m hz)
      (u.mono fun i y => (s.receipt i).law.feed_slow y (a i)))
  · intro z hz h
    obtain ⟨_, tz, a⟩ := high h
    obtain ⟨x, u⟩ := e.rep (axis tz) (e.straight.axis_mem hz)
    exact (eq hz).trans (r.fast x (m hz)
      (u.mono fun i y => (s.receipt i).law.feed_fast y (a i)))

end VorticityPreparation.Asymptotic.Wind.Upper

end

end OAI.MathematicalPhysics.NavierStokes
