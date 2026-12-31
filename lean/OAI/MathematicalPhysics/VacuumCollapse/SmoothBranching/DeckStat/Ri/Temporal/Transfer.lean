module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Bending
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Operator identities and transport of the wave equation

We verify on *actual fields* the intertwining implied by the
deformation equations for the symbols.

Consider a field on spacetime satisfying a first-order evolution,
and its values on the displaced surfaces. Write

* `z` for the displaced field, `v` its time (`s`) derivative;
* `w = v − act F z`, the new defect in the evolution;
* `u` for the deformation parameter, `D = ∂u − h ∂s`.

We have `D z = D v = 0`. Both for generator `f = F` and for the
synthesis symbol, the deformation equation gives

  D (act f z) = − act (comm f) w

up to small errors. Crucially, `comm f` is order ≤ 0, and from the
defect's known size at `u = 0` we can use a simple Gronwall argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Stat _root_.Set
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 3
local notation "N" => Freq.N
local notation "K" => capFreq

variable {I J : Type} [Fintype I] [Fintype J]

abbrev Field (J : Type) := X → J → ℂ
abbrev Track (J : Type) := ℝ → Field J

/-- Field and time derivative. -/
structure Path (z v : Track J) : Prop where
  cd : ContDiff ℝ 1 (Function.uncurry z)
  cont : Continuous (Function.uncurry v)
  der (s : ℝ) (x : X) : HasDerivAt (fun t => z t x) (v s x) s

/-- Evaluate on displaced surfaces. -/
def atGraph (h : X → ℝ) (z : Track J) (u s : ℝ) : Field J :=
  fun x => z (s + u * h x) x

omit [Fintype J] in
theorem graph_zero (h : X → ℝ) (z : Track J) (s : ℝ) : atGraph h z 0 s = z s := by
  funext x
  simp [atGraph]

/-- Multiply by the graph height. -/
def times (h : X → ℝ) (v : Field J) : Field J := fun x => h x • v x

/-- Derivative of the output along `D`, evaluated with the moved fields
`z` and `v`. -/
def current (R : ℝ) (f : MS J I) (u s : ℝ) (h : X → ℝ) (z v : Field J) : Field I :=
  act R 0 (slice (du f) u s) z - times h (act R 0 (slice (ds f) u s) z)
    + (act R 0 (slice f u s) (times h v) - times h (act R 0 (slice f u s) v))

section
open Micro.Extensions

/-! ## Exact differentiation -/

variable {z v : Track J} {h : X → ℝ}

theorem Path.graph_der (p : Path z v) (hh : ContDiff ℝ 1 h) (a c u : ℝ)
    (l : Λ 3 × J) :
    HasDerivAt (fun t => vanalyze (atGraph h z t (a - t * c)) l)
      (vanalyze (times h (atGraph h v u (a - u * c)) - c • atGraph h v u (a - u * c)) l) u := by
  obtain ⟨l, j⟩ := l
  have hc : ContDiff ℝ 1 (Function.uncurry fun t => atGraph h z t (a - t * c)) :=
    p.cd.comp (((contDiff_const.sub (contDiff_fst.mul contDiff_const)).add
      (contDiff_fst.mul (hh.comp contDiff_snd))).prodMk contDiff_snd)
  have hv : Continuous (atGraph h v u (a - u * c)) :=
    p.cont.comp ((continuous_const.add
      (continuous_const.mul hh.continuous)).prodMk continuous_id)
  refine hasDerivAt_analyze (f := fun t x => atGraph h z t (a - t * c) x j)
    (fun _ _ => (contDiff_pi.mp hc j).contDiffAt)
    (continuous_pi_iff.mp ((hh.continuous.smul hv).sub (continuous_const.smul hv)) j).continuousOn
    ?_ l
  intro x _
  have ht : HasDerivAt (fun t => a - t * c + t * h x) (h x - c) u := by
    simpa [sub_eq_add_neg, add_comm] using!
      (((hasDerivAt_id' u).mul_const c).const_sub a).add ((hasDerivAt_id' u).mul_const (h x))
  have hd := (p.der _ x).scomp u ht
  rw [sub_smul] at hd
  exact hasDerivAt_pi.mp hd j

theorem mat_along (R a c u : ℝ) {f : MS J I}
    (hf : ∀ x ξ : X, ContDiffAt ℝ 1 f (u, a - u * c, x, ξ))
    (k : Λ 3 × I) (l : Λ 3 × J) :
    HasDerivAt (fun t => mat (op R 0 (slice f t (a - t * c))) k l)
      (mat (op R 0 (slice (du f) u (a - u * c) - c • slice (ds f) u (a - u * c))) k l) u := by
  by_cases hk : k ∈ portBox R; swap
  · simp only [(box_op ..).out.mat_eq_zero hk]
    exact hasDerivAt_const _ _
  by_cases hl : l ∈ portBox R; swap
  · simp only [(box_op ..).inp.mat_eq_zero _ hl]
    exact hasDerivAt_const _ _
  obtain ⟨k, i⟩ := k
  obtain ⟨l, j⟩ := l
  simp only [mat_op_eq _ _ hk hl, mat_qt, xhat_entry]
  let ξ := qtCenter 0 k l
  refine hasDerivAt_analyze (f := fun t x => f (t, a - t * c, x, ξ) i j)
    (fun x _ => ((hf x ξ).cmat_entry i j).comp (u, x) (contDiffAt_fst.prodMk
      ((contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_const)).prodMk
        (contDiffAt_snd.prodMk contDiffAt_const)))) ?_ ?_ _
  · intro x _
    have hc := hf x ξ
    exact ((((joint_cd (k := 0) hc eu).sub
      ((contDiffAt_const (c := c)).smul (joint_cd (k := 0) hc es))).cmat_entry i j).comp x
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk
        (contDiffAt_id.prodMk contDiffAt_const)))).continuousAt.continuousWithinAt
  · intro x _
    have hd : HasDerivAt (fun t => (t, a - t * c, x, ξ)) (eu - c • es) u :=
      ((hasDerivAt_id' u).prodMk ((((hasDerivAt_id' u).mul_const c).const_sub a).prodMk
        (hasDerivAt_const u (x, ξ)))).congr_deriv (by simp [eu, es])
    have e := ((hf x ξ).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u hd
    rw [map_sub, map_smul] at e
    exact e.cmat_entry i j

/-- Derivative of the readout along a line of displacement. -/
theorem Path.act_der (p : Path z v) (hh : ContDiff ℝ 1 h) (R a u : ℝ) (x : X)
    {f : MS J I} (hf : ∀ x' ξ : X, ContDiffAt ℝ 1 f (u, a - u * h x, x', ξ)) :
    HasDerivAt
      (fun t => act R 0 (slice f t (a - t * h x)) (atGraph h z t (a - t * h x)) x)
      (current R f u (a - u * h x) h
        (atGraph h z u (a - u * h x)) (atGraph h v u (a - u * h x)) x) u := by
  have eq (z' v' : Field J) (s : ℝ) : current R f u s h z' v' x =
      act R 0 (slice (du f) u s - h x • slice (ds f) u s) z' x +
      act R 0 (slice f u s) (times h v' - h x • v') x := by
    rw [map_sub, LinearMap.map_smul_of_tower, map_sub, LinearMap.map_smul_of_tower]
    rfl
  rw [eq, ← Pi.add_apply]
  simp only [act_apply, ← map_add]
  rw [Pi.add_def]
  refine hasDerivAt_vsynth_box
    (fun _ => (box_op ..).out.write _) ?_ x
  exact hasDerivAt_operator (portBox_finite R)
    (fun _ => (box_op ..).inp) (box_op ..).inp (mat_along R a (h x) u hf)
    (p.graph_der hh _ _ _)

end

/-! ## Working on a slice -/

variable [Freq] {b : Budget} {u s r A B : Hy ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symbol estimates required at just one pair of times. -/
structure OnRing (b : Budget) (u s r A : Hy ℝ) (f : Hy (Z → E)) : Prop where
  per : Ev (Per f)
  jet (x : Hy X) {ξ : Hy X} {l : Hy ℝ} (hl : Focus b ξ l) :
    At b (u, s, x, ξ) r (l * A) f

namespace OnRing

variable {f : Hy (Z → E)}

theorem full (hf : OnRing b u s r A f) (x ξ : Hy X) :
    At b (u, s, x, ξ) r A f :=
  (hf.jet x .one).mono (by ugrow [])

theorem cd (hf : OnRing b u s r A f) (hr : Ev (r ≠ 0)) (d : ℕ) :
    Ev (∀ x ξ : X, ContDiffAt ℝ d f (u, s, x, ξ)) :=
  ev_forall.mpr fun x => ev_forall.mpr fun ξ => (hf.full x ξ).cd hr d

theorem supp (hf : OnRing b u s r A f) {x ξ : Hy X}
    (he : Ev (slice f u s (x, ξ) ≠ 0)) : ‖ξ‖ ≐[b] N := by
  by_contra h
  have hz := (hf.jet x (.zero h)).sliced.val
  simpa only [zero_mul, ne_eq, not_true_eq_false, ev_const] using
    hz.nz (he.mono fun h => norm_ne_zero_iff.mpr h)

theorem ball (hf : OnRing b u s r A f) : BallSym b N r A (slice f u s) where
  per := hf.per.mono fun hp ξ x k => hp.shifted _ _ x ξ k
  good x ξ := (hf.full x ξ).sliced
  supp _ _ h := (hf.supp h).1

theorem compact (hf : OnRing b u s r A f) (hb : b ≤ subpow) :
    CompactBand N r A (slice f u s) where
  per := hf.ball.per
  good x ξ := (hf.ball.good x ξ).mono_budget hb
  supp _ _ h := ⟨(hf.supp h).1.mono hb, (hf.supp h).2.mono hb⟩

theorem band (hf : OnRing b u s r A f) (hb : b ≤ subpow) (hr : Scale r) (hA : Tame A) :
    Band N r A (slice f u s) :=
  (hf.compact hb).band Freq.scale hr hA

theorem mono (hf : OnRing b u s r A f) (h : A ≲[b] B) : OnRing b u s r B f :=
  ⟨hf.per, fun x _ _ hl => (hf.jet x hl).mono (by ugrow [h])⟩

end OnRing

theorem BandJet.ring {f : Hy (Z → E)} (hf : BandJet b r (fun _ => A) f)
    (hu : Ev (|u| < 2)) : OnRing b u s r A f :=
  ⟨hf.per, fun _ _ _ hl => hf.jet hu hl⟩

theorem OnRing.time {f : Hy (Z → E)} (hf : OnRing b u s r A f) (hr : Ev (r ≠ 0)) :
    OnRing b u s r (A * r) (ds f) :=
  ⟨hf.per.mono fun h => h.joint _, fun x _ _ hl =>
    ((hf.jet x hl).time hr).mono (by ugrow [])⟩

variable {P : Type} [Fintype P]

omit [Freq] in
theorem tail_slice (t : ℝ) (L : ℕ) (f : MS J I) (g : MS P J) (u s : ℝ) :
    slice (tail t L 0 f g) u s =
      mixTaylor (.comp 0 t 0) (L+1) (slice f u s) (slice g u s) := by
  have e : Finset.Icc 0 L = Finset.range (L+1) := by
    ext i
    simp
  funext z
  rw [slice, tail, mixTaylor, Finset.sum_apply, e]
  rfl

/-- Separation of the slow and fast scales. -/
structure Depth (r : Hy ℝ) (L : ℕ) : Prop where
  sep : Gap N r
  many : 2 ≤ L
  deep : (r / N) ^ (L+1) ≲ₛ N ^ (-2000 : ℝ)

/-- Data for operator transfer. -/
structure Motion (r : Hy ℝ) (L : ℕ) (h : Hy (X → ℝ)) : Prop
    extends Depth r L, Height sharp h where
  slow : 1 ≲[sharp] r
  size : Ev (∀ x, |h x| ≤ 1)

variable {L : ℕ} {h : Hy (X → ℝ)}

theorem Motion.near (m : Motion r L h) (z : Hy Z) : Local sharp z r L h :=
  ⟨m.slow, sharp.of_bound m.sep.gap.strict.bound, m.many, m.toHeight.base z⟩

theorem OnRing.comm_ring [DecidableEq J] {f : Hy (MS J I)}
    (hf : OnRing sharp u s r N f) (m : Motion r L h) :
    OnRing sharp u s r 1 (comm L h f) where
  per := by
    filter_upwards [hf.per, m.per] with i hf hh
    exact hf.comm hh L
  jet x _ _ hl := ((hf.jet x hl).comm_cost (m.near _)).mono (by ugrow [])

/-! ## Approximate symbolic identities -/

def SmallField (A : Hy ℝ) (z : Hy (Field J)) : Prop :=
  ∀ x : Hy X, ‖z x‖ ≲[sharp] A

namespace SmallField

variable {f g : Hy (Field J)}

omit [Freq]

theorem mono (hf : SmallField A f) (h : A ≲[sharp] B) : SmallField B f :=
  fun x => (hf x).trans h

theorem add (hf : SmallField A f) (hg : SmallField A g) : SmallField A (f + g) :=
  fun x => (hf x).norm_add (hg x)

theorem neg (hf : SmallField A f) : SmallField A (-f) :=
  fun x => by simp only [Pi.neg_apply, norm_neg]; exact hf x

end SmallField

local notation "flawCost" => N ^ (-900 : ℝ)
local notation "tinyCost" => N ^ (-800 : ℝ)

theorem tameN (a : ℝ) : Tame (N ^ a) :=
  Freq.tame.rpow_posBase Freq.scale.pos a

/-- Agreement well past the required order. -/
def Close (f g : Hy (Field J)) : Prop :=
  ∀ x : Hy X, ‖f x - g x‖ ≲[sharp] tinyCost

namespace Close

variable {a c d e : Hy (Field J)}

theorem refl (a : Hy (Field J)) : Close a a :=
  fun _ => Budget.Bound.norm_gap_self

theorem trans (h : Close a c) (g : Close c d) : Close a d :=
  fun x => (h x).norm_gap_trans (g x)

theorem fuzz (h : a ≋ c) : Close a c :=
  fun x => sharp.of_bound ((h.norm_sub x).rel (tameN _)).strict.bound

theorem sub (h : Close a c) (g : Close d e) : Close (a - d) (c - e) := by
  intro x
  exact .trans (.norm_ev_eq (.of_forall (sub_sub_sub_comm ..))) ((h x).norm_sub (g x))

end Close

/-- Safe field with a generous bound. -/
structure Working (z : Hy (Field J)) : Prop where
  safe : Safe z
  size : SmallField (N ^ (30 : ℝ)) z

variable [Later] [HardAPI] [SymbolAPI]

/-- Composition on fields to high order. -/
theorem Depth.compose (d : Depth r L) {f : Hy (MS J I)} {g : Hy (MS P J)}
    (hf : OnRing sharp u s r N f) (hg : Band N r N (slice g u s))
    {z : Hy (Field P)} (hz : Working z) :
    Close
      (act K 0 (slice f u s) (act K 0 (slice g u s) z))
      (act K 0 (slice (tail 0 L 0 f g) u s) z) := by
  have hf' := hf.band sharp_le d.sep.slow Freq.tame
  refine (Close.fuzz (hf'.reg.act_comp hg.reg d.sep.slow 0 0 0 hz.safe)).trans ?_
  have h := hf'.mixError hg d.sep Freq.tame Freq.tame (.comp 0 0 0) (L+1)
  have hc := hf'.reg.mixError_concentrated hg.reg d.sep
    (.inl (hf.compact sharp_le).concentrated) (.comp 0 0 0) (L+1)
  have scale := (Freq.tame.mul Freq.tame).mul ((d.sep.slow.tame.div Freq.tame).pow (L+1))
  intro x
  simp only [tail_slice]
  have hx := h.reg.act_point d.sep scale (h.on_safe hc hz.safe Freq.scale)
    0 (tameN 30) (x := x) (fun y _ => (hz.size y).mono sharp_le)
  simp only [mixError, map_sub, LinearMap.sub_apply, Pi.sub_apply] at hx
  exact sharp.of_bound (hx.trans_strict (show _ ≺ₛ tinyCost by
    fgrow [d.deep, Freq.scale.pos, Freq.large])).strict.bound

namespace Motion

variable (m : Motion r L h) {z : Hy (Field J)}
include m

section

omit [HardAPI] [SymbolAPI]

theorem nice : Nice subpow r 1 h :=
  fun x => (((m.toHeight.base (0, 0, x, 0)).rate oneNZ m.slow).sliced.mono_budget sharp_le).nice_x

omit [Later] in
theorem tper : Ev (TPer h) :=
  m.per.mono fun hp x k => hp.shifted 0 0 x 0 k

theorem cd : Ev (ContDiff ℝ 1 h) := m.nice.cd m.sep.slow.tame.nz 1

theorem times_reg (hz : TReg z) : TReg (times h z) := by
  have ht : TReg h := ⟨m.tper, m.nice.moderate subpow_le_poly m.sep.slow.tame (.refl _)⟩
  exact ht.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hz

section

variable (J) [DecidableEq J]

theorem eye_nice : Nice subpow r 1 (fun x => h x • (1 : Matrix J J ℂ)) :=
  fun x => ((((m.toHeight.base (0, 0, x, 0)).rate oneNZ m.slow).eye_cost
    (J := J)).sliced.mono_budget sharp_le).nice_x

omit [Later] [Fintype J] in
theorem eye_per : Ev (TPer (fun x => h x • (1 : Matrix J J ℂ))) :=
  m.tper.mono fun hp x k => congr($(hp x k) • (1 : Matrix J J ℂ))

theorem eye_low [PacketAPI] : Low r (fun x => h x • (1 : Matrix J J ℂ)) :=
  (m.eye_nice J).low m.sep.slow (.refl _) (m.eye_per J)

theorem eye_band : Band N r N (slice (eye J (space h)) u s) :=
  ((m.eye_nice J).band_position (m.eye_per J) Tame.one).mono Freq.large.bound

end

end

variable [PacketAPI]

omit [SymbolAPI] in
theorem left {f : Hy (MS J I)} (hf : SymReg r (slice f u s)) (hz : Safe z) :
    times h (act K 0 (slice f u s) z) ≋ act K 0 (slice (tip h f) u s) z := by
  classical
  have e := HardAPI.pos_act_left (m.eye_low I) hf m.sep.slow hz
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mul,
    Matrix.one_mul] at e
  exact e

variable [DecidableEq J]

omit [SymbolAPI] in
theorem right {f : Hy (MS J I)} (hf : SymReg r (slice f u s)) (hz : Safe z) :
    act K 0 (slice f u s) (times h z) ≋
      act K 0 (slice f u s) (act K 0 (slice (eye J (space h)) u s) z) := by
  apply hf.act_fuzz m.sep.slow 0 (m.times_reg hz.reg)
    ((m.eye_band J).reg.act_reg m.sep.slow 0 hz.reg)
  have e := act_position (m.eye_low J) m.sep.slow 0 hz
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec] at e
  exact e.symm

theorem bracket {f : Hy (MS J I)} (hf : OnRing sharp u s r N f) (hz : Working z) :
    Close (times h (act K 0 (slice f u s) z) - act K 0 (slice f u s) (times h z))
      (act K 0 (slice (comm L h f) u s) z) := by
  have hg := (hf.band sharp_le m.sep.slow Freq.tame).reg
  have d := Close.sub (.fuzz (m.left hg hz.safe))
    ((Close.fuzz (m.right hg hz.safe)).trans (m.toDepth.compose hf (m.eye_band J) hz))
  have e [UIdx] : slice (comm L h f) u s =
      slice (tip h f) u s - slice (tail 0 L 0 f (eye J (space h))) u s := by
    rw [tail_eq _ _ _ (Nat.zero_le _), term_zero]
    funext x
    rw [Pi.sub_apply]
    simp only [slice, comm, tip, eye, Matrix.mul_smul, Matrix.mul_one, sub_add_eq_sub_sub,
      sub_self, zero_sub]
  simp only [e, map_sub, LinearMap.sub_apply]
  exact d

end Motion

omit [HardAPI] in
theorem OnRing.price {f : Hy (MS J I)} (hf : OnRing sharp u s r A f)
    (hr : Scale r) (hA : Tame A) {z : Hy (Field J)} (hz : TReg z)
    (hB : Tame B) (hb : SmallField B z) :
    SmallField (A * B) (act K 0 (slice f u s) z) :=
  fun _ => hf.ball.left_point Freq.scale hr hA sharp_le hz hB (fun y _ => hb y)

omit [Later] [HardAPI] [SymbolAPI] in
theorem Close.adjust {a b c d : Hy (Field I)} (h : Close a b) (g : Close c d) :
    Close a (b + (c - d)) := by
  intro x
  exact .trans (.norm_ev_eq (.of_forall (sub_add_eq_sub_sub ..)))
    ((h x).norm_sub (g x))

namespace Motion

variable [PacketAPI] [DecidableEq J] (m : Motion r L h)
  {F : Hy (MS J J)} {f : Hy (MS J I)} {z v : Hy (Field J)}
include m

/-- The intertwining identity. -/
theorem intertwine (hF : OnRing sharp u s r N F) (hf : OnRing sharp u s r N f)
    (hz : Working z) (hv : Working v) :
    Close (current K f u s h z v)
      (-(act K 0 (slice (flaw L h F f) u s) z +
        act K 0 (slice (comm L h f) u s) (v - act K 0 (slice F u s) z))) := by
  have hc := hf.comm_ring m
  have compose := m.toDepth.compose (hc.mono (sharp.of_bound Freq.large.strict.bound))
    (hF.band sharp_le m.sep.slow Freq.tame) hz
  have ht := (hf.time m.sep.slow.tame.nz).band sharp_le m.sep.slow
    (Freq.tame.mul m.sep.slow.tame)
  have left := Close.sub (.refl (act K 0 (slice (du f) u s) z))
    (.fuzz (m.left ht.reg hz.safe))
  have hp := (left.sub (m.bracket hf hv)).adjust compose
  intro x
  refine .trans (.norm_ev_eq (.of_forall ?_)) (hp x)
  intro
  have e : slice (flaw L h F f) u s =
      slice (tail 0 L 0 (comm L h f) F) u s -
        (slice (du f) u s - slice (tip h (ds f)) u s) := rfl
  simp only [e, current, map_sub, LinearMap.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  abel

theorem current_cost (hF : OnRing sharp u s r N F) (hf : OnRing sharp u s r N f)
    (hz : Working z) (hv : Working v)
    (he : OnRing sharp u s r flawCost (flaw L h F f))
    (hA : Tame A) (ha : tinyCost ≲[sharp] A)
    (hw : SmallField A (v - act K 0 (slice F u s) z)) :
    SmallField A (current K f u s h z v) := by
  have herr := he.price m.sep.slow (tameN _) hz.safe.reg (tameN _) hz.size
  have c : flawCost * N ^ (30 : ℝ) ≲[sharp] tinyCost :=
    sharp.of_bound (show _ ≺ₛ _ by fgrow [Freq.large, Freq.scale.pos]).strict.bound
  have reg := hv.safe.reg.sub
    ((hF.band sharp_le m.sep.slow Freq.tame).reg.act_reg m.sep.slow 0 hz.safe.reg)
  have hc := (hf.comm_ring m).price m.sep.slow Tame.one reg hA hw
  simp only [one_mul] at hc
  have bound := ((herr.mono (c.trans ha)).add hc).neg
  intro x
  have diff := (m.intertwine hF hf hz hv x).trans ha
  exact .trans (.norm_ev_eq (.of_forall (sub_add_cancel ..).symm)) (diff.norm_add (bound x))

end Motion

/-! ## The transport estimate

To transfer the small defects we use an exponential barrier `M * N ^ u`.
Its rate of growth dominates sharp constants.

Use a shrinking time interval for `s`. The evolution defect is
bounded by this barrier initially and the bound improves itself
by integrating along any displacement. Then both the evolution and
synthesis defects enjoy the bound at the target small `M`.
-/

/-- Defect of either identity (evolution or synthesis). `y` is the
target field, on the original surfaces. -/
def miss (R : ℝ) (h : X → ℝ) (f : MS J I) (z : Track J) (y : Track I)
    (u s : ℝ) : Field I :=
  atGraph h y u s - act R 0 (slice f u s) (atGraph h z u s)

def cone (u s : ℝ) : Prop := u ∈ Icc (0 : ℝ) 1 ∧ |s| ≤ 1 - u

def Fence (n : ℝ) (w : ℝ → ℝ → Field I) (M : ℝ) : Prop :=
  ∀ u s, cone u s → ∀ x, ‖w u s x‖ ≤ M * n ^ u

section
omit [Freq] [Later] [HardAPI] [SymbolAPI]

theorem cone.time {u s : ℝ} (h : cone u s) : |u| < 2 := by
  rw [abs_of_nonneg h.1.1]
  exact h.1.2.trans_lt (by norm_num)

theorem fence_along {z v : Track J} {h : X → ℝ} {y : Track I} {f : MS J I} {R M n : ℝ}
    (hn : 0 < n) (p : Path z v) (hh : ContDiff ℝ 1 h) (hb : ∀ x, |h x| ≤ 1)
    (hf : ∀ u s, cone u s → ∀ x ξ, ContDiffAt ℝ 1 f (u, s, x, ξ))
    (h₀ : ∀ s, |s| ≤ 1 → ∀ x, ‖y s x - act R 0 (slice f 0 s) (z s) x‖ ≤ M)
    (hd : ∀ u s, cone u s → ∀ x,
      ‖current R f u s h (atGraph h z u s) (atGraph h v u s) x‖ ≤
        M * n ^ u * Real.log n) :
    Fence n (miss R h f z y) M := by
  intro u s hu x
  let a := s + u * h x
  let β (t : ℝ) := a - t * h x
  have hc (t : ℝ) (ht : t ∈ Icc 0 u) : cone t (β t) := by
    refine ⟨⟨ht.1, ht.2.trans hu.1.2⟩, ?_⟩
    rw [show β t = s + (u - t) * h x by dsimp only [β, a]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linarith [mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr ht.2), hu.2]
  let g (t : ℝ) := miss R h f z y t (β t) x
  let d (t : ℝ) := -current R f t (β t) h (atGraph h z t (β t)) (atGraph h v t (β t)) x
  have der (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt g (d t) t := by
    refine ((p.act_der hh R a t x (hf t _ (hc t ht))).const_sub (y a x)).congr_of_eventuallyEq
      (.of_forall fun t' => ?_)
    simp [g, miss, atGraph, β]
  rw [show s = β u from (add_sub_cancel_right s (u * h x)).symm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (B := fun t => M * n ^ t) (B' := fun t => M * n ^ t * Real.log n)
    (fun t ht => (der t ht).continuousAt.continuousWithinAt)
    (fun t ht => (der t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    ?_ ?_ ?_ (right_mem_Icc.mpr hu.1.1)
  · simp only [g, miss, graph_zero, Pi.sub_apply, Real.rpow_zero, mul_one]
    exact h₀ _ (by simpa using (hc 0 (left_mem_Icc.mpr hu.1.1)).2) x
  · intro t
    simp only [Real.rpow_def_of_pos hn, mul_assoc]
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (Real.log n)).exp.const_mul M)
  · intro t ht
    simp only [d, norm_neg]
    exact hd _ _ (hc t (Ico_subset_Icc_self ht)) x

theorem Fence.tighten {w : ℝ → ℝ → Field I} {n lo hi : ℝ}
    (h : Fence n w hi) (hl : 0 < lo) (hn : 0 < n)
    (improve : ∀ M ∈ Icc lo hi, Fence n w M → Fence n w (M / 2)) : Fence n w lo := by
  by_contra hw
  have must (M : ℝ) (hm : Fence n w M) : lo < M :=
    lt_of_not_ge (fun h' => hw fun u s hc x =>
      (hm u s hc x).trans (mul_le_mul_of_nonneg_right h' (by positivity)))
  have iter (k : ℕ) : Fence n w (hi / 2 ^ k) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [show hi / 2 ^ (k+1) = hi / 2 ^ k / 2 by rw [pow_succ]; field_simp]
      refine improve _ ⟨(must _ ih).le, ?_⟩ ih
      exact div_le_self (hl.trans (must _ h)).le (one_le_pow₀ (by norm_num))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (hi / lo) (by norm_num : (1:ℝ) < 2)
  exact ((div_lt_iff₀' hl).mp hk).not_ge
    ((lt_div_iff₀ (by positivity)).mp (must _ (iter k))).le

end

local notation "floorCost" => N ^ (-450 : ℝ)
local notation "roofCost" => N ^ (50 : ℝ)

/-- Symbolic input needed for transfer, generator or synthesis. -/
structure Driven [DecidableEq J] (r : Hy ℝ) (L : ℕ) (h : Hy (X → ℝ))
    (F : Hy (MS J J)) (f : Hy (MS J I)) : Prop where
  band : BandJet sharp r (fun _ => N) f
  flaw : BandJet sharp r (fun _ => flawCost) (flaw L h F f)

/-- Initial identity. -/
def Starts (f : Hy (MS J I)) (z : Hy (Track J)) (y : Hy (Track I)) : Prop :=
  ∀ s : Hy ℝ, Ev (|s| ≤ 1) → ∀ x : Hy X,
    ‖y s x - act K 0 (slice f 0 s) (z s) x‖ ≲ₛ N ^ (-470 : ℝ)

/-- Field input needed for transfer. -/
structure Moving (h : Hy (X → ℝ)) (z v : Hy (Track J)) : Prop where
  path : Ev (Path z v)
  w {u s : Hy ℝ} : Ev (cone u s) → Working (atGraph h z u s)
  d {u s : Hy ℝ} : Ev (cone u s) → Working (atGraph h v u s)

omit [Freq] [Later] [HardAPI] [SymbolAPI] in
theorem strict_le (h : A ≺[b] B) (hb : Ev (0 < B)) : Ev (A ≤ B) := by
  filter_upwards [h.strict.lt, hb] with i h hb
  exact (le_abs_self _).trans (h.le.trans_eq (abs_of_pos hb))

structure Size (a c x : Hy ℝ) : Prop where
  pos : Ev (0 < x)
  tame : Tame x
  low : a ≲[sharp] x
  high : x ≲[sharp] c

section
omit [Later] [HardAPI] [SymbolAPI]

theorem Size.between {x : Hy ℝ} (ha : Tame A) (hc : Tame B)
    (hap : Ev (0 < A)) (hx : Ev (x ∈ Icc A B)) : Size A B x := by
  have hp : Ev (0 < x) := by
    filter_upwards [hap, hx] with i ha hx using ha.trans_le hx.1
  have low (b : Budget) : A ≲[b] x :=
    .of_le (hap.mono le_of_lt) (hx.mono fun h => h.1)
  have high (b : Budget) : x ≲[b] B :=
    .of_le (hp.mono le_of_lt) (hx.mono fun h => h.2)
  exact ⟨hp, ⟨(high _).trans hc.1, ha.2.trans (low _)⟩, low _, high _⟩

theorem size_time (hc : Ev (cone u s)) : Size 1 N (N ^ u) := by
  refine .between Tame.one Freq.tame (.of_forall zero_lt_one) ?_
  filter_upwards [hc, Freq.huge.one_lt] with i h hn
  exact ⟨Real.one_le_rpow hn.le h.1.1,
    (Real.rpow_le_rpow_of_exponent_le hn.le h.1.2).trans_eq (Real.rpow_one _)⟩

theorem posN (a : ℝ) : Ev (0 < N ^ a) := Freq.scale.pos.mono fun h => by positivity

end

namespace Motion

variable [DecidableEq J] {F : Hy (MS J J)} {f : Hy (MS J I)}
  {z v : Hy (Track J)} {y : Hy (Track I)}
  (m : Motion r L h) (Fok : Driven r L h F F) (p : Moving h z v)

include m Fok p

omit [HardAPI] in
theorem top : Ev (Fence N (miss K h F z v) roofCost) := by
  unfold Fence
  refine ev_forall.mpr fun u => ev_forall.mpr fun s => ev_imp.mpr fun hc =>
    ev_forall.mpr fun x => ?_
  have ha := (Fok.band.ring (hc.mono cone.time)).price m.sep.slow Freq.tame
    (p.w hc).safe.reg (tameN _) (p.w hc).size (s := s) x
  have hv := (p.d hc).size x
  have e : ‖miss K h F z v u s x‖ ≲ₛ N * N ^ (30 : ℝ) :=
    ((hv.mono sharp_le).trans (by fgrow [Freq.large])).norm_sub (ha.mono sharp_le)
  have hu := size_time hc
  exact strict_le (e.trans_strict
    (by fgrow [Freq.large, Freq.scale.pos, hu.low.mono sharp_le])) (by
      filter_upwards [Freq.scale.pos] with i h using by positivity)

variable [PacketAPI]

theorem step (hf : Driven r L h F f) (hi : Starts f z y)
    (ha : Ev (A ∈ Icc floorCost roofCost))
    (hg : Ev (Fence N (miss K h F z v) A)) :
    Ev (Fence N (miss K h f z y) (A / 2)) := by
  have a := Size.between (tameN _) (tameN _) (posN _) ha
  have cd : Ev (∀ u s, cone u s → ∀ x ξ, ContDiffAt ℝ 1 f (u, s, x, ξ)) :=
    ev_forall.mpr fun u => ev_forall.mpr fun s => ev_imp.mpr fun hc =>
      (hf.band.ring (hc.mono cone.time)).cd m.sep.slow.tame.nz 1
  have init : Ev (∀ s, |s| ≤ 1 → ∀ x, ‖y s x - act K 0 (slice f 0 s) (z s) x‖ ≤ A / 2) :=
    ev_forall.mpr fun s => ev_imp.mpr fun hs => ev_forall.mpr fun x =>
      strict_le ((hi s hs x).trans_strict
        (by fgrow [Freq.large, Freq.scale.pos, a.low.mono sharp_le]))
        (a.pos.mono fun h => by positivity)
  have d : Ev (∀ u s, cone u s → ∀ x,
      ‖current K f u s h (atGraph h z u s) (atGraph h v u s) x‖ ≤
        A / 2 * N ^ u * Real.log N) := by
    refine ev_forall.mpr fun u => ev_forall.mpr fun s => ev_imp.mpr fun hc =>
      ev_forall.mpr fun x => ?_
    have hw : SmallField (A * N ^ u) (miss K h F z v u s) := by
      intro y
      refine .norm_of_le ?_ (.refl _)
      filter_upwards [hc, hg] with i hc hg
      exact hg _ _ hc _
    have t := size_time hc
    have small : tinyCost ≲[sharp] A * N ^ u := by
      fgrow [sharp_huge Later.huge, Freq.scale.pos, a.low, t.low]
    have time := hc.mono cone.time
    have price := m.current_cost (Fok.band.ring time) (hf.band.ring time) (p.w hc) (p.d hc)
      (hf.flaw.ring time) (a.tame.mul t.tame) small hw (s := s) x
    refine strict_le (price.trans_strict ?_) ?_
    · fgrow [sharp_huge Later.huge.log, a.pos, t.pos]
    · filter_upwards [Later.huge.log.pos, a.pos, t.pos] with i hl ha ht
      positivity
  filter_upwards [Freq.scale.pos, p.path, m.cd, m.size, cd, init, d]
    with i hn hp hh hb cd h₀ hd
  exact fence_along hn hp hh hb cd h₀ hd

variable (hp : Starts F z v)
include hp

theorem floor_bound : Ev (Fence N (miss K h F z v) floorCost) := by
  have step : Ev (∀ M ∈ Icc floorCost roofCost, Fence N (miss K h F z v) M →
      Fence N (miss K h F z v) (M / 2)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun ha => ev_imp.mpr (m.step Fok p Fok hp ha)
  filter_upwards [step, m.top Fok p, Freq.scale.pos] with i step top hn
  exact top.tighten (by positivity) hn step

/-- Transfer of either identity, throughout the cone. -/
theorem transfer (hf : Driven r L h F f) (hi : Starts f z y) (hc : Ev (cone u s)) :
    SmallField (N ^ (-440 : ℝ)) (miss K h f z y u s) := by
  have gap : Ev (floorCost ∈ Icc floorCost roofCost) :=
    Freq.huge.one_lt.mono fun hn =>
      ⟨le_rfl, Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)⟩
  have hi := m.step Fok p hf hi gap (m.floor_bound Fok p hp)
  have b : floorCost / 2 * N ^ u ≲[sharp] N ^ (-440 : ℝ) := by
    fgrow [(size_time hc).high, sharp_huge Later.huge, Freq.scale.pos]
  intro x
  refine .norm_of_le ?_ b
  filter_upwards [hi, hc] with i hi hc
  exact hi _ _ hc _

/-- The deformed state evolves in `u` with symbol `tip h F = h F`. -/
theorem advance (hc : Ev (cone u s)) :
    SmallField (N ^ (-440 : ℝ))
      (times h (atGraph h v u s) - act K 0 (slice (tip h F) u s) (atGraph h z u s)) := by
  have reg := ((Fok.band.ring (s := s) (hc.mono cone.time)).band sharp_le
    m.sep.slow Freq.tame).reg
  intro x
  have eq := (m.left reg (p.w hc).safe).norm_sub x
  have tr := m.transfer Fok p hp Fok hp hc x
  simp only [miss, Pi.sub_apply] at tr ⊢
  refine Budget.Bound.norm_gap_trans ?_ (sharp.of_bound (eq.rel (tameN _)).strict.bound)
  simp only [times, ← smul_sub, norm_smul]
  have cost : ‖h x‖ ≲[sharp] 1 :=
    .norm_of_le (m.size.mono fun hi => hi x) (.refl _)
  exact (cost.mul tr).trans (by ugrow [])

end Motion

/-! ## Preparing the input fields -/

omit [HardAPI] [SymbolAPI]

/-- Return from periodic time to the natural time, using the
compression factor `D`. -/
def track (D : ℝ) (z : V 4 → J → ℂ) : Track J :=
  fun s x => z (tx (s / D) x)

def speed (D : ℝ) (z : V 4 → J → ℂ) : V 4 → J → ℂ :=
  fun y => D⁻¹ • pd 0 z y

omit [Freq] [Later] in
theorem track_path {z : V 4 → J → ℂ} (hz : ContDiff ℝ 1 z) (D : ℝ) :
    Path (track D z) (track D (speed D z)) where
  cd := hz.comp ((contDiff_fst.div_const D).tx contDiff_snd)
  cont := (continuous_const (y := D⁻¹)).smul (((hz.pd (m := 0) 0 le_rfl).continuous).comp
    ((continuous_fst.div_const D).tx continuous_snd))
  der s x := by
    have hs : HasDerivAt (fun t => t / D) D⁻¹ s := by
      simpa using! ((hasDerivAt_id' s).div_const D)
    exact (hasDerivAt_tx_left (hz.differentiable one_ne_zero _)).scomp s hs

variable [PacketAPI] {D : Hy ℝ} {z : Hy (V 4 → J → ℂ)}

theorem Motion.track_field (m : Motion r L h) (hc : Ev (cone u s)) (hd : D⁻¹ ≲ₛ 1)
    (hz : Nice subpow N (N ^ (12 : ℝ)) z) (hp : Ev (TPer z)) :
    Working (atGraph h (track D z) u s) := by
  have per : Ev (TPer (atGraph h (track D z) u s)) := by
    filter_upwards [m.tper, hp] with i hh hz x k
    simp only [atGraph, track, hh x k]
    exact slicePer hz _ x k
  have nice : Nice subpow N (N ^ (12 : ℝ)) (atGraph h (track D z) u s) := by
    intro x
    have hs : ‖s‖ ≲ₛ 1 := .norm_of_le (hc.mono fun h =>
      h.2.trans (sub_le_self 1 h.1.1)) (.refl _)
    have hu : ‖u‖ ≲ₛ 1 := .norm_of_le (hc.mono fun h => by
      rw [Real.norm_of_nonneg h.1.1]; exact h.1.2) (.refl _)
    have j₁ : Var subpow x 1 (fun y => (s + u * h y) / D) := by
      simp only [div_eq_mul_inv]
      apply Var.of_jet
      have jy := ((AllJetAt.const hu).mul ((m.jet x).mono_budget sharp_le)).mono
        (show _ ≲ₛ 1 by ugrow [])
      have hdinv : ‖D⁻¹‖ ≲ₛ 1 := hd.abs
      exact (((AllJetAt.const hs).add jy).mul (.const hdinv)).mono (by ugrow [])
    have j₂ : AllJetAt subpow 1 (fun y => y - x) x := by
      apply NiceAt.one_iff.mp
      simp only [NiceAt, inv_one, one_smul, add_sub_cancel_left]
      exact .id (by simp only [norm_zero]; exact .zero)
    exact (hz.comp_clm (txCLE 3).toContinuousLinearMap _).comp_slow_center
      (f := fun y => ((s + u * h y) / D, y)) Freq.large.bound (j₁.diff.prodMk j₂)
  refine ⟨(nice.low Freq.scale (tameN _).1 per).safe Freq.scale, fun x => ?_⟩
  exact sharp.of_bound ((nice x).val.trans_strict (by
    fgrow [Freq.large, Freq.scale.pos])).strict.bound

theorem Motion.track_moves (m : Motion r L h) (hd : D⁻¹ ≲ₛ 1)
    (hz : Low N z) (ha : ∀ y : Hy (V 4), ‖z y‖ ≲ₛ N ^ 10) :
    Moving h (track D z) (track D (speed D z)) := by
  have nice := hz.nice Freq.scale (Freq.tame.pow 10) ha
  constructor
  · exact (hz.reg.cd 1).mono fun cd => track_path cd D
  · exact fun hc => m.track_field hc hd (nice.mono (by fgrow [Freq.large, Freq.scale.pos]))
      hz.reg.per
  · intro u s hc
    refine m.track_field hc hd ?_ ?_
    · exact ((Nice.const (show ‖D⁻¹‖ ≲ₛ 1 from hd.abs)).smul (nice.pd Freq.tame.nz 0)).mono
        (by fgrow [Freq.large, Freq.scale.pos])
    · exact (hz.pd 0).reg.per.mono fun h => h.map (D⁻¹ • ·)

/-! ## Packaging deformation with the covariance equation -/

variable {β : Budget}

/-- The symbols used to read a covariance, at a slice. `H` is the leading
approximation to the synthesis symbol `f`. -/
structure Readout (β : Budget) (u s r : Hy ℝ)
    (q : Hy (Z → ℝ)) (H f : Hy (MS J I)) : Prop where
  density : OnRing β u s 1 1 q
  principal : OnRing β u s 1 1 H
  actual : OnRing β u s r 1 f
  error : OnRing β u s r N⁻¹ (fun y => f y - H y)

/-- Covariance equation in the deformation parameter. This is the
symbol information needed for covariance transport under generator
`G`, in addition to bounds on `q`. -/
def Orchestrated [DecidableEq J] (r : Hy ℝ) (m : Hy (X → ℝ))
    (G : Hy (MS J J)) (q : Hy (Z → ℝ)) : Prop :=
  ∃ (p : Hy (Z → ℝ)) (b : Hy (MS J J)) (g : Hy (Z → ℝ)),
    Tempo sharp r m p b g ∧ Ev (G = gen p b) ∧
    Ev (∀ z : Z, cone z.u z.s → du q z = source p g q z)

omit [PacketAPI] [Later]

theorem Motion.back_reach {p : Hy (Z → ℝ)} (m : Motion r L h)
    {w : Hy Z} (hc : Ev (cone w.u w.s)) :
    Ev (|(back h p w).s| ≤ 1) := by
  filter_upwards [hc, m.size] with i hc hh
  rw [back_eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg hc.1.1, space]
  exact (add_le_add hc.2
    (mul_le_mul_of_nonneg_left (hh _) hc.1.1)).trans (by rw [mul_one, sub_add_cancel])

variable {m : Hy (X → ℝ)} {p₀ p q₀ : Hy (Z → ℝ)} {H₀ f₀ f : Hy (MS J I)}

theorem Shear.readout (sh : Shear sharp h p₀ p) (mo : Motion r L h)
    (horiz : ∀ u s : Hy ℝ, Ev (|s| ≤ 1) → Readout sharp u s r q₀ H₀ f₀)
    (hf : BandJet sharp r (fun _ => 1) f)
    (e : BandJet sharp r (fun _ => N⁻¹) (fun y => f y - f₀ (back h p y)))
    (hc : Ev (cone u s)) :
    Readout sharp u s r (carry h p₀ p q₀) (fun y => H₀ (back h p y)) f := by
  have here := horiz 0 0 (.of_forall (by intro; norm_num))
  have time := hc.mono cone.time
  have before (x ξ : Hy X) :
      Readout sharp (back h p (u, s, x, ξ)).u (back h p (u, s, x, ξ)).s r q₀ H₀ f₀ :=
    horiz _ _ (mo.back_reach hc)
  have hp : Ev (Per (fun y => H₀ (back h p y))) := by
    filter_upwards [here.principal.per, sh.per, sh.high.per] with i hf hp hh
    exact hf.behind hp hh
  refine ⟨⟨?_, ?_⟩, ⟨hp, ?_⟩, hf.ring time, ⟨?_, ?_⟩⟩
  · filter_upwards [here.density.per, sh.per, sh.per₀, sh.high.per] with i hf hp hp₀ hh
    exact hf.carry_per hp hp₀ hh
  · intro x ξ _ hl
    have time : Ev (Time (u, s, x, ξ)) := time
    exact sh.carry_cost time (.refl _)
      ((before x ξ).density.jet _ (sh.focus_back time hl))
  · intro x ξ _ hl
    have time : Ev (Time (u, s, x, ξ)) := time
    exact sh.behind time (.refl _)
      ((before x ξ).principal.jet _ (sh.focus_back time hl))
  · filter_upwards [hf.per, hp] with i hf hp
    exact hf.sub hp
  · intro x ξ _ hl
    have time : Ev (Time (u, s, x, ξ)) := time
    refine ((e.jet time hl).add (sh.behind time mo.slow
      ((before x ξ).error.jet _ (sh.focus_back time hl)))).congr ?_
    exact .of_forall (fun [_] => .of_forall (fun _ => (sub_add_sub_cancel ..).symm))

/-- Deformation of both symbols together, with the covariance equation.
It suffices that the original principal synthesis and density information
is available on the unit interval around zero. The horizontal data are
typically all taken independent of `u`. -/
theorem Shear.launch [DecidableEq J] (sh : Shear sharp h p₀ p) (mo : Motion r L h)
    (c : Scales sharp r m L) {b₀ : Hy (MS J J)} (i : Initial sharp r m p₀ b₀)
    (hf₀ : Before sharp r 1 f₀)
    (horiz : ∀ u s : Hy ℝ, Ev (|s| ≤ 1) → Readout sharp u s r q₀ H₀ f₀)
    (ray_eq : Ev (∀ z : Z, z.u = 0 → |z.s| ≤ 1 → along (ray p₀) q₀ z = 0)) :
    ∃ (F : Hy (MS J J)) (f : Hy (MS J I)),
      Driven r L h F F ∧ Driven r L h F f ∧
      Ev (∀ s, slice F 0 s = slice (gen p₀ b₀) 0 s) ∧
      Ev (∀ s, slice f 0 s = slice f₀ 0 s) ∧
      Orchestrated r m (tip h F) (carry h p₀ p q₀) ∧
      ∀ u s : Hy ℝ, Ev (cone u s) →
        Readout sharp u s r (carry h p₀ p q₀) (fun y => H₀ (back h p y)) f := by
  obtain ⟨b, t, start, d⟩ := sh.deform_gen c i (L + 1)
  obtain ⟨f, hf, start_f, e, d'⟩ := sh.deform_syn c t.band hf₀ (L + 1)
  have small : (r / N) ^ (L + 1) ≲[sharp] flawCost :=
    sharp.of_bound (show _ ≺ₛ _ by fgrow [mo.deep, Freq.large, Freq.scale.pos]).strict.bound
  refine ⟨gen p b, f,
    ⟨sh.gen_band c.slow c.unit t.band, d.mono (fun _ => small)⟩,
    ⟨hf.mono (fun _ => c.unit), d'.mono (fun _ => small)⟩,
    ?_, ?_, ?_, fun _ _ => sh.readout mo horiz hf e⟩
  · filter_upwards [sh.bend, start] with n bend st s
    funext x
    simp only [slice, gen, imaginary, bend.start (0, s, x) rfl, st (0, s, x) rfl]
  · exact start_f.mono fun st s => funext fun x => st (0, s, x) rfl
  refine ⟨_, _, _, t.angled_tempo sh c.slow, .of_forall (tip_gen ..), ?_⟩
  refine ev_forall.mpr fun w => ev_imp.mpr fun hc => ?_
  have reach := mo.back_reach (p := p) hc
  have hg := (horiz (back h p w).u _ reach).density
  have hd := (hg.full (back h p w).x (back h p w).ξ).diff oneNZ
  have ht : Ev (Time w) := hc.mono cone.time
  filter_upwards [sh.good ht, hd, ray_eq, reach] with n g hd he hr
  exact g.source_eq hd (he _ back_u hr)

theorem Depth.choose (sep : Gap N r) : ∃ L : ℕ, Depth r L := by
  obtain ⟨k, hk⟩ := pow_damp sep.ratio (tameN (-2000)).2 (tameN _).nz
  refine ⟨k + 2, sep, by omega, ?_⟩
  simp only [pow_succ]
  fgrow [sep.ratio, hk]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
