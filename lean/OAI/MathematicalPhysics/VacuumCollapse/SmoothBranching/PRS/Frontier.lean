module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFrontierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Kiln.PathFrontierKiln

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlAtlasPadding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Preparing the edges

Proof of the Frontier contract.

After calibration, we work with a station parameter `x` (a `Mark`).
Sibling A = false, B = true. At `x`, prepare vertices from the
sprayed fields and prepare small variations, including mixed stations.
Specify a variation by:

* a `Mark` to take A packets from; B packets are taken from `x`;
* a `Setting`, specifying which siblings to use, and the fields.

For mixing, take the packets at endpoints of an edge; use a mask at
`x` to manufacture the fields. See `Pair` for how short an edge will
do and `Protect.pair_near` for its feasibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Frontier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Ultra.Grow

open Ultra Cyl Set Filter
open scoped Topology ContDiff unitInterval FastInstances FastInstances.Normed
open Render (VField)

/-! ## Station parameters and large-scale regime -/

structure Mark where
  n : ℕ
  t : I
  K : ℝ

def Mark.ε (x : Mark) : ℝ := Real.exp (-x.K)

lemma Mark.ε_pos (x : Mark) : 0 < x.ε := Real.exp_pos _

structure Large (x : Hy Mark) : Prop where
  late : ¬ Std 0 x.n
  std : Std 1 x.n
  huge : Huge 1 x.K

namespace Large
variable {x : Hy Mark} (L : Large x)

lemma of_window (h : Lantern.Window x.n x.K) : Large x := by
  refine ⟨h.1, h.2.1, fun z hz => ?_⟩
  have small : z ≺[Budget.level 1] x.K := fun he => h.2.2.2 (he.trans hz.level_bound)
  filter_upwards [small.strict.lt, h.2.2.1] with _ hs hp
  rw [abs_of_pos hp] at hs
  exact (le_abs_self _).trans_lt hs

include L

lemma ge (j : ℕ) : Ev (j ≤ x.n) :=
  (not_std_iff.mp L.late j (.const _)).mono fun h => h.le

lemma huge' {K : Hy ℝ} (hK : Ev (|K - x.K| ≤ 1)) : Huge 1 K := by
  intro z hz
  filter_upwards [L.huge _ (hz.map (· + 1)), hK] with _ h h'
  linarith only [h, (abs_le.mp h').1]

lemma tiny {K : Hy ℝ} (hK : Ev (|K - x.K| ≤ 1)) : x.ε ≺[Budget.poly 0 K] 1 := by
  have H := (L.huge' hK).of_level (Nat.zero_le _)
  have close : K - x.K ≲ 1 := .of_abs_le (by simpa using hK)
  refine H.strict_poly_iff.mpr fun d hd => ?_
  obtain ⟨r, hr⟩ := std_zero_iff.mp hd
  have e : Real.log K * r ≺ x.K := by
    have hl : Real.log K ≺[Budget.subpow 0 K] K :=
      fun he => H.one_strict (he.trans H.log_subpow)
    ugrow [close, hl.strict, H.one_strict.strict]
  filter_upwards [hr, e.lt, H.pos, L.huge.pos] with _ hr he hp hq
  rw [abs_of_pos hq] at he
  rw [hr, Real.rpow_def_of_pos hp, abs_of_pos x.ε_pos, Mark.ε, ← Real.exp_add,
    abs_one, Real.exp_lt_one_iff, ← sub_eq_add_neg, sub_neg]
  exact (le_abs_self _).trans_lt he

lemma tiny_level : x.ε ≺[Budget.level 1] 1 := by
  have hb : Budget.level 1 ≤ Budget.poly 0 x.K :=
    ((Budget.level_le_subpow 1 _).trans
      (L.huge.subpow_anti (Nat.zero_le _))).trans (Budget.subpow_le_poly ..)
  exact fun h => L.tiny (.of_forall (by simp)) (h.mono hb)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma negligible (k : ℕ) {K : Hy ℝ} (hK : Ev (|K - x.K| ≤ 1)) {f : Hy (V 4 → E)}
    (hf : Ev (cdGauge (k + x.n) f (x.ε + x.ε))) : CdNegl K f := by
  have tiny' : x.ε + x.ε ≺[Budget.poly 0 K] 1 := by ugrow [L.tiny hK]
  refine fun j => ⟨_, ?_, tiny'.little⟩
  filter_upwards [hf, L.ge j] with _ hf hj
  exact CdBall.lower hf (hj.trans (Nat.le_add_left ..))

end Large

/-! ## Smooth fields within tolerance -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A sufficiently close sprayed-field variation. -/
structure Faint (p j : ℕ) (ε : ℝ) (B f : V 4 → E) : Prop where
  echo : Echo p f
  smooth : IsCd ∞ f
  close : cdGauge j (f - B) ε

namespace Faint
variable {p j : ℕ} {ε : ℝ} {B f g : V 4 → E}

lemma refl (he : Echo p B) (hs : IsCd ∞ B) (hp : 0 < ε) : Faint p j ε B B :=
  ⟨he, hs, by rw [sub_self]; exact CdBall.mono (cdGauge_valid _).zero hp.le⟩

lemma diff (hf : Faint p j ε B f) (hg : Faint p j ε B g) :
    cdGauge j (f - g) (ε + ε) := by
  simpa only [sub_sub_sub_cancel_right] using (cdGauge_valid _).sub hf.close hg.close

lemma lerp (hf : Faint p j ε B f) (hg : Faint p j ε B g) (t : I) :
    Faint p j ε B ((1 - (t : ℝ)) • f + (t : ℝ) • g) := by
  refine ⟨(hf.echo.prodMk hg.echo).post (fun x => (1 - (t : ℝ)) • x.1 + (t : ℝ) • x.2),
    (hf.smooth.const_smul _).add (hg.smooth.const_smul _), ?_⟩
  have h := (cdGauge_valid _).add ((cdGauge_valid _).smul (1 - (t : ℝ)) hf.close)
    ((cdGauge_valid _).smul t hg.close)
  rw [abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1, ← add_mul,
    sub_add_cancel, one_mul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, sub_add_cancel,
    one_smul] at h
  exact h

end Faint

def blend (m : V 4 → ℝ) (A B : V 4 → E) : V 4 → E :=
  A + m • (B - A)

/-- A mask has finite cost: its presence doesn't prevent us meeting
arbitrarily tight tolerances. -/
lemma blend_near {m : V 4 → ℝ} {p j : ℕ} (hp : 0 < p)
    (me : Echo p m) (ms : IsCd ∞ m) {ε tol : ℝ} (he : 0 < ε) (hs : 0 < tol)
    {α : Type} {l : Filter α} {f : α → V 4 → E} {x : α}
    (fe : ∀ y, Echo p (f y)) (fs : ∀ y, IsCd ∞ (f y))
    (fc : (cdGauge j).Tendsto f l (f x)) :
    ∀ᶠ y in l,
      Faint p j ε (f x) (f y) ∧
      Faint p j ε (f x) (blend m (f y) (f x)) ∧
      cdGauge j (blend m (f y) (f x) - f x) tol := by
  obtain ⟨r, hr⟩ := me.cd_mem (k := j) hp (ms.of_le (WithTop.coe_le_coe.mpr le_top))
  have hr0 : 0 ≤ r := hr.nonneg
  have hz : 0 < 1 + 2 ^ j * r := by positivity
  let δ := min ε tol / (1 + 2 ^ j * r)
  filter_upwards [fc ε he, fc δ (div_pos (lt_min he hs) hz)] with y hy hy'
  have hy'' : cdGauge j (f x - f y) δ := by
    simpa only [neg_sub] using (cdGauge_valid _).neg hy'
  have h := (cdGauge_valid _).add hy' (CdBall.smul hr hy'')
  rw [sub_add_eq_add_sub, ← one_add_mul, mul_div_cancel₀ _ hz.ne'] at h
  refine ⟨⟨fe y, fs y, hy⟩, ⟨?_, (fs y).add (ms.smul ((fs x).sub (fs y))),
    CdBall.mono h (min_le_left ..)⟩, CdBall.mono h (min_le_right ..)⟩
  exact (((fe y).prodMk (fe x)).prodMk me).post fun z => z.1.1 + z.2 • (z.1.2 - z.1.1)

end

/-! ## Station construction -/

/-- Data after calibration. -/
structure Plan where
  k : ℕ
  a : Road
  m : Manifest
  box : ℕ → I → House.Box
  c : Calib
  h : Calib.High
  ha : a.Good k
  hm : m.OK k a box
  hc : c.Success h k a m

/-- Used with `x` for B, `y` for A. -/
structure Setting where
  take : Bool → Bool
  g : Fabric
  T : VField

def endpoint (x y : Mark) (b : Bool) := if b then x else y

namespace Plan
variable (P : Plan)

def ticks (x : Mark) := P.a.pitch x.n
def g (x : Mark) := P.m.G x.n x.t x.K
def T (x : Mark) := P.m.T x.n x.t x.K
def node (x : Mark) := P.c.nodes x.n x.t
def wage (x : Mark) := P.c.wage x.n x.t
def rate (x : Mark) := Kiln.rate P.c x.n x.t

abbrev FaintG (x : Mark) := Faint (P.ticks x) (P.k + x.n) x.ε (P.g x)
abbrev FaintT (x : Mark) := Faint (P.ticks x) (P.k + x.n) x.ε (P.T x)

/-- Make a site centered on `x` (for ticks etc.), taking packet data
of `x` for B, `y` for A. For vertices use `x=y`. -/
def site (x y : Mark) (S : Setting) : Site :=
  let ep := endpoint x y
  { ticks := P.ticks x
    g := S.g
    T := S.T
    node := fun i => P.node (ep i.sib) i
    w := fun i => P.c.w (ep i.sib).n
    wait := fun i => Kiln.delay (ep i.sib).n (ep i.sib).K
    height := fun b => if S.take b then (ep b).n + 1 else 0
    K := max x.K y.K
    amplitude := fun i => P.wage (ep i.sib) i
    width := fun i => P.c.knob (ep i.sib).n }

def solo (x : Mark) (b : Bool) : Setting :=
  ⟨(· == b), P.g x, P.T x⟩

def single (x : Mark) (b : Bool) : Site := P.site x x (P.solo x b)

/-- `y` acceptable for borrowing packets. -/
structure Fresh (x y : Mark) : Prop where
  leg : y.n = x.n ∨ y.n = x.n - 1
  freq : |y.K - x.K| ≤ min 1 x.ε
  node (i : UnitID) : i.Active y.n → dist (P.node y i) (P.node x i) ≤ x.ε
  wage (i : UnitID) : i.Active y.n → dist (P.wage y i) (P.wage x i) ≤ x.ε
  g : P.FaintG x (P.g y)
  T : P.FaintT x (P.T y)

/-- Requirements as a variation at `x`. -/
structure Clear (x y : Mark) (S : Setting) : Prop where
  fresh : P.Fresh x y
  g : P.FaintG x S.g
  T : P.FaintT x S.T

lemma single_solo (x : Mark) (b : Bool) : (P.single x b).Solo b := by
  cases b <;> exact ⟨rfl, Nat.succ_pos _⟩

lemma self (x : Mark) : P.Fresh x x where
  leg := .inl rfl
  freq := by simp [x.ε_pos.le]
  node _ _ := by rw [dist_self]; exact x.ε_pos.le
  wage _ _ := by rw [dist_self]; exact x.ε_pos.le
  g := Faint.refl (P.hm.sprayG.echo _ _ _) (P.hm.sprayG.smooth _ _ _) x.ε_pos
  T := Faint.refl (P.hm.sprayT.echo _ _ _) (P.hm.sprayT.smooth _ _ _) x.ε_pos

variable {P}

section
variable {x y : Mark} {S : Setting}

lemma height_le (b : Bool) : (P.site x y S).height b ≤ (endpoint x y b).n + 1 := by
  simp only [site]
  split
  · exact le_rfl
  · exact Nat.zero_le _

lemma active {i : UnitID} (hi : (P.site x y S).has i) : i.Active (endpoint x y i.sib).n :=
  Nat.lt_succ_iff.mp (lt_of_lt_of_le hi (height_le _))

namespace Fresh
variable (h : P.Fresh x y)
include h

lemma le : y.n ≤ x.n := by have := h.leg; omega

lemma le' : x.n ≤ y.n + 1 := by have := h.leg; omega

lemma dvd : P.ticks y ∣ P.ticks x := by
  unfold ticks
  rcases h.le.eq_or_lt with he | he
  · rw [he]
  · rw [show x.n = y.n + 1 from h.le'.antisymm he]
    exact P.a.schedule.dvd_succ _

lemma ep (b : Bool) : P.Fresh x (endpoint x y b) := by
  cases b
  · exact h
  · exact P.self x

lemma max_close (b : Bool) : |max x.K y.K - (endpoint x y b).K| ≤ min 1 x.ε := by
  refine le_trans ?_ h.freq
  cases b <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte]
  · rcases max_choice x.K y.K with he | he
    · rw [he, abs_sub_comm]
    · rw [he, sub_self, abs_zero]; exact abs_nonneg _
  · rcases max_choice x.K y.K with he | he
    · rw [he, sub_self, abs_zero]; exact abs_nonneg _
    · rw [he]

lemma node_close (i : UnitID) (hi : (P.site x y S).has i) :
    dist ((P.site x y S).node i) (P.node x i) ≤ x.ε :=
  (h.ep _).node i (active hi)

lemma timed (i : UnitID) : Kiln.Timed x.n (P.site x y S).K ((P.site x y S).wait i) := by
  refine ⟨_, _, (h.ep i.sib).leg, ?_, rfl⟩
  rw [abs_sub_comm]
  exact (le_min_iff.mp (h.max_close _)).1

lemma slots (b : Bool) (z : ℤ) :
    ∃ z' : ℤ, z * P.ticks x = z' * P.ticks (endpoint x y b) := by
  obtain ⟨q, hq⟩ := (h.ep b).dvd
  exact ⟨z * q, by rw [hq, Nat.cast_mul, mul_comm _ (q : ℤ), ← mul_assoc]⟩

lemma echo : (P.site x y S).EchoFields where
  w _ _ _ := rfl
  wait _ _ _ := rfl
  width _ _ _ := rfl
  node i hi z := by
    obtain ⟨q, eq⟩ := h.slots i.sib z
    rw [show (P.site x y S).ticks = P.ticks x from rfl, eq]
    exact P.hc.match_node.echo _ _ (active hi) q
  amplitude i hi z := by
    obtain ⟨q, eq⟩ := h.slots i.sib z
    rw [show (P.site x y S).ticks = P.ticks x from rfl, eq]
    exact P.hc.match_wage.echo _ _ (active hi) q

end Fresh

namespace Clear
variable (h : P.Clear x y S)
include h

lemma sim : Calib.Sim P.k P.a P.m x.n x.t S.g S.T (x.ε + x.ε) where
  echo_g := h.g.echo
  echo_T := h.T.echo
  cd_g := h.g.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  cd_T := h.T.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  approx_g := by
    simpa only [Plan.g, sub_add_sub_cancel, Mark.ε] using
      (cdGauge_valid _).add h.g.close (P.hm.sprayG.error x.n x.t x.K)
  approx_T := by
    simpa only [Plan.T, sub_add_sub_cancel, Mark.ε] using
      (cdGauge_valid _).add h.T.close (P.hm.sprayT.error x.n x.t x.K)

lemma fits (he : x.ε + x.ε ≤ P.c.tol x.n) :
    P.c.Fits P.k P.a P.m x.n x.t (P.site x y S) := by
  have le := le_trans (le_add_of_nonneg_right x.ε_pos.le) he
  exact {
    sim := h.sim.mono he
    ticks := rfl
    height := fun b => (height_le b).trans (Nat.succ_le_succ (h.fresh.ep b).le)
    echo := h.fresh.echo
    node := fun i hi => (h.fresh.node_close i hi).trans le
    amplitude := fun i hi => ((h.fresh.ep _).wage i (active hi)).trans le
    params := fun b => ⟨_, (h.fresh.ep b).leg, fun i _ he => by subst b; exact ⟨rfl, rfl⟩⟩
  }

end Clear
end

/-! ## Charging and inheriting -/

/-- Condition on a setting for applying Kiln: the ordinary condition
`Clear`, now in the large regime. -/
structure Prepared (P : Plan) (x y : Hy Mark) (S : Hy Setting) : Prop where
  large : Large x
  clear : Ev (P.Clear x y S)

namespace Prepared
variable {x y : Hy Mark} {S : Hy Setting} (h : P.Prepared x y S)
include h

lemma ep_large (b : Bool) : Large (endpoint x y b) where
  late hz := h.large.late ((hz.map (· + 1)).of_le (h.clear.mono fun c => (c.fresh.ep b).le'))
  std := h.large.std.of_le (h.clear.mono fun c => (c.fresh.ep b).le)
  huge := h.large.huge' (h.clear.mono fun c => (le_min_iff.mp (c.fresh.ep b).freq).1)

lemma close : Ev (|(P.site x y S).K - x.K| ≤ 1) :=
  h.clear.mono fun c => (le_min_iff.mp (c.fresh.max_close true)).1

lemma fuel : Kiln.Fuel P.k P.a P.m P.c x.n x.t (P.site x y S) where
  late := h.large.late
  std := h.large.std
  huge := h.large.huge' h.close
  cd_g := h.clear.mono fun c => c.g.smooth
  cd_T := h.clear.mono fun c => c.T.smooth
  near_g := h.large.negligible P.k h.close (h.clear.mono fun c => c.sim.approx_g)
  near_T := h.large.negligible P.k h.close (h.clear.mono fun c => c.sim.approx_T)
  timed := h.clear.mono fun c i _ => c.fresh.timed i
  vertex i hi := by
    refine fun he => h.large.tiny_level (he.trans (.of_abs_le ?_))
    filter_upwards [h.clear, hi] with _ c hi
    rw [abs_of_nonneg dist_nonneg, abs_of_pos x.ε_pos]
    exact c.fresh.node_close i hi
  fits := by
    have e : x.ε + x.ε ≺[Budget.level 1] 1 := by ugrow [h.large.tiny_level]
    have e' := Budget.infinitesimal_level_iff.mp e _ (h.large.std.map P.c.tol)
      (.of_forall (P.hc.tol_pos _))
    filter_upwards [h.clear, e'] with _ c he
    exact c.fits ((le_abs_self _).trans he.le)

def world : Theater := h.fuel.world P.box

lemma charged [Kiln.API] : Kiln.Charged P.m P.c x.n x.t h.world :=
  Kiln.API.heat P.ha P.hm P.hc h.fuel

end Prepared

def settle (P : Plan) (x : Mark) (b : Bool) : Settle :=
  ⟨P.single x b, P.box x.n x.t⟩

lemma soloPrep (P : Plan) {x : Hy Mark} (L : Large x) (b : Bool) :
    P.Prepared x x (P.solo x b) :=
  ⟨L, .of_forall (by exact ⟨P.self x, (P.self x).g, (P.self x).T⟩)⟩

lemma vertex [Kiln.API] (P : Plan) {x : Hy Mark} (L : Large x) (b : Bool) :
    Front.Vertex (P.soloPrep L b).world b (P.settle x b) :=
  ⟨(P.soloPrep L b).charged.full, .of_forall (P.single_solo x b), .of_forall rfl⟩

lemma height_self {x : Mark} (b : Bool) : (P.single x b).height b = x.n + 1 := by
  cases b <;> rfl

lemma height_take {x y : Mark} {S : Setting} {b : Bool} (hb : S.take b = true) :
    (P.site x y S).height b = (endpoint x y b).n + 1 := ite_eq_left hb

namespace Prepared
variable [Kiln.API] {x y : Hy Mark} {S : Hy Setting} (h : P.Prepared x y S)
    (both : Ev (∀ b, S.take b = true))
include both

lemma linked {α : Hy ℝ} (ha : Ev (|α - P.rate x| ≤ 0.1)) :
    Front.Linked h.world (P.ticks x) α (P.rate x) where
  full := h.charged.full
  ticks := .of_forall rfl
  circle d β hd hb := by
    apply h.charged.circle
    · filter_upwards [h.clear, hd, both] with _ c hd both
      refine ⟨hd, fun b => Or.inr ?_⟩
      change _ ≤ (P.site x y S).height b
      rw [height_take (both b)]
      exact (c.fresh.ep b).le'
    · filter_upwards [ha, hb] with _ ha hb
      rw [abs_sub_comm] at ha ⊢
      exact (abs_sub_right_of_mem_uIcc hb).trans ha

/-- With both siblings activated, only `Copies` is lacking to
inherit the respective vertex. -/
lemma inherits (b : Bool)
    (copy : Ev ((P.site x y S).Copies (P.single (endpoint x y b) b))) :
    h.world.Inherits (P.soloPrep (h.ep_large b) b).world b where
  inheritRows := copy
  solo := .of_forall (P.single_solo _ b)
  split := by
    filter_upwards [both] with _ both
    change (P.site x y S).split
    rw [Site.split, height_take (both _), height_take (both _)]
    exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩
  height := both.mono fun h => (height_take (h b)).trans (height_self b).symm
  ticks := h.clear.mono fun c => (c.fresh.ep b).dvd
  safe := by
    filter_upwards [h.clear, h.charged.clear] with _ c hc
    have f := c.fresh.ep b
    exact fun i hi z hz =>
      (hc _ f.le' (Nat.le_succ_of_le f.le) i hi z hz).trans_le (P.hm.δ_le _ _)
  freq := by
    apply Ev.of_forall
    intro
    change max (endpoint x y b).K (endpoint x y b).K ≤ max x.K y.K
    rw [max_self]
    cases b
    · exact le_max_right ..
    · exact le_max_left ..
  close := by
    refine fun he => h.large.tiny h.close (he.trans (.of_abs_le ?_))
    filter_upwards [h.clear] with _ c
    change |max x.K y.K - max (endpoint x y b).K (endpoint x y b).K| ≤ _
    rw [max_self, abs_of_pos x.ε_pos]
    exact (le_min_iff.mp (c.fresh.max_close b)).2
  base := h.large.negligible P.k h.close (h.clear.mono fun c => c.g.diff (c.fresh.ep b).g)
  tilt := h.large.negligible P.k h.close (h.clear.mono fun c => c.T.diff (c.fresh.ep b).T)

end Prepared

/-! ## Mixing by a mask -/

structure Mask where
  m : V 4 → ℝ
  tol : ℝ
  deriving Inhabited

def Mask.Match {E : Type} (M : Mask) (b : Bool) (f g : V 4 → E) : Prop :=
  ∀ z, M.m z = (if b then 1 else 0) → f z = g z

lemma match_blend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Mask) (f : Mark → V 4 → E) (x y : Mark) (b : Bool) :
    M.Match b (blend M.m (f y) (f x)) (f (endpoint x y b)) := by
  intro z hz
  cases b <;> simp [endpoint, blend, hz]

variable (P)

def mixG (x y : Mark) (M : Mask) := blend M.m (P.g y) (P.g x)
def mixT (x y : Mark) (M : Mask) := blend M.m (P.T y) (P.T x)

def mix (x y : Mark) (M : Mask) (D : VField) : Setting :=
  ⟨fun _ => true, P.mixG x y M, D⟩

/-- Protection warranty at `x` for B. -/
structure Protect (x : Mark) (M : Mask) : Prop where
  pos : 0 < M.tol
  echo : Echo (P.ticks x) M.m
  smooth : IsCd ∞ M.m
  copies (y D) :
    let s := P.site x y (P.mix x y M D)
    s.way.Good → cdGauge 5 (s.g - P.g x) M.tol →
      ∀ b : Bool, M.Match b D (P.T (endpoint x y b)) →
        s.Copies (P.single (endpoint x y b) b)

structure Keeps (s t : Site) (i : UnitID) : Prop where
  has : s.has i
  node : s.node i = t.node i
  w : s.w i = t.w i
  wait : s.wait i = t.wait i
  width : s.width i = t.width i
  amplitude : s.amplitude i = t.amplitude i

lemma endpoint_self (x : Mark) (b : Bool) : endpoint x x b = x := by cases b <;> rfl

lemma keeps (x y : Mark) {S : Setting} {b : Bool} (hb : S.take b = true)
    (i : UnitID) (hi : (P.single (endpoint x y b) b).has i) :
    Keeps (P.site x y S) (P.single (endpoint x y b) b) i := by
  have he := (P.single_solo _ _).sib hi
  have hi' : (P.site x y S).has i := by
    rw [Site.has, he, height_self] at hi
    rwa [Site.has, he, height_take hb]
  constructor
  · exact hi'
  all_goals simp only [single, site, endpoint_self, he]

/-- The geometric argument for mixing. -/
lemma protect [Way.API] (x : Mark) :
    let B := P.single x true
    B.way.Good → (∀ i, B.has i → B.way.Covers i (8 * B.H i)) →
    ∃ M, P.Protect x M := by
  intro B hg hc
  let H := 8 * shift (Kiln.delay x.n x.K)
  have eH (i : UnitID) : 8 * B.H i = H := by
    simp only [B, H, Site.H, single, site, endpoint_self]
  obtain ⟨m, r, hp, he, hs, hon, hoff⟩ := hg.protect H
  let M : Mask := ⟨m, r⟩
  refine ⟨M, hp, he, hs, ?_⟩
  intro y D s hw hclose
  let v (b : Bool) := P.single (endpoint x y b) b
  have keep (b i) (hi : (v b).has i) : Keeps s (v b) i := P.keeps _ _ rfl i hi
  have field (b) : M.Match b s.g (v b).g := match_blend M P.g x y b

  have color (b i) (hi : (v b).has i) (z) (hz : z ∈ s.way.range i (8 * s.H i)) :
      m =ᶠ[𝓝 z] (fun _ => if b then 1 else 0) := by
    cases b
    · -- A packet is not in B, so it gets color 0 in the mix.
      have ext : ∀ i, B.has i → s.has i ∧ s.node i = B.node i ∧ s.w i = B.w i := fun i h =>
        let k := keep true i h
        ⟨k.has, k.node, k.w⟩
      have notB : ¬ B.has i := fun h => Bool.false_ne_true
        (((P.single_solo _ false).sib hi).symm.trans ((P.single_solo x true).sib h))
      exact hoff s.way hw rfl ext hclose i (keep false i hi).has notB _ z hz
    · -- On B get color 1 before mixing; then ranges agree!
      have k : Keeps s B i := keep true i hi
      have stitch : B.way.Stitch s.way i H :=
        ⟨hi, k.has, k.node.symm, k.w.symm, fun z hz =>
          (hon i hi z hz).mono fun z' hz' => (field true z' hz').symm⟩
      have patch := (stitch.patches hg hw (eH i ▸ hc i hi)).1
      have eq : 8 * s.H i = H := by rw [← eH i, Site.H, Site.H, k.wait]
      rw [eq, ← patch.range] at hz
      exact hon i hi z hz

  intro b hD
  change s.Copies (v b)
  exact {
    wait := fun i hi => (keep b i hi).wait
    width := fun i hi => (keep b i hi).width
    amplitude := fun i hi => (keep b i hi).amplitude
    stitch := fun i hi =>
      let k := keep b i hi
      ⟨k.has, hi, k.node, k.w, fun z hz => (color b i hi z hz).mono (field b)⟩
    germ := fun i hi z hz => (color b i hi z hz).mono hD
  }

lemma mask [Way.API] [Kiln.API] {x : Hy Mark} (L : Large x) :
    ∃ M : Hy Mask, Ev (P.Protect x M) := by
  apply ev_exists.mp
  have hw := (P.soloPrep L true).charged.full.online
  filter_upwards [hw.climate.rig.good, hw.covers] with _ hg hc using P.protect x hg hc

/-! ## Shortening the edge -/

/-- Small-edge condition sufficient for mixing. Rate at `y` given separately:
if borrowing A at a knee, use its rate on the present segment. -/
structure Pair (x y : Mark) (M : Mask) (α : ℝ) : Prop where
  protect : P.Protect x M
  fresh : P.Fresh x y
  rate : |α - P.rate x| ≤ 0.1
  g : P.FaintG x (P.mixG x y M)
  T : P.FaintT x (P.mixT x y M)
  tolerance : cdGauge (P.k + x.n) (P.mixG x y M - P.g x) M.tol

/-- Parameter to use at A. -/
def first (n : ℕ) (t : I) (K : ℝ) : Mark :=
  if t = 0 ∧ 0 < n then ⟨n - 1, 1, K⟩ else ⟨n, t, K⟩

variable {P}

section
variable {x : Mark} {M : Mask} {α K : ℝ}

lemma Pair.previous {n : ℕ} (hn : x.n = n + 1) (h : P.Pair x ⟨n + 1, 0, K⟩ M α) :
    P.Pair x ⟨n, 1, K⟩ M α := by
  have eg : P.g ⟨n, 1, K⟩ = P.g ⟨n + 1, 0, K⟩ := P.hm.sprayG.join n K
  have eT : P.T ⟨n, 1, K⟩ = P.T ⟨n + 1, 0, K⟩ := P.hm.sprayT.join n K
  refine {
    protect := h.protect
    fresh := ?_
    rate := h.rate
    g := by rw [mixG, eg]; exact h.g
    T := by rw [mixT, eT]; exact h.T
    tolerance := by rw [mixG, eg]; exact h.tolerance
  }
  exact {
    leg := .inr (by simp [hn])
    freq := h.fresh.freq
    node := fun i hi => by
      change dist (P.c.nodes n 1 i) _ ≤ _
      rw [P.hc.match_node.join n hi]
      exact h.fresh.node i (hi.mono (Nat.le_succ _))
    wage := fun i hi => by
      change dist (P.c.wage n 1 i) _ ≤ _
      rw [P.hc.match_wage.join n hi]
      exact h.fresh.wage i (hi.mono (Nat.le_succ _))
    g := eg.symm ▸ h.fresh.g
    T := eT.symm ▸ h.fresh.T
  }

lemma Pair.first' {t : I} (h : P.Pair x ⟨x.n, t, K⟩ M α) :
    P.Pair x (first x.n t K) M α := by
  unfold first
  split
  · rename_i he
    obtain ⟨rfl, hp⟩ := he
    refine Pair.previous (Nat.sub_add_cancel hp).symm ?_
    rwa [Nat.sub_add_cancel hp]
  · exact h

/-- The edge condition is feasible by continuity (and compatibility
at knees, for A). -/
lemma Protect.pair_near (h : P.Protect x M) :
    ∀ᶠ z in 𝓝 (x.t, x.K), P.Pair x (first x.n z.1 z.2) M (Kiln.rate P.c x.n z.1) := by
  have bg := blend_near (x := (x.t, x.K)) (f := fun z => P.m.G x.n z.1 z.2)
    (P.a.schedule.pos x.n) h.echo h.smooth x.ε_pos h.pos
    (fun _ => P.hm.sprayG.echo _ _ _) (fun _ => P.hm.sprayG.smooth _ _ _)
    (P.hm.sprayG.cont (P.k + x.n) x.n x.t x.K)
  have bT := blend_near (x := (x.t, x.K)) (f := fun z => P.m.T x.n z.1 z.2)
    (P.a.schedule.pos x.n) h.echo h.smooth x.ε_pos h.pos
    (fun _ => P.hm.sprayT.echo _ _ _) (fun _ => P.hm.sprayT.smooth _ _ _)
    (P.hm.sprayT.cont (P.k + x.n) x.n x.t x.K)
  have bn := P.hc.match_node.uniform node_shift_iso x.n x.t x.ε_pos
  have bw := P.hc.match_wage.uniform (fun _ => isometry_id) x.n x.t x.ε_pos
  have br := Metric.tendsto_nhds.mp ((Kiln.rate_cont P.hc x.n).tendsto x.t) 0.1 (by norm_num)
  have bf := Metric.tendsto_nhds.mp (continuous_snd.tendsto (x.t, x.K)) _
    (lt_min one_pos x.ε_pos)
  have fst : Tendsto Prod.fst (𝓝 (x.t, x.K)) (𝓝 x.t) := continuous_fst.tendsto _
  filter_upwards [bg, bT, fst.eventually bn, fst.eventually bw, fst.eventually br, bf]
    with z g t n w r f
  exact Pair.first' {
    protect := h
    rate := r.le
    fresh := {
      leg := .inl rfl
      freq := f.le
      node := fun i hi => (n i hi).le
      wage := fun i hi => (w i hi).le
      g := g.1
      T := t.1
    }
    g := g.2.1
    T := t.2.1
    tolerance := g.2.2
  }

end

/-! ## Edges and vertices -/

open Front

/-- The edge condition suffices, using also interpolated damping. -/
lemma bridge [Kiln.API] {x y : Hy Mark} {M : Hy Mask} {α : Hy ℝ}
    (L : Large x) (pair : Ev (P.Pair x y M α)) :
    ∃ u v w : Theater,
      Vertex u false (P.settle y false) ∧
      Vertex v true (P.settle x true) ∧
      Linked w (P.ticks x) α (P.rate x) ∧
      Side w u false (P.ticks x) α (P.rate x) ∧
      Side w v true (P.ticks x) α (P.rate x) := by
  have prep (D : Hy VField) (hf : Ev (P.FaintT x D)) : P.Prepared x y (P.mix x y M D) :=
    ⟨L, (pair.and hf).mono fun p => ⟨p.1.fresh, p.1.g, p.2⟩⟩

  let C : Hy VField := P.mixT x y M
  have hc : Ev (P.FaintT x C) := pair.mono fun p => p.T
  let v (b : Bool) : Theater := (P.soloPrep ((prep C hc).ep_large b) b).world

  have linked (D : Hy VField) (hf : Ev (P.FaintT x D)) :
      Linked (prep D hf).world (P.ticks x) α (P.rate x) :=
    (prep D hf).linked (.of_forall (fun _ => rfl)) (pair.mono fun p => p.rate)
  have inherits (b : Bool) (D : Hy VField) (hf : Ev (P.FaintT x D))
      (hm : Ev (M.Match b D (P.T (endpoint x y b)))) :
      (prep D hf).world.Inherits (v b) b := by
    apply (prep D hf).inherits (.of_forall (fun _ => rfl))
    filter_upwards [pair, L.ge 5, hm, (prep D hf).charged.full.online.climate.rig.good]
      with _ p hn hm hg
    exact p.protect.copies y D hg
      (CdBall.lower p.tolerance (hn.trans (Nat.le_add_left ..))) b hm

  have side (b : Bool) : Side (prep C hc).world (v b) b (P.ticks x) α (P.rate x) := by
    have matchC : Ev (M.Match b C (P.T (endpoint x y b))) :=
      .of_forall (match_blend M P.T x y b)
    refine ⟨inherits b C hc matchC, fun t => ?_⟩
    let D : Hy VField := (1 - (t : ℝ)) • P.T (endpoint x y b) + (t : ℝ) • C
    have hf : Ev (P.FaintT x D) := pair.mono fun p => (p.fresh.ep b).T.lerp p.T t
    refine ⟨_, linked D hf, inherits b D hf ?_, .of_forall rfl⟩
    filter_upwards [matchC] with _ hm
    intro z hz
    dsimp only [D, Pi.add_apply, Pi.smul_apply]
    rw [hm z hz, ← add_smul, sub_add_cancel, one_smul]

  exact ⟨v false, v true, _, P.vertex ((prep C hc).ep_large false) false, P.vertex L true,
    linked C hc, side false, side true⟩

variable (P)

def front : Front where
  schedule := P.a.schedule
  rate := Kiln.rate P.c
  dot b n t K := P.settle (if b then ⟨n, t, K⟩ else first n t K) b

lemma knee_eq (n K) : P.front.dot false n 1 K = P.settle ⟨n, 1, K⟩ false := by
  simp [front, first]

lemma ready [Way.API] [Kiln.API] : P.front.Ready P.a where
  joined n K := by rw [P.knee_eq]; simp [front, first]
  knee n K h := by
    let x : Hy Mark := ⟨n, 1, K⟩
    have L : Large x := .of_window h
    simp only [P.knee_eq]
    exact ⟨_, P.vertex L false, .of_forall rfl, .of_forall rfl, fun d hd =>
      (P.soloPrep L false).charged.jump d (.of_forall rfl)
        (hd.mono fun h => ⟨h.1, h.2, Nat.lt_succ_self _⟩)⟩
  edge n t K h := by
    let x : Hy Mark := ⟨n, t, K⟩
    have L : Large x := .of_window h
    obtain ⟨M, hM⟩ := P.mask L
    exact ⟨{z | P.Pair x (first n z.1 z.2) M (Kiln.rate P.c n z.1)},
      hM.mono (fun h => h.pair_near),
      fun s K' hp => bridge (M := M) (y := first n s K') (α := Kiln.rate P.c n s) L hp⟩

end Plan

public theorem api [Manifest.API] [Course.API] [Kiln.API] [Calib.API] [Way.API] :
    FrontierAPI where
  front := by
    obtain ⟨i, hm⟩ := Manifest.API.ok
    obtain ⟨j, hc⟩ := Calib.API.choose
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with k hi hj
    intro a ha
    obtain ⟨S, hd, calib⟩ := hc k hj a ha.toGood
    have hr := ha.reschedule hd
    obtain ⟨m, box, ok⟩ := hm k hi _ hr
    obtain ⟨c, h, success⟩ := calib m ok.toEdges
    let P : Plan := ⟨k, a.reschedule S, m, box, c, h, hr.toGood, ok, success⟩
    have r := P.ready
    exact ⟨P.front, hd, r.joined, r.knee, r.edge⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Frontier.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Frontier
