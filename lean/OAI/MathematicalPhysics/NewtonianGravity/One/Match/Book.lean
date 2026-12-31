module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Atlas
public import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Coupling
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Ideal discrepancy, and framework for choosing tests in matching
-/

@[expose] public section
noncomputable section

/-!
## Sums after converting units

Across outward flights the velocity units grow geometrically, by factors
from the palette. The momentum unit is the *inverse* of the velocity
unit. Thus summation over either half in central units has geometric tails,
uniform in schedule.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match
open Set Filter
open scoped Topology

variable {r : ℕ}

/-- Bound on reciprocal velocity gains. -/
structure Decay (t : Theme r) (ρ : ℝ) : Prop where
  rate : ρ ∈ Ioo 0 1
  pos (a) : 0 < t.g a
  bound (a) : (t.g a)⁻¹ ≤ ρ

variable {t : Theme r} {ρ : ℝ}

theorem Decay.exists (h : ∀ a, 1 < t.g a) : ∃ ρ, Decay t ρ := by
  obtain ⟨a, _, hmin⟩ := Finset.exists_min_image Finset.univ t.g Finset.univ_nonempty
  have p i := lt_trans zero_lt_one (h i)
  exact ⟨_, ⟨inv_pos.mpr (p a), inv_lt_one_of_one_lt₀ (h a)⟩, p,
    fun i => (inv_le_inv₀ (p i) (p a)).mpr (hmin i (Finset.mem_univ i))⟩

/-- Conversion from local momentum units to central ones. -/
def weight (w : Song r) (s : Side) (i : ℕ) : ℝ :=
  ∏ j ∈ Finset.range i, (w.out ⟨s, j⟩).2⁻¹

@[simp] theorem weight_zero (w : Song r) (s) : weight w s 0 = 1 :=
  Finset.prod_range_zero _

theorem weight_succ (w : Song r) (s i) :
    weight w s (i+1) = weight w s i * (w.out ⟨s, i⟩).2⁻¹ :=
  Finset.prod_range_succ ..

variable {w : Song r}

theorem Decay.weight_pos (h : Decay w.toTheme ρ) (s i) : 0 < weight w s i :=
  Finset.prod_pos fun _ _ => inv_pos.mpr (h.pos _)

theorem Decay.weight_le (h : Decay w.toTheme ρ) (s i) : weight w s i ≤ ρ ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [weight_succ, pow_succ]
    exact mul_le_mul ih (h.bound _) (inv_pos.mpr (h.pos _)).le (pow_nonneg h.rate.1.le _)

def pairTerm (w : Song r) (f : Edge → ℝ) (i : ℕ) :=
  weight w .future i * f ⟨.future, i⟩ - weight w .past i * f ⟨.past, i⟩

/-- Signed sum after conversion: future half minus past half. -/
def Pays (w : Song r) (f : Edge → ℝ) (x : ℝ) : Prop :=
  HasSum (pairTerm w f) x

namespace Pays

variable {f g : Edge → ℝ} {x y C : ℝ}

theorem unique (hf : Pays w f x) (hg : Pays w f y) : x = y := HasSum.unique hf hg

theorem congr (hf : Pays w f x) (eq : ∀ e, f e = g e) : Pays w g x := funext eq ▸ hf

theorem add (hf : Pays w f x) (hg : Pays w g y) :
    Pays w (fun e => f e + g e) (x + y) :=
  (HasSum.add hf hg).congr_fun fun _ => by unfold pairTerm; est

theorem sub (hf : Pays w f x) (hg : Pays w g y) :
    Pays w (fun e => f e - g e) (x - y) :=
  (HasSum.sub hf hg).congr_fun fun _ => by unfold pairTerm; est

theorem scale (hf : Pays w f x) (c : ℝ) :
    Pays w (fun e => c * f e) (c * x) :=
  (HasSum.mul_left c hf).congr_fun fun _ => by unfold pairTerm; est

theorem central (h : ∀ e : Edge, e.i ≠ 0 → f e = 0) :
    Pays w f (f ⟨.future, 0⟩ - f ⟨.past, 0⟩) := by
  have off (i : ℕ) (ne : i ≠ 0) : pairTerm w f i = 0 := by
    rw [pairTerm, h _ ne, h _ ne, mul_zero, mul_zero, sub_self]
  simpa only [Pays, pairTerm, weight_zero, one_mul] using hasSum_single 0 off

private theorem pointwise (h : Decay w.toTheme ρ) (hf : ∀ e, |f e| ≤ C) (i) :
    ‖pairTerm w f i‖ ≤ 2 * C * ρ ^ i := by
  have key s : |weight w s i * f ⟨s, i⟩| ≤ C * ρ ^ i := by
    est [h.weight_pos s i, h.weight_le s i, hf ⟨s, i⟩]
  unfold pairTerm
  est [key .future, key .past]

theorem exists_pay (h : Decay w.toTheme ρ) (hf : ∀ e, |f e| ≤ C) :
    ∃ x, Pays w f x :=
  ((summable_geometric_of_lt_one h.rate.1.le h.rate.2).mul_left _).of_norm_bounded
    (pointwise h hf)

theorem bound (hx : Pays w f x) (h : Decay w.toTheme ρ) (hf : ∀ e, |f e| ≤ C) :
    |x| ≤ (2 * (1 - ρ)⁻¹) * C := by
  rw [mul_right_comm]
  exact HasSum.norm_le_of_bounded hx
    ((hasSum_geometric_of_lt_one h.rate.1.le h.rate.2).mul_left _) (pointwise h hf)

/-- The telescoping trick. -/
theorem telescope (h : Decay w.toTheme ρ) (hg : ∀ e, |g e| ≤ C)
    (eq : ∀ e, f e = g e - (w.out e).2⁻¹ * g ⟨e.side, e.i + 1⟩) :
    Pays w f (g ⟨.future, 0⟩ - g ⟨.past, 0⟩) := by
  obtain ⟨x, hx⟩ := exists_pay h hg
  have a := HasSum.sub hx ((hasSum_nat_add_iff' 1).mpr hx)
  rw [sub_sub_cancel, Finset.sum_range_one, pairTerm, weight_zero, weight_zero, one_mul, one_mul] at a
  refine a.congr_fun fun i => ?_
  unfold pairTerm
  rw [eq, eq, weight_succ, weight_succ]
  est

theorem convergence {α : Type*} {l : Filter α}
    {W : α → Song r} {F : α → Edge → ℝ} {X : α → ℝ} (h : Decay w.toTheme ρ)
    (hx : Pays w f x) (hX : ∀ᶠ a in l, Pays (W a) (F a) (X a))
    (hW : ∀ᶠ a in l, (W a).toTheme = w.toTheme)
    (weight_eq : ∀ s i, ∀ᶠ a in l, weight (W a) s i = weight w s i)
    (conv : ∀ e, Tendsto (fun a => F a e) l (𝓝 (f e)))
    (bound : ∀ᶠ a in l, ∀ e, |F a e| ≤ C) :
    Tendsto X l (𝓝 x) := by
  rw [← HasSum.tsum_eq hx]
  refine Tendsto.congr' (hX.mono fun a ha => HasSum.tsum_eq ha)
    (tendsto_tsum_of_dominated_convergence
      ((summable_geometric_of_lt_one h.rate.1.le h.rate.2).mul_left (2*C)) (fun i => ?_)
      ((hW.and bound).mono fun _ hb => pointwise (hb.1.symm ▸ h) hb.2))
  have key s := tendsto_nhds_of_eventually_eq (weight_eq s i)
  exact ((key _).mul (conv _)).sub ((key _).mul (conv _))

end Pays

theorem exists_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Edge → E →L[ℝ] ℝ) {C : ℝ}
    (h : Decay w.toTheme ρ) (bound : ∀ e, ‖f e‖ ≤ C) :
    ∃ F : E →L[ℝ] ℝ, ∀ y, Pays w (fun e => f e y) (F y) := by
  have point y : ∃ x, Pays w (fun e => f e y) x :=
    Pays.exists_pay h fun e => (f e).le_of_opNorm_le (bound e) y
  choose F hF using point
  let A : E →ₗ[ℝ] ℝ := {
    toFun := F
    map_add' y z := (hF _).unique <| ((hF y).add (hF z)).congr fun _ => (map_add ..).symm
    map_smul' c y := (hF _).unique <| ((hF y).scale _).congr fun _ => (map_smul _ c _).symm }
  exact ⟨A.toContinuousLinearMap, hF⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

/-!
## The ideal discrepancy (Paper I §ZB)

To first order in the width of the layout, the axial compatibility
condition is a linear functional of the second row. Here we compute its
ideal value, i.e. for zero rolls and assigned planar shapes, on the infinite
schedule with both halves always on their default symbols. In space, choose
the second row path so this discrepancy vanishes at its midpoint and
has nonzero slope.

Important for implementation: we don't need to compute this functional.
The row path has to be among those allowed by the layout (so admitted
for NC); the planar targets have no such restriction. Make the row choice
using an open condition, then adjust a planar target to give exact vanishing.
We have enough freedom even using just the two central targets.

We can carry out this selection even in the planar case, though then we
don't have any axial matching equation to use it with.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match
open Set

variable {r p : ℕ}

def plainSong (t : Theme r) : Song r := ⟨t, 0, plain t, fun _ => []⟩

/-- Axial effect of one flight if the binary momentum points along the
second axis, of magnitude `q` times circular momentum. In near encounter units.
`j` assigns triple spins by station. -/
def ideal (t : Theme r) (g : Col r p) (j : Option (Fin p) → ℝ)
    (e : Edge) (q : ℝ) : Row p →L[ℝ] ℝ :=
  let J (s : Side) := (g.wish (plain t) e s).action * j (g.site (e.enc s))
  let G := q * (g.wish (plain t) e e.side).circ
  (G - J e.side) • g.slope (plain t) e e.side -
    (G - ((plainSong t).out e).2⁻¹ * J e.side.flip) • g.slope (plain t) e e.side.flip

/-- Ideal choice: row segment `y + u v`, planar targets `q`, rational
scaling of the axial discrepancy, and ideal discrepancy functional `F`. -/
structure Ideal (p : ℕ) where
  y : Row p
  v : Row p
  q : Edge → ℝ
  scale : ℚ
  F : Row p →L[ℝ] ℝ

structure Ideal.Valid (I : Ideal p) (t : Theme r) (g : Col r p)
    (j : Option (Fin p) → ℝ) (a : ℝ) : Prop where
  frame : g.frame I.y I.v
  band (e) : I.q e ∈ Icc a (3 * a)
  tail (e) : e.i ≠ 0 → I.q e = 2 * a
  field (z) : Pays (plainSong t) (fun e => ideal t g j e (I.q e) z) (I.F z)
  intercept : I.F I.y = 0
  slope : 3 < I.scale * I.F I.v

lemma ideal_sub (t : Theme r) (g : Col r p) (j e q q' z) :
    ideal t g j e q z - ideal t g j e q' z =
      (q-q') * (g.wish (plain t) e e.side).circ * jump (g.slope (plain t)) e z := by
  simp only [ideal, jump, sub_apply, smul_apply, smul_eq_mul]
  est

variable {t : Theme r} {g : Col r p} {ρ a : ℝ}

lemma Col.Valid.circ_pos (hg : g.Valid t) (w e s) : 0 < (g.wish w e s).circ :=
  (inv_pos.mpr hg.pos).trans_le (hg.box w e s).circ.1

private lemma bounded (hg : g.Valid t) (h : Decay t ρ) (j q) :
    ∃ K, ∀ e, ‖ideal t g j e q‖ ≤ K := by
  obtain ⟨C, hC⟩ := hg.slopeBound
  obtain ⟨B, hB⟩ := Finite.exists_le (fun s => |j s|)
  let M := |q| * g.B + g.B * B
  refine ⟨M*C + M*C, fun e => ?_⟩
  unfold ideal
  extract_lets J G
  have g' : |G| ≤ |q| * g.B := by
    unfold G; est [hg.circ_pos (plain t) e e.side, (hg.box (plain t) e e.side).circ.2]
  have j' s : |J s| ≤ g.B * B := by
    have ⟨lo, hi⟩ := (hg.box (plain t) e s).action
    unfold J; est [hg.pos, lo, hi, hB (g.site (e.enc s))]
  have a₁ : |G - J e.side| ≤ M := by unfold M; est [g', j' e.side]
  let k := ((plainSong t).out e).2⁻¹
  have k₁ : 0 < k := inv_pos.mpr (h.pos _)
  have k₂ : k ≤ 1 := (h.bound _).trans h.rate.2.le
  have a₂ : |G - k * J e.side.flip| ≤ M := by unfold M; est [g', j' e.side.flip, k₁, k₂]
  unfold k at a₂
  est [a₁, a₂, hC (plain t) e e.side, hC (plain t) e e.side.flip]

private lemma scale_exists {c : ℝ} (h : c ≠ 0) : ∃ s : ℚ, 3 < s * c := by
  rcases h.lt_or_gt with n|p
  · obtain ⟨s, hs⟩ := exists_rat_lt (3/c)
    exact ⟨s, by est [hs, n]⟩
  · obtain ⟨s, hs⟩ := exists_rat_gt (3/c)
    exact ⟨s, by est [hs, p]⟩

/-- Selection by linear algebra. We can tweak a baseline functional
`A` in two independent directions `jump`, with weights `b, c` and
arbitrarily small amplitudes. -/
private lemma selection {slope} {frame : Row p → Row p → Prop}
    (h : FrameFreedom slope frame) (A : Row p →L[ℝ] ℝ)
    (ha : 0 < a) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    let Jp := jump slope ⟨.future, 0⟩
    let Jm := jump slope ⟨.past, 0⟩
    ∃ u w, |u| ≤ a ∧ |w| ≤ a ∧
      let F := A + (u*b) • Jp - (w*c) • Jm
      ∃ y v, frame y v ∧ F y = 0 ∧ F v ≠ 0 := by
  intro Jp Jm
  obtain ⟨H, free, chooseRow⟩ := h
  obtain ⟨x, xH, xval⟩ := free (fun | .future => 1 | .past => 0)
  obtain ⟨z, zH, zval⟩ := free (fun _ => 1)
  have xp : Jp x = 1 := xval _
  have xm : Jm x = 0 := xval _
  have zm : Jm z = 1 := zval _
  -- Tweak in one direction to get a functional nonzero on x.
  obtain ⟨u, hu, hx⟩ : ∃ u, |u| ≤ a ∧ A x + u*b ≠ 0 := by
    by_cases hz : A x = 0
    · exact ⟨a, by est [ha], by est [ha, hb, hz]⟩
    · exact ⟨0, by est [ha], by simpa only [zero_mul, add_zero]⟩
  let B := A + (u*b) • Jp
  have bx : B x ≠ 0 := by simpa only [B, add_apply, smul_apply, smul_eq_mul, xp, mul_one]
  -- Open aiming condition: sufficiently small discrepancy at y.
  obtain ⟨y, hy, chooseV⟩ := chooseRow {y | |B y| < a*c*Jm y}
    (isOpen_lt B.continuous.abs (continuous_const.mul Jm.continuous)) (by
      refine ⟨z - (B z / B x) • x, H.sub_mem zH (H.smul_mem _ xH), ?_⟩
      simp only [mem_ofPred, map_sub, map_smul, smul_eq_mul, xm, zm, div_mul_cancel₀ _ bx]
      est [ha, hc])
  change |B y| < _ at hy
  -- Final tweak in the other direction, for zero discrepancy.
  have p : 0 < Jm y := by est [hy, ha, hc]
  let w := B y / Jm y / c
  have hw : |w| ≤ a := by unfold w; est [hy, p, hc]
  let F := B - (w*c) • Jm
  have fy : F y = 0 := by
    simp only [F, w, sub_apply, smul_apply, smul_eq_mul]; est [p, hc]
  have fx : F x ≠ 0 := by simpa [F, xm]
  obtain ⟨v, fr, hv⟩ := chooseV F ⟨x, xH, fx⟩
  exact ⟨u, w, hu, hw, y, v, fr, fy, hv⟩

theorem Ideal.exists_valid (hg : g.Valid t) (h : Decay t ρ) (j) (ha : 0 < a) :
    ∃ I : Ideal p, I.Valid t g j a := by
  obtain ⟨_, bound⟩ := bounded hg h j (2*a)
  obtain ⟨A, baseline⟩ := exists_form (w := plainSong t) _ h bound
  let J s := jump (g.slope (plain t)) ⟨s, 0⟩
  let C s := (g.wish (plain t) ⟨s, 0⟩ s).circ
  have pos s : 0 < C s := hg.circ_pos ..
  obtain ⟨u, w, hu, hw, y, v, fr, fy, hv⟩ :=
    selection hg.freedom A ha (pos .future) (pos .past)
  obtain ⟨s, hs⟩ := scale_exists hv
  let F := A + (u*C .future) • J .future - (w*C .past) • J .past
  let q : Edge → ℝ
    | ⟨.future, 0⟩ => 2*a+u
    | ⟨.past, 0⟩ => 2*a+w
    | ⟨_, _+1⟩ => 2*a
  have band e : q e ∈ Icc a (3 * a) := by
    unfold q; split <;> constructor <;> est [ha, hu, hw]
  have tail e : e.i ≠ 0 → q e = 2 * a := by
    rcases e with ⟨s, _|_⟩
    · exact fun h => False.elim (h rfl)
    · cases s <;> exact fun _ => rfl
  refine ⟨⟨y, v, q, s, F⟩, fr, band, tail, fun z => ?_, fy, hs⟩
  change Pays _ (fun e => ideal _ _ _ e (q e) z) (F z)
  let f e := ideal t g j e (q e) z - ideal t g j e (2*a) z
  have off e : e.i ≠ 0 → f e = 0 := fun h => by unfold f; rw [tail e h, sub_self]
  have eq : F z = A z + (f ⟨.future, 0⟩ - f ⟨.past, 0⟩) := by
    simp only [f, ideal_sub, q, add_sub_cancel_left, F, sub_apply, add_apply, smul_apply, smul_eq_mul]
    exact (add_sub_assoc ..)
  rw [eq]
  exact ((baseline z).add (Pays.central off)).congr fun _ => add_sub_cancel ..

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

/-!
## Experiment book

Interface between test selection (§§R,ZB,M) and analysis of the
flight and half-route matches.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Three (Dim)
open Two.Final (Param)
open Two.Final.Match (aim)
open Filter NC Predict Set
open scoped Topology

variable {D : Dim} {r : ℕ}

namespace Slot

/-- Side of each flight end, for a flight on half s. -/
def side : Slot → Side → Side
  | .near => id
  | .far => Side.flip

@[simp] theorem near_side (s : Side) : near.side s = s := rfl
@[simp] theorem far_side (s : Side) : far.side s = s.flip := rfl

/-- Encounter of each flight end. -/
def enc (b : Slot) (e : Edge) := e.enc (b.side e.side)

@[simp] theorem near_enc (e : Edge) : near.enc e = e.near := e.enc_side
@[simp] theorem far_enc (e : Edge) : far.enc e = e.far := e.enc_flip

end Slot

/-- Reflection sign assignment. -/
def flips (t : Theme r) (i : ℤ) : Bool := decide (t.P ≤ i.natAbs % t.K)

/-- Spin per station. -/
abbrev Rig.spin (R : Rig D r) (j : Option D.Ext) := (R.station j).j

/-- Table entry. -/
structure Tune (D : Dim) extends Test D where
  proc : Test.Proc D
  axes : Slot → Fin D.d

/-- Requirements on an individual flight test. -/
structure Tune.Valid (u : Tune D) (R : Rig D r) (ρ q σ M : ℝ) (w : Song r) (e : Edge) :
    Prop where
  site (s) : u.site s = (R.terminal (s.enc e)).toTerminalSite
  flip (s) : u.flip s = flips R.t (s.enc e)
  certified (s) : Certified (R.wall (R.col.site (s.enc e))) R.rule (s.side e.side)
    (u.site s) (u.acc s)
  axes (s) : (u.acc s).Axis (u.site s).plant (u.axes s)
  solution : u.toTest.Solution R.k R.t.l u.proc
  cap : u.proc.cost ≤ M
  shape (s : Slot) : dist (s.get u.toTest.ideal.2).2 (aim _ (0, q)) ≤ σ ^ 4
  twist : |u.twist| ≤ σ ^ 4
  mismatch (s : Slot) :
    u.proc.cost * |(R.col.wish w.tape e (s.side e.side)).speed - s.get u.speeds| ≤
      σ ^ 4 * ρ ^ e.i

/-- One experiment. -/
structure Page (D : Dim) (r : ℕ) where
  /-- Number of blocks to freeze. -/
  J : ℕ
  /-- Fine scale, also a roll range. -/
  σ : ℝ
  /-- Cost ceiling for all local solvers. -/
  M : ℝ
  table : Key r → Tune D
  dummy : Option D.Ext → Wide D

def Page.δ (p : Page D r) := p.σ ^ 4 / p.M

def Page.test (p : Page D r) (w : Song r) (e : Edge) := p.table (w.key p.J e)

/-- Test assignment works on one schedule; only needed on schedules
with default prefix. -/
structure Page.Fits (p : Page D r) (R : Rig D r) (I : Ideal D.p) (ρ : ℝ) (w : Song r) :
    Prop where
  test (e) : (p.test w e).Valid R ρ (I.q e) p.σ p.M w e
  block (s j) :
    |∑ i ∈ Finset.range R.t.K, (p.test w ⟨s, j * R.t.K + i⟩).twist| ≤
      p.σ ^ 4 * ρ ^ (j * R.t.K)

structure Page.Valid (p : Page D r) (R : Rig D r) (I : Ideal D.p) (ρ : ℝ) : Prop where
  pos : 0 < p.σ
  small : p.σ ≤ 1
  nc : NCConst p.σ
  one : 1 ≤ p.M
  dummy (j) : ‖p.dummy j - (R.station j).band‖ ≤ p.δ
  dummyNC (j) : NCConst (p.dummy j)
  fits : ∀ᶠ w in songs R.t p.J, p.Fits R I ρ w

/-- All choices made before the limiting argument.
`page n`: design of precision n. -/
structure Book (D : Dim) (r : ℕ) extends Rig D r where
  a : ℝ
  I : Ideal D.p
  ρ : ℝ
  param : Option D.Ext → Mass D.Body → Param
  gauge : Gauge.Ops D.d
  page : ℕ → Page D r

def Book.scene (B : Book D r) := B.profile B.I.y B.I.v

structure Book.Valid (B : Book D r) : Prop where
  step : 0 < B.t.l
  period : 0 < B.t.P
  spin (j) : 0 < B.spin j
  spinNC (j) : NCConst (B.spin j)
  place (j) : Three.CK.PlaceSpec B.k (fun b _ => (B.station j).band b) (B.station j).rule
  col : B.col.Valid B.t
  scene : B.scene.Valid B.t B.col B.I.y B.I.v B.m B.k.A
  tiny : 0 < B.a ∧ 3 * B.a < 1/1000
  ideal : B.I.Valid B.t B.col B.spin B.a
  param (j) : B.param j B.m = (B.station j).plant.p
  paramNC (j) : NCAt (B.param j) B.m
  decay : Decay B.t B.ρ
  rate : B.col.rate ≤ B.ρ ^ 4
  lag : Test.lag B.k B.t.l ≤ B.ρ ^ 4
  rateNC : NCConst B.ρ
  gauge : Gauge.Valid B.gauge
  page (k) : (B.page k).Valid B.toRig B.I B.ρ
  fine : Tendsto (fun k => (B.page k).σ) atTop (𝓝 0)
  prefixLong : Tendsto (fun k => (B.page k).J) atTop atTop
  bounded : ∃ H, ∀ f w i, B.hint B.I.y f w i ≤ H
  hint {α : Type} {C : Ctx α} {w : α → Song r}
    {i : α → ℤ} {b : α → ℕ} {f : α → Bool} :
    Song.Known .nc C w b → Runs .nc C i → Runs .nc C f →
    (∀ᶠ x in C.l, (i x).natAbs ≤ b x) →
    Runs .nc C (fun x => B.hint B.I.y (f x) (w x) (i x))

end OAI.MathematicalPhysics.NewtonianGravity.One.Match
