module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterOptics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterAnchor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds

/-!
# Optical phase in the row integral

Use the *exact* phase shift between cuts from the low perturbation,
as a function of the event. It costs little; clipping the width event
makes a continuous affordable phase on all of width space.

For a localized low perturbation (insertion) compare additionally
with eikonal variation on straight rays of the model chart. The support
condition confines each actual shift to a short path. Compare along
that path with high power accuracy exactly as for the carrier phases
and the source: match clock times, compare labels and thus infer
the accurate coordinate comparison. Use one LF derivative to compare
the integrands.

Here `Trial` handles both versions (actual shift; insertion),
leading to `Installed.accuracy` and `Installed.insertion` with
the specification `Phase` of `Optics`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall

set_option autoImplicit false

open Fifth ER
open scoped Matrix

open scoped Accelerate

open scoped Dominance Est EvRW Price VDom

/-! ## Actual phase costs and regularity -/

-- CAt.chain, taking inner first for elaboration.

@[elab_without_expected_type]
theorem chain {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x : E} (hf : CAt 0 f x) (hg : CAt 0 g (f x)) :
    CAt 0 (fun y => g (f y)) x :=
  hg.chain hf

/-- Regularity of a density along the integration segment. -/
def Regular {n : ℕ} (f : X n → ℝ → ℝ) (y : X n) (l r : ℝ) : Prop :=
  ∀ t ∈ Set.uIcc l r, CAt 0 (Function.uncurry f) (y, t)

theorem Regular.cont {n : ℕ} {f : X n → ℝ → ℝ} {y : X n} {l r : ℝ}
    (hf : Regular f y l r) : ContinuousOn (f y) (Set.uIcc l r) := by
  intro t ht
  have hw : CAt 0 (fun t => (y, t)) t := by est
  exact (chain hw (hf t ht)).continuousAt.continuousWithinAt

variable [Epoch] [Rigged]

variable {e : ℋ LF} {τ : ℝ} {x : ℋ (X 4)}

section
variable {c : ℋ Cell} {p : ℋ Port}

theorem len_bd (hc : Ev c.Ok) {l r : ℋ ℝ} (hl : Cell.Window c l) (hr : Cell.Window c r) :
    K.Bd 0 (r - l) := by
  have h₀ := (Cell.duration_mag hc).bd _ (lt_add_one _)
  have h : Ev (c.hi - c.lo ≤ (Cell.duration c + 1) * Real.log K.val) := by
    evt [h₀]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos K.pos,
      Real.exp_le_exp] at h₀
    rwa [mul_comm]
  have h' : Ev (|r-l| ≤ (Cell.duration c + 1) * Real.log K.val + cutWidth) := by
    evt [hl.during le_rfl, hr.during le_rfl, h] with hl hr h
    price [hl.1, hl.2, hr.1, hr.2, Cell.cut_pos]
  vdom [h', K.log_mag, Cell.cut_mag, a_pos]

theorem lf_bd (he : LFGood τ 1.001 e) (hx : (Cell.view c).has x) :
    K.Bd (-1.001) (e x) := by
  have h : K.g.Dom (e x) (1 * K.val ^ (-1.001 : ℝ)) := he.bd x (Cell.view_sub c x hx).1
  dominance only [h]

theorem lf_cAt (he : LFGood τ 1.001 e) (hx : (Cell.view c).has x) :
    Ev (CAt 0 e x) :=
  he.uc x (Cell.view_sub c x hx).1 0 le_top

omit [Epoch] [Rigged] in
theorem quad_bd {g : ℋ (Ten ℝ)} {d : ℝ}
    (hg : K.Bd d g) (hx : K.Bd 0 x) :
    K.Bd d (Raw.quad g x) := by
  unfold Raw.quad Raw.bil unpack
  est; price

local notation "D" => (c.tube p)

def ride [Cur] (d : Duct) (e : LF) (y : X 3) (t : ℝ) : ℝ :=
  Cast.integrand d e (d.emb (X.cons t y))

theorem ride_point (hp : Ev (c.Has p)) (he : LFGood τ 1.001 e)
    {y : ℋ (X 3)} (hy : Cell.Opening y) {t : ℋ ℝ} (ht : Cell.Window c t) :
    Ev (CAt 0 (Function.uncurry (ride (D) e)) (y, t)) ∧
      K.Bd (-0.001) (ride (D) e y t) := by
  let q : ℋ (X 4) := X.cons t y
  have hx : (Cell.view c).has ((D).emb q) := (ht.near hp hy).view hp
  have hs := (Cell.clear hp).sound (q := q) (ht.here hp hy.bd')
  have k := hs.world le_rfl hs.k_pull
  constructor
  · evt [hs.emb 0 le_top, Cast.integrand_cAt hx hp (lf_cAt he hx)] with hx hi
    have hw : CAt 0 (fun p : X 3 × ℝ => X.cons p.2 p.1) (y, t) := by est
    exact chain (chain hw hx) hi
  · have hk : K.Bd 0 ((D).k (tensor g0) ((D).emb q)) := by dominance only [k.val]
    change K.Bd _ (Cast.integrand (D) e ((D).emb q))
    unfold Cast.integrand
    dominance only [Cast.speed_mag hx hp, quad_bd (lf_bd he hx).fst hk]

theorem ride_span (hp : Ev (c.Has p)) (he : LFGood τ 1.001 e)
    {y : ℋ (X 3)} (hy : Cell.Opening y)
    {l r : ℋ ℝ} (hl : Cell.Window c l) (hr : Cell.Window c r) :
    Ev (Regular (ride (D) e) y l r) ∧
      K.Bd (-0.001) (Cast.shift (D) e l r y) := by
  constructor
  · exact Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht =>
      (ride_point hp he hy (hl.uIcc hr ht)).1
  · rw [← zero_add (-0.001 : ℝ)]
    exact (len_bd (Cell.ok_of_has hp) hl hr).intervalIntegral (f := ride (D) e y)
      (fun t ht => (ride_point hp he hy (hl.uIcc hr ht)).2)

theorem shift_cost (hp : Ev (c.Has p)) (he : LFGood τ 1.001 e)
    {Y : ℋ (X 4 → X 3)} {L R : ℋ (X 4 → ℝ)} {w : ℋ (X 4)}
    (hy : Cell.Opening (Y w))
    (hl : Cell.Window c (L w)) (hr : Cell.Window c (R w))
    (cy : Ev (CAt 0 Y w)) (cl : Ev (CAt 0 L w)) (cr : Ev (CAt 0 R w)) :
    Ev (ContinuousAt (fun z => Cast.shift (D) e (L z) (R z) (Y z)) w) ∧
      K.Bd (-0.001) (Cast.shift (D) e (L w) (R w) (Y w)) := by
  obtain ⟨hf, hb⟩ := ride_span hp he hy hl hr
  refine ⟨?_, hb⟩
  evt [hf, cy, cl, cr]
  refine (contDiffAt_intervalIntegral' (c := fun p => ride (D) e (Y p.1) p.2) cl cr ?_).continuousAt
  intro t ht
  have hw : CAt 0 (fun p : X 4 × ℝ => (Y p.1, p.2)) (w, t) := by est
  exact chain hw (hf t ht)

end

/-! ## Affordable comparisons -/

abbrev Piece := X 4 → ℝ

/-- Use the second phase (clipped), continuous and affordable.
On subpower events it must agree accurately with the first. -/
structure Trial (f g : ℋ Piece) : Prop where
  cost (w : ℋ (X 4)) : Ev (ContinuousAt (fun z => g (clip z)) w) ∧
    K.Bd (-0.001) (g (clip w))
  cmp {w : ℋ (X 4)} (hw : K.Bd 0 w) : K.Bd (-0.98) (f w - g w)

namespace Trial
omit [Rigged]
variable {f g f' g' : ℋ Piece}

theorem zero : Trial 0 0 where
  cost _ := ⟨by evt []; exact continuousAt_const, .zero⟩
  cmp _ := by simp only [Pi.zero_apply, sub_self]; exact .zero

theorem congr (h : Trial f g) (hf : Ev (f = f')) (hg : Ev (g = g')) :
    Trial f' g' where
  cost w := ⟨by evrw [← hg]; exact (h.cost w).1,
    by evrw [← hg]; exact (h.cost w).2⟩
  cmp hw := by evrw [← hf, ← hg]; exact h.cmp hw

theorem add (h : Trial f g) (k : Trial f' g') :
    Trial (fun z => f z + f' z) (fun z => g z + g' z) where
  cost w := ⟨by evt [(h.cost w).1, (k.cost w).1] with h k; exact h.add k,
    (h.cost w).2.add (k.cost w).2⟩
  cmp hw := by simp only [add_sub_add_comm]; exact (h.cmp hw).add (k.cmp hw)

theorem mul (h : Trial f g) (c : ℝ) :
    Trial (fun z => c * f z) (fun z => c * g z) where
  cost w := ⟨by evt [(h.cost w).1] with h; exact continuousAt_const.mul h,
    by dominance only [(h.cost w).2]⟩
  cmp hw := by simp only [← mul_sub]; dominance only [h.cmp hw]

theorem sum {ι : Type} [Fintype ι] {f g : ℋ (ι → Piece)} (c : ι → ℝ)
    (h : ∀ i, Trial (f i) (g i)) :
    Trial (fun z => ∑ i, c i * f i z) (fun z => ∑ i, c i * g i z) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact ((h i).mul _).add ih

end Trial

/-! ### True shifts -/

section
variable [Cur] (b : Hall)

/-- Total actual shift to be modeled. -/
def total (r : Far.Row) (e : LF) (w : X 4) : ℝ :=
  Cast.shiftSum b.cell r e (b.event r.out w) +
  b.legPhase r.out (b.labelAt r.out w) e

/-- Shift from event *toward* either cut. -/
def swing (o : Addr) (e : LF) (i : Addr) (finish : ℝ) (w : X 4) : ℝ :=
  let d := b.tube i
  let x := b.event o w
  Cast.shift d e (d.time x) finish (d.labels x)

def transit (o : Addr) (e : LF) (w : X 4) : ℝ :=
  b.legPhase o (b.labelAt o w) e

omit [Rigged] in
theorem total_eq (r : Far.Row) (e : LF) :
    b.total r e = fun w =>
      (∑ i, -(Far.sign i : ℝ) * b.swing r.out e (r.leaf i) b.cell.lo w) +
      b.swing r.out e r.out b.cell.hi w +
      b.transit r.out e w := by
  funext w
  unfold total Cast.shiftSum swing transit Cast.shift
  refine congrArg (· + _) (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_))
  dsimp only
  rw [intervalIntegral.integral_symm, mul_neg, neg_mul]
end

variable {b : ℋ Hall} {o i : ℋ Addr} {w : ℋ (X 4)}

namespace Good
variable (h : Good b) (ho : Ev (o ∈ b.g.outs))
include h ho

theorem swing_cost (he : LFGood τ 1.001 e)
    (hi : Ev (i ∈ b.g.ports)) {f : ℋ ℝ} (hf : Cell.Window b.cell f) :
    Trial (b.swing o e i f) (b.swing o e i f) where
  cmp _ := by simp only [sub_self]; exact .zero
  cost w := by
    have hn := (h.clipped ho w).near hi
    obtain ⟨ht, hy⟩ := h.slot_drift ho w hi
    exact shift_cost (Y := fun z => (b.tube i).labels (b.event o (clip z)))
      (L := fun z => (b.tube i).time (b.event o (clip z))) (R := fun _ => f) (w := w)
      (h.root.has hi) he hn.opening hn.window hf
      (hy.uc 0 le_top) (ht.uc 0 le_top) (.all (.const _))

theorem flight_has : Ev ((b.flight o).Has ((b.flight o).port o)) := by
  evt [h.born ho, cellNet] with ht hnet
  exact ht.ok.has ht.input

theorem transit_cost (he : LFGood τ 1.001 e) :
    Trial (b.transit o e) (b.transit o e) where
  cmp _ := by simp only [sub_self]; exact .zero
  cost w := by
    have hc := Cell.ok_of_has (h.flight_has ho)
    exact shift_cost (Y := fun z => H.val⁻¹ • b.labelAt o (clip z))
      (L := fun _ => _) (R := fun _ => _) (w := w) (h.flight_has ho) he
      (h.clipped ho w).opening (Cell.window_start hc) (Cell.window_end hc)
      ((h.y_drift ho w).uc 0 le_top) (.all (.const _)) (.all (.const _))

end Good

/-! ## Insertion: support -/

def Local (b : ℋ Hall) (e : ℋ LF) : Prop :=
  ∀ x : ℋ (X 4), ¬ K.Bd (-a) (x - b.sill.x) → Ev (e x = 0)

theorem Good.ride_zero (h : Good b) (hs : Local b e)
    (hi : Ev (i ∈ b.g.ports)) {t : ℋ ℝ} {y : ℋ (X 3)}
    (hq : Duct.Here (b.tube i) (X.cons t y)) (ht : ¬K.Bd (-a) (t - b.cell.center)) :
    Ev (ride (b.tube i) e y t = 0) := by
  have hx : ¬K.Bd (-a) ((b.tube i).emb (X.cons t y) - b.sill.x) := by
    simp only [← loc]
    exact mt (h.contact hi hq) ht
  evt [hs _ hx] with he
  simp [ride, Cast.integrand, he, Raw.quad, Raw.bil, unpack]

omit [Epoch] [Rigged] in
theorem interval_zero {l r : ℋ ℝ} {f : ℋ (ℝ → ℝ)}
    (hf : ∀ t : ℋ ℝ, Ev (t ∈ Set.uIcc l r) → Ev (f t = 0)) :
    Ev ((∫ t in l..r, f t) = 0) := by
  have h : Ev (∀ t ∈ Set.uIcc l r, f t = 0) :=
    Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr (hf t)
  evt [h]
  rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun t ht => h t ht)]
  simp

/-- The flight is past the cut; the same-ray observation prevents the
inserted metric from contributing there. -/
theorem Good.transit_local (h : Good b) (ho : Ev (o ∈ b.g.outs)) (hs : Local b e) :
    Trial (b.transit o e) 0 where
  cost w := Trial.zero.cost w
  cmp {w} hw := by
    simp only [Pi.zero_apply, sub_zero]
    suffices hu : Ev (b.transit o e w = 0) by evrw [hu]; exact .zero
    have hp := h.flight_has ho
    have hc := Cell.ok_of_has hp
    have hy := (h.anchor ho hw).opening
    apply interval_zero (f := ride (Cast.tube (b.flight o) o) e (H.val⁻¹ • b.labelAt o w))
    intro t ht
    have ht' := (Cell.window_start hc).uIcc (Cell.window_end hc) ht
    have ht₀ : Ev (b.cell.center + cutWidth - cutWidth/4 ≤ t) := by
      evt [ht'.during le_rfl] with ht
      change (b.flight o).center + _ - _ ≤ t
      simpa [Cell.lo, flight, Cell.flight] using ht.1
    have hout : ¬K.Bd (-a) (t - b.cell.center) := by
      vdom [ht₀, Cell.cut_mag, Ev.all Cell.cut_pos, a_pos]
    exact h.ride_zero hs (portOut ho) (ht'.here hp hy.bd') hout

/-! ## Comparing the eikonal integrand

First work at a true point x and a model point w, given that they
correspond accurately. Pull the model point back through the chart.
-/

structure Aligned (b : ℋ Hall) (x w : ℋ (X 4)) : Prop where
  good : Good b
  view : (Cell.view b.cell).has x
  close : K.Bd (-0.99) (H.val • b.sill.coords x - w)

namespace Aligned
open scoped BdRewrite
open Sill (Near Calm)
variable (h : Aligned b x w)
include h

local notation "y" => (b.sill.coords x)
local notation "y'" => (H.val⁻¹ • w)
local notation "x'" => (b.sill.inv (y'))
local notation "J" => (jac b.sill.coords x)
local notation "J'" => (jac b.sill.inv (y'))
local notation "Ω" => (b.sill.omega x)
local notation "Ω'" => (b.sill.omega x')

omit [Rigged] in
theorem close_y : K.Bd (-0.99 - a) ((y') - y) := by
  have he : Ev ((y') - y = -(H.val⁻¹ • (H.val • y - w))) := by
    evt []; rw [smul_sub, neg_sub, inv_smul_smul₀ H.pos.ne']
  dominance only [he, h.close]

omit [Rigged] in
theorem near_y : Near (y') y := vanishes (by price [a_pos]) h.close_y

theorem near : Near x b.sill.x := h.good.halo_near h.view

theorem calm : Calm b.sill.inv y :=
  fun _ hy => h.good.patch.regular.inv.drift (hy.trans (h.good.patch.regular.near h.near))

theorem dist : K.Bd (-0.99 - a) (x' - x) := by
  have hl := h.calm.lip h.near_y Gauge.Dom.self_norm
  evrw [h.good.patch.left h.near] at hl
  dominance only [hl, h.close_y]

theorem valid : (Cell.view b.cell).has x' := Cell.view_ball h.view (h.dist.mono (by price))

theorem omega : K.Bd (-0.99) (Ω' - Ω) := by
  have hc : Calm b.sill.omega x := fun _ hx => (h.good.patch.omega (hx.trans h.near)).drift
  have hl := hc.lip (vanishes (by price [a_pos]) h.dist) Gauge.Dom.self_norm
  dominance only [hl, h.dist, a_pos]

theorem jac_eq : Ev (jac b.sill.inv y = (J).inv) := by
  evt [h.good.patch.regular.left_germ h.near, (h.good.patch.coords h.near).uc.diff le_top,
    h.calm.here.uc.diff le_top] with hg hc hi
  exact (Mat.inv_eq_left_inv (jac_left_inv hi hc hg)).symm

theorem jac_diff : K.Bd (-0.99) (J' - (J).inv) := by
  evrw [← h.jac_eq]
  have hl := h.calm.jac.lip h.near_y Gauge.Dom.self_norm
  dominance only [hl, h.close_y, a_pos]

theorem lf_diff (he : LFGood 0.001 1.001 e) : K.Bd (-1.99) (e x' - e x) := by
  refine (seg_bd (d := 0.001) (s := -1.001) ?_ h.dist).mono (by price [a_pos])
  intro u hu
  have hv := Cell.view_ball h.view
    ((h.dist.mono (by price)).mono_left (hu.mono norm_sub_le_of_mem_segment))
  have hsym := he.sym (by norm_num) u (Cell.view_sub _ u hv).1
  change K.g.Sym _ _ _ _ (1 * _) at hsym
  simp only [one_mul] at hsym
  exact (hsym.lower le_top).drift

theorem regular (he : LFGood τ 1.001 e) (p : ℋ (X 4)) :
    Ev (CAt 0 (Eikonal.test b.sill e p) w) := by
  evt [(h.calm h.near_y).uc 0 le_top, (h.calm.jac h.near_y).uc 0 le_top,
    (h.good.patch.omega (h.good.halo_near h.valid)).uc 0 le_top,
    lf_cAt he h.valid, (h.good.omega h.valid).lo.ne_zero] with hi hj ho he hn
  unfold Eikonal.test Raw.quad Raw.bil unpack Mat.mv
  dsimp only
  est
  exact pow_ne_zero _ hn

omit [Epoch] [Rigged] h in
theorem quad_err {g g' : ℋ (Ten ℝ)} {p p' : ℋ (X 4)}
    (hg : K.Bd (-1.001) g) (hp : K.Bd 0 p)
    (hg' : K.Bd (-1.99) (g-g')) (hp' : K.Bd (-0.99) (p-p')) :
    K.Bd (-1.99) (Raw.quad g p - Raw.quad g' p') := by
  unfold Raw.quad Raw.bil unpack
  bdrew [hg', hp'] only [hg, hp]
  simp only [sub_self]; exact .zero

omit [Epoch] [Rigged] h in
theorem quad_smul (g : Ten ℝ) (p : X 4) (r : ℝ) :
    Raw.quad g (r • p) = r ^ 2 * Raw.quad g p := by
  simp only [Raw.quad, Raw.bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

local notation "p₀" => (Label.ray (b.label i))
local notation "ν" => (b.frame.rate i)
local notation "r₀" => (((Ω')^2)⁻¹)
local notation "k₀" => (Duct.k (b.tube i) (tensor g0) x)
local notation "σ" => (Cast.speed (b.tube i) x)

theorem velocity (hi : Ev (i ∈ b.g.ports)) :
    K.Bd (-0.99) (r₀ • (J').mv p₀ - k₀) := by
  have hp : K.Bd 0 p₀ := (h.good.root.reg hi).ray.bd
  bdrew [h.jac_diff, h.omega] only
    [hp, h.good.jac_bd h.view, h.good.jac_det h.view, h.good.omega h.view]
  vdom [h.good.velocity h.view hi]

theorem speed (hi : Ev (i ∈ b.g.ports)) :
    K.Bd (-0.99) (σ - r₀ * ν) := by
  bdrew [h.omega] only [h.good.omega h.view, (h.good.rate hi).1]
  simpa only [frame, inv_pow] using h.good.speed h.view hi

/-- Integrand comparison per straight ray parameter.
Replace speed by νr₀ and k by r₀ times the pulled-back model velocity,
where r₀ = (Ω'²)⁻¹; the net conformal factor is r₀. -/
theorem compare (hi : Ev (i ∈ b.g.ports)) (he : LFGood 0.001 1.001 e) :
    K.Bd (-0.99 - a)
      (ν / H.val * Cast.integrand (b.tube i) e x -
        K.val / (2 * H.val) * Eikonal.test b.sill e p₀ w) := by
  have hr : K.Mag 0 r₀ := by dominance only [h.good.omega h.valid]
  have hj : K.Bd 0 (J') := by
    dominance only [(h.calm.shift h.near_y).jac_val]
  have hv := hj.mv₀ (h.good.root.reg hi).ray.bd
  have hp : K.Bd 0 (r₀ • (J').mv p₀) := by simpa using hr.bd.smul hv
  have hg := (lf_bd he h.valid).fst
  have hq := quad_bd hg hp
  have hq' := quad_err hg hp (h.lf_diff he).fst (h.velocity hi)
  have hn := (h.good.rate hi).1
  unfold Cast.integrand Eikonal.test
  dsimp only
  bdrew [h.speed hi, ← hq'] only [hr, hq, hn]
  refine Scale.Bd.zero.congr ?_
  evt [hn.lo.ne_zero, hr.lo.ne_zero] with hn hr
  rw [quad_smul]
  generalize r₀ = r at hr ⊢
  field_simp
  simp

end Aligned

/-! ## Walking a short segment

Start at an event w and walk for up to `radius` width units of straight
ray parameter. On the model side use w + t • p. On the actual side
follow the duct with the corresponding clock time. These points
align, allowing one to compare eikonal increments.
-/

section
variable [Cur] (b : Hall)

def radius : ℝ := H.val ^ (0.0001 : ℝ)

def line (i : Addr) (w : X 4) (t : ℝ) : X 4 :=
  w + t • (b.label i).ray

def timer (i : Addr) (w : X 4) (t : ℝ) : ℝ :=
  b.time w + (b.frame.rate i / H.val) * t

def ticket (o i : Addr) (w : X 4) : X 3 :=
  (b.tube i).labels (b.event o w)

def walk (o i : Addr) (w : X 4) (t : ℝ) : X 4 :=
  (b.tube i).emb (X.cons (b.timer i w t) (b.ticket o i w))

omit [Rigged] in
theorem time_line (i : Addr) (w : X 4) (t : ℝ) :
    b.time (b.line i w t) = b.timer i w t :=
  b.time_step i w t

end

namespace Anchor
variable (h : Anchor b o w) (hi : Ev (i ∈ b.g.ports))
include h hi

theorem ticket : Cell.Opening (b.ticket o i w) := (h.near hi).opening

theorem timer {t : ℋ ℝ} (ht : K.Bd (0.0001*a) t) :
    Cell.Window b.cell (b.timer i w t) := by
  apply h.window.close (d := -0.9999*a) (by price [a_pos])
  simp only [Hall.timer, add_sub_cancel_left]
  dominance only [ht, (h.good.rate hi).1]

theorem aligned {t : ℋ ℝ} (ht : K.Bd (0.0001*a) t) :
    Aligned b (b.walk o i w t) (b.line i w t) := by
  have hp := h.good.root.has hi
  have ht' := h.timer hi ht
  have hy := h.ticket hi
  have hx := (ht'.near hp hy).view hp
  have he : Ev ((b.tube i).back (b.walk o i w t) =
      X.cons (b.timer i w t) (b.ticket o i w)) :=
    ((h.good.clear hi).sound (ht'.here hp hy.bd')).back_eq
  refine ⟨h.good, hx, h.good.locate hi hx ?_ ?_⟩
  · evt [he]; rw [time_line, Duct.time, he]; simp
  · refine (h.label_error hi).congr ?_
    have hr : Ev (b.label i).Ok := (h.good.root.reg hi).ok
    evt [he, hr]
    simp [labelAt, line, Mat.mv_add, Mat.mv_smul, hr.proj_ray, localAt,
      Duct.labels, he, Hall.ticket]

end Anchor

def density [Cur] (b : Hall) (e : LF) (i : Addr) (w : X 4) (t : ℝ) : ℝ :=
  K.val / (2 * H.val) * Eikonal.test b.sill e (b.label i).ray (b.line i w t)

def model [Cur] (b : Hall) (e : LF) (i : Addr) (d : ℝ) (w : X 4) : ℝ :=
  ∫ t in (0 : ℝ)..d, b.density e i w t

variable {d : ℋ ℝ}

/-- Integrate the density comparison. Applies on the entire
enlarged scale at which we clip (and gives bounds for the model
without needing support considerations). -/
theorem Anchor.segment (h : Anchor b o w) (hi : Ev (i ∈ b.g.ports))
    (he : LFGood 0.001 1.001 e) (hd : K.Bd (0.0001*a) d) :
    Ev (CAt 0 (b.model e i d) w) ∧
    K.Bd (-0.001) (b.model e i d w) ∧
    K.Bd (-0.98)
      ((∫ t in b.time w..b.timer i w d, ride (b.tube i) e (b.ticket o i w) t) -
        b.model e i d w) := by
  have cost (t : ℋ ℝ) (ht : Ev (t ∈ Set.uIcc 0 d)) : K.Bd (0.0001*a) t := by
    have hu : Ev (|t| ≤ |d|) := by evt [ht]; rcases Set.mem_uIcc.mp ht with h|h <;> price [h.1, h.2]
    dominance only [hd, hu]
  have hc : Ev (Regular (b.density e i) w 0 d) := by
    apply Ev.forall_iff.mpr; intro t
    apply Ev.imp_iff.mpr; intro ht
    evt [(h.aligned hi (cost t ht)).regular he (b.label i).ray] with ha
    have hw : CAt 0 (Function.uncurry (b.line i)) (w, t) := by
      unfold Function.uncurry line; est
    exact (CAt.const _).mul (chain hw ha)
  refine ⟨hc.mono (fun hc => cAt_intervalIntegral hc), ?_⟩
  obtain ⟨hr, hb⟩ := ride_span (h.good.root.has hi) he (h.ticket hi) h.window (h.timer hi hd)
  let I : ℋ ℝ :=
    ∫ t in b.time w..b.timer i w d, ride (b.tube i) e (b.ticket o i w) t
  have hd' : K.Bd (0.0001*a) (d-0) := by simpa using hd
  have cmp : K.Bd (-0.98) (I - b.model e i d w) := by
    have hu : K.Bd (-0.99-a + 0.0001*a) ((1 : ℝ) • I - b.model e i d w) := by
      refine interval_cmp (y := b.time w) (m := b.frame.rate i / H.val)
        (.all ⟨by simp, rfl⟩) (hr.mono Regular.cont) (hc.mono Regular.cont) hd' fun t ht _ => ?_
      simp only [one_mul]
      exact (h.aligned hi (cost t ht)).compare hi he
    simp only [one_smul] at hu
    exact hu.mono (by price [a_pos])
  change K.Bd (-0.001) I at hb
  exact ⟨by vdom [hb, cmp], cmp⟩

omit [Rigged] in
theorem radius_pos [Cur] : 0 < radius := Real.rpow_pos_of_pos H.pos _

omit [Rigged] in
theorem radius_mag : K.Mag (0.0001*a) radius := Cell.width_mag _

/-- Truncate swing at the model endpoint: on the remaining interval
toward the gate cut, support forces zero actual phase integrand. -/
theorem Good.swing_local (h : Good b) (ho : Ev (o ∈ b.g.outs))
    (he : LFGood 0.001 1.001 e) (hs : Local b e)
    (hi : Ev (i ∈ b.g.ports)) {f : ℋ ℝ} (hf : Cell.Window b.cell f)
    (hd : K.Bd (0.0001*a) d)
    (hdir : Ev ((d = radius ∧ f = b.cell.hi) ∨ (d = -radius ∧ f = b.cell.lo))) :
    Trial (b.swing o e i f) (b.model e i d) where
  cost w := by
    obtain ⟨hc, hb, _⟩ := (h.clipped ho w).segment hi he hd
    refine ⟨?_, hb⟩
    evt [hc, (clip_sym w).uc 0 le_top] with hm hc
    exact (chain hc hm).continuousAt
  cmp {w} hw := by
    have ha := h.anchor ho hw
    have hp := h.root.has hi
    have hm := ha.timer hi hd
    have hy := ha.ticket hi
    have tail : Ev ((∫ t in b.timer i w d..f, ride (b.tube i) e (b.ticket o i w) t) = 0) := by
      apply interval_zero; intro t ht
      apply h.ride_zero hs hi ((hm.uIcc hf ht).here hp hy.bd')
      -- If t were close to center at the subpower width scale,
      -- it'd be strictly on the event side of both endpoints.
      intro hz
      have hc : Ev (|t-b.cell.center| < cutWidth) := by
        dominance only [hz, Cell.cut_mag, Ev.all Cell.cut_pos, a_pos]
      have hu : Ev (|t-b.time w| < b.frame.rate i / H.val * radius) := by
        vdom [hz, h.time_bd hw, (h.rate hi).1, (h.rate hi).2, Ev.all radius_pos, radius_mag, a_pos]
      have hf : Ev False := by
        evt [ht, hc, hu, hdir]
        change (d = radius ∧ f = b.cell.center + cutWidth) ∨
          (d = -radius ∧ f = b.cell.center - cutWidth) at hdir
        unfold timer at ht
        rcases hdir with ⟨hd, hf⟩|⟨hd, hf⟩
        · rw [hd, hf] at ht
          exact not_lt_of_ge ht.1 (lt_min (by price only [hu]) (by price only [hc]))
        · rw [hd, hf, mul_neg] at ht
          exact not_lt_of_ge ht.2 (max_lt (by price only [hu]) (by price only [hc]))
      simp at hf
    refine (ha.segment hi he hd).2.2.congr ?_
    evt [tail, (ride_span hp he hy ha.window hm).1, (ride_span hp he hy hm hf).1, ha.slot_time hi]
      with hz h₁ h₂ ht
    have hj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      h₁.cont.intervalIntegrable h₂.cont.intervalIntegrable
    rw [hz, add_zero] at hj
    unfold swing
    dsimp only
    rw [ht, hj]
    rfl

/-! ## Row phase -/

def simulated [Cur] (b : Hall) (r : Far.Row) (e : LF) (w : X 4) : ℝ :=
  (∑ i, -(Far.sign i : ℝ) * b.model e (r.leaf i) (-radius) w) +
    b.model e r.out radius w

omit [Rigged] in
theorem simulated_eq [Cur] (b : Hall) (k : Addr) (e : LF) (w : X 4) :
    b.simulated (b.g.recipe.row k) e w = Eikonal.increment b.g k b.j e w := by
  unfold simulated model density Eikonal.increment
  simp only [intervalIntegral.integral_const_mul]
  rw [mul_add, Finset.mul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [intervalIntegral.integral_symm, mul_neg, neg_mul_neg, mul_left_comm]
  rfl

namespace Installed

variable {k : ℋ Addr}

theorem actual (h : Installed b k) (he : LFGood τ 1.001 e) :
    Trial (b.total (b.row k) e) (b.total (b.row k) e) := by
  obtain ⟨n, l, hd, _, leaf⟩ := h.slice
  have hc := h.good.root.ok
  let f : ℋ (Fin n → Piece) := fun i => b.swing (b.row k).out e (l i) b.cell.lo
  have h₁ := Trial.sum (f := f) (g := f) (fun i => -(Far.sign i : ℝ)) fun i =>
    h.good.swing_cost h.out he (portIn (leaf i)) (Cell.window_start hc)
  have h₂ := h.good.swing_cost h.out he (portOut h.out) (Cell.window_end hc)
  have h₃ := h.good.transit_cost h.out he
  apply ((h₁.add h₂).add h₃).congr <;> evt [hd] <;> rw [hd, total_eq]

theorem simulate (h : Installed b k) (he : LFGood 0.001 1.001 e) (hs : Local b e) :
    Trial (b.total (b.row k) e) (b.simulated (b.row k) e) := by
  obtain ⟨n, l, hd, _, leaf⟩ := h.slice
  have hc := h.good.root.ok
  let f : ℋ (Fin n → Piece) := fun i => b.swing (b.row k).out e (l i) b.cell.lo
  let g : ℋ (Fin n → Piece) := fun i => b.model e (l i) (-radius)
  have h₁ := Trial.sum (f := f) (g := g) (fun i => -(Far.sign i : ℝ)) fun i =>
    h.good.swing_local h.out he hs (portIn (leaf i)) (Cell.window_start hc) radius_mag.bd.neg
      (.all (.inr ⟨rfl, rfl⟩))
  have h₂ := h.good.swing_local h.out he hs (portOut h.out) (Cell.window_end hc) radius_mag.bd
    (.all (.inl ⟨rfl, rfl⟩))
  have h₃ := h.good.transit_local h.out hs
  apply ((h₁.add h₂).add h₃).congr
  · evt [hd]; rw [hd, total_eq]
  · evt [hd]; simp only [Pi.zero_apply, add_zero]; rw [hd]; rfl

end Installed

section
omit [Rigged]

theorem shift_smul [Cur] (d : Duct) (e : LF) (l r : ℝ) (y : X 3) (t : ℝ) :
    Cast.shift d (t • e) l r y = t * Cast.shift d e l r y := by
  unfold Cast.shift
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  unfold Cast.integrand Raw.quad Raw.bil unpack
  dsimp only
  rw [mul_left_comm t]
  congr 1
  simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem total_smul [Cur] (b : Hall) (r : Far.Row) (e : LF) (t : ℝ) (w : X 4) :
    b.total r (t • e) w = t * b.total r e w := by
  simp only [total, Cast.shiftSum, legPhase, shift_smul, mul_add, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]

variable {r : ℋ Far.Row} {m : ℋ Piece}

public theorem phase_zero : Phase b r 0 0 where
  continuous := .all continuous_const
  pays _ := .zero
  shift {w} _ := by
    change K.Bd _ (b.total r 0 w - 0)
    refine Scale.Bd.zero.congr ?_
    evt []
    simpa using (total_smul b r 0 0 w).symm

public theorem Phase.smul {m : ℋ (X 4 → ℝ)} (h : Phase b r e m) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Phase b r (t • e) (t • m) where
  continuous := by evt [h.continuous] with hc; exact continuous_const.mul hc
  pays w := by change K.Bd _ (t * m w); dominance only [ht, h.pays w]
  shift {w} hw := by
    have h : K.Bd (-0.98) (b.total r e w - m w) := h.shift hw
    change K.Bd _ (b.total r (t • e) w - t * m w)
    simp only [total_smul, ← mul_sub]
    dominance only [h, ht]

theorem Trial.phase (h : Trial (b.total r e) m) :
    Phase b r e (fun w => m (clip w)) where
  continuous := by
    simp only [continuous_iff_continuousAt, Ev.forall_iff]
    exact fun w => (h.cost w).1
  pays w := (h.cost w).2
  shift hw := by evrw [clip_fixed hw]; exact h.cmp hw

end

public theorem Installed.accuracy {k : ℋ Addr}
    (h : Installed b k) (he : LFGood τ 1.001 e) :
    ∃ m : ℋ (X 4 → ℝ), Phase b (b.row k) e m :=
  ⟨_, (h.actual he).phase⟩

public theorem Installed.insertion {k : ℋ Addr}
    (h : Installed b k) (he : LFGood 0.001 1.001 e)
    (hs : ∀ x : ℋ (X 4), ¬ K.Bd (-a) (x - b.sill.x) → Ev (e x = 0)) :
    ∃ m : ℋ (X 4 → ℝ), Phase b (b.g.recipe.row k) e m ∧
      ∀ w : ℋ (X 4), K.Bd 0 w → Ev (m w = Eikonal.increment b.g k b.j e w) := by
  refine ⟨_, (h.simulate he hs).phase, fun w hw => ?_⟩
  evt [clip_fixed hw] with hw
  rw [hw, simulated_eq]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall
