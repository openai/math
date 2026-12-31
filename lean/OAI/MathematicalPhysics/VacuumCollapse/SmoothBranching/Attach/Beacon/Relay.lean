module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Song
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Guide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Tactic.ScopedNS

/-!
# Timelike guides through return shots

We use the timelike displacement test (Id3.1) at a null circuit. Even in
a perturbed geometry one can use rays for **reference** metrics to aim the
signal; it suffices that the metric discrepancy be negligible relative to
the displacement.

We work on the expanding chamber annulus throughout. Consequences for
access and its extrusion:

* Xa1.2 split case. For a split upper circuit one may displace the point on
  the seam slightly in the positive momentum direction, obtaining a pilot:
  a mark admitting timelike return after one period. This is uniform for
  paths of split circuits.
* Detuning at tangency. On a detuning path at small positive parameter, the
  phase-space shot from the reading device has a favorable return displacement,
  of order the detuning. We take its position as the mark. It is a pilot, and
  can itself be joined, along pilots, to within relay range of the pilots
  obtained from split circuits. For this we use shots of varying frequency ratio,
  all the way up to but excluding that of the split upper return.
* Tracking, Id3. For the crease branch we attach at the limiting tangent
  station. We still recover on the plateau: large forward steps for surviving
  the splice errors, small negative steps afterwards. Then we march through
  station-interpolating epochs bearing pilot marks. See `Tracking.fills`.
* Stable two-bracket arguments, cf. Id3–Ij. See `Radio`, especially
  `Station.block`, `Station.pour`, `Station.skirt` there. We leave the application
  to the final epochs of the rollout for later.

Includes implementations of `Geometry.BeaconAPI` and `Attach.Beacon.SongAPI`.
For tracking we'll use the displacement result `Relay.strike` itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped RealArith
section
namespace Relay

open Geometry World _root_.Set _root_.Filter Bichar
open scoped Topology _root_.ContDiff FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

variable {ι : Type} {l : Filter ι} {P : ℝ} {g : Met} {ref roll : ι → Met}
  {e : Phase} {z : ι → Phase} {d : ι → ℝ} {t : ℝ}

abbrev region := interior (Pin.cage annulus)

/-- One projective return in the interior. -/
structure Circuit (P : ℝ) (g : Met) (e : Phase) : Prop where
  pos : 0 < P
  stays : Through g region 0 e P
  fixed : pRay g 0 e P = e

lemma Circuit.path (c : Circuit P g e) (ht : t ∈ Icc 0 P) : Through g region 0 e t :=
  c.stays.sub (by rw [uIcc_of_le c.pos.le]; exact ht)

/-- C² convergence of the metrics we'll use for aiming. -/
structure Drift (l : Filter ι) (ref : ι → Met) (g : Met) : Prop where
  tends : TendsCOn 2 l ref g region
  reg : ∀ᶠ i in l, ∀ p ∈ region, Regular (ref i) p

/-- Lower regularity would work too; this is convenient. -/
structure Near (l : Filter ι) (roll ref : ι → Met) (g : Met) (d : ι → ℝ) : Prop where
  tends : TendsCOn 1 l roll g region
  err (p : V 4) : p ∈ region →
    Tendsto (fun y : ι × V 4 => (d y.1)⁻¹ • (roll y.1 y.2 - ref y.1 y.2))
      (l ×ˢ 𝓝 p) (𝓝 0)

lemma Drift.near (f : Drift l ref g) : Near l ref ref g d where
  tends _ hp := (f.tends _ hp).of_le (by decide)
  err _ _ := by simp only [sub_self, smul_zero]; exact tendsto_const_nhds

lemma Drift.whole (f : Drift l ref g) (h : Through g region 0 e P) :
    TendsCAt 1 l (fun i => inputs (ray (ref i))) (inputs (ray g)) (0, e, P) ∧
    ∀ᶠ y in l ×ˢ 𝓝 (0, e, P), Lives (ref y.1) y.2.1 y.2.2.1 y.2.2.2 := by
  refine h.lives.tends le_rfl (by simp) (fun _ ht => f.tends _ (h.mem _ ht)) (fun _ ht => ?_)
  filter_upwards [tendsto_fst.eventually f.reg,
    tendsto_snd.eventually (isOpen_interior.mem_nhds (h.mem _ ht))]
    with y r m using r _ m

lemma Drift.ray (f : Drift l ref g) (h : Through g region 0 e P)
    (hz : Tendsto z l (𝓝 e)) :
    Tendsto (fun i => Bichar.ray (ref i) 0 (z i) P) l (𝓝 (Bichar.ray g 0 e P)) := by
  have t : Tendsto (fun i => (0, z i, P)) l (𝓝 ((0 : ℝ), e, P)) :=
    tendsto_const_nhds.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds)
  have hr := (f.whole h).1.tendsto_apply t
  exact hr

/-- Position path -/
def leg (g : Met) (e : Phase) (t : ℝ) := (ray g 0 e t).1

lemma Drift.position (f : Drift l ref g) (h : Through g region 0 e t) :
    TendsCAt 1 l (fun i z => leg (ref i) z t) (fun z => leg g z t) e :=
  (((tendsCAt_const tendsto_const_nhds).prodMk
    (tendsCAt_id.prodMk (tendsCAt_const tendsto_const_nhds))).andThen (f.whole h).1).fst

lemma Drift.path (f : Drift l ref g) (h : Through g region 0 e t) (hz : Tendsto z l (𝓝 e)) :
    TendsCAt 1 l (fun i => leg (ref i) (z i)) (leg g e) t :=
  (((tendsCAt_const tendsto_const_nhds).prodMk
    ((tendsCAt_const hz).prodMk tendsCAt_id)).andThen (f.whole h).1).fst

private lemma tangent (h : Lives g 0 e t) :
    tx 1 (deriv (leg g e) t) = tang (g (tx t (leg g e t))) (ray g 0 e t).2 := by
  exact congrArg (tx 1) (deriv_fst h.deriv).deriv

open Crease.Guide

private lemma null (h : Lives g 0 e t) :
    energy g t (leg g e t) (deriv (leg g e) t) = 0 := by
  rw [energy, tangent h]
  exact tang_null h.finish.1.sliced h.finish.2

private lemma favorable (c : Circuit P g e) {v : V 3} (hp : 0 < e.2 ⬝ᵥ v) :
    bil (g (tx P (leg g e P))) (tx 1 (deriv (leg g e) P)) (tx 0 v) < 0 := by
  have h := c.stays.lives
  have hs := h.finish.1.sliced
  have hn := h.finish.2
  rw [← c.fixed] at hp
  change 0 < ((rad (ray g 0 e P).2)⁻¹ • _) ⬝ᵥ v at hp
  rw [smul_dotProduct, smul_eq_mul, mul_pos_iff_of_pos_left (inv_pos.mpr h.rad_pos)] at hp
  have w := wav_dot hs hn (tx 0 v)
  rw [dot_tx_zero] at w
  have spw : sp (wav (g (tx P (ray g 0 e P).1)) (ray g 0 e P).2) = (ray g 0 e P).2 :=
    sp_tx _ _
  rw [spw] at w
  rw [tangent h]
  exact lt_of_not_ge fun hb => (hp.trans_eq w).not_ge
    (mul_nonpos_of_nonpos_of_nonneg (aff_neg hs hn).le hb)

lemma tendsto_tx {ι : Type} {l : Filter ι} {s : ι → ℝ} {x : ι → V 3}
    {a : ℝ} {b : V 3} (hs : Tendsto s l (𝓝 a)) (hx : Tendsto x l (𝓝 b)) :
    Tendsto (fun i => tx (s i) (x i)) l (𝓝 (tx a b)) :=
  ((txCLE 3).continuous.tendsto _).comp (hs.prodMk_nhds hx)

private lemma Drift.velocity (f : Drift l ref g) (h : Through g region 0 e t)
    (hz : Tendsto z l (𝓝 e)) :
    TendsCAt 0 l (fun i => deriv (leg (ref i) (z i))) (deriv (leg g e)) t :=
  ((f.path h hz).fderiv_right (by simp)).clm_apply (tendsCAt_const tendsto_const_nhds)

private lemma defect (f : Drift l ref g) (n : Near l roll ref g d)
    (h : Through g region 0 e t) (hz : Tendsto z l (𝓝 e)) :
    Tendsto (fun y : ι × ℝ => (d y.1)⁻¹ * energy (roll y.1) y.2
      (leg (ref y.1) (z y.1) y.2) (deriv (leg (ref y.1) (z y.1)) y.2))
      (l ×ˢ 𝓝 t) (𝓝 0) := by
  have i : Tendsto Prod.fst (l ×ˢ 𝓝 t) l := tendsto_fst
  have lives := (i.prodMk (tendsto_const_nhds.prodMk_nhds
    ((hz.comp i).prodMk_nhds tendsto_snd))).eventually (f.whole h).2
  have ev := tendsto_tx tendsto_snd (f.path h hz).tendsto
  have vv := tendsto_tx (tendsto_const_nhds (x := 1)) (f.velocity h hz).tendsto
  have hm := ((n.err _ h.finish).comp (i.prodMk ev)).bil vv vv
  rw [zero_bil] at hm
  refine hm.congr' (lives.mono fun y hy => ?_)
  rw [Function.comp_apply, smul_bil, sub_bil]
  have ne : energy (ref y.1) y.2 (leg (ref y.1) (z y.1) y.2)
      (deriv (leg (ref y.1) (z y.1)) y.2) = 0 := null hy
  unfold energy at ne ⊢
  rw [ne, sub_zero]

private lemma in_annulus {x : V 3} (h : tx t x ∈ region) : x ∈ interior annulus := by
  have s : ∀ᶠ p in 𝓝 (tx t x), sp p ∈ annulus := mem_interior_iff_mem_nhds.mp h
  have hx := (tendsto_tx tendsto_const_nhds tendsto_id).eventually s
  exact mem_interior_iff_mem_nhds.mpr (hx.mono fun y hy => sp_tx t y ▸ hy)

private lemma window (g : Met) : Coord.window g 0 1 = g := by
  funext x
  rw [Coord.window, tx_zero_zero, zero_add, one_pow, inv_one, one_smul]

private lemma trial {w : ι → V 3} {v : V 3}
    (f : Drift l ref g) (n : Near l roll ref g d)
    (c : Circuit P g e) (hz : Tendsto z l (𝓝 e))
    (hd : Tendsto d l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 v)) (hv : 0 < e.2 ⬝ᵥ v) :
    Test l 0 P annulus g (fun t => (leg g e t, deriv (leg g e) t))
      roll (fun _ => 0) (fun _ => 1) (fun i => leg (ref i) (z i)) d w v where
  gap := c.pos
  cont _ ht :=
    have h := c.path ht
    ((f.path h hz).contDiffAt.continuousAt.prodMk
      (f.velocity h hz).contDiffAt.continuousAt).continuousWithinAt
  stays _ ht := in_annulus (c.path ht).finish
  null _ ht := null (c.path ht).lives
  lorentz _ ht := (c.path ht).lives.finish.1.sliced.toLorentz
  tends t ht := by simp only [window]; exact n.tends _ (c.path ht).finish
  cd := isCompact_Icc.eventually_forall_within fun _ ht =>
    ((f.path (c.path ht) hz).eventually_contDiffAt le_rfl (by decide)).filter_mono
      (prod_mono le_rfl nhdsWithin_le_nhds)
  path _ ht :=
    have h := c.path ht
    ((f.path h hz).tendsto.prodMk_nhds (f.velocity h hz).tendsto).mono_left
      (prod_mono le_rfl nhdsWithin_le_nhds)
  defect t ht := by
    simp only [window]
    exact (defect f n (c.path ht) hz).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)
  size := hd
  direction := hw
  neg := favorable c hv

/-- Displace from trial ray end to target mark. -/
lemma strike [Lor.PathTheory] {x : ι → V 3} {v : V 3}
    (c : Circuit P g e) (f : Drift l ref g)
    (n : Near l roll ref g d)
    (hz : Tendsto z l (𝓝 e)) (hd : Tendsto d l (𝓝[>] 0))
    (hw : Tendsto (fun i => (d i)⁻¹ • (x i - leg (ref i) (z i) P)) l (𝓝 v))
    (hv : 0 < e.2 ⬝ᵥ v) :
    ∀ᶠ i in l, Hand P (roll i) (z i).1 (x i) := by
  have h := (trial f n c hz hd hw hv).chron (fun _ => Pin.cage annulus)
    (.of_forall fun _ t _ y hy => by
      change sp (tx (0+t) y) ∈ annulus
      rw [sp_tx]; exact interior_subset hy)
  filter_upwards [h, hd.eventually self_mem_nhdsWithin] with i hi (hp : 0 < d i)
  rw [zero_add, zero_add, smul_inv_smul₀ hp.ne', add_sub_cancel, leg, ray_self] at hi
  exact hi

/-! ## Perturbing the initial point as well -/

def response (P : ℝ) (g : Met) (e : Phase) :=
  fderiv ℝ (fun z => leg g z P) e

lemma Drift.offset (f : Drift l ref g) (c : Circuit P g e)
    (hz : Tendsto z l (𝓝 e)) (hd : Tendsto d l (𝓝[>] 0))
    {u : ι → Phase} {a x : ι → V 3} {v : Phase} {w b : V 3}
    (hw : Tendsto (fun i => (d i)⁻¹ • (x i - leg (ref i) (z i) P)) l (𝓝 w))
    (hu : Tendsto u l (𝓝 v)) (ha : Tendsto a l (𝓝 b)) :
    Tendsto (fun i => (d i)⁻¹ •
      (x i + d i • a i - leg (ref i) (z i + d i • u i) P))
      l (𝓝 (w + b - response P g e v)) := by
  have t := (f.position c.stays).tendsto_slope hz hu (hd.mono_right (nhdsGT_le_nhdsNE _))
  refine ((hw.add ha).sub t).congr' ?_
  filter_upwards [hd.eventually self_mem_nhdsWithin] with i (hp : 0 < d i)
  simp only [smul_sub, smul_add, inv_smul_smul₀ hp.ne']
  abel

lemma tendsto_add_vanish {u : ι → Phase} {v : Phase}
    (hz : Tendsto z l (𝓝 e)) (hd : Tendsto d l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => z i + d i • u i) l (𝓝 e) :=
  by simpa only [zero_smul, add_zero] using
    hz.add ((hd.mono_right nhdsWithin_le_nhds).smul hu)

lemma Circuit.project (c : Circuit P g e) (v : Phase) :
    response P g e v = (phaseD (pRay g) 0 e P v).1 :=
  DFunLike.congr_fun (phaseD_deriv c.stays.lives.p_cd1).fst.fderiv v

lemma Circuit.unit (c : Circuit P g e) : rad e.2 = 1 :=
  c.fixed ▸ c.stays.lives.rad_pRay

lemma Circuit.response_pair (c : Circuit P g e) (v : Phase) :
    e.2 ⬝ᵥ response P g e v = mult g 0 e P * (e.2 ⬝ᵥ v.1) := by
  have h := c.stays.lives.taut_pRay_unit c.unit v
  rw [c.fixed] at h
  rw [c.project]
  exact h

lemma Circuit.returns (c : Circuit P g e) : leg g e P = e.1 :=
  (pRay_fst ..).symm.trans (congrArg Prod.fst c.fixed)

lemma circuit (hp : 0 < P) (h : Pin.Root g P (interior annulus) e) :
    Circuit P g e where
  pos := hp
  stays := (h.stays P).mono <|
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage continuous_sp)
  fixed := h.fixed

/-! ## Pilot marks -/

section
variable [Lor.PathTheory]

private lemma marks (c : Circuit P g e) (lt : mult g 0 e P < 1)
    (f : Drift l ref g) (hz : Tendsto z l (𝓝 e))
    (hc : ∀ᶠ i in l, Circuit P (ref i) (z i)) (hd : Tendsto d l (𝓝[>] 0)) :
    ∀ᶠ i in l, Pilot P (ref i) (buoy (z i) (d i)) ∧
      Hand P (ref i) (z i).1 (buoy (z i) (d i)) := by
  have unit := rad_eq_one.mp c.unit
  have hu := hz.snd_nhds.prodMk_nhds (tendsto_const_nhds (x := (0 : V 3)))
  have t : Tendsto (fun i => (d i)⁻¹ • ((z i).1 - leg (ref i) (z i) P)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hc.mono fun i h => by simp only [h.returns, sub_self, smul_zero])
  apply Eventually.and
  · have err := f.offset c hz hd t hu hz.snd_nhds
    have hv : 0 < e.2 ⬝ᵥ (0 + e.2 - response P g e (e.2, 0)) := by
      rw [zero_add, dotProduct_sub, c.response_pair]
      simpa only [unit, mul_one, sub_pos] using lt
    have s := strike c f f.near (tendsto_add_vanish hz hd hu) hd err hv
    exact s
  · refine strike c f f.near hz hd ?_ (zero_lt_one.trans_eq unit.symm)
    refine hz.snd_nhds.congr' ?_
    filter_upwards [hc, hd.eventually self_mem_nhdsWithin] with i ci (hp : 0 < d i)
    rw [ci.returns, buoy, add_sub_cancel_left, inv_smul_smul₀ hp.ne']

/-- Return to chamber time after a Hand in shifted coordinates. -/
lemma unshift {s : ℝ} {x y : V 3} (h : Hand P (shift s g) x y) :
    (Lor.ofSlice g).Chron (Pin.cage annulus) (tx s x) (tx (P+s) y) := by
  have e : ∀ x, x ∈ Pin.cage annulus ↔ x + tx s 0 ∈ Pin.cage annulus := fun x => by
    change sp x ∈ annulus ↔ sp _ ∈ annulus
    rw [sp_add, sp_tx, add_zero]
  have h' := (Lor.chron_shift_iff e).mp h.chron
  rwa [tx_shift, tx_shift, zero_add] at h'

private lemma repeat_hand {x y : V 3} (h : Hand P g x y) (hy : Pilot P g y)
    (per : shift P g = g) {n : ℕ} (hn : 0 < n) : Hand (n * P) g x y := by
  induction n, hn using Nat.le_induction generalizing x with
  | base => rw [Nat.cast_one, one_mul]; exact h
  | succ n _ ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact h.chron.trans (unshift (by rw [per]; exact ih hy.hand))

end

theorem beacon [Lor.PathTheory] [TubeAPI] : BeaconAPI where
  hand_mul h hy per _ hn := repeat_hand h hy per hn
  transfer h setup _ _ _ _ _ _ hP hg hx hy := by
    rw [← tube_univ] at hg
    have st := setup.chron_limit ordConnected_univ hg
      (by rw [tube_univ]; exact h.chron)
      (tendsto_tx (tendsto_const_nhds (x := 0)) hx) (tendsto_tx hP hy)
    rw [tube_univ] at st
    refine st.mono fun i hi x y => hi ?_ ?_
    · change sp _ ∈ annulus
      rwa [sp_tx]
    · change sp _ ∈ annulus
      rwa [sp_tx]
  buoy_root_compact {T _ S g e P} hS hg setup he root lt := by
    refine hS.eventually_forall_within fun t ht => ?_
    have c (u) (hu : u ∈ S) := circuit (setup u hu).pos (root u hu)
    have s : Tendsto Prod.snd ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝[S] t) (𝓝[S] t) := tendsto_snd
    have m := s.eventually self_mem_nhdsWithin
    refine marks (c t ht) (lt t ht) ?_ ((he t ht).tendsto.comp s)
      (m.mono fun _ hu => c _ hu) tendsto_fst
    exact ⟨fun p hp => (hg t ht p (interior_subset hp)).reindex s,
      m.mono fun _ hu p hp => (setup _ hu).regular p (interior_subset hp)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Beacon.Relay.beacon

/-! ## Pilots of detuned shots -/

variable {D : Pin.Device}

lemma Drift.mono (f : Drift l ref g) {L} (hle : L ≤ l) : Drift L ref g :=
  ⟨fun p hp => (f.tends p hp).filter_mono hle, f.reg.filter_mono hle⟩

abbrev cage := Pin.cage annulus

private lemma shot_limit (f : Drift l ref g) {k : ι → ℝ} {k₀ : ℝ}
    (hk : Tendsto k l (𝓝 k₀)) (h : D.Armed g P k₀ cage)
    (hi : ∀ᶠ i in l, D.Armed (ref i) P (k i) cage) :
    Tendsto (fun i => D.shot (ref i) P (k i)) l (𝓝 (D.shot g P k₀)) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have hc : IsCompact D.ball := isCompact_closedBall _ _
  have ha := hi.filter_mono hu
  obtain ⟨a, hb, t⟩ := compact_lim hc (ha.mono fun _ h => interior_subset h.inside)
  have r := (f.mono hu).ray (h.through a hb) t.fst_nhds
  have x := t.fst_nhds.fst_nhds
  have p := t.fst_nhds.snd_nhds
  have lim : Tendsto (fun i => D.residual (ref i) P (k i) (D.shot (ref i) P (k i)))
      u (𝓝 (D.residual g P k₀ a)) :=
    (r.sub ((x.add (t.snd_nhds.smul tendsto_const_nhds)).prodMk_nhds
      ((hk.mono_left hu).smul p))).prodMk_nhds
        (((continuous_rad.tendsto _).comp p).sub tendsto_const_nhds)
  have eq : D.residual g P k₀ a = 0 := tendsto_nhds_unique_of_eventuallyEq lim
    tendsto_const_nhds (ha.mono fun _ h => h.solves)
  rw [← h.unique _ hb eq]
  exact t

private lemma round_trip (h : D.Centered g P cage e) : ray g 0 e P = e := by
  rw [← h.state_eq, h.toArmed.endpoint_state, h.read_zero, zero_smul, add_zero]

private lemma centered_circuit (p : 0 < P) (h : D.Centered g P cage e) :
    Circuit P g e where
  pos := p
  stays := h.state_eq ▸ h.toArmed.path_state
  fixed := by
    rw [pRay, round_trip h, ← h.state_eq]
    exact normed_eq h.toArmed.unit_state

private lemma dir_good (h : D.Centered g P cage e) : 0 < e.2 ⬝ᵥ -D.dir := by
  rw [← h.state_eq, dotProduct_neg]
  exact neg_pos.mpr h.toArmed.sign_state

private lemma error {k} (h : D.Armed g P k cage) :
    (D.shot g P k).1.1 - leg g (D.shot g P k).1 P = (D.shot g P k).2 • -D.dir := by
  rw [leg, h.endpoint, smul_neg]
  exact sub_add_eq_sub_sub _ _ _ |>.trans (by rw [sub_self, zero_sub])

private lemma shot_pilots [Lor.PathTheory] (p : 0 < P) (h : D.Centered g P cage e)
    (f : Drift l ref g) {k : ι → ℝ} (hk : Tendsto k l (𝓝 1))
    (ha : ∀ᶠ i in l, D.Armed (ref i) P (k i) cage)
    (hp : ∀ᶠ i in l, 0 < (D.shot (ref i) P (k i)).2) :
    ∀ᶠ i in l, Pilot P (ref i) (D.shot (ref i) P (k i)).1.1 := by
  have t := shot_limit f hk h.toArmed ha
  have s : Tendsto (fun i => (D.shot (ref i) P (k i)).1) l (𝓝 e) :=
    h.state_eq ▸ t.fst_nhds
  have r : Tendsto (fun i => (D.shot (ref i) P (k i)).2) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.read_zero ▸ t.snd_nhds, hp⟩
  refine strike (centered_circuit p h) f f.near s r ?_ (dir_good h)
  apply tendsto_const_nhds.congr'
  filter_upwards [ha, hp] with i h hp
  rw [error h, inv_smul_smul₀ hp.ne']

private def ratio (P : ℝ) (g : Met) (e : Phase) := (mult g 0 e P)⁻¹

private lemma ratio_gt (h : D.Bridge g P annulus e) : 1 < ratio P g e :=
  (one_lt_inv₀ (h.split.enclosed.stays P).lives.mult_pos).mpr h.split.lt

private lemma ratio_limit (p : 0 < P) (h : D.Centered g P cage e)
    (f : Drift l ref g) (hz : Tendsto z l (𝓝 e)) :
    Tendsto (fun i => ratio P (ref i) (z i)) l (𝓝 1) := by
  have c := centered_circuit p h
  have t := f.ray c.stays hz
  rw [round_trip h] at t
  have s := (continuous_rad.tendsto _).comp hz.snd_nhds
  have r := (continuous_rad.tendsto _).comp t.snd_nhds
  rw [c.unit] at s r
  have m : Tendsto (fun i => mult (ref i) 0 (z i) P) l (𝓝 1) :=
    div_one (1 : ℝ) ▸ s.div r one_ne_zero
  exact inv_one (G := ℝ) ▸ m.inv₀ one_ne_zero

private def mark (D : Pin.Device) (P : ℝ) (g : Met) (k : ℝ) :=
  (D.shot g P k).1.1

private def Flight (D : Pin.Device) (P : ℝ) (g : Met) (e : Phase) : Prop :=
  ∀ k ∈ Ico 1 (ratio P g e), Pilot P g (mark D P g k)

private lemma flights [Lor.PathTheory] (p : 0 < P) (h : D.Centered g P cage e)
    (f : Drift l ref g) (hz : Tendsto z l (𝓝 e))
    (hb : ∀ᶠ i in l, D.Bridge (ref i) P annulus (z i)) :
    ∀ᶠ i in l, Flight D P (ref i) (z i) := by
  unfold Flight
  refine ev_all_ultra fun u hu k => Ultrafilter.eventually_imp.mpr fun hk => ?_
  have t : Tendsto k u (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((ratio_limit p h f hz).mono_left hu) (hk.mono fun _ h => h.1)
      (hk.mono fun _ h => h.2.le)
  have hb' := hk.and (hb.filter_mono hu)
  exact shot_pilots p h (f.mono hu) t
    (hb'.mono fun _ ⟨hk, h⟩ => h.armed _ ⟨hk.1, hk.2.le⟩)
    (hb'.mono fun _ ⟨hk, h⟩ => h.pos _ hk)

private lemma disembark [BeaconAPI] (hs : Setup g rim stop) (h : D.Bridge g P annulus e)
    (hf : Flight D P g e) {y : V 3} (hy : Hand P g e.1 y) :
    ∃ w : ℝ → V 3, ContinuousOn w (Icc 0 1) ∧ w 0 = mark D P g 1 ∧
      (∀ r ∈ Icc (0 : ℝ) 1, Pilot P g (w r)) ∧ Hand P g (w 1) y := by
  have gt := ratio_gt h
  have hc : ContinuousOn (mark D P g) (Icc 1 (ratio P g e)) := h.cont.fst.fst
  have t : Tendsto (mark D P g) (𝓝[<] (ratio P g e)) (𝓝 e.1) := by
    have last : mark D P g (ratio P g e) = e.1 := by rw [mark, ratio, h.last]
    rw [← last]
    exact (hc _ (right_mem_Icc.mpr gt.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT gt)
  obtain ⟨k, hk, hk'⟩ := ((hy.vary hs t tendsto_const_nhds).and (Ico_mem_nhdsLT gt)).exists
  let j (r : ℝ) := 1 + r * (k - 1)
  have m {r} (hr : r ∈ Icc (0 : ℝ) 1) : j r ∈ Ico 1 (ratio P g e) := by
    have a := sub_nonneg.mpr hk'.1
    exact ⟨le_add_of_nonneg_right (mul_nonneg hr.1 a),
      lt_of_le_of_lt (by dsimp only [j]; rarith [mul_le_of_le_one_left a hr.2]) hk'.2⟩
  refine ⟨mark D P g ∘ j, ?_, by simp [j], fun _ hr => hf _ (m hr), ?_⟩
  · exact hc.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun _ hr => Ico_subset_Icc_self (m hr)
  · have yk := hk (hf k hk').mem hy.right
    simpa only [Function.comp_apply, j, one_mul, add_sub_cancel] using yk

private lemma onset {G : ℝ → Met} {r : ℝ}
    (h : D.Centered (G 0) P cage e)
    (hd : HasDerivAt (fun t => D.read (G t) P) r 0)
    (hp : 0 < r) (hs : DifferentiableAt ℝ (fun t => D.state (G t) P) 0)
    (ha : ∀ᶠ t in 𝓝[>] 0, D.Armed (G t) P 1 cage) :
    VoiceNear P G (fun t => (D.state (G t) P).1) e where
  slope := by
    have ht := (deriv_fst hs.hasDerivAt).tendsto_slope_zero_right
    simp only [zero_add, h.state_eq] at ht
    exact ⟨_, ht⟩
  trial := by
    have ht := hd.tendsto_slope_zero_right
    simp only [zero_add, h.read_zero, sub_zero, smul_eq_mul] at ht
    refine ⟨_, r • (-D.dir), ?_, h.state_eq ▸ hs.continuousAt.continuousWithinAt, .rfl, ?_⟩
    · rw [dotProduct_smul]
      exact mul_pos hp (dir_good h)
    apply (ht.smul tendsto_const_nhds).congr'
    filter_upwards [ha] with t ha
    change _ = t⁻¹ • ((D.shot (G t) P 1).1.1 - leg _ (D.shot _ P 1).1 P)
    rw [error ha, mul_smul]
    rfl

theorem make_song [BeaconAPI] [Lor.PathTheory] : SongAPI where
  sing {P G D e _ f} p h hd hp hs hg hb hz := by
    have ha : ∀ᶠ t in 𝓝[>] 0, D.Armed (G t) P 1 cage :=
      hb.mono fun t h => h.armed _ (left_mem_Icc.mpr (ratio_gt h).le)
    refine ⟨onset h hd hp hs ha, ?_⟩
    have hd : ∀ᶠ t in 𝓝 0, Drift (𝓝 t) G (G t) := by
      filter_upwards [hg, eventually_eventually_nhds.mpr hg] with t ht ht'
      exact ⟨fun _ h => ht.1 _ (interior_subset h),
        ht'.mono fun _ g _ h => g.2.1.regular _ (interior_subset h)⟩
    have hf := flights p h (hd.self_of_nhds.mono nhdsWithin_le_nhds) hz hb
    filter_upwards [eventually_eventually_nhdsWithin.mpr ha, hb, hf,
      eventually_nhdsWithin_of_eventually_nhds (hg.and hd), self_mem_nhdsWithin]
      with t ht b fl g pos
    rw [isOpen_Ioi.nhdsWithin_eq pos] at ht
    have hs := g.1.2.1
    refine ⟨(shot_limit g.2 tendsto_const_nhds ht.self_of_nhds ht).fst_nhds.fst_nhds,
      fl 1 (left_mem_Ico.mpr (ratio_gt b)), ?_⟩
    have pin : Pin.Setup (G t) P annulus :=
      ⟨p, g.1.2.2, isCompact_annulus, hs.regular⟩
    exact (buoy_split pin b.split).mono fun _ h => ⟨h.1, disembark hs b fl h.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Beacon.Relay.make_song

end Relay

/-! ## Guiding through a detuned rollout

For a path with a pilot at each positive parameter and a trial shot near
zero. The trajectory crosses a tangent splice, lingers on a slightly detuned
plateau, then advances slowly. Errors initially are only of order of the
detuning itself! We recover from this by large (but fixed in detuning units)
positive center steps, then small negative steps before locking on; thus we
don't need intersection with a limiting null path or advance at the first
splice seam in a prescribed region.

We code in annulus coordinates with only schedule and comparison hypotheses;
these are used by the seam test argument later as well.
-/

namespace Tracking

open Geometry World _root_.Set _root_.Filter Bichar Relay
open scoped Topology _root_.ContDiff FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

class Concert where
  P : ℝ
  song : ℝ → Met
  y : ℝ → V 3
  setup (u) : Setup (song u) rim stop
  smooth (u) : TendsCOn 2 (𝓝 u) song (song u) cage
  voice {u} : 0 < u → VoiceAt P (song u) y u

  e : Phase
  circuit : Circuit P (song 0) e
  center : ∃ v : Phase,
    0 < e.2 ⬝ᵥ v.1 ∧ response P (song 0) e v = v.1
  onset : VoiceNear P song y e

  deck : ℕ → Met
  δ : ℕ → ℝ
  s : ℕ → ℤ → ℝ
  δpos (j) : 0 < δ j
  small : Tendsto δ atTop (𝓝 0)
  hold (n) : ∀ᶠ j in atTop, s j n = δ j
  range (j n) : s j n ∈ Icc (δ j) 1
  slow (j n) : s j (n+1) - s j n ∈ Icc 0 (δ j ^ 2)
  /-- Center the deck at epoch n. Its metric error compared to the scheduled
  station is O(δ) near detuning, o(δ) there at growing epochs;
  farther along the song only unscaled convergence is needed. -/
  error {ι : Type} {l : Filter ι} (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) :
    Tendsto j l atTop →
    (Tendsto (fun i => r i * δ (j i)) l (𝓝 0) ∨
      Tendsto n l atTop ∧ r = (δ ∘ j)⁻¹) →
    (Tendsto (fun i => s (j i) (n i)) l (𝓝 0) ∨ r = 1) →
    TendsCOn 2 l (fun i => r i •
      (shift (n i * P) (deck (j i)) - song (s (j i) (n i)))) 0 cage

variable [Concert]
open Concert

def epoch (j : ℕ) (n : ℤ) := shift (n * P) (deck j)

variable {ι : Type} {l : Filter ι} {u : ι → ℝ} {t : ℝ} {j : ι → ℕ} {n : ι → ℤ}

lemma song_lim (ht : Tendsto u l (𝓝 t)) : TendsCOn 2 l (song ∘ u) (song t) cage :=
  fun p hp => (smooth t p hp).reindex ht

lemma drift (ht : Tendsto u l (𝓝 t)) : Drift l (song ∘ u) (song t) :=
  ⟨fun p hp => song_lim ht p (interior_subset hp), .of_forall fun i p hp =>
    (setup (u i)).regular p (interior_subset hp)⟩

lemma epoch_lim (hj : Tendsto j l atTop) (hs : Tendsto (fun i => s (j i) (n i)) l (𝓝 t)) :
    TendsCOn 2 l (fun i => epoch (j i) (n i)) (song t) cage := by
  have o : Tendsto (fun i => 1 * δ (j i)) l (𝓝 0) := by
    simp only [one_mul]; exact small.comp hj
  have h := error j n (fun _ => 1) hj (.inl o) (.inr rfl)
  have he := h.add (song_lim hs)
  simp only [one_smul, Pi.sub_apply, Pi.zero_apply, Function.comp_apply, sub_add_cancel,
    zero_add] at he
  exact he

private lemma close (hj : Tendsto j l atTop)
    (hs : (fun i => s (j i) (n i)) =ᶠ[l] u) (ht : Tendsto u l (𝓝 0))
    {d : ι → ℝ}
    (scale : Tendsto (fun i => (d i)⁻¹ * δ (j i)) l (𝓝 0) ∨
      Tendsto n l atTop ∧ d = δ ∘ j) :
    Near l (fun i => epoch (j i) (n i)) (song ∘ u) (song 0) d where
  tends p hp := (epoch_lim hj (ht.congr' hs.symm) p (interior_subset hp)).of_le (by decide)
  err p hp := by
    have h := error j n d⁻¹ hj (scale.imp_right fun h => ⟨h.1, congrArg Inv.inv h.2⟩)
      (.inl (ht.congr' hs.symm))
    refine (h p (interior_subset hp)).tendsto.congr' ?_
    filter_upwards [tendsto_fst.eventually hs] with z hz
    simp only [Pi.smul_apply, Pi.inv_apply, Pi.sub_apply, hz, Function.comp_apply, epoch]

lemma s_pos (j n) : 0 < s j n := (δpos j).trans_le (Concert.range j n).1

private lemma close_late (hj : Tendsto j l atTop) (hn : Tendsto n l atTop)
    (hs : Tendsto (fun i => s (j i) (n i)) l (𝓝 0)) :
    Near l (fun i => epoch (j i) (n i)) (fun i => song (s (j i) (n i))) (song 0)
      (fun i => s (j i) (n i)) := by
  have h := close hj .rfl hs (.inr ⟨hn, rfl⟩)
  refine ⟨h.tends, fun p hp => ?_⟩
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp (h.err p hp))
  refine .of_forall fun z => ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (s_pos _ _)).le,
    Function.comp_apply, Real.norm_of_nonneg (inv_pos.mpr (δpos _)).le]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (δpos _) (Concert.range _ _).1) (norm_nonneg _)

/-- A center step small enough for the favorable detuning. -/
class Chord where
  z : ℝ → Phase
  w : V 3
  trial : Tendsto z (𝓝[>] 0) (𝓝 e)
  trial_y : (fun t => (z t).1) =ᶠ[𝓝[>] 0] y
  gain_limit : Tendsto (fun t => t⁻¹ • (y t - leg (song t) (z t) P)) (𝓝[>] 0) (𝓝 w)
  gain : 0 < e.2 ⬝ᵥ w
  v : Phase
  same : response P (song 0) e v = v.1
  forward : 0 < e.2 ⬝ᵥ v.1
  back : 0 < e.2 ⬝ᵥ (w - v.1)

lemma chord : Nonempty Chord := by
  obtain ⟨z, w, h, hz, he, hd⟩ := onset.trial
  obtain ⟨v, hv, hc⟩ := Concert.center
  obtain ⟨r, hr, hlt⟩ := exists_between (div_pos h hv)
  refine ⟨⟨z, w, hz, he, hd, h, r • v, ?_, ?_, ?_⟩⟩
  · rw [map_smul, hc]
    rfl
  · rw [Prod.smul_fst, dotProduct_smul]
    exact mul_pos hr hv
  · rw [dotProduct_sub, Prod.smul_fst, dotProduct_smul]
    exact sub_pos.mpr ((lt_div_iff₀ hv).mp hlt)

/-! ### The slow march -/

lemma limit_hand {u : Ultrafilter ι} {a b : ι → ℝ} (ht : 0 < t)
    (ha : Tendsto a u (𝓝 t)) (hb : Tendsto b u (𝓝 t)) (hle : ∀ i, a i ≤ b i) :
    ∃ x z, Tendsto (y ∘ a) u (𝓝 x) ∧ Tendsto (y ∘ b) u (𝓝 z) ∧
      Hand P (song t) x z := by
  obtain ⟨x, L, p, h⟩ := (voice ht).left
  have R := (continuousWithinAt_Ioi_iff_Ici.mp (voice ht).right).tendsto
  have split (c : ι → ℝ) : (∀ᶠ i in u, c i < t) ∨ ∀ᶠ i in u, t ≤ c i :=
    Ultrafilter.eventually_or.mp (.of_forall fun _ => lt_or_ge ..)
  rcases split a with lo | hi
  · have ax := L.comp (tendsto_nhdsWithin_iff.mpr ⟨ha, lo⟩)
    rcases split b with lo' | hi
    · exact ⟨x, x, ax, L.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, lo'⟩), p.hand⟩
    · exact ⟨_, _, ax, R.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, hi⟩), h⟩
  · exact ⟨_, _, R.comp (tendsto_nhdsWithin_iff.mpr ⟨ha, hi⟩),
      R.comp (tendsto_nhdsWithin_iff.mpr ⟨hb, hi.mono fun i h => h.trans (hle i)⟩),
      (voice ht).pilot.hand⟩

lemma small_pos : Tendsto δ atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨small, .of_forall δpos⟩

private lemma ratio_next (hj : Tendsto j l atTop) :
    Tendsto (fun i => (s (j i) (n i))⁻¹ * s (j i) (n i+1)) l (𝓝 1) := by
  have upper : Tendsto (fun i => 1 + δ (j i)) l (𝓝 1) :=
    by simpa only [add_zero, Function.comp_apply] using (small.comp hj).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper ?_ ?_
  · intro i
    rw [le_inv_mul_iff₀ (s_pos _ _), mul_one]
    exact sub_nonneg.mp (slow _ _).1
  · intro i
    rw [inv_mul_le_iff₀ (s_pos _ _)]
    rarith [(slow (j i) (n i)).2, mul_le_mul_of_nonneg_right
      (Concert.range (j i) (n i)).1 (δpos (j i)).le]

open Chord

private lemma margin [Chord] {a b : ι → ℝ}
    (ha : Tendsto a l (𝓝[>] 0)) (hb : Tendsto b l (𝓝[>] 0))
    (hr : Tendsto (fun i => (a i)⁻¹ * b i) l (𝓝 1)) :
    Tendsto (fun i => (a i)⁻¹ • (y (b i) - leg (song (a i)) (z (a i)) P)) l (𝓝 w) := by
  obtain ⟨v, hv⟩ := onset.slope
  have h := ((hr.smul (hv.comp hb)).sub (hv.comp ha)).add (gain_limit.comp ha)
  rw [one_smul, sub_self, zero_add] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually self_mem_nhdsWithin] with i (hi : 0 < b i)
  simp only [Function.comp_apply, mul_smul, smul_inv_smul₀ hi.ne', ← smul_sub, ← smul_add,
    sub_sub_sub_cancel_right, sub_add_sub_cancel]

def March (j : ℕ) (n : ℤ) : Prop :=
  Hand P (epoch j n) (y (s j n)) (y (s j (n+1)))

private lemma march_on [BeaconAPI] [Lor.PathTheory]
    {u : Ultrafilter ι} (hj : Tendsto j u atTop) (hn : Tendsto n u atTop) :
    ∀ᶠ i in u, March (j i) (n i) := by
  let a i := s (j i) (n i)
  let b i := s (j i) (n i + 1)
  have hr := ratio_next (n := n) hj
  have ea : ∀ᶠ i in u, a i ∈ Icc 0 1 :=
    .of_forall fun _ => ⟨(s_pos _ _).le, (Concert.range _ _).2⟩
  obtain ⟨t, m, ha⟩ := compact_lim isCompact_Icc ea
  have hb : Tendsto b u (𝓝 t) := by
    have h := ha.mul hr
    rw [mul_one] at h
    exact h.congr fun _ => mul_inv_cancel_left₀ (s_pos _ _).ne' _
  rcases lt_or_eq_of_le m.1 with ht | rfl
  · obtain ⟨_, _, ax, bx, h⟩ := limit_hand ht ha hb (fun _ => sub_nonneg.mp (slow _ _).1)
    have step := h.transfer (setup _) tendsto_const_nhds
      (epoch_lim hj ha).tendstoLocallyUniformlyOn ax bx
    exact step.mono fun _ h => h (voice (s_pos _ _)).pilot.mem (voice (s_pos _ _)).pilot.mem
  · obtain ⟨ch⟩ := chord
    have a' : Tendsto a u (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha, .of_forall fun _ => s_pos _ _⟩
    have b' : Tendsto b u (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hb, .of_forall fun _ => s_pos _ _⟩
    have step := strike Concert.circuit (drift ha) (close_late hj hn ha)
      (Chord.trial.comp a') a' (margin a' b' hr) gain
    filter_upwards [step, a'.eventually trial_y] with i h hi
    change (z (a i)).1 = y (a i) at hi
    rwa [Function.comp_apply, hi] at h

lemma slow_march [BeaconAPI] [Lor.PathTheory] :
    ∀ᶠ i in atTop ×ˢ atTop, March i.1 i.2 :=
  ev_ultra fun _ hu => march_on (tendsto_fst.mono_left hu) (tendsto_snd.mono_left hu)

/-! ### On the plateau

It won't suffice just to know there's enough time for sending finite signals.
We have to intercept the guide, not only reach some downstream region.
-/

section

variable [Chord]

def spot (j : ℕ) (q : Phase) := y (δ j) + δ j • q.1

def landmark (j k : ℕ) := spot j ((k : ℝ) • v)

def aim (j : ℕ) (q : Phase) := z (δ j) + δ j • q

def landing (j : ℕ) (q : Phase) := leg (song (δ j)) (aim j q) P

private lemma hit : ∀ᶠ j in atTop, ∀ q, (aim j q).1 = spot j q :=
  (small_pos.eventually trial_y).mono fun j h q => by
    rw [aim, Prod.fst_add, spot, ← h]
    rfl

variable {q : ℕ → Phase} {u : Phase}

private lemma aiming (hq : Tendsto q atTop (𝓝 u)) :
    Tendsto (fun j => aim j (q j)) atTop (𝓝 e) :=
  tendsto_add_vanish (Chord.trial.comp small_pos) small_pos hq

private lemma away (hq : Tendsto q atTop (𝓝 u)) (r : Phase) :
    Tendsto (fun j => (δ j)⁻¹ • (spot j r - landing j (q j))) atTop
      (𝓝 (w + r.1 - response P (song 0) e u)) :=
  (drift small).offset Concert.circuit (Chord.trial.comp small_pos) small_pos
    (gain_limit.comp small_pos) hq tendsto_const_nhds

omit [Concert] [Chord] in
private lemma nested {ι κ α : Type} {l : Filter ι} {m : Filter κ} {X : Filter α}
    {f : ι × κ → α} (h : ∀ i, Tendsto (fun j => f (i, j)) m X) :
    Tendsto f (l.curry m) X :=
  fun _ hs => show ∀ᶠ i in l, ∀ᶠ j in m, f (i, j) ∈ _ from .of_forall fun i => h i hs

/-- Startup and positive steps. n is fixed, so the rollout error in units δ
may be order one. k grows to dominate; we aim on the larger scale kδ.
The order of limits here means *fix* a sufficiently large k, *then*
decrease the detuning. -/
lemma positive [Lor.PathTheory] (n : ℤ) (hq : Tendsto q atTop (𝓝 u)) :
    ∃ k : ℕ, ∀ᶠ j in atTop, Hand P (epoch j n) (spot j (q j)) (landmark j k) := by
  let l := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have hj : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  have hk : Tendsto (fun i => (i.1 : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_fst.mono_left curry_le_prod)
  have pos := hk.eventually (eventually_gt_atTop 0)
  let d (i : ℕ × ℕ) : ℝ := i.1 * δ i.2
  have hd : Tendsto d l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nested fun k => ?_,
      pos.mono fun i h => mul_pos h (δpos i.2)⟩
    exact mul_zero (k : ℝ) ▸ small.const_mul _
  have tiny : Tendsto (fun i => (d i)⁻¹ * δ i.2) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hk).congr fun i => by
      dsimp only [d]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ (δpos i.2).ne', mul_one]
      rfl
  have hd' := small.comp hj
  have near := close (n := fun _ => n) hj (hj.eventually (hold n)) hd' (.inl tiny)
  have err : Tendsto (fun i => (d i)⁻¹ • (landmark i.2 i.1 - landing i.2 (q i.2))) l
      (𝓝 v.1) := by
    have h := (tiny.smul ((away hq 0).comp hj)).add_const v.1
    rw [zero_smul, zero_add] at h
    apply h.congr'
    filter_upwards [hd.eventually self_mem_nhdsWithin] with i (hi : 0 < d i)
    have e : landmark i.2 i.1 = spot i.2 0 + d i • v.1 := by
      simp only [landmark, spot, Prod.smul_fst, Prod.fst_zero, smul_zero, add_zero, d]
      rw [mul_comm, mul_smul]
    rw [Function.comp_apply, mul_smul, smul_inv_smul₀ (δpos i.2).ne', e,
      add_sub_right_comm, smul_add, inv_smul_smul₀ hi.ne']
  have h := strike Concert.circuit (drift hd') near ((aiming hq).comp hj) hd err forward
  apply Eventually.exists (f := atTop)
  show ∀ᶠ i in l, Hand P (epoch i.2 n) (spot i.2 (q i.2)) (landmark i.2 i.1)
  filter_upwards [h, hj.eventually hit] with i hi he
  rw [← he]
  exact hi

/-- Late negative steps. Use the invariant first-order displacement on
the center mode, and the o(δ) rollout error. Here again the order of
limits matters: for a fixed sufficiently late n and arbitrary *fixed* k,
one can recover from step k+1 down to k on the plateau. -/
lemma negative [Lor.PathTheory] :
    ∀ᶠ n in atTop, ∀ k : ℕ, ∀ᶠ j in atTop,
      Hand P (epoch j n) (landmark j (k+1)) (landmark j k) := by
  refine ev_all fun k => ?_
  let l := (atTop : Filter ℤ).curry (atTop : Filter ℕ)
  let q n : Phase := ((k n + 1 : ℕ) : ℝ) • v
  have hj : Tendsto Prod.snd l atTop := tendsto_snd.mono_left curry_le_prod
  have hn : Tendsto Prod.fst l atTop := tendsto_fst.mono_left curry_le_prod
  have hs : ∀ᶠ i in l, s i.2 i.1 = δ i.2 :=
    show ∀ᶠ n in atTop, ∀ᶠ j in atTop, s j n = δ j from .of_forall hold
  have near := close hj hs (small.comp hj) (.inr ⟨hn, rfl⟩)
  have hz : Tendsto (fun i => aim i.2 (q i.1)) l (𝓝 e) :=
    nested fun _ => aiming tendsto_const_nhds
  have err : Tendsto (fun i => (δ i.2)⁻¹ •
      (landmark i.2 (k i.1) - landing i.2 (q i.1))) l (𝓝 (w - v.1)) := by
    refine nested fun n => ?_
    have h := away (tendsto_const_nhds (x := q n)) ((k n : ℝ) • v)
    have eq : response P (song 0) e (q n) = (k n : ℝ) • v.1 + v.1 := by
      dsimp only [q]
      rw [map_smul, same, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [Prod.smul_fst, eq, ← sub_sub, add_sub_cancel_right] at h
    exact h
  have h := strike Concert.circuit (drift (small.comp hj)) near hz (small_pos.comp hj)
    err back
  show ∀ᶠ i in l, Hand P (epoch i.2 i.1) (spot i.2 (q i.1)) (landmark i.2 (k i.1))
  filter_upwards [h, hj.eventually hit] with i hi he
  rw [← he]
  exact hi

end

def Lit (j : ℕ) (n : ℤ) (x : V 3) : Prop :=
  (Lor.ofSlice (deck j)).Chron cage (tx 0 e.1) (tx (n*P) x)

variable [Lor.PathTheory]

lemma Lit.next {j n} {x z : V 3}
    (h : Lit j n x) (s : Hand P (epoch j n) x z) : Lit j (n+1) z := by
  have r := unshift s
  rw [Lit, Int.cast_add, Int.cast_one, add_mul, one_mul, add_comm]
  exact Lor.Chron.trans h r

section
variable [Chord]

def Hit (n : ℤ) (k : ℕ) : Prop := ∀ᶠ j in atTop, Lit j n (landmark j k)

private lemma startup : ∃ k, Hit 1 k := by
  let q j : Phase := (-((δ j)⁻¹ • (y (δ j) - e.1)), 0)
  have sq (j) : spot j (q j) = e.1 := by
    simp only [spot, q, smul_neg, smul_inv_smul₀ (δpos j).ne']
    abel
  obtain ⟨u, hu⟩ := onset.slope
  have hq : Tendsto q atTop (𝓝 (-u, 0)) :=
    ((hu.comp small_pos).neg).prodMk_nhds tendsto_const_nhds
  obtain ⟨k, h⟩ := positive 0 hq
  refine ⟨k, h.mono fun j hj => ?_⟩
  have r := unshift hj
  rw [Int.cast_zero, zero_mul, add_zero, sq] at r
  rw [Lit, Int.cast_one, one_mul]
  exact r

private lemma advance (n : ℤ) (hn : 1 ≤ n) : ∃ k, Hit n k := by
  induction n, hn using Int.leInduction with
  | base => exact startup
  | succ n _ ih =>
    obtain ⟨k, h⟩ := ih
    obtain ⟨k', s⟩ := positive n (tendsto_const_nhds (x := (k : ℝ) • v))
    exact ⟨k', h.mp (s.mono fun _ r lit => lit.next r)⟩

private lemma recover (M : ℤ) : ∃ n ≥ M, Hit n 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((eventually_ge_atTop M).and (eventually_ge_atTop 1)).and negative)
  have ret (k n) (hn : N ≤ n) (hit : Hit n k) : ∃ n ≥ M, Hit n 0 := by
    induction k generalizing n with
    | zero => exact ⟨n, (hN n hn).1.1, hit⟩
    | succ k ih =>
      apply ih (n+1) (hn.trans (le_add_of_nonneg_right zero_le_one))
      exact hit.mp (((hN n hn).2 k).mono fun _ r lit => lit.next r)
  obtain ⟨k, h⟩ := advance N (hN N le_rfl).1.2
  exact ret k N le_rfl h

end

/-- Lock onto the guide at some fixed late epoch, and thereafter reach it at
every epoch. -/
lemma fills [BeaconAPI] : ∃ N : ℤ, ∀ᶠ j in atTop, ∀ n ≥ N, Lit j n (y (s j n)) := by
  obtain ⟨ch⟩ := chord
  obtain ⟨_, hs, _, hb, step⟩ := eventually_prod_iff.mp slow_march
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  obtain ⟨N, hn, h⟩ := recover M
  refine ⟨N, ?_⟩
  filter_upwards [hs, h, hold N] with j hj lit he n hle
  induction n, hle using Int.leInduction with
  | base =>
    simp only [landmark, spot, Nat.cast_zero, zero_smul, Prod.fst_zero, smul_zero, add_zero] at lit
    rw [he]
    exact lit
  | succ n h ih => exact ih.next (step hj (hM n (hn.trans h)))

end Tracking
end

/-! ## Timed signals in both directions

Tools for E-annulus tests. Writing times and positions separately keeps
seam arguments simple. Include the compactness principle for "histories"
from earlier times.
-/

namespace Radio

open Relay (tendsto_tx)
open Bichar Geometry World _root_.Set _root_.Filter
open scoped Topology FastInstances Matrix.Norms.Elementwise FastInstances.Elementwise

abbrev hall := shell rim stop
abbrev Venue (g : Met) := Setup g rim stop

/-- Propagation and timelike reach. -/
abbrev J (g : Met) (s : ℝ) (x : V 3) (t : ℝ) (y : V 3) :=
  (Lor.ofSlice g).Causal hall (tx s x) (tx t y)

abbrev I (g : Met) (s : ℝ) (x : V 3) (t : ℝ) (y : V 3) :=
  (Lor.ofSlice g).Chron hall (tx s x) (tx t y)

variable {g : Met} {s t a : ℝ} {x y : V 3}

lemma at_tx : tx s x ∈ hall ↔ x ∈ annulus := by
  change sp _ ∈ annulus ↔ _
  rw [sp_tx]

lemma J.left (h : J g s x t y) : x ∈ annulus := at_tx.mp h.left_mem
lemma J.right (h : J g s x t y) : y ∈ annulus := at_tx.mp h.right_mem

lemma I.cause [Lor.PathTheory] (h : I g s x t y) (b : Venue g) : J g s x t y :=
  h.causal' (fun _ h => (b.regular _ h).sliced.good)

lemma Venue.push [TubeAPI] (b : Venue g) : (Lor.ofSlice g).PushUp hall :=
  by rw [hall, ← tube_univ]; exact b.pushUp ordConnected_univ

lemma J.cut (h : J g s x t y) (hl : s ≤ a) (hr : a ≤ t) :
    ∃ z, J g s x a z ∧ J g a z t y := by
  obtain ⟨p, hp, m, l, r⟩ := h
  have c : ContinuousOn (fun u => p u 0) (Icc 0 1) :=
    (continuous_apply _).comp_continuousOn hp.continuousOn
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc zero_le_one c
    (show a ∈ Icc _ _ by rw [l, r, tx_zero, tx_zero]; exact ⟨hl, hr⟩)
  refine ⟨sp (p u), ?_⟩
  unfold J
  rw [← he, tx_sp, ← l, ← r]
  exact ⟨hp.causal_of_le m hu.1 (Icc_subset_Icc le_rfl hu.2),
    hp.causal_of_le m hu.2 (Icc_subset_Icc hu.1 le_rfl)⟩

lemma I.cut [Lor.PathTheory] (h : I g s x t y) (hl : s < a) (hr : a < t) :
    ∃ z, I g s x a z ∧ I g a z t y := by
  obtain ⟨p, hp, m, l, r⟩ := h
  have c : ContinuousOn (fun u => p u 0) (Icc 0 1) :=
    (continuous_apply _).comp_continuousOn hp.continuousOn
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo zero_le_one c
    (show a ∈ Ioo _ _ by rw [l, r, tx_zero, tx_zero]; exact ⟨hl, hr⟩)
  refine ⟨sp (p u), ?_⟩
  unfold I
  rw [← he, tx_sp, ← l, ← r]
  exact ⟨hp.chron_of_lt m hu.1 (Icc_subset_Icc le_rfl hu.2.le),
    hp.chron_of_lt m hu.2 (Icc_subset_Icc hu.1.le le_rfl)⟩

lemma shifted (a : ℝ) (p : V 4) : p ∈ hall ↔ p + tx a 0 ∈ hall := by
  change sp p ∈ annulus ↔ sp _ ∈ annulus
  rw [sp_add, sp_tx, add_zero]

lemma J.shifted_iff [Lor.PathTheory] :
    J (shift a g) s x t y ↔ J g (s+a) x (t+a) y := by
  rw [J, J, Lor.causal_shift_iff (shifted a), tx_shift, tx_shift]

lemma I.shifted_iff [Lor.PathTheory] :
    I (shift a g) s x t y ↔ I g (s+a) x (t+a) y := by
  rw [I, I, Lor.chron_shift_iff (shifted a), tx_shift, tx_shift]

lemma Venue.shifted [TubeAPI] (b : Venue g) (a : ℝ) : Venue (shift a g) :=
  b.shift (fun _ _ => trivial)

/-- Setup and local convergence on the hall. -/
structure Echo {ι : Type} (l : Filter ι) (G : ι → Met) (g : Met) : Prop where
  venue : Venue g
  eventually_venue : ∀ᶠ i in l, Venue (G i)
  lim : TendstoLocallyUniformlyOn G g l hall

variable {ι : Type} {l : Filter ι} {G : ι → Met}
  {S T : ι → ℝ} {X Y : ι → V 3}

lemma Venue.echo (b : Venue g) (l : Filter ι) : Echo l (fun _ => g) g :=
  ⟨b, .of_forall fun _ => b,
    fun _ hu _ _ => ⟨_, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩⟩

lemma Echo.close [TubeAPI] [l.NeBot] (e : Echo l G g)
    (hs : Tendsto S l (𝓝 s)) (hx : Tendsto X l (𝓝 x))
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y))
    (h : ∀ᶠ i in l, J (G i) (S i) (X i) (T i) (Y i)) :
    J g s x t y := by
  rw [J, hall, ← tube_univ]
  exact e.venue.causal_limit isClosed_univ (by rw [tube_univ]; exact e.lim)
    e.eventually_venue (by rw [tube_univ]; exact h) (tendsto_tx hs hx) (tendsto_tx ht hy)

lemma I.persist [TubeAPI] (h : I g s x t y) (e : Echo l G g)
    (hs : Tendsto S l (𝓝 s)) (hx : Tendsto X l (𝓝 x))
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y))
    (m : ∀ᶠ i in l, X i ∈ annulus) (n : ∀ᶠ i in l, Y i ∈ annulus) :
    ∀ᶠ i in l, I (G i) (S i) (X i) (T i) (Y i) := by
  have r := e.venue.chron_limit ordConnected_univ (G := G) (by rw [tube_univ]; exact e.lim)
    (by rw [tube_univ]; exact h) (tendsto_tx hs hx) (tendsto_tx ht hy)
  rw [tube_univ] at r
  filter_upwards [m, n, r] with _ m n h using h (at_tx.mpr m) (at_tx.mpr n)

/-- Target admits some causal arrival from time s. -/
def History (g : Met) (s t : ℝ) (y : V 3) := ∃ x, J g s x t y

lemma choose_eventually {α : Type} [Nonempty α] {p : ι → α → Prop}
    (h : ∀ᶠ i in l, ∃ x, p i x) : ∃ X : ι → α, ∀ᶠ i in l, p i (X i) :=
  ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma Echo.history [TubeAPI] {u : Ultrafilter ι} (e : Echo u G g)
    (hs : Tendsto S u (𝓝 s)) (ht : Tendsto T u (𝓝 t)) (hy : Tendsto Y u (𝓝 y))
    (h : ∀ᶠ i in u, History (G i) (S i) (T i) (Y i)) :
    History g s t y := by
  obtain ⟨X, h⟩ := choose_eventually h
  obtain ⟨x, _, hx⟩ := compact_lim isCompact_annulus (h.mono fun _ h => h.left)
  exact ⟨x, e.close hs hx ht hy h⟩

lemma History.shorten (h : History g s t y) (hl : s ≤ a) (hr : a ≤ t) : History g a t y :=
  let ⟨_, j⟩ := h
  let ⟨_, _, r⟩ := j.cut hl hr
  ⟨_, r⟩

lemma History.shifted_iff [Lor.PathTheory] :
    History (shift a g) s t y ↔ History g (s+a) (t+a) y :=
  exists_congr fun _ => J.shifted_iff

/-! ### At an anchor with clearance -/

def mark (r : ℝ → V 3 → ℝ) (t : ℝ) (x : V 3) := rad x - r t (angle x)
def moving (r : ℝ → V 3 → ℝ) (p : V 4) := mark r (p 0) (sp p)

structure Station (g : Met) (r : ℝ → V 3 → ℝ) (z : V 3) : Prop where
  venue : Venue g
  inner (t : ℝ) {x} : rad x = 1 → r t x ∈ Ioo rim stop
  clear : Clearance g (moving r) z

namespace Station

variable {r : ℝ → V 3 → ℝ} {z : V 3} {ε : ℝ}

lemma early (c : Station g r z) (t : ℝ) (hp : 0 < ε) :
    ∃ a < t, ∀ y, History g a t y → -ε < mark r t y := by
  obtain ⟨d, hd, b⟩ := c.clear.bands ε hp
  refine ⟨t-d, sub_lt_self t hd, ?_⟩
  rintro y ⟨_, j⟩
  by_contra! hn
  have block := (b (tx t y) (by rw [sp_tx]; exact j.right)).1
  rw [moving, tx_zero, sp_tx] at block
  have h := block hn _ j
  rw [tx_zero] at h
  rarith [h]

lemma late [Lor.PathTheory] (c : Station g r z) (t : ℝ) (hp : 0 < ε) :
    ∃ a, ∀ s < a, ∀ y ∈ annulus, ε ≤ mark r t y → I g s z t y := by
  obtain ⟨d, _, b⟩ := c.clear.bands ε hp
  refine ⟨t-d, fun _ h y m hle => ?_⟩
  have i := (b (tx t y) (by rwa [sp_tx])).2
  rw [moving, tx_zero, sp_tx] at i
  exact (c.clear.vertical.chron h).trans (i hle)

lemma after [Lor.PathTheory] (c : Station g r z) (hle : s ≤ t)
    (m : y ∈ annulus) (hp : 0 < mark r t y) : History g s t y := by
  obtain ⟨a, h⟩ := c.late t hp
  obtain ⟨u, hlt⟩ := exists_lt (min s a)
  obtain ⟨hu, hua⟩ := lt_min_iff.mp hlt
  have past : History g u t y := ⟨_, (h u hua y m le_rfl).cause c.venue⟩
  exact past.shorten hu.le hle

lemma radial (hx : rad x = 1) (ha : a ∈ Ioo rim stop) :
    (a • x ∈ annulus) ∧ mark r t (a • x) = a - r t x := by
  have hp := rim_pos.trans ha.1
  change rad _ ∈ Icc rim stop ∧ _
  rw [mark, rad_smul, hx, abs_of_pos hp, mul_one, angle_smul hp, angle_eq hx]
  exact ⟨Ioo_subset_Icc_self ha, rfl⟩

lemma histories [Lor.PathTheory] [TubeAPI] (c : Station g r z) (hle : s ≤ t)
    (m : y ∈ annulus) (hn : 0 ≤ mark r t y) : History g s t y := by
  rcases hn.lt_or_eq with h | h
  · exact c.after hle m h
  have e : r t (angle y) = rad y := (sub_eq_zero.mp h.symm).symm
  let l := 𝓝[>] (rad y)
  have v : Tendsto (fun a => a • angle y) l (𝓝 y) := by
    simpa only [id_eq, rad_smul_angle] using
      ((tendsto_id'.mpr nhdsWithin_le_nhds : Tendsto id l (𝓝 (rad y))).smul
        (tendsto_const_nhds (x := angle y)))
  have mem := e ▸ c.inner t (rad_angle y)
  have ev : ∀ᶠ a in l, History g s t (a • angle y) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds mem)] with a ha hr
    obtain ⟨m, eq⟩ := radial (r := r) (t := t) (rad_angle y) hr
    apply c.after hle m
    rw [eq, e]
    exact sub_pos.mpr ha
  exact (c.venue.echo _).history tendsto_const_nhds tendsto_const_nhds
    (v.mono_left (Ultrafilter.of_le l)) (ev.filter_mono (Ultrafilter.of_le l))

lemma negative [Lor.PathTheory] [TubeAPI] (c : Station g r z)
    (j : J g s x t y) (hn : mark r t y < 0) : mark r s x < 0 := by
  obtain ⟨a, ha, h⟩ := c.early t (neg_pos.mpr hn)
  by_contra! hm
  obtain ⟨_, past⟩ := c.histories (min_le_right a s) j.left hm
  have all : History g (min a s) t y := ⟨_, past.trans j⟩
  have bad := h y (all.shorten (min_le_left ..) ha.le)
  rarith [bad]

end Station

open World.Signal

abbrev Pulse (g : Met) (d : ℝ) := Flash g univ d 0.137 0.183

lemma full : Graph.chamber univ = hall := tube_univ

variable {d : ℝ}

lemma Pulse.send (f : Pulse g d) (m : x ∈ annulus) (low : rad x ≤ 0.137)
    (hle : s + d ≤ t) (h : History g (s-d) t y) : I g s x t y := by
  obtain ⟨z, j⟩ := h
  have fn := Flash.send f (p := tx s x) (q := tx t y) (a := tx (s-d) z)
  rw [full, sp_tx, tx_zero, tx_zero, tx_zero] at fn
  exact fn (at_tx.mpr m) low j (sub_add_cancel _ _).le hle

lemma Pulse.deliver (f : Pulse g d) (m : y ∈ annulus) (high : 0.183 ≤ rad y)
    {z} (j : J g s x a z) (hle : s + d ≤ t) (hle' : t + d ≤ a) : I g s x t y := by
  have fn := Flash.deliver f (p := tx s x) (q := tx t y) (b := tx a z)
  rw [full, sp_tx, tx_zero, tx_zero, tx_zero] at fn
  exact fn (at_tx.mpr m) high j hle hle'

/-- Snap off a signal just on the excluded side. -/
lemma Station.pre [TubeAPI] [Lor.PathTheory] {r z} (c : Station g r z)
    (f : Pulse g d) (hd : 0 < d) (m : x ∈ annulus) (low : rad x ≤ 0.137)
    (hle : s + d ≤ t) :
    ∃ y, mark r t y < 0 ∧ I g s x t y := by
  let p := angle x
  have hp : rad p = 1 := rad_angle x
  have point {a} := Station.radial (r := r) (t := t) (a := a) hp
  have mem := c.inner t hp
  obtain ⟨my, ey⟩ := point mem
  have h := c.histories (show s-d ≤ t by rarith [hd, hle]) my (by rw [ey, sub_self])
  have sig := f.send m low hle h
  let l := 𝓝[<] (r t p)
  have ev : ∀ᶠ a in l, a • p ∈ annulus ∧ mark r t (a • p) < 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds mem)]
      with a ha hr
    exact ⟨(point hr).1, (point hr).2.trans_lt (sub_neg.mpr ha)⟩
  have ty : Tendsto (fun a => a • p) l (𝓝 (r t p • p)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).smul tendsto_const_nhds
  have e := sig.persist (c.venue.echo _) tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds ty (.of_forall fun _ => m) (ev.mono fun _ h => h.1)
  obtain ⟨a, ⟨_, ha⟩, hy⟩ := (ev.and e).exists
  exact ⟨_, ha, hy⟩

/-! ### Stable bracket tests from clearance

At a fixed seam; not a global comparison of edge graphs. We need only
continuity at that time.
-/

lemma Echo.reindex {κ : Type} {m : Filter κ} {i : κ → ι} (e : Echo l G g)
    (hi : Tendsto i m l) : Echo m (G ∘ i) g :=
  ⟨e.venue, hi.eventually e.eventually_venue,
    fun _ hu _ hx =>
      let ⟨_, hn, h⟩ := e.lim _ hu _ hx
      ⟨_, hn, hi.eventually h⟩⟩

lemma History.right (h : History g s t y) : y ∈ annulus :=
  let ⟨_, j⟩ := h
  j.right

namespace Station

variable [TubeAPI] {r : ℝ → V 3 → ℝ} {z : V 3} {ε : ℝ}

/-- Exclude pre markers. -/
lemma block (c : Station g r z) (ct : ContinuousOn (mark r t) annulus)
    (e : Echo l G g) (hp : 0 < ε) :
    ∃ a < t, ∀ᶠ i in l, ∀ y, History (G i) a t y → -ε < mark r t y := by
  obtain ⟨a, ha, h⟩ := c.early t hp
  refine ⟨a, ha, ev_all_ultra fun u hu Y => Ultrafilter.eventually_imp.mpr fun hy => ?_⟩
  have m := hy.mono fun _ h => h.right
  obtain ⟨y, my, ty⟩ := compact_lim isCompact_annulus m
  have past := (e.reindex (tendsto_id'.mpr hu)).history tendsto_const_nhds tendsto_const_nhds ty hy
  exact ((ct y my).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ty, m⟩)).eventually
    (lt_mem_nhds (h y past))

variable [Lor.PathTheory]

/-- Reach post markers. The same marker test suffices for a short
interval of arrival times leading up to the seam. -/
lemma pour (c : Station g r z) (ct : ContinuousOn (mark r t) annulus)
    (e : Echo l G g) (hp : 0 < ε) :
    ∃ a, ∀ s < a, ∃ h > 0, ∀ᶠ i in l, ∀ v ∈ Icc (t-h) t,
      ∀ y ∈ annulus, ε ≤ mark r t y → I (G i) s z v y := by
  obtain ⟨a, p⟩ := c.late t hp
  refine ⟨a, fun s hs => ?_⟩
  have main : ∀ᶠ i in 𝓝[>] 0 ×ˢ l, ∀ v ∈ Icc (t-i.1) t,
      ∀ y ∈ annulus, ε ≤ mark r t y → I (G i.2) s z v y := by
    refine ev_all_ultra fun u hu v => Ultrafilter.eventually_imp.mpr fun hv =>
      ev_all fun Y => Ultrafilter.eventually_imp.mpr fun m =>
      Ultrafilter.eventually_imp.mpr fun high => ?_
    obtain ⟨y, my, ty⟩ := compact_lim isCompact_annulus m
    have ip := p s hs y my (ge_of_tendsto ((ct y my).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ty, m⟩)) high)
    have tn := ((tendsto_fst.mono_left hu).mono_right nhdsWithin_le_nhds).const_sub t
    rw [sub_zero] at tn
    have tv := tendsto_of_tendsto_of_tendsto_of_le_of_le' tn tendsto_const_nhds
      (hv.mono fun _ h => h.1) (hv.mono fun _ h => h.2)
    exact ip.persist (e.reindex (tendsto_snd.mono_left hu)) tendsto_const_nhds tendsto_const_nhds
      tv ty (.of_forall fun _ => c.clear.vertical.mem) m
  have pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  exact (pos.and main.curry).exists

def Exit (r : ℝ → V 3 → ℝ) (t m : ℝ) (g : Met) (s : ℝ) (x : V 3) : Prop :=
  ∃ y, mark r t y ≤ -(2*m) ∧ I g s x t y

private lemma hop (c : Station g r z) (ct : ContinuousOn (mark r t) annulus)
    (f : Pulse g d) (hd : 0 < d)
    {u : Ultrafilter ι} (e : Echo u G g) {m : ι → ℝ} (tm : Tendsto m u (𝓝 0))
    (ts : Tendsto S u (𝓝 s)) (hlt : ∀ᶠ i in u, S i < t)
    (mx : ∀ᶠ i in u, X i ∈ annulus) (low : ∀ᶠ i in u, rad (X i) ≤ 0.137) :
    ∀ᶠ i in u, Exit r t (m i) (G i) (S i) (X i) := by
  obtain ⟨x, hx, tx⟩ := compact_lim isCompact_annulus mx
  have hs := le_of_tendsto ts (hlt.mono fun _ h => h.le)
  obtain ⟨p, hp, j⟩ := c.pre f hd hx (le_of_tendsto ((continuous_rad.tendsto x).comp tx) low)
    (show s+d ≤ t+d from add_le_add_left hs _)
  have mp := (j.cause c.venue).right
  have h := j.persist e ts tx tendsto_const_nhds tendsto_const_nhds mx (.of_forall fun _ => mp)
  have cuts : ∀ᶠ i in u, ∃ y, I (G i) (S i) (X i) t y ∧ J (G i) t y (t+d) p := by
    filter_upwards [h, hlt, e.eventually_venue] with i h lt v
    obtain ⟨y, l, r⟩ := h.cut lt (lt_add_of_pos_right _ hd)
    exact ⟨y, l, r.cause v⟩
  obtain ⟨Y, hY⟩ := choose_eventually cuts
  have my := hY.mono fun _ h => h.2.left
  obtain ⟨y, hy, ty⟩ := compact_lim isCompact_annulus my
  have path := e.close tendsto_const_nhds ty tendsto_const_nhds tendsto_const_nhds
    (hY.mono fun _ h => h.2)
  have hn := c.negative path hp
  have tr := (ct y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ty, my⟩)
  have t2 := (tm.const_mul 2).neg
  rw [mul_zero, neg_zero] at t2
  filter_upwards [tr.eventually_lt t2 hn, hY] with i lt h using ⟨_, lt.le, h.1⟩

/-- Reach some pre marker even for arrivals shortly after a low-radius
event. To do so, send a signal to a strict pre event *beyond* the
seam and then split at the seam. -/
lemma skirt (c : Station g r z) (ct : ContinuousOn (mark r t) annulus)
    (f : Pulse g d) (hd : 0 < d) (e : Echo l G g) (a : ℝ) (hp : 0 < ε) :
    ∃ m ∈ Ioo 0 ε, ∀ᶠ i in l, ∀ s ∈ Ico a t, ∀ x ∈ annulus, rad x ≤ 0.137 →
      Exit r t m (G i) s x := by
  have main : ∀ᶠ i in 𝓝[>] 0 ×ˢ l, ∀ s ∈ Ico a t, ∀ x ∈ annulus, rad x ≤ 0.137 →
      Exit r t i.1 (G i.2) s x := by
    refine ev_all_ultra fun u hu S => Ultrafilter.eventually_imp.mpr fun hs =>
      ev_all fun X => Ultrafilter.eventually_imp.mpr fun mx =>
      Ultrafilter.eventually_imp.mpr fun low => ?_
    obtain ⟨_, _, ts⟩ := compact_lim isCompact_Icc (hs.mono fun _ h => Ico_subset_Icc_self h)
    exact c.hop ct f hd (e.reindex (tendsto_snd.mono_left hu))
      ((tendsto_fst.mono_left hu).mono_right nhdsWithin_le_nhds)
      ts (hs.mono fun _ h => h.2) mx low
  have ev : ∀ᶠ m in 𝓝[>] 0, m ∈ Ioo 0 ε := Ioo_mem_nhdsGT hp
  exact (ev.and main.curry).exists

end Station

/-! ### Null propagation and the exact tail -/

variable [Lor.PathTheory] {e : Phase} {h : Met} {P : ℝ}

lemma propagate (hle : s ≤ t)
    (path : ∀ u ∈ Icc s t, Through g hall a e u)
    (agree : ∀ u ∈ Icc s t, ∀ x ∈ annulus, h (tx u x) = g (tx u x)) :
    J h s (ray g a e s).1 t (ray g a e t).1 := by
  let q u := tx u (ray g a e u).1
  have hd (u) (hu : u ∈ Icc s t) : HasDerivAt q (tang (g (q u)) (ray g a e u).2) u :=
    (hasDerivAt_id u).tx (deriv_fst (path u hu).lives.deriv)
  refine Lor.Causal.of_deriv (q := q) hle (fun u hu => (hd u hu).differentiableAt)
    (fun _ hu => (path _ hu).finish) (fun u hu => ?_)
  have last := (path u hu).lives.finish
  have he : h (q u) = g (q u) := agree u hu _ (at_tx.mp (path u hu).finish)
  change (Cone.ofSlice (h (q u))).causal _
  rw [(hd u hu).deriv, he]
  exact tang_causal last.1.sliced last.2

lemma upstream (hle : s ≤ t) (path : Through g hall t e s) :
    J g s (ray g t e s).1 t e.1 := by
  have j := propagate hle
    (fun u hu => path.sub (by rwa [uIcc_of_ge hle])) (fun _ _ _ _ => rfl)
  rwa [ray_self] at j

lemma approach (c : Relay.Circuit P g e) (per : shift P g = g)
    (tail : ∀ t ≤ 0, ∀ x ∈ annulus, h (tx t x) = g (tx t x))
    (k : ℕ) :
    J h (-k*P) e.1 0 e.1 := by
  induction k generalizing h with
  | zero =>
    rw [Nat.cast_zero, neg_zero, zero_mul]
    exact Lor.Causal.refl (interior_subset c.stays.start)
  | succ k ih =>
    have eq (t) (ht : t ≤ P) (x) (hx : x ∈ annulus) :
        shift (-P) h (tx t x) = g (tx t x) := by
      rw [shift_tx, tail _ (by rarith [ht]) x hx]
      calc
        _ = shift P g (tx (t + -P) x) := by rw [per]
        _ = _ := by rw [shift_tx, add_assoc, neg_add_cancel, add_zero]
    have final := propagate c.pos.le (fun _ ht => (c.path ht).mono interior_subset)
      (fun t ht => eq t ht.2)
    have e' : (ray g 0 e P).1 = e.1 := c.returns
    rw [ray_self, e'] at final
    have j : J (shift (-P) h) (-k*P) e.1 P e.1 :=
      (ih (fun t ht => eq t (ht.trans c.pos.le))).trans final
    have back := J.shifted_iff.mp j
    rw [add_neg_cancel] at back
    rw [Nat.cast_succ, neg_add, add_mul, neg_one_mul]
    exact back

end Radio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
