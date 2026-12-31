module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.TemplateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.RedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Rocket.Train
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.JetControl.PulseRocketJetOpen
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest.FamilyNearTends

/-!
# Assembling the shells

Provides ShellAPI. Uses the rocket mechanism of `Train` between
redshift and spin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section

section
namespace Pulse.Rocket
open SmoothBranching

open Set Filter AP AP.KP Block Block.EvolutionAPI Edge Optics
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Ending an experiment with a spin shot -/

section

abbrev lastCue (s : Stage) (t : Shot) : Cue Param := s.cue.concat t.cue

/-- Manifest for an experiment, given final joined cell. -/
def manifest (s : Stage) (t : Shot) (c : Cell Param) : Manifest where
  cargo := s.cargo
  tank := c.tank (lastCue s t) (-s.cue.T)
  c := c.chest (lastCue s t) (-s.cue.T)

/-- Properties of the last weld. -/
structure Weld (B : Set Cargo) (k : ℕ) (s : Stage) (t : Shot)
    (b : Cell Param) (y : Param → Face) (c : Cell Param) : Prop where
  stage : s.Valid B k
  shot : b.Valid k params t.cue s.face y
  top : b.top = t.top
  valid : c.Valid k params (lastCue s t) (fun _ => s.cargo.face) y
  joined : c.Joined s.cell b params s.cue t.cue
  keeps : (c.later s.cue.T).Keeps b 0.005

variable {B : Set Cargo} {k : ℕ} {s : Stage} {t : Shot} {b : Cell Param}
  {y : Param → Face} {c : Cell Param} {m Z e : ℝ}

theorem pos : (0 : ℝ) < 0.005 := by norm_num
theorem gap : (0.005 : ℝ) < 0.01 := by norm_num

theorem weld [JoinAPI] (hk : 2 ≤ k) (hs : s.Valid B k)
    (ht : t.Good m Z e)
    (hl : s.cue.finish = (1, 0))
    (hw : s.cell.top s.cue.T = 0.8)
    (hb : b.Valid k params t.cue s.face y)
    (htop : b.top = t.top) :
    ∃ c, Weld B k s t b y c := by
  obtain ⟨c, hc, hj, hk⟩ := JoinAPI.join hk isCompact_params hs.plays hb hl
    (by rw [hw, htop, ht.start]) pos
  exact ⟨c, hs, hb, htop, hc, hj, hk⟩

theorem Z_le (ht : t.Good m Z e) : Z ≤ t.T := by
  rw [ht.time]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem span (ht : t.Good m Z e) {v : ℝ} (hv : v ∈ Icc 0.01 Z) :
    v ∈ Icc 0 t.T :=
  ⟨(pos.trans gap).le.trans hv.1, hv.2.trans (Z_le ht)⟩

theorem late_subset (ht : t.Good m Z e) :
    (Chest.late Z).set ⊆ ((t.cell (P := Param)).box t.cue).set := by
  rintro p ⟨hv, ⟨hw, h⟩, hu⟩
  have hv' := span ht hv
  exact ⟨hv', ⟨hw, h.trans ((show (0.65 : ℝ) ≤ 0.7 by norm_num).trans (ht.width _ hv'))⟩, hu⟩

namespace Weld

variable (h : Weld B k s t b y c)
include h

theorem start : (lastCue s t).start = (1, 0) :=
  (Cue.start_concat _ _ h.stage.plays.good.pos).trans h.stage.start

theorem quiet (ht : t.Good m Z e) :
    ∀ᶠ z in 𝓝ˢ params, ∀ v, 0.01 ≤ v → ∀ q, q ≠ 0 → ((manifest s t c).c z).S (v, q) = 0 := by
  obtain ⟨δ, hδ, _, _, he⟩ := h.stage.plays.good.ends
  filter_upwards [he] with z hz
  intro v hv q hq
  change s.cue.S z (v - -s.cue.T, q) + t.S (v - -s.cue.T - s.cue.T, q) = _
  have hv' : _ ≤ v + s.cue.T :=
    le_add_of_nonneg_left ((pos.trans gap).le.trans hv)
  rw [sub_neg_eq_add, add_sub_cancel_right, hz _ (.inr ((sub_le_self _ hδ.le).trans hv')) q hq,
    zero_add]
  exact ht.quiet _ (.inr (ht.sq_small.le.trans hv)) q hq

theorem runs [ExportAPI] (ht : t.Good m Z e) (hZ : 0.01 < Z) :
    (manifest s t c).tank.Runs k Z s.cargo.inlet (manifest s t c).c := by
  have hb : b.Small t.cue := by
    intro v hv
    rw [h.top]
    exact ht.small _ hv
  refine ExportAPI.send h.valid (neg_lt_zero.mpr h.stage.plays.good.pos) hZ ?_
    (h.joined.tiny h.stage.small hb) h.start ?_ ?_
    (.of_forall fun _ => ⟨rfl, h.stage.composed.bill_eq⟩) (h.quiet ht)
  · rw [sub_neg_eq_add, add_comm]
    exact add_le_add le_rfl (Z_le ht)
  · intro v hv
    rw [sub_neg_eq_add]
    exact ite_eq_right (not_lt_of_ge (le_add_of_nonneg_left hv.le))
  · intro v hv
    rw [sub_neg_eq_add, add_comm]
    change _ ≤ (c.later _).top v
    rw [h.keeps.top _ (gap.le.trans hv.1), h.top]
    exact le_trans (by norm_num : (0.65 : ℝ) ≤ 0.7) (ht.width v (span ht hv))

theorem field_eq {z : Param × Pt} (hz : 0.005 ≤ z.2.v) :
    Chest.field (manifest s t c).c z = b.u z.1 z.2 := by
  change c.u z.1 ((z.2.v - -s.cue.T, z.2.w), z.2.u) = _
  rw [sub_neg_eq_add, add_comm]
  exact h.keeps.u z.1 z.2 hz

theorem early : EqOn (manifest s t c).tank.L Scri.level (Iic (-s.cue.T)) := by
  obtain ⟨δ, hδ, hL, _, _⟩ := h.valid.good.ends
  intro v hv
  exact (hL _ ((sub_nonpos.mpr hv).trans hδ.le)).trans h.start

/-! ### Finishing the account -/

open AP.Scri

variable {mode : Mode} {q : ℕ} {read : Manifest.Reader q} {N : ℕ} {u : Optics.Tilt N} {A : Aff}

noncomputable def pullShot (t : Shot) (read : Manifest.Reader q) : Manifest.Reader q :=
  fun C T L =>
    let d := ((Cue.mk T L 0 : Cue Param).concat t.cue)
    (read C (-T) (fun v => d.L (v - -T))).comp (delay (-T))

omit h in
theorem same_reading
    (ctrl : Control mode (pullShot t read) u last s A) (z : Param) :
    let m := manifest s t c
    read m.cargo m.tank.a m.tank.L (m.signal z) = read m.cargo m.tank.a m.tank.L (m.signal 0) := by
  let R := pullShot t read s.cargo s.cue.T s.cue.L
  change R (s.cue.S z + delay s.cue.T t.S) = R (s.cue.S 0 + delay s.cue.T t.S)
  rw [map_add, map_add, ctrl.killed, ctrl.killed]

omit h in
theorem cut (L : Scri.Tilt) (S : Beam) {a v₀ T : ℝ} (ha : a ≤ v₀) (hT : v₀ ≤ T)
    (θ : Q) (hq : ∀ v, v₀ ≤ v → S (v, θ) = 0) :
    ∫ v in a..v₀, flux L S (v, θ) = ∫ v in a..T, flux L S (v, θ) := by
  rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le (ha.trans hT)]
  symm
  refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    (Ioc_subset_Ioc_right hT) ?_
  rintro v ⟨⟨hv,_⟩, hn⟩
  have hlt : v₀ < v := lt_of_not_ge fun le => hn ⟨hv, le⟩
  have he : (fun w => S (w, θ)) =ᶠ[𝓝 v] fun _ => 0 := (le_mem_nhds hlt).mono hq
  dsimp only [flux, dot, dvS]
  rw [he.deriv_eq, deriv_const, zero_div, map_zero, mul_zero]

omit h in
theorem delayed (L : Scri.Tilt) (S : Beam) (a T : ℝ) (θ : Q) :
    (∫ v in a..T, flux (fun v => L (v - a)) (delay a S) (v, θ)) =
      ∫ v in 0..(T-a), flux L S (v, θ) := by
  have he : (fun v => flux (fun v => L (v - a)) (delay a S) (v, θ)) =
      (fun v => flux L S (v - a, θ)) := by
    funext v
    have hd : dvS (delay a S) (v, θ) = dvS S (v - a, θ) :=
      deriv_comp_sub_const (fun w => S (w, θ)) _ _
    rw [flux, dot, hd]
    rfl
  rw [he, intervalIntegral.integral_comp_sub_right (fun v => flux L S (v, θ)), sub_self]

theorem money (ht : t.Good mEnd Z e) (hZ : 0.01 < Z)
    (ctrl : Control mode (pullShot t read) u last s A) :
    let m := manifest s t c
    ∀ᶠ z in 𝓝ˢ params, ∀ θ : Q, θ ≠ 0 →
      (∫ v in m.tank.a..0.01, flux m.tank.L (m.signal z) (v,θ)) = 1 + carry mode A z.1 := by
  intro m
  have ha : m.tank.a ≤ 0.01 :=
    (neg_lt_zero.mpr h.stage.plays.good.pos).le.trans (pos.trans gap).le
  have he : t.T - -s.cue.T = (lastCue s t).T := by rw [sub_neg_eq_add, add_comm]; rfl
  filter_upwards [h.quiet ht, h.valid.paid, h.shot.paid, ctrl.last_mass] with z hz h₁ h₂ hm
  intro θ hθ
  have h₁ := congrArg Bill.mass (h₁ θ hθ)
  have h₂ := congrArg Bill.mass (h₂ θ hθ)
  change s.cargo.ε + (∫ v in 0..(lastCue s t).T,
    flux (lastCue s t).L ((lastCue s t).S z) (v,θ)) = (y z).mass θ at h₁
  change (s.face z).mass θ + (∫ v in 0..t.T, flux level t.S (v,θ)) = (y z).mass θ at h₂
  rw [ht.mass θ hθ, hm θ hθ] at h₂
  rw [← h₂, ← he, ← delayed] at h₁
  rw [cut _ (m.signal z) ha (hZ.le.trans (Z_le ht)) θ fun v hv => hz v hv θ hθ]
  exact add_left_cancel (h₁.trans (by ring))

theorem ready [ExportAPI] (ht : t.Good mEnd Z e) (hZ : 0.01 < Z)
    (ctrl : Control mode (pullShot t read) u last s A)
    {δ : ℝ} {a : V 3}
    (hr : (manifest s t c).tank.Rides Z δ a (manifest s t c).seed (manifest s t c).c) :
    (manifest s t c).Ready k Z δ a B mode read where
  composed := h.stage.composed
  money := ⟨_,ctrl.slope,h.money ht hZ ctrl⟩
  same_reading := Weld.same_reading ctrl
  cargo := h.stage.good
  runs := h.runs ht hZ
  rides := hr
  mem := h.stage.mem
  early := h.early
  quiet := by
    obtain ⟨r, hr, _, _, he⟩ := h.valid.good.ends
    refine ⟨r + -s.cue.T, lt_add_of_pos_left _ hr, ?_⟩
    filter_upwards [he, h.quiet ht] with z hz hz'
    intro v hv
    rcases hv with hv | hv
    · exact hz _ (.inl (sub_le_iff_le_add.mpr hv))
    exact hz' v hv
  affine := by
    have ha : (t.cue (P := Param)).IsAffine := .of_const (fun _ _ => rfl)
    intro hm d z p
    exact (ctrl.affine hm).concat ha d z (p.1 - -s.cue.T, p.2)

end Weld
end

/-!
## Recovery from reachability

Suppose we have a spinning mold: its chest is a shot and its patterns have
the associated recovery property. To approximate on a given parameter plane,
it suffices to *reach* the input front for the shot in that plane. Then a last
application of block stability (in ordinary coordinates, shot duration fixed)
preserves convergence up through the final slab. For cell joins we have
freedom to choose the off-domain extensions: we keep the last cell's extensions
in the late region.
-/

section

variable {B : Set Cargo} {k : ℕ} {t : Shot} {m Z e tol : ℝ}

theorem family_near (ht : t.Good m Z e)
    {s : ℕ → Stage} {y : ℕ → Param → Face} {b c : ℕ → Cell Param}
    (hb : Cell.Strong k params t.cue atTop b t.cell)
    (hc : ∀ᶠ i in atTop, Weld B k (s i) t (b i) (y i) (c i))
    (htol : 0 < tol) :
    ∀ᶠ i in atTop, Chest.FamilyNear k Z (manifest (s i) t (c i)).c (fun _ => t.toChest) tol := by
  have hg : (0.01 : ℝ) ≤ 1 / 2 := by norm_num
  refine Chest.FamilyNear.of_quiet ?_
    (hc.mono fun _ h => (h.quiet ht).mono fun _ hw v hv => hw v (hg.trans hv))
    (.of_forall fun _ v hv => ht.quiet v (.inr ((ht.sq_small.le.trans hg).trans hv))) htol
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  have hz' : ∀ᶠ w in 𝓝 (p, z), 0.005 ≤ w.2.v :=
    continuousAt_snd.fst.fst.eventually
      (le_mem_nhds ((show (0.005 : ℝ) < 0.01 by norm_num).trans_le hz.1.1))
  have h := (hb (p, z) ⟨hp, late_subset ht hz⟩).self_of_nhds
  refine h.congr ?_ (.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually hc, tendsto_snd.eventually hz'] with w hw hz
  exact (hw.field_eq hz).symm

variable [EvolutionAPI] [JoinAPI]

theorem stabilize_shot (hk : 2 ≤ k) (ht : t.Good m Z e) {s : ℕ → Stage}
    (hs : ∀ᶠ i in atTop, (s i).Valid B k ∧ (s i).cue.finish = (1, 0) ∧
      (s i).cell.top (s i).cue.T = 0.8)
    (hx : Face.Approximates (need k) params 0.8 (1, 0) atTop (fun i => (s i).face)
      (fun _ => Sch.faceRest m)) :
    ∃ (b : ℕ → Cell Param) (y : ℕ → Param → Face) (c : ℕ → Cell Param),
      Cell.Strong k params t.cue atTop b t.cell ∧
      ∀ᶠ i in atTop, Weld B k (s i) t (b i) (y i) (c i) := by
  rw [← ht.start] at hx
  obtain ⟨b, y, _, hb, h⟩ := stabilize k isCompact_params (ht.valid _ params) (ht.face _ params) hx
  have hj : ∀ᶠ i in atTop, ∃ c, Weld B k (s i) t (b i) (y i) c := by
    filter_upwards [hs, h] with i hs hi
    exact weld hk hs.1 ht hs.2.1 hs.2.2 hi.2 hi.1
  obtain ⟨c, hc⟩ := hj.choice
  exact ⟨b, y, c, hb, hc⟩

theorem finish {mode : Mode} {q : ℕ} {read : Manifest.Reader q} [ExportAPI]
    (hk : 9 ≤ k) (hZ : 0.01 < Z)
    {N : ℕ} {M : Mold N} {F : ℝ × V N → Front} {δ : ℝ}
    (ht : t.Good mEnd Z e) (he : M.c = t.toChest)
    (hr : Recovery M.edge F Z δ M.a t)
    {u : Tilt N} (hu : u.Small)
    (h : AtBurn B (need k) last u 0.8 (F ∘ u.map))
    (htol : 0 < tol) :
    ∃ r : Manifest, r.Ready k Z δ M.a B mode read ∧ r.NearMold k Z M u tol := by
  have le : k ≤ need k := (Nat.le_add_right k 4).trans (need_ge k)
  have hk₂ : 2 ≤ k := le_trans (by decide) hk
  obtain ⟨s, A, ⟨hs, hx, hf⟩, _, _, hc₀⟩ := h mode q (Weld.pullShot t read)
  obtain ⟨b, y, c, hb, hc⟩ := stabilize_shot hk₂ ht
    (hs.mono fun _ hi => ⟨hi.1.lower le, hi.2⟩) hx
  have h8 : (8 : ℕ∞ω) ≤ need k := by exact_mod_cast le_trans (by decide : 8 ≤ 9) (hk.trans le)
  have hp := hr u hu (hs.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
    (fun p hp => (hf p hp).of_le h8) hk hb (hc.mono fun _ hi => hi.top) tol htol
  obtain ⟨i, ctrl, hi, hn, hp⟩ := (hc₀.and (hc.and ((family_near ht hb hc htol).and hp))).exists
  obtain ⟨hride, hclose⟩ := hp (le_trans (by decide : 3 ≤ 9) hk) hi.valid hi.joined
  refine ⟨_, hi.ready ht hZ ctrl hride, hclose, ?_⟩
  rw [he]
  exact hn

end

/-!
## The shell experiment

Put together the three stages of pulse design.

* A redshift pulse tunes a round-front crossing by amplitude.
* A rocket train steers the front, through additional mass deposits.
* A spin pulse finishes the preparation for a near-Kerr exterior.

Approximation properties on selected parameter planes are retained
throughout. The precision in the last such approximation need not obey
any fixed rate in spin, and in fact the plane and precision are chosen
*after* the spin. This order matters for using the construction with
later threshold and genericity arguments.
-/

section

def axis : V 3 := Pi.single 0 1
def aim : V 3 := Pi.single 1 1

theorem axis_dir : dir axis = axis :=
  dir_eq (rad_eq_one.mpr (by simp [axis]))

theorem aim_unit : rad aim = 1 := rad_eq_one.mpr (by simp [aim])

def band : Set (V 3) := {x | |x ⬝ᵥ axis| ≤ 0.01}

theorem band_mem : band ∈ 𝓝 aim := by
  have h : |aim ⬝ᵥ axis| < 0.01 := by norm_num [aim, axis]
  exact (continuous_id.dotProduct continuous_const).abs.continuousAt (ge_mem_nhds h)

variable {N k : ℕ} {Z δ ρ : ℝ}

theorem shots [SpinTheory] (k : ℕ) (hZ : 1 < Z) {τ : ℝ}
    (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∃ (s : ℝ → Shot) (a : ℝ → V 3),
      Shot.Converges k Z s ∧ Tendsto a (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝[>] 0, (s e).Good mEnd Z e ∧ dir (a e) = axis ∧
        ‖a e‖ ∈ Ioc 0 (ρ * τ) ∧
        Chest.Near k Z (s e).toChest (Chest.target (a e)) (ρ * ‖a e‖) := by
  obtain ⟨c, hc, s, hcvg, hs, hn⟩ := SpinTheory.make k axis (m := mEnd) (by norm_num [mEnd]) hZ
  let a (e : ℝ) := (e ^ 2 * c) • axis
  have ha : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous a :=
      ((continuous_id.pow 2).mul continuous_const).smul continuous_const
    rw [← show a 0 = 0 by simp [a]]
    exact h.continuousAt.mono_left nhdsWithin_le_nhds
  have hnorm : ∀ᶠ e in 𝓝[>] 0, ‖a e‖ ≤ ρ * τ :=
    ha.norm.eventually (ge_mem_nhds (norm_zero.trans_lt (mul_pos hρ hτ)))
  refine ⟨s, a, hcvg, ha, ?_⟩
  filter_upwards [hs, self_mem_nhdsWithin, hnorm, hn _ (mul_pos hρ hc)] with e hs he hnorm hn
  have hp : 0 < e ^ 2 * c := mul_pos (pow_pos he 2) hc
  have nn : ‖a e‖ = e ^ 2 * c := by
    rw [show ‖a e‖ = _ from norm_smul (e ^ 2 * c) axis,
      Real.norm_of_nonneg hp.le, axis, Pi.norm_single, norm_one, mul_one]
  refine ⟨hs, (dir_smul hp _).trans axis_dir, ⟨nn.symm ▸ hp, hnorm⟩, ?_⟩
  rw [nn, mul_comm _ c, ← mul_assoc]
  exact hn

/-- End-of-train reachability, ready to insert a spin shot. -/
def Prepared (k : ℕ) (F : ℝ × V N → Front) : Prop :=
  ∃ n ≥ k, ∀ B, Cargo.Supply B n mStart →
    ∀ u : Tilt N, u.Small →
      AtBurn B k last u 0.8 (F ∘ u.map)

theorem prepare [RedshiftAPI] [EvolutionAPI] [JoinAPI]
    [CellAPI] [EngineAPI] [RedAPI]
    [JetControl.JetOpenAPI] (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∃ S : Shape N, S.Good ∧ S.n0 ∈ band ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ τ in 𝓝[>] (0 : ℝ), Prepared k (feed S mStart η τ) := by
  obtain ⟨N, h⟩ := train
  obtain ⟨j, hj, h⟩ := h k hk
  obtain ⟨S, hs, hb, h⟩ := h aim aim_unit band band_mem
  obtain ⟨n, hn, hr⟩ := atBurn_first N j
  have he : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 0.00001 := Ioc_mem_nhdsGT (by norm_num)
  refine ⟨N, S, hs, hb, ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, he] with η h he
  filter_upwards [h] with τ h
  exact ⟨n, hj.trans hn, fun B hB u hu => h B u hu (hr B hB η he u)⟩

section Final
variable [EvolutionAPI] [JoinAPI] [ExportAPI]

theorem flexible (hk : 9 ≤ k) (hZ : 0.01 < Z) {F : ℝ × V N → Front}
    (hf : Prepared (need k) F) {M : Mold N} {s : Shot} {e : ℝ}
    (hs : s.Good mEnd Z e) (he : M.c = s.toChest)
    (hr : Recovery M.edge F Z δ M.a s) :
    M.Flexible k Z δ := by
  intro u hu
  obtain ⟨n, hn, h⟩ := hf
  have le : k ≤ n := ((Nat.le_add_right k 4).trans (need_ge k)).trans hn
  exact ⟨n, le, fun B hB _ _ _ _ ht => finish hk hZ hs he hr hu (h B hB u hu) ht⟩

end Final

/-- Assembly provider for the shell experiment. -/
public theorem shellProvider [EvolutionAPI] [JoinAPI] [ExportAPI]
    [SpinTheory] [RedshiftAPI] [CellAPI] [EngineAPI] [RedAPI]
    [JetControl.JetOpenAPI] [TemplateAPI] :
    ShellAPI where
  molds k hk Z δ hZ hδ := by
    obtain ⟨N, S, hs, hb, hf⟩ := prepare (need k)
      ((show 3 ≤ k + 4 by omega).trans (need_ge k))
    obtain ⟨η, hf, t, ht₀, ht, h⟩ := (hf.and
      (TemplateAPI.make hs m_start ((show (5 : ℝ) < 6 by norm_num).trans hZ) hδ)).exists
    refine ⟨N, t, ht, fun ρ hρ => ?_⟩
    have hτ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc 0 ρ := Ioc_mem_nhdsGT hρ
    obtain ⟨τ, hτ, hf, h⟩ := (hτ.and (hf.and (h ρ hρ))).exists
    obtain ⟨s, a, hc, ha, hg⟩ := shots k ((show (1 : ℝ) < 6 by norm_num).trans hZ) hτ.1 hρ
    have hk' : 9 ≤ k := le_trans (by decide) hk
    obtain ⟨e, ⟨hs, hd, hn, hnr⟩, P, hreg, hmatch, hr⟩ :=
      (hg.and (h hk' (hg.mono fun _ h => h.1) hc ha)).exists
    let M : Mold N := ⟨a e, τ, P, (s e).toChest⟩
    refine ⟨M, ⟨hτ, hn, ?_, hreg, hmatch, hs.late, hnr⟩,
      flexible hk' ((show (0.01 : ℝ) < 6 by norm_num).trans hZ) hf hs rfl hr⟩
    change |t.n0 ⬝ᵥ dir (a e)| ≤ _
    rw [hd, ht₀]
    exact hb

end

end Pulse.Rocket
end

public section

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.JetControl.jetProvider BlackHoleFormation.Pulse.Rocket.shellProvider
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
