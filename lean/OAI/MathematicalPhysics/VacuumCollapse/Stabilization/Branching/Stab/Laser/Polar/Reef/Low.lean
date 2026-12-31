module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Decay
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Loom
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef

/-!
# The first radiative columns

Low-order matching calculation for Hl; cf. [V] K5. At a fixed axis time,
once we have radial corner data in hand:

* `Glow` packages the hypotheses from the physical expansion.
* `Echo` refers to an asymptotic behavior matching given incident and
  excess outgoing amplitudes; `Landing` asks this for a particular
  harmonic before secular correction.
* The first two columns have zero excess (use radiation and
  `Quart.Theory.vanish`). For the third-order reading we also use
  sharper orders `Surf`. See `Glow.full` for entry into the quartic theory.

Then:

* `Sound` is a corner hypothesis at the outer face; `land` imports it as
  an `Echo`. Similarly for `Surf` we need outer vanishing (tangent mean
  and phase, through second order).
* We supply all corner data from outer amplitude expansions `Hue`,
  using homogeneous streams.
* This yields low vanishing and quartic output laws on actual stories:
  see `Dawn`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

namespace Cove
open SmoothBranching.Extensions

open SmoothBranching.Stab.Laser.Columns Branching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart Complex

local notation "Z" => Ten ℂ

variable {x : V 3} {k : ℤ} {a b : V 3 → Z}

/-! ### The radiative branches -/

structure Cap (a : V 3 → Z) : Prop where
  smooth : RoundSm a
  support (d : V 3) : rad d = 1 → d 2 < 9/10 → a d = 0

lemma Cap.zero : Cap 0 :=
  ⟨fun _ _ ↦ contDiffAt_const, fun _ _ _ ↦ rfl⟩

def coasts (k : ℤ) (a b : V 3 → Z) (x : V 3) :=
  radOsc k x • a (-dir x) +
  radOsc (-k) x • (b (dir x) - a (dir x))

def edgeSum (a b : V 3 → Z) (d : V 3) :=
  a (-d) + (b d - a d)

def sky (a b : V 3 → Z) (x : V 3) :=
  (if Quart.branch x < 0 then b (label x) else 0) + Quart.branch x • a (label x)

lemma sheet_choice (hx : x ≠ 0) :
    (Quart.branch x = -1 ∧ label x = dir x ∧ 0 ≤ dir x 2) ∨
      (Quart.branch x = 1 ∧ label x = -dir x ∧ dir x 2 < 0) := by
  simp only [label, Quart.branch]
  split
  · exact .inl ⟨rfl, by simp, mul_nonneg (inv_nonneg.mpr (rad_nonneg _)) ‹_›⟩
  · exact .inr ⟨rfl, by simp, mul_neg_of_pos_of_neg
      (inv_pos.mpr (rad_pos_iff.mpr hx)) (not_le.mp ‹_›)⟩

lemma label_unit (hx : x ≠ 0) : rad (label x) = 1 := by
  rcases sheet_choice hx with h | h <;> simp [h.2.1, rad_dir hx]

lemma coasts_far (ha : Cap a) (hb : Cap b) (hx : x ≠ 0) (k : ℤ) :
    edgeSum a b (dir x) = sky a b x ∧
    coasts k a b x = radOsc (Quart.branch x * k) x • sky a b x := by
  have d := rad_dir hx
  rcases sheet_choice hx with ⟨br,l,h⟩ | ⟨br,l,h⟩
  · have z := ha.support (-dir x) (by rwa [rad_neg]) (by rw [Pi.neg_apply]; linarith)
    simp [edgeSum, sky, coasts, br, l, z, sub_eq_add_neg]
  · have hh : dir x 2 < 9/10 := by linarith
    simp [edgeSum, sky, coasts, br, l, ha.support _ d hh, hb.support _ d hh]

lemma horizon_avoid (hx : 2 < rad x) : x ≠ 0 := rad_pos_iff.mp (by linarith)

lemma horizon : ∀ᶠ x in cocompact (V 3), 2 < rad x :=
  rad_far.eventually (eventually_gt_atTop _)

lemma horizon_ne : ∀ᶠ x in cocompact (V 3), x ≠ 0 :=
  horizon.mono fun _ ↦ horizon_avoid

lemma horizon_phase (hx : 2 < rad x) (hc : 9/10 ≤ label x 2) :
    innerPhase x = Quart.branch x * rad x ∧
    ∀ i, pd i innerPhase x = -label x i := by
  have h := horizon_avoid hx
  have br : ∃ s : Half, (Quart.branch x : ℝ) = -s.sign ∧ 1/4 < aim s x := by
    rcases sheet_choice h with ⟨e,l,-⟩ | ⟨e,l,-⟩
    · rw [l] at hc
      exact ⟨.out, by simp [e, Half.sign], by simp [aim, Half.sign]; linarith⟩
    · rw [l, Pi.neg_apply] at hc
      exact ⟨.back, by simp [e, Half.sign], by simp [aim, Half.sign]; linarith⟩
  obtain ⟨s,e,ha⟩ := br
  have eq : innerPhase =ᶠ[𝓝 x] fun y ↦ Quart.branch x * rad y := by
    filter_upwards [continuousAt_const.eventually_lt continuous_rad.continuousAt hx,
      continuousAt_const.eventually_lt (aim_cd s h).continuousAt ha] with y hy hc
    have hp : (kap 1 (tx 0 y))⁻¹ ≤ 7/10 := by
      have h1 := rz_le_kap 1 (tx 0 y)
      rw [rz_tx] at h1
      rw [inv_eq_one_div, div_le_iff₀ (kap_one_pos _)]
      linarith
    rw [e]
    simpa using innerPhase_eq (h := s) hp (by simpa using hc.le)
  refine ⟨eq.eq_of_nhds, fun i ↦ ?_⟩
  rw [eq.pd_eq, pd_const_mul, pd, fderiv_rad h]
  simp [label]

lemma coasts_chirp (ha : Cap a) (hb : Cap b) (hx : 2 < rad x) (k : ℤ) :
    chirp k x • ((rad x)⁻¹ • edgeSum a b (dir x)) = coasts k a b x := by
  have hn := horizon_avoid hx
  obtain ⟨e,r⟩ := coasts_far ha hb hn k
  rw [e,r]
  rcases lt_or_ge (label x 2) (9/10) with hc | hc
  · simp [sky, ha.support _ (label_unit hn) hc, hb.support _ (label_unit hn) hc]
  rw [← Complex.coe_smul, smul_smul, chirp, radOsc, (horizon_phase hx hc).1]
  rcases sheet_choice hn with h | h <;> simp [h.1, oscK_neg, div_eq_mul_inv]

/-- Far field: incident amplitude `a` and excess outgoing amplitude `b`. -/
structure Echo (k : ℤ) (u a b : V 3 → Z) : Prop where
  incident : Cap a
  extra : Cap b
  error : Decay (-2) (fun x ↦ u x - coasts k a b x)

namespace Echo

variable {u v : V 3 → Z}

lemma cross (hu : Echo k u 0 b) (hv : Echo k v a 0)
    {p : V 3 → ℂ} (hp : RoundSm p)
    {w : V 3 → Z} (ew : ∀ x, 2 < rad x → w x = u x + p (label x) • v x) :
    Echo k w (fun d ↦ p d • a d) b := by
  have hc : Cap (fun d ↦ p d • a d) := ⟨fun _ hd ↦
    (hp _ hd).smul (hv.incident.smooth _ hd), fun _ hd h ↦ by
      rw [hv.incident.support _ hd h, smul_zero]⟩
  refine ⟨hc, hu.extra, ?_⟩
  have de := hp.decay (d:=label) (fun _ ↦ label_unit)
  refine (hu.error.add ((de.smul hv.error).mono (zero_add _).le)).congr ?_
  filter_upwards [horizon] with x hx
  have hn := horizon_avoid hx
  rw [ew x hx, (coasts_far Cap.zero hu.extra hn k).2,
    (coasts_far hv.incident Cap.zero hn k).2, (coasts_far hc hu.extra hn k).2]
  simp only [sky, Pi.zero_apply, ite_self, smul_zero, add_zero, zero_add]
  rw [smul_comm (Quart.branch x) (p (label x))]
  rw [smul_sub, smul_comm (p (label x)) (radOsc _ x), smul_add]
  abel

open Asymptotics

private lemma little {v : V 3 → ℂ} (hv : Decay (-2) v) :
    v =o[cocompact (V 3)] fun x ↦ (rad x)⁻¹ := by
  have hr : Decay 1 (rad : V 3 → ℝ) := by simpa using Decay.rpow 1
  have h := (isLittleO_one_iff ℝ).mpr ((hr.smul hv).tends (by norm_num))
  refine ((isBigO_refl (fun x : V 3 ↦ (rad x)⁻¹) _).smul_isLittleO h).congr' ?_ ?_
  · filter_upwards [horizon_ne] with x hx
    rw [inv_smul_smul₀ (rad_pos_iff.mpr hx).ne']
  · exact .of_forall fun _ ↦ mul_one _

lemma radiation [Radiation] (hu : Echo k u a b) (hk : k ≠ 0)
    (hc : ContDiff ℝ ∞ u)
    (hh : ∀ i x, helm k (fun y ↦ u y i) x = 0) :
    (∀ d, rad d = 1 → b d = 0) ∧
    ∀ x i, u x i = planeWave k (fun d ↦ ((k:ℂ)*I/(2*Real.pi)) * a d i) x := by
  have aux (i : SymIx) :=
    Radiation.repr hk (a := fun d ↦ a (-d) i) (b := fun d ↦ b d i - a d i)
      (contDiff_pi.mp hc i) (hh i)
      ((hu.incident.smooth.coord i).continuousOn.comp continuous_neg.continuousOn
        (fun d hd ↦ show rad (-d) = 1 from (rad_neg _).trans hd))
      ((hu.extra.smooth.coord i).continuousOn.sub (hu.incident.smooth.coord i).continuousOn)
      MeasureTheory.MemLp.zero
      (little ((hu.error.coord i).eq fun x ↦ by
        simp [coasts, radOsc, radWave, add_div]
        ring))
  refine ⟨fun d hd ↦ funext fun i ↦ ?_, fun x i ↦ by simpa using (aux i).2 x⟩
  simpa using (aux i).1 d hd

lemma outgoing (hu : Echo k u 0 b) :
    Decay (-2) (fun x ↦ u x - radOsc (-k) x • b (dir x)) :=
  hu.error.eq fun _ ↦ by simp [coasts]

lemma decay (hu : Echo k u 0 0) : Decay (-2) u := by simpa using hu.outgoing

end Echo

/-! ### Physical mode calculation -/

variable {m n N : ℕ} {d t : ℝ} {c : Cove} {r : Roll duo} {f : MeanFn}
  {A L : V 3 → Z} {y : V 3 → ℝ} {j : Bool}

/-- Phase-shifted carrier harmonics, before secular corrections. -/
def Roll.bell (r : Roll duo) (t : ℝ) (j : Bool) (n : ℕ) (k : ℤ) (x : V 3) :=
  chirp k x • r.ring j n k (tx t x)

def onset (A : V 3 → Z) (n : ℕ) (k : ℤ) :=
  if n = 1 ∧ k = 1 then A else 0

def launchpad (A : V 3 → Z) (j : Bool) (n : ℕ) (k : ℤ) :=
  if j then 0 else onset A n k

def entry (A : V 3 → Z) (y : V 3 → ℝ) (j : Bool) (n : ℕ) (k : ℤ) :=
  if j then fun d ↦ (I*k*y d) • onset A n k d else onset A n k

def Landing (r : Roll duo) (t : ℝ) (A : V 3 → Z) (j : Bool) (n : ℕ)
    (k : ℤ) (L : V 3 → Z) :=
  Echo k (r.bell t j n k) (launchpad A j n k) L

def Settled (r : Roll duo) (t : ℝ) (A : V 3 → Z) (n : ℕ) :=
  ∀ j (k : ℤ), 0 < k → Landing r t A j n k 0

structure Glow (c : Cove) (d : ℝ) (m : ℕ) (f : MeanFn) (r : Roll duo)
    (N : ℕ) (t : ℝ) (A : V 3 → Z) (y : V 3 → ℝ) : Prop
    extends Playing c d m f r where
  through : c.Early d f r true (N+1)
  inside : |t| < d
  profile : Profile (c.axisFrame t) A
  round : RoundSm y
  agreement (x : V 3) : 2 < rad x → column r.χ true 0 (tx t x) = y (label x)

namespace Glow

variable (h : c.Glow d m f r N t A y)
include h

lemma slab_t : slab d (tx t x) := h.inside

lemma echo (hn : n = 1 ∨ n = 2) (hk : 0 < k)
    (hv : Landing r t A j n k L)
    (hu : j = true → Landing r t A false n k 0) :
    Echo k (Quart.mode (r.probe t) j n k) (entry A y j n k) L := by
  rw [Roll.quart]
  have e (b : Bool) (x : V 3) :
      r.pitchAt b n k (tx t x) = r.bell t b n k x +
        if b then (I*k*column r.χ true 0 (tx t x)) • r.bell t false n k x else 0 := by
    rw [← Roll.play, sp_tx, h.mild.dry_low h.toFree h.slab_t hk.ne' hn]
    cases b
    · simp [Roll.bell]
    · simp [Roll.bell, smul_comm (chirp _ _ : ℂ) (I*k*_)]
  cases j
  · simp only [e, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact hv
  · exact Echo.cross hv (hu rfl)
      (p := fun d ↦ I*k*y d)
      (fun _ hd ↦ contDiffAt_const.mul (ofRealCLM.contDiff.comp_contDiffAt _ (h.round _ hd)))
      (fun x hx ↦ by simpa [h.agreement x hx] using e true x)

lemma mean_one (j) : Quart.mode (r.probe t) j 1 0 = 0 := by
  rw [Roll.quart]
  funext x
  rw [h.pitch_mean h.slab_t, h.mild.mean1 h.slab_t]
  simp

variable [Reduced.ReducedAPI]

lemma helm_one (hn : 1 ≤ N) (j k i x) :
    helm k (fun y ↦ Quart.mode (r.probe t) j 1 k y i) x = 0 := by
  have z : surface (column (r.probe t) j 1) = 0 := by
    funext x
    have e := h.through 1 (Nat.lt_succ_of_le hn) j (by cases j <;> decide) t h.inside x
    rw [h.first_col h.room h.oil h.inside x
      (fun _ ↦ h.mild.asset_z h.toFree h.inside x)] at e
    exact (smul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (h.room.factor_pos h.inside).ne')
  change helm k (fun y ↦ pitch _ k y i) x = 0
  rw [← (h.strum h.inside).helm_surface, z]
  simp [pitch, harmon_const]

variable [Radiation]

lemma one (hn : 1 ≤ N) (hk : 0 < k)
    (hv : Landing r t A j 1 k L)
    (hu : j = true → Landing r t A false 1 k 0) :
    (∀ d, rad d = 1 → L d = 0) ∧
    Quart.mode (r.probe t) j 1 k = if k = 1 then Quart.first A y j else 0 := by
  obtain ⟨hL,e⟩ := (h.echo (.inl rfl) hk hv hu).radiation hk.ne'
    ((h.strum h.inside).pitch_cd k) (h.helm_one hn j k)
  refine ⟨hL, ?_⟩
  split
  · subst k
    funext x i
    rw [e]
    cases j <;> simp [Quart.first, entry, onset]
  · rename_i hk
    funext x i
    rw [e]
    cases j <;> simp [entry, onset, hk, planeWave]

omit h [Reduced.ReducedAPI] [Radiation] in
lemma single {u : ℝ → Ten ℝ} (hu : Trig m u) (hk : 0 < k)
    (h : ∀ l, 0 < l → l ≠ k → harmon l u = 0) (T : ℝ) :
    let z := oscK k T • harmon k u
    cVec (u T) = harmon 0 u + (z + star z) := by
  have mean : harmon 0 u = cVec (circleMean u) :=
    funext (harmon_freq_zero hu.continuous)
  have tr := trig_carrier k (harmon k u)
  have e := hu.ext_harmon ((Trig.const (circleMean u)).add tr) (fun l hl ↦ by
    rw [harmon_add continuous_const tr.continuous, harmon_const, harmon_carrier,
      ite_eq_right (show l ≠ -k by omega), add_zero]
    split
    · subst l
      rw [ite_eq_right (Ne.symm hk.ne'), add_zero, ← mean]
    · rw [zero_add]
      split
      · subst l; rfl
      · exact h l (by omega) ‹_›)
  dsimp only
  rw [congrFun e T, map_add, ← mean]
  congr 1
  funext i
  simp [ofReal_carrier]

omit [Reduced.ReducedAPI] [Radiation] in
lemma single_col (hk : 0 < k)
    (hc : ∀ l, 0 < l → l ≠ k → Quart.mode (r.probe t) j n l = 0) (T x) :
    let z := oscK k T • Quart.mode (r.probe t) j n k x
    cVec (column (r.probe t) j n (tx T x)) = Quart.mode (r.probe t) j n 0 x + (z + star z) :=
  single ((h.strum h.inside).trig x) hk
    (fun l hl hl' ↦ congrFun (hc l hl hl') x) T

variable (s : Settled r t A 1)
include s

lemma first_mode (hn : 1 ≤ N) (j) (hk : 0 < k) :
    Quart.mode (r.probe t) j 1 k = if k = 1 then Quart.first A y j else 0 :=
  (h.one hn hk (s j k hk) (fun _ ↦ s false k hk)).2

lemma lead_mode (hn : 1 ≤ N) (j) :
    Quart.mode (r.probe t) j 1 1 = Quart.first A y j :=
  (h.first_mode s hn j one_pos).trans (ite_eq_left rfl)

lemma matches_low (hn : 1 ≤ n) (hN : n ≤ N) (hn' : n < 4) :
    Match n (c.axisFrame t) A y (r.probe t) where
  valid := h.room.core.axisFrame_valid (dia_time (h.room.dia (Shell.here h.inside)))
  profile := h.profile
  sm_y := h.round
  sm_U := h.probe_cd h.inside
  per _ _ _ x := ((h.strum h.inside).trig x).periodic
  resid j i hi x := (h.frozen_col h.room h.oil h.inside x (hi.trans_lt hn')).trans
    (h.through i (Nat.lt_succ_of_le (hi.trans hN)) j (by cases j <;> decide) t h.inside x)
  base j x := by
    cases j
    · simp only [column, jetCol_zero, Bool.false_eq_true, ↓reduceIte, Roll.probe]
      rw [congrFun h.U_anchor]
      change c.frozen t = c.base (c.center t)
      have ht : |t| < c.maxT := (dia_time (h.room.dia (Shell.here h.inside)))
      rw [frozen, h.room.core.chart_center ht]
    · exact h.mild.U_z h.toFree (stage_slab h.inside x) _
  lead j T x := by
    have hl := hn.trans hN
    dsimp only
    rw [h.single_col (k:=1) one_pos (fun l pl ne ↦ by rw [h.first_mode s hl j pl, ite_eq_right ne]),
      h.mean_one, h.lead_mode s hl, Pi.zero_apply, zero_add]

omit s [Reduced.ReducedAPI] [Radiation] in
lemma second_echo (hk : 0 < k)
    (hv : Landing r t A j 2 k L)
    (hu : j = true → Landing r t A false 2 k 0) :
    Echo k (Quart.mode (r.probe t) j 2 k) 0 L := by
  have e : entry A y j 2 k = 0 := by cases j <;> funext d <;> simp [entry, onset]
  rw [← e]
  exact h.echo (.inr rfl) hk hv hu

lemma two [Quart.Theory] (hn : 2 ≤ N) (hk : 0 < k)
    (hv : Landing r t A j 2 k L)
    (hu : j = true → Landing r t A false 2 k 0) :
    (∀ d, rad d = 1 → L d = 0) ∧
    (k ≠ 2 → Quart.mode (r.probe t) j 2 k = 0) :=
  Quart.Theory.vanish (h.matches_low s (by decide) hn (by decide)) j hk
    (Echo.extra hv).smooth.continuousOn
    (h.second_echo hk hv hu).outgoing

end Glow

/-! ### Third columns and far reading -/

lemma slice_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {a : ℤ} (hf : Fall d a f) (ht : |t| < d) :
    ContDiff ℝ ∞ (vSec f t) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    (hf.smooth (z:=tx t x) ht).comp x (contDiffAt_const.tx contDiffAt_id)

lemma slice_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {a : ℤ} (hf : Fall d a f) (ht : |t| < d) (i) :
    pd i (vSec f t) = vSec (pd i.succ f) t :=
  funext fun x ↦ pd_tx_right ((hf.smooth (z:=tx t x) ht).differentiableAt (by simp)) i

lemma slice_pd_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {a : ℤ} (hf : Fall d a f) (ht : |t| < d) (i) :
    Decay (a-1) (pd i (vSec f t)) := by
  rw [slice_pd hf ht]
  simpa using (hf.deriv_space i).decay ht

lemma chirp_decay (k : ℤ) : Decay 0 (chirp k) :=
  .bounded 1 (.of_forall fun x ↦ by simp [chirp])

def hook (k : ℤ) (i : Fin 3) (x : V 3) : ℂ :=
  I*k*pd i innerPhase x

/-- In a first derivative we get the leading order by differentiating
the deposited oscillation. -/
structure Wake (k : ℤ) (u : V 3 → Z) : Prop where
  decay : Decay (-1) u
  defect (i : Fin 3) : Decay (-2) (fun x ↦ pd i u x - hook k i x • u x)

lemma wake {f : V 4 → Z} {u : V 3 → Z} (hf : Fall d (-1) f) (ht : |t| < d)
    (e : ∀ x, u x = chirp k x • f (tx t x)) :
    Wake k u := by
  rw [show u = chirp k • vSec f t from funext e]
  constructor
  · exact ((chirp_decay k).smul (hf.decay ht)).mono (by norm_num)
  · intro i
    refine (((chirp_decay k).smul (slice_pd_decay hf ht i)).eq (g := fun x ↦
      pd i (chirp k • vSec f t) x - hook k i x • (chirp k • vSec f t) x) ?_).mono (by norm_num)
    intro x
    have dx := innerPhase_cd.differentiable (by simp) x
    have dy := hasDerivAt_oscK k (innerPhase x)
    have dxy : DifferentiableAt ℝ (chirp k) x := dy.differentiableAt.comp x dx
    have e : pd i (chirp k) x = hook k i x * chirp k x := by
      change pd i (oscK k ∘ innerPhase) x = _
      rw [pd_comp dy.differentiableAt dx, dy.hasFDerivAt.fderiv]
      simp [hook, chirp, real_smul]
      ring
    unfold pd at *
    rw [fderiv_smul dxy ((slice_cd hf ht).differentiable (by simp) x)]
    simp [e, smul_smul]

lemma fall_twist {f : V 4 → Z} {u : V 4 → ℝ} (hf : Fall d (-1) f) (hu : Fall d 0 u)
    (c : ℂ) :
    Fall d (-1) (fun z ↦ (c*u z) • f z) := by
  refine Fall.pi fun i ↦ ?_
  exact ((Fall.const c).mul (hu.clm ofRealCLM)).mul (hf.clm (.proj _))

/-- Additional orders needed at column 3. -/
structure Surf (d : ℝ) (r : Roll duo) : Prop where
  ring {n : ℕ} (hn : n < 4) (j k) : Fall d (-1) (r.ring j n k)
  phase {n : ℕ} (hn : n < 4) : Fall d 1 (column r.χ false n)
  phase_var {n : ℕ} (hn : n < 3) : Fall d 0 (column r.χ true n)
  mean (j : Bool) : Fall d (if j then -1 else 0) (column r.M j 2)

namespace Glow

variable (h : c.Glow d m f r 3 t A y) (w : Surf d r)
include h w

lemma hook_decay (k i) : Decay 0 (hook k i) := by
  have e : vSec (column r.χ false 0) t = innerPhase :=
    funext fun x ↦ by simp [vSec, column, jetCol_zero, h.χz]
  have q := (Decay.const (I*k)).mul (slice_pd_decay (w.phase (n:=0) (by decide))
    h.inside i).complex
  rw [e] at q
  exact q.mono (by norm_num)

lemma pd_decay {u : V 3 → Z} (hu : Wake k u) (i) : Decay (-1) (pd i u) :=
  (((hu.defect i).mono (by norm_num : (-2:ℝ) ≤ -1)).add
    (((h.hook_decay w k i).smul hu.decay).mono (by norm_num))).eq fun _ ↦ sub_add_cancel ..

lemma two_wake (j) : Wake 2 (Quart.mode (r.probe t) j 2 2) := by
  have g (b) := w.ring (n:=2) (by decide) b 2
  refine wake (f := r.dry j 2 2) ?_ h.inside (fun x ↦ ?_)
  · cases j
    · exact (g false).congr fun z hz ↦ by
        rw [h.mild.dry_low h.toFree hz (by decide) (.inr rfl)]
        simp
    · exact ((g true).add (fall_twist (g false) (w.phase_var (n:=0) (by decide))
        (I*((2:ℤ):ℂ)))).congr fun z hz ↦
          (h.mild.dry_low h.toFree hz (by decide) (.inr rfl)).symm
  · simp only [Roll.quart, ← Roll.play, sp_tx]

omit h w in
abbrev secular (r : Roll duo) (t : ℝ) := vSec (column r.χ false 2) t

omit h w in
abbrev shift (r : Roll duo) (t : ℝ) := vSec (column r.χ true 2) t

omit h w in
abbrev rest (r : Roll duo) (t : ℝ) (A : V 3 → Z) (y : V 3 → ℝ) :=
  Quart.remainder (r.probe t) A y (secular r t)

variable [Reduced.ReducedAPI] [Radiation] (s : Settled r t A 1)
include s

omit h w s in
def shelf (r : Roll duo) (j : Bool) (z : V 4) :=
  r.ring j 3 1 z + if j then
    (I * column r.χ true 0 z) • r.ring false 3 1 z +
    (I * column r.χ true 2 z) • r.ring false 1 1 z
  else 0

omit w in
lemma rest_eq (j x) :
    rest r t A y j x = chirp 1 x • shelf r j (tx t x) := by
  have e := h.mild.dry_three (j:=j) h.toFree (h.slab_t (x:=x))
  rw [rest, Quart.remainder, ← h.lead_mode s (by decide), shelf, ← e]
  simp only [Roll.quart, ← Roll.play, sp_tx, secular, vSec, smul_sub]
  rw [smul_comm (chirp 1 x) (I*_)]

lemma rest_wake (j) : Wake 1 (rest r t A y j) := by
  have g (b) := w.ring (n:=3) (by decide) b 1
  refine wake ?_ h.inside (h.rest_eq s j)
  cases j
  · exact (g false).congr fun _ _ ↦ by simp [shelf]
  · exact (g true).add ((fall_twist (g false) (w.phase_var (n:=0) (by decide)) I).add
      (fall_twist (w.ring (n:=1) (by decide) false 1) (w.phase_var (n:=2) (by decide)) I))

variable (l : Landing r t A true 3 1 L)
include l

omit h w s l [Reduced.ReducedAPI] [Radiation] in
lemma coasts_signal (ha : Cap A) (hb : Cap L) (γ : V 3 → ℝ) (hx : x ≠ 0) :
    Quart.signal A L γ x =
      coasts 1 0 L x + (I * γ x) • coasts 1 A 0 x := by
  rw [(coasts_far Cap.zero hb hx 1).2, (coasts_far ha Cap.zero hx 1).2]
  simp only [sky, Pi.zero_apply, ite_self, zero_add, smul_zero, add_zero, mul_one, Quart.signal]
  rw [smul_comm (I*_) (radOsc _ _), smul_add]

lemma read_far : Decay (-2) (fun x ↦ rest r t A y true x -
    (I * y (label x)) • rest r t A y false x - Quart.signal A L (shift r t) x) := by
  have lead : Echo 1 (r.bell t false 1 1) A 0 := s false 1 one_pos
  have far : Echo 1 (r.bell t true 3 1) 0 L := l
  have sh : Decay 0 (fun x ↦ I * shift r t x) :=
    ((Decay.const I).mul ((w.phase_var (n:=2) (by decide)).decay h.inside).complex).mono
      (by norm_num)
  refine (far.error.add ((sh.smul lead.error).mono (by norm_num))).congr ?_
  filter_upwards [horizon] with x hx
  rw [coasts_signal lead.incident far.extra _ (horizon_avoid hx),
    h.rest_eq s true, h.rest_eq s false]
  simp only [shelf, shift, vSec, Roll.bell, h.agreement _ hx, Bool.false_eq_true,
    ↓reduceIte, add_zero, smul_sub, smul_add, smul_comm (chirp 1 x) (I*_)]
  abel

omit h w s l [Reduced.ReducedAPI] [Radiation] in
lemma hook_signal (ha : Cap A) (hb : Cap L) (γ : V 3 → ℝ) (hx : 2 < rad x) (i) :
    hook 1 i x • Quart.signal A L γ x =
      (-I * label x i) • Quart.signal A L γ x := by
  rcases lt_or_ge (label x 2) (9/10) with hc | hc
  · have d := label_unit (horizon_avoid hx)
    simp [Quart.signal, ha.support _ d hc, hb.support _ d hc]
  simp [hook, (horizon_phase hx hc).2]

lemma read_pd (i) : Decay (-2) (fun x ↦ pd i (rest r t A y true) x -
      (I * y (label x)) • pd i (rest r t A y false) x -
      (-I * label x i) • Quart.signal A L (shift r t) x) := by
  have hd := (h.round.decay (d:=label) (fun _ ↦ label_unit)).complex.const_smul I
  have e := (hd.smul ((h.rest_wake w s false).defect i)).mono (zero_add _).le
  have e' := ((h.hook_decay w 1 i).smul (h.read_far w s l)).mono (zero_add _).le
  refine ((((h.rest_wake w s true).defect i).sub e).add e').congr ?_
  filter_upwards [horizon] with x hx
  rw [← hook_signal ⟨h.profile.smooth, h.profile.cap⟩ (Echo.extra l) _ hx i]
  simp only [smul_eq_mul, smul_sub, smul_comm (hook 1 i x) (I*_)]
  abel

lemma far_three :
    FarThree (r.probe t) A y L (secular r t) (shift r t) := by
  have hp := w.phase (n:=2) (by decide)
  refine {
    cd := slice_cd hp h.inside
    order := (hp.decay h.inside).mono (by norm_num)
    pd1 := fun i ↦ (slice_pd_decay hp h.inside i).mono (by norm_num)
    pd2 := fun i j ↦ ?_
    rem := fun j ↦ (h.rest_wake w s j).decay
    rem_pd := fun j ↦ h.pd_decay w (h.rest_wake w s j)
    read := h.read_far w s l
    read_pd := h.read_pd w s l }
  rw [secular, slice_pd hp h.inside]
  exact (slice_pd_decay (hp.deriv_space j) h.inside i).mono (by norm_num)

omit l s [Reduced.ReducedAPI] [Radiation] in
lemma two_mean (j) :
    ∃ u, Quart.mode (r.probe t) j 2 0 = vSec u t ∧ Fall d (if j then -1 else 0) u := by
  refine ⟨_, ?_, (w.mean j).clm cVec⟩
  rw [Roll.quart]
  exact funext fun x ↦ h.pitch_mean h.slab_t

omit l in
lemma far_two [Quart.Theory] (v : Settled r t A 2) : FarTwo (r.probe t) where
  modes j := h.single_col (k:=2) (by decide) (fun l pl ↦
    (h.two s (by decide) pl (v j l pl) (fun _ ↦ v false l pl)).2)
  mean j := by
    obtain ⟨u,e,g⟩ := h.two_mean w j
    rw [e]
    exact (g.decay h.inside).mono (by cases j <;> norm_num)
  mean_pd j i := by
    obtain ⟨u,e,g⟩ := h.two_mean w j
    rw [e]
    exact (slice_pd_decay g h.inside i).mono (by cases j <;> norm_num)
  two j := by
    have p : (0:ℤ) < 2 := by decide
    exact (h.second_echo p (v j _ p) (fun _ ↦ v false _ p)).decay
  two_pd j := h.pd_decay w (h.two_wake w j)

theorem full [Quart.Theory] (v : Settled r t A 2) :
    Quart.Full (c.axisFrame t) A y L (r.probe t) where
  toMatch := h.matches_low s (by decide) le_rfl (by decide)
  cont := (Echo.extra l).smooth.continuousOn
  cap := (Echo.extra l).support
  two := h.far_two w s v
  three := ⟨_, _, h.far_three w s l⟩

end Glow

/-! ## Importing the corners -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Tail

/-- Time freezing preserves far shape. -/
lemma hold_far {f : V 4 → E} (hf : FarShape d f) (ht : |t| < d) :
    FarShape d (fun z ↦ f (tx t (sp z))) := by
  obtain ⟨d',ht,hd⟩ := exists_between ht
  obtain ⟨k,g,hg⟩ := hf.model hd
  let r : ℝ × V 4 → ℝ × V 4 := fun x ↦ (x.1, tx t (sp x.2))
  have hr : ContDiff ℝ ∞ r :=
    contDiff_fst.prodMk (contDiff_const.tx contDiff_snd.sp)
  have maps : Set.MapsTo r (farDom d) (farDom d') := by
    rintro ⟨p,z⟩ ⟨hp,a,-⟩
    refine ⟨hp, ?_, ht⟩
    simpa [r, ann, rz] using a
  exact FarShape.mk (fun x L ↦ g (r x,L))
    (fun x hx L ↦
      (hg.smooth _ (maps hx) L).comp x (hr.contDiffAt.prodMk contDiffAt_const))
    (fun _ hx ↦ hg.poly _ (maps hx))
    (fun p z hz hp ↦ by
      simpa [r] using hg.rep _ _ (maps hz) hp)

def scarf (A : V 3 → E) (p : ℝ) (z : V 4) :=
  (fringe (ratio p z) * (kap p z / rz z)) • A (dir (sp z))

lemma scarf_cd {A : V 3 → E} (hA : RoundSm A)
    {p z} (hp : 0 ≤ p) (hk : 0 < kap p z) :
    ContDiffAt ℝ ∞ (Function.uncurry (scarf A)) (p,z) := by
  by_cases h : sp z = 0
  · have h5 : 4/5 < ratio p z := by rw [ratio_eq hp hk h]; norm_num
    refine (contDiffAt_const (c:=0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt (ratio_cd hk).continuousAt h5] with y hy
    simp [Function.uncurry, scarf, fringe_eq_zero hy.le]
  have hr : 0 < rz z := rad_pos_iff.mpr h
  exact ((fringe_cd.comp_contDiffAt _ (ratio_cd hk)).mul
      ((contDiffAt_kap hk).div ((contDiffAt_rz hr).comp (g:=rz) (p,z) contDiffAt_snd) hr.ne')).smul
    ((hA _ (rad_dir h)).comp (p,z)
      ((contDiffAt_dir h).comp (g:=dir) (p,z) contDiffAt_snd.sp))

lemma scarf_far (A : V 3 → E) {p : ℝ} (hp : 0 < p) (z) :
    scarf A 1 (sh p⁻¹ z) = scarf A p z := by
  simp only [scarf, ratio, sp_sh, dir_smul (inv_pos.mpr hp), kap_far hp,
    rz_sh (inv_pos.mpr hp).le, one_div, inv_div, ← div_eq_inv_mul,
    div_div_div_cancel_right₀ hp.ne']

/-- A radial limit with smooth value identifies the leading term uniformly. -/
lemma recede [CompleteSpace E] {A : V 3 → E} (hA : RoundSm A)
    {f : V 4 → E} (hf : Fall d (-1) f) (ht : |t| < d)
    (lim : ∀ z, ann 0 z → Tendsto (fun p ↦
      let w := sh p⁻¹ z
      kap 1 w • f (tx t (sp w))) (𝓝[>] 0) (𝓝 (A (dir (sp z))))) :
    Decay (-2) (fun x ↦ f (tx t x) - (rad x)⁻¹ • A (dir x)) := by
  have cap : FarShape d (scarf A 1) :=
    FarShape.mk (k:=0) (fun x _ ↦ scarf A x.1 x.2)
      (fun _ hx _ ↦ scarf_cd hA hx.1 hx.2.1.kap_pos)
      (fun _ _ ↦ .const _) (fun _ _ _ hp ↦ scarf_far A hp _)
  let g (z : V 4) := kap 1 z • f (tx t (sp z)) - scarf A 1 z
  have frozen : FarShape d (fun z ↦ kap 1 z • f (tx t (sp z))) := by
    simpa [kap,rz] using hold_far hf ht
  have gs : FarShape d g :=
    ((Fall.of_shape frozen).sub (Fall.of_shape cap)).shape
  have gf : Fades d g := by
    intro z hz ha
    have c0 : scarf A 0 z = A (dir (sp z)) := by
      have h := ha.kap_pos
      rw [kap_zero] at h
      simp [scarf, ratio, div_self h.ne', fringe_eq_one (show (0:ℝ) ≤ 7/10 by norm_num)]
    have cs : Tendsto (fun p ↦ scarf A 1 (sh p⁻¹ z)) (𝓝[>] 0) (𝓝 (A (dir (sp z)))) := by
      rw [← c0]
      refine ((scarf_cd hA le_rfl ha.kap_pos).continuousAt.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds
          (tendsto_id.prodMk_nhds tendsto_const_nhds))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (scarf_far A hp z).symm
    simpa [g] using (lim z ha).sub cs
  have fg : Fall d (-1) g := by simpa [Fall] using gs.gain gf
  refine (((Fall.inv_kap.smul fg).decay ht).mono (by norm_num)).congr ?_
  filter_upwards [horizon] with x hx
  have hk : ratio 1 (tx t x) ≤ 7/10 := by
    have h := rz_le_kap 1 (tx t x)
    rw [rz_tx] at h
    rw [ratio, div_le_iff₀ (kap_one_pos _)]
    linarith
  simp only [vSec, g, scarf, fringe_eq_one hk, sp_tx, rz_tx, one_mul]
  rw [smul_sub, inv_smul_smul₀ (kap_one_pos _).ne', smul_smul, div_eq_mul_inv,
    inv_mul_cancel_left₀ (kap_one_pos _).ne']

end Tail

lemma harmon_limit {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → ℝ → Ten ℝ}
    {v : ℝ → Ten ℝ} (ht : ∀ p, Trig m (u p))
    (hl : ∀ θ, Tendsto (fun p ↦ u p θ) l (𝓝 (v θ))) (k) :
    Tendsto (fun p ↦ harmon k (u p)) l (𝓝 (harmon k v)) := by
  rw [harmon_eq (Trig.of_tendsto (.of_forall ht) hl)]
  simp only [harmon_eq (ht _)]
  exact ((tuneMap m k).continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr fun _ ↦ hl _)

/-- Corner reading on the outer face, at a fixed value of the formal log. -/
structure Sound (D : Story) (ℓ t : ℝ) (n : ℕ) (k : ℤ) (a b : V 3 → Z) : Prop where
  incident : Cap a
  extra : Cap b
  corner (x : V 3) (hx : x ≠ 0) : ∃ u : ℝ → Ten ℝ,
    (∀ θ, Tendsto (fun p : ℝ ↦ outside n (hem D θ) ℓ (tx t (p • x))) (𝓝[>] 0) (𝓝 (u θ))) ∧
    harmon k u = edgeSum a b (dir x)

namespace Concert

variable {H D : Story} {K : ℕ} {r : Roll (Panel K)} {ℓ : ℝ}
    (h : c.Concert d m f H D r)
include h

lemma land (ht : |t| < d) (hn : n < 4)
    (q : Sound (lane j H D) ℓ t n k a b) :
    Echo k ((r.slice ℓ).bell t j n k) a b := by
  refine ⟨q.incident, q.extra, ?_⟩
  have ea := q.incident.smooth
  have eb := q.extra.smooth
  have e : RoundSm (edgeSum a b) := fun d hd ↦
    ((ea (-d) ((rad_neg _).trans hd)).comp d contDiffAt_id.neg).add
      ((eb _ hd).sub (ea _ hd))
  refine ((((chirp_decay k).smul
    (recede e (h.ring_low ℓ j hn k) ht ?_))).mono (zero_add _).le).congr ?_
  · intro z ha
    have hz : sp z ≠ 0 := rad_pos_iff.mp (by simpa [rz] using ha.kap_pos)
    obtain ⟨u,hu,he⟩ := q.corner _ hz
    rw [← he]
    let v := tx t (sp z)
    have va : ann 0 v := by simpa [ann, v, rz] using ha
    let w (p : ℝ) := sh p⁻¹ v
    have sw (p) : slab d (w p) := ht
    have i (θ) := ((h.hem j θ).corner (z:=v) ht va hn ℓ (u θ)).mp
      (by simpa [v] using hu θ)
    let y (p θ) := kap 1 (w p) • column (r.slice ℓ).A j n (w p,θ)
    have yl (θ) : Tendsto (fun p ↦ y p θ) (𝓝[>] 0) (𝓝 (u θ)) :=
      (i θ).congr fun p ↦ by
        dsimp only [y]
        rw [h.col_A (sw p) j θ (h.hem j θ), smul_inv_smul₀ (kap_one_pos _).ne']
    refine (harmon_limit (fun p ↦
      ((h.playing ℓ).A_trig_col (sw p)).const_smul _) yl k).congr ?_
    intro p
    simp [harmon_smul, w, v, kap, rz, Roll.ring]
  · filter_upwards [horizon] with x hx
    rw [smul_sub, coasts_chirp q.incident q.extra hx]
    rfl

end Concert

lemma eventual_punct {z} (hz : slab d z) (hr : 0 < rz z) :
    ∀ᶠ p in 𝓝[>] 0, punct d (sh p z) := by
  have h : ∀ᶠ p : ℝ in 𝓝 0, |z 0| + 2*(p * rz z) < d :=
    (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_id.mul continuousAt_const))).eventually_lt continuousAt_const
      (by simpa [slab] using hz)
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with p hp e
  change 0 < p at hp
  unfold punct Polar.diamond
  rw [rz_sh hp.le]
  exact ⟨e, mul_pos hp hr⟩

lemma corner_gain [CompleteSpace E] {u : ℝ → V 4 → E} (hu : BShape d u)
    (hn : n < 3) (hw : OutWeak d 3 u) (ℓ : ℝ) :
    Fall d (-1) (inside n u ℓ) := by
  have hn' : n < 4 := hn.trans (by decide)
  rw [Fall, neg_neg]
  simpa using (hu.inside_low hn' ℓ).gain (fun z hz ha ↦ by
    refine (hu.corner hz ha hn' ℓ 0).mp ?_
    refine tendsto_const_nhds.congr' ?_
    have hr : 0 < rz z := by simpa using ha.kap_pos
    filter_upwards [eventual_punct hz hr] with p hp
    have tr := hu.outside_trace hp ((hw _ hp).mono hn.le)
    exact (congrFun (tr.unique (Trace.trace_zero_iff.mpr ((hw _ hp).mono hn))) ℓ).symm)

lemma Concert.surf {H D : Story} {K : ℕ} {r : Roll (Panel K)}
    (h : c.Concert d m f H D r)
    (hm : OutWeak d 3 (gum D))
    (hp : OutWeak d 3 (weave D)) (ℓ) :
    Surf d (r.slice ℓ) where
  ring hn j k := h.ring_low ℓ j hn k
  phase hn := h.phase_low ℓ _ hn
  phase_var {n} hn := (Fall.radius.smul (corner_gain (h.silk true) hn hp ℓ)).congr
    fun _ hz ↦ (h.col_χ h.room hz true (h.silk true) n ℓ).symm
  mean
    | false => h.mean_low ℓ _ (by decide)
    | true => (corner_gain (h.meal true) (by decide) hm ℓ).congr
        fun _ hz ↦ (h.col_M h.room hz true (h.meal true) 2 ℓ).symm

end Cove

namespace Cove

open SmoothBranching.Stab.Laser.Columns Branching.Stab.Laser.Quart SmoothBranching.Stab.Laser.Quart

/-! ## Outer-face hypothesis and law -/

variable {c : Cove} {d t ℓ : ℝ} {n : ℕ} {j : Bool} {H D : Story}

def pattern (c : Cove) (j : Bool) (A : DomeAmp) : WaveFn :=
  if j then 0 else c.dawn A

/-- Outer amplitude expansion through order `n`: leading term b times
`w`, plus term `v` at order `n`. -/
def Hue (d : ℝ) (n : ℕ) (H : Story) (w : WaveFn) (v : ℝ → WaveFn) :=
  ∀ z, punct d z → ∀ θ, Trace n (fun b ↦ (H b).2.2 (z,θ) - b • w (z,θ))
    (fun ℓ ↦ v ℓ (z,θ))

abbrev Tint (d : ℝ) (n : ℕ) (H : Story) (w : WaveFn) :=
  Hue d n H w 0

lemma Hue.lower {w v} (h : Hue d n H w v) {m : ℕ} (hm : m < n) :
    Tint d m H w :=
  fun _ hz θ ↦ Trace.trace_zero_iff.mpr ((h _ hz θ).weak.mono hm)

lemma Tint.down {w} (h : Tint d n H w) {m : ℕ} (hm : m ≤ n) :
    Tint d m H w := by rcases hm.eq_or_lt with rfl|g; exact h; exact h.lower g

lemma rho_read_cd {z} (h : 0 < rz z) : ContDiffAt ℝ ∞ (fun b ↦ rho b z) 0 :=
  (contDiffAt_kap (by simpa using h)).comp
    (f := fun b : ℝ ↦ (b^4,z)) 0 ((contDiffAt_id.pow 4).prodMk contDiffAt_const)

lemma rho_read {z} (h : 0 < rz z) :
    Trace 0 (fun b ↦ rho b z) (fun _ ↦ rz z) := by
  simpa [rho] using (LogJet.plain (rho_read_cd h)).leading

lemma Hue.corner {w v z θ} (h : Hue d n H w v)
    (s : BShape d (hem H θ)) (hz : punct d z) (hn : n < 4) (ℓ : ℝ) :
    outside n (hem H θ) ℓ z =
      rz z • (if n = 1 then w (z,θ) else 0) + rz z • v ℓ (z,θ) := by
  obtain ⟨_,hg⟩ := s.outer
  have jet := (hg z hz).jet
  let u := w (z,θ)
  let q b := rho b z • b • u
  have cq : ContDiffAt ℝ ∞ q 0 := (rho_read_cd hz.2).smul
    (contDiffAt_id.smul contDiffAt_const)
  have tr : Trace n (fun b ↦ hem H θ b z - q b) (fun ℓ ↦ rz z • v ℓ (z,θ)) := by
    simpa [smul_sub, q, hem, u] using (rho_read hz.2).smul (h z hz θ)
  have e := congrFun (((jet.sub (LogJet.plain cq)).trace_of_weak tr.weak).unique tr) ℓ
  rw [coeffD_sub (jet.smooth ℓ) cq] at e
  rw [outside, jet.lcoeff_eq, sub_eq_iff_eq_add'.mp e]
  congr 1
  have cg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ kap p.1 z • p.2 • u) (0,0) :=
    ((contDiffAt_kap (by simpa using hz.2)).comp (f := fun p : ℝ × ℝ ↦ (p.1,z)) _
      (contDiffAt_fst.prodMk contDiffAt_const)).smul
      (contDiffAt_snd.smul contDiffAt_const)
  have eq : coeffD n q = coeffD n (fun b ↦ rz z • b • u) := by
    simpa [q,rho] using coeffD_freeze cg hn 1
  have ed : deriv (fun b : ℝ ↦ b • u) = fun _ ↦ u :=
    funext fun b ↦ by simpa using ((hasDerivAt_id b).smul_const u).deriv
  rw [eq, coeffD_const_smul]
  congr 1
  clear e tr
  cases n with
  | zero => simp [coeffD_zero]
  | succ n =>
    rw [coeffD_succ, ed, coeffD_const]
    cases n <;> simp [u]

def along (w : WaveFn) (t : ℝ) (x : V 3) (θ p : ℝ) :=
  rz (tx t (p • x)) • w (tx t (p • x), θ)

lemma band_unit {x : V 3} (hx : rad x = 1) (B t k) :
    band B t k x = harmon k (fun θ ↦ B ((t,x),θ)) := by rw [band, dir_eq hx]

lemma band_zero (t k) : band 0 t k = 0 :=
  funext fun _ ↦ harmon_zero _

def refraction (A : DomeAmp) (t : ℝ) (d : V 3) :=
  A (t,-d) - A (t,d)

structure Prism (c : Cove) (d : ℝ) (A : DomeAmp) : Prop where
  profile (t : ℝ) (ht : |t| < d) : Profile (c.axisFrame t) (domeSlice A t)
  run {t : ℝ} (ht : |t| < d) {x : V 3} (hx : x ≠ 0) (θ) :
    Tendsto (along (c.dawn A) t x θ) (𝓝[>] 0)
      (𝓝 (carrier 1 (refraction A t (dir x)) θ))

structure Flare (c : Cove) (d : ℝ) (B : Screen) : Prop where
  cap {t : ℝ} (ht : |t| < d) (k) : Cap (band B t k)
  song (u : SkyPt) (hu : Dome d u) :
    ∃ m n, Musical m n (fun θ ↦ B (u,θ))
  run {t : ℝ} (ht : |t| < d) {x : V 3} (hx : x ≠ 0) (θ) :
    Tendsto (along (c.beam B) t x θ) (𝓝[>] 0)
      (𝓝 (B ((t,dir x),θ)))

lemma Flare.zero : c.Flare d 0 where
  cap _ k := by rw [band_zero]; exact .zero
  song _ _ := ⟨0,0,.zero⟩
  run := by
    intro t ht x hx θ; unfold along; simp

lemma Flare.vanish {B : Screen} (g : c.Flare d B)
    (h : ∀ t, |t| < d → ∀ k : ℤ, 0 < k → ∀ x, rad x = 1 → band B t k x = 0) :
    ∀ u, Dome d u → ∀ θ, B (u,θ) = 0 := by
  rintro ⟨t,x⟩ hu θ
  obtain ⟨m,n,hM⟩ := g.song _ hu
  rw [← show (∑ k ∈ Finset.Ioc (0:ℤ) m, carrier k
      (harmon k (fun θ ↦ B ((t,x),θ))) θ) = B ((t,x),θ) from
      hM.trig.sum_carrier hM.mean θ]
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [← band_unit hu.2, h _ hu.1 k (Finset.mem_Ioc.mp hk).1 _ hu.2, carrier_zero]

variable {A : DomeAmp} {B : ℝ → Screen} {k : ℤ}

lemma Hue.sound
    (h : Hue d n H (c.pattern j A) (fun ℓ ↦ c.beam (B ℓ)))
    (s : ∀ θ, BShape d (hem H θ))
    (p : c.Prism d A) (g : c.Flare d (B ℓ))
    (ht : |t| < d) (hn : n < 4) (hk : 0 < k) :
    Sound H ℓ t n k (launchpad (domeSlice A t) j n k) (band (B ℓ) t k) where
  incident := by
    unfold launchpad onset
    split_ifs
    · exact .zero
    · exact ⟨(p.profile _ ht).smooth, (p.profile _ ht).cap⟩
    · exact .zero
  extra := g.cap ht k
  corner x hx := by
    let r := if n = 1 ∧ j = false then refraction A t (dir x) else 0
    let u := (t,dir x)
    obtain ⟨m,l,hM⟩ := g.song u ⟨ht,rad_dir hx⟩
    refine ⟨fun θ ↦ carrier 1 r θ + B ℓ (u,θ), ?_, ?_⟩
    · intro θ
      have tr : Tendsto (fun p : ℝ ↦ if n = 1 then along (c.pattern j A) t x θ p else 0)
          (𝓝[>] 0) (𝓝 (carrier 1 r θ)) := by
        by_cases hn : n = 1
        · cases j
          · simpa [hn, pattern, r] using p.run ht hx θ
          · simp [hn, pattern, r, along]
        · simp [hn, r]
      refine (tr.add (g.run ht hx θ)).congr' ?_
      have hz := eventual_punct (z:=tx t x) ht (by simpa using rad_pos_iff.mpr hx)
      filter_upwards [hz] with p hp
      rw [sh_tx] at hp
      rw [h.corner (s θ) hp hn]
      split <;> simp [along]
    · rw [harmon_add (trig_carrier _ _).continuous hM.trig.continuous, harmon_carrier,
        ite_eq_right (show k ≠ -1 by omega), add_zero, edgeSum, band_unit (rad_dir hx)]
      cases j
      · by_cases h : n = 1
        · by_cases k1 : k = 1
          · simp [r,h,u,k1,refraction,launchpad,onset,domeSlice]
            abel
          · simp [k1,launchpad,onset,u]
        · simp [h,launchpad,onset,r,u]
      · simp [launchpad,r,u]

lemma Tint.sound (h : Tint d n H (c.pattern j A))
    (s : ∀ θ, BShape d (hem H θ)) (p : c.Prism d A)
    (ht : |t| < d) (hn : n < 4) (hk : 0 < k) :
    Sound H ℓ t n k (launchpad (domeSlice A t) j n k) 0 := by
  have h' : Hue d n H (c.pattern j A) (fun _ ↦ c.beam 0) := by
    rw [map_zero]
    exact h
  rw [← band_zero t k]
  exact Hue.sound (B:=fun _ ↦ 0) h' s p Flare.zero ht hn hk

/-- Matching differential of blended phase to a prescribed angular profile.
We only test outside radius 2. -/
structure TintSky (d : ℝ) (D : Story) (Y : SkyPt → ℝ) : Prop where
  smooth (t : ℝ) (ht : |t| < d) : RoundSm (domeSlice Y t)
  offset (t : ℝ) (ht : |t| < d) (x : V 3) (hx : 2 < rad x) :
    Trace 0 (fun b ↦ kap 1 (tx t x) * weave D b (sh (b^4) (tx t x)))
      (fun _ ↦ Y (t,label x))

structure Preview (c : Cove) (d : ℝ) (j : Bool) (n : ℕ) (A : DomeAmp)
    (Y : SkyPt → ℝ) (B : ℝ → Screen) (f : MeanFn) (H D : Story)
    (ℓ : ℝ) : Prop where
  prism : c.Prism d A
  sky : TintSky d D Y
  flare : c.Flare d (B ℓ)
  through (i : Bool) : At d .int (n+1) (c.reaction f H D i)
  top : Hue d n (lane j H D) (c.pattern j A) (fun s ↦ c.beam (B s))
  side : Tint d (min n 2) (lane (!j) H D) (c.pattern (!j) A)

namespace Preview

variable {f : MeanFn} {Y : SkyPt → ℝ} {m K : ℕ} {r : Roll (Panel K)}

section
variable (p : c.Preview d j n A Y B f H D ℓ)
    (h : c.Concert d m f H D r) (ht : |t| < d)
include p h ht

lemma landing (hn : n < 4) (hk : 0 < k) :
    Landing (r.slice ℓ) t (domeSlice A t) j n k (band (B ℓ) t k) :=
  h.land ht hn (p.top.sound (h.hem j) p.prism p.flare ht hn hk)

lemma side_landing (hn : n ≤ 2) (hk : 0 < k) (hj : j = true) :
    Landing (r.slice ℓ) t (domeSlice A t) false n k 0 := by
  subst j
  have hn' := hn.trans_lt (by decide : 2 < (4:ℕ))
  exact h.land ht hn' (Tint.sound (Tint.down p.side (le_min le_rfl hn)) (h.hem false)
    p.prism ht hn' hk)

lemma settled {i : ℕ} (hi : i < n) (hi' : i ≤ 2) :
    Settled (r.slice ℓ) t (domeSlice A t) i := by
  intro q k hk
  have w : Tint d i (lane q H D) (c.pattern q A) := by
    rcases show q = j ∨ q = !j by cases q <;> cases j <;> decide with e|e
    · rw [e]; exact p.top.lower hi
    · rw [e]; exact Tint.down p.side (le_min hi.le hi')
  have hn : i < 4 := by omega
  exact h.land ht hn (Tint.sound w (h.hem q) p.prism ht hn hk)

lemma glow [Reduced.ReducedAPI] :
    c.Glow d m f (r.slice ℓ) n t (domeSlice A t) (domeSlice Y t) where
  toPlaying := h.playing ℓ
  through := h.early (fun b _ ↦ p.through b) ℓ
  inside := ht
  profile := p.prism.profile t ht
  round := p.sky.smooth t ht
  agreement x hx := by
    have tr := p.sky.offset t ht x hx
    exact congrFun (((h.expand_χ h.room (z:=tx t x) ht true).trace tr.weak).unique tr) ℓ

end

variable [Reduced.ReducedAPI] [Radiation] [Quart.Theory]

theorem clear (p : c.Preview d j n A Y B f H D ℓ)
    (h : c.Concert d m f H D r)
    (hn : n = 1 ∨ n = 2) : ∀ u, Dome d u → ∀ θ, B ℓ (u,θ) = 0 := by
  refine p.flare.vanish fun t ht k hk ↦ ?_
  have g := p.glow h ht
  have v := p.landing h ht (by omega) hk
  have w := p.side_landing h ht (by omega) hk
  rcases hn with rfl | rfl
  · exact (g.one le_rfl hk v w).1
  · exact (g.two (p.settled h ht (by decide) (by decide)) le_rfl hk v w).1

theorem full (p : c.Preview d true 3 A Y B f H D ℓ)
    (h : c.Concert d m f H D r) (hm : OutWeak d 3 (gum D))
    (hp : OutWeak d 3 (weave D)) (t) (ht : |t| < d) :
    ∃ U, Quart.Full (c.axisFrame t) (domeSlice A t) (domeSlice Y t) (band (B ℓ) t 1) U :=
  ⟨_, (p.glow h ht).full (h.surf hm hp ℓ)
    (p.settled h ht (by decide) (by decide))
    (p.landing h ht (by decide) one_pos)
    (p.settled h ht (by decide) (by decide))⟩

end Preview

end Cove

open Cove hiding diamond

namespace Pier

variable {c : Pier} {d t : ℝ} {β : Budget} {n : ℕ}

lemma stream_limit {s : Half} {w : Hy WaveFn} {B : Hy Screen}
    (h : c.Streams s β d n B w) :
    Ev (∀ t, |t| < d → ∀ x, x ≠ 0 → ∀ θ, Tendsto (along w t x θ)
      (𝓝[>] 0) (𝓝 (B ((t,s.sign • dir x),θ)))) := by
  filter_upwards [h.limit] with i hi t ht x hx θ
  have hr : Tendsto (fun p ↦ p * rad x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_id.mul_const (rad x)).mono_left (nhdsWithin_le_nhds (a:=0))) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact mul_pos hp (rad_pos_iff.mpr hx)
  refine ((hi t ht _ (rad_dir hx) θ).comp hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  simp [along, mul_smul, rad_smul, abs_of_pos (show 0 < p from hp)]

lemma dome_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy (SkyPt → E)} (h : DomeTame β d A) :
    Ev (∀ u, Dome d u → ContDiffAt ℝ ∞ A u) :=
  ev_forall.mpr fun u ↦ ev_imp.mpr fun hu ↦ (h u hu).sm_if trivial

lemma flare [Transit] (g : c.Hall d) {B : Hy Screen} (h : c.ScreenOK β d n B) :
    Ev (c.c.Flare d B) := by
  have l := stream_limit (c:=c) (Transit.homogeneous .out g.core g.range h)
  obtain ⟨m,hs⟩ := h.musical
  have smooth : Ev (∀ i : Trig.Index m, ∀ u, Dome d u →
      ContDiffAt ℝ ∞ (fun y ↦ B (y,Trig.node i)) u) := by
    exact eventually_all.mpr fun i ↦ dome_smooth (h.tame (Trig.node i))
  have sup : Ev (∀ u, Dome d u → u.2 2 < 9/10 → ∀ θ, B (u,θ) = 0) :=
    ev_forall.mpr fun u ↦ ev_imp.mpr fun hu ↦ ev_imp.mpr fun hlo ↦
      h.support u hu fun hp ↦ ev_not.mp
        (((g.core.north hp).mem (le_mem_nhds (show (9:ℝ)/10 < 1 by norm_num))).mono fun a ↦ not_lt.mpr a) hlo
  filter_upwards [l, hs, smooth, sup] with i l hs smooth sup
  refine {
    run := fun {t} ht {x} hx ↦ by simpa [Half.sign, beam] using l t ht x hx
    song := fun u hu ↦ ⟨m,n,hs u hu⟩
    cap := fun {t} ht k ↦ ⟨?_, ?_⟩ }
  · intro x hx
    have hn := rad_pos_iff.mp (hx.symm ▸ one_pos)
    have cd : ContDiffAt ℝ ∞ (fun y ↦ samples m (fun θ ↦ B ((t,dir y),θ))) x :=
      contDiffAt_pi.mpr fun j ↦
        (smooth j _ ⟨ht,rad_dir hn⟩).comp x
          (contDiffAt_const.prodMk (contDiffAt_dir hn))
    refine ((tuneMap m k).contDiff.comp_contDiffAt _ cd).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hn] with y hy
    exact harmon_eq (hs _ ⟨ht,rad_dir hy⟩).trig k
  · intro x hx lo
    rw [band_unit hx]
    simp only [sup (t,x) ⟨ht,hx⟩ lo]
    exact harmon_zero k

lemma prism [Transit] (g : c.Hall d) {A : Hy DomeAmp} (h : c.Rune β d A) :
    Ev (c.c.Prism d A) := by
  have l (s) := stream_limit (Transit.homogeneous s g.core g.range (h.screen s))
  filter_upwards [h.profile, l .back, l .out] with i q e f
  refine ⟨q, ?_⟩
  intro t ht x hx θ
  have eq : carrier 1 (refraction A t (dir x)) θ =
      seedScreen .back A ((t,Half.back.sign • dir x),θ) +
      seedScreen .out A ((t,Half.out.sign • dir x),θ) := by
    simp [refraction, seedScreen, Half.sign, sub_eq_add_neg, carrier_add]
  rw [eq]
  refine ((e t ht x hx θ).add (f t ht x hx θ)).congr ?_
  intro b; simp [along, dawn, smul_add, flash, sun]

lemma Shower.vanish {B} (s : c.Shower d n B)
    (h : ∀ ℓ : ℝ, Ev (∀ u, Dome d u → ∀ θ, B ℓ (u,θ) = 0)) :
    Ev (∀ ℓ, ∀ u, Dome d u → ∀ θ, B ℓ (u,θ) = 0) := by
  obtain ⟨m,hm⟩ := s.poly
  have hi : Ev (∀ i : Fin (m+1), ∀ u, Dome d u → ∀ θ, B i.val (u,θ) = 0) :=
    eventually_all.mpr fun i ↦ h _
  filter_upwards [hm,hi] with _ p hi ℓ u hu θ
  rw [p.interp ℓ, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i gi ↦ smul_eq_zero_of_right (P1.pw m i ℓ)
    (hi ⟨i,Finset.mem_range.mp gi⟩ u hu θ)

/-- Input of the low-order physical laws.
Both backgrounds are through order `n`; one amplitude may have
order-`n` excess given by an outgoing stream. -/
structure Dawn (c : Pier) (d : ℝ) (j : Bool) (n : ℕ) (A : Hy DomeAmp)
    (Y : Hy (SkyPt → ℝ)) (B : Hy (ℝ → Screen)) (f : Hy MeanFn)
    (H D : Hy Story) : Prop where
  room : c.Hall d
  bg : c.Fit d 2 H
  tangent : c.Fit d 0 D
  oil : Ev (c.c.Oil d f)
  prism : Ev (c.c.Prism d A)
  sky : Ev (TintSky d D Y)
  shower : c.Shower d n B
  through (i : Bool) : Ev (At d .int (n+1) (c.c.reaction f H D i))
  top : Ev (Hue d n (lane j H D) (c.c.pattern j A) (fun s ↦ c.c.beam (B s)))
  side : Ev (Tint d (min n 2) (lane (!j) H D) (c.c.pattern (!j) A))

namespace Dawn

variable {j : Bool} {A : Hy DomeAmp} {Y : Hy (SkyPt → ℝ)}
  {B : Hy (ℝ → Screen)} {f : Hy MeanFn} {H D : Hy Story}
  [Transit]

lemma preview (p : c.Dawn d j n A Y B f H D) (ℓ : ℝ) :
    Ev (c.c.Preview d j n A Y B f H D ℓ) := by
  filter_upwards [p.prism, p.sky, flare p.room (p.shower.screen ℓ), p.top, p.side,
    p.through false, p.through true] with i a y b t s n₀ n₁
  exact ⟨a,y,b,fun | false => n₀ | true => n₁, t,s⟩

variable [Reduced.ReducedAPI] [Radiation] [Quart.Theory]

/-- Low vanishing law: the excess outgoing stream vanishes throughout. -/
theorem clear (p : c.Dawn d j n A Y B f H D) (hn : n = 1 ∨ n = 2) :
    Ev (∀ ℓ z, Polar.diamond d z → ∀ θ, c.c.beam (B ℓ) (z,θ) = 0) := by
  refine (p.room.shell.and (p.shower.vanish (fun ℓ ↦ ?_))).mono
    (fun ⟨g,h⟩ ℓ _ hz _ ↦ Cove.stream_zero g.core g.range (h ℓ) hz)
  obtain ⟨_,hh⟩ := concert p.room p.bg p.tangent p.oil
  filter_upwards [p.preview ℓ,hh] with _ pv hh
  obtain ⟨_,_,h⟩ := hh
  exact pv.clear h hn

/-- Third-order law: reading suitable for quartic calculation. -/
theorem full (p : c.Dawn d true 3 A Y B f H D)
    (hm : Ev (OutWeak d 3 (gum D))) (hp : Ev (OutWeak d 3 (weave D))) (ℓ : ℝ) :
    Ev (∀ t, |t| < d → ∃ U, Quart.Full (c.c.axisFrame t) (domeSlice A t) (domeSlice Y t)
      (band (B ℓ) t 1) U) := by
  obtain ⟨_,hh⟩ := concert p.room p.bg p.tangent p.oil
  filter_upwards [p.preview ℓ,hh,hm,hp] with _ pv hh hm hp
  obtain ⟨_,_,h⟩ := hh
  exact pv.full h hm hp

end Dawn

end Pier

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef
