module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Transfer.API
public import OAI.MathematicalPhysics.VacuumCollapse.IVTransferMute
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.BuildAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.HeaderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.FinalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# From calibration to the final matrix disk

The reverse-then-forward construction keeps a certificate from the
reverse step: spectral matrix control with wide quadratic recoil.
But not necessarily at the same reduction as for forward stabilization.
Here we organize the resulting disk with fixed east configuration,
now using gauge equivalence to transfer to the forward smooth setup.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.UPar
open Stabilization.Branching

open _root_.Set _root_.Filter Stabilization.Public SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Stabilization.Branching.Cal
open scoped _root_.ContDiff

local notation "U" => Ground (Ten ℝ)

/-!
## Reading the horizon certificate and its persistence

In particular we want a robust conclusion, since in C only the
reduced equations (not the header hypotheses) are directly available
on the new branches.
-/

section

open SmoothBranching.Geometry SmoothBranching.Bichar

/-- The conormal identity reads the sheet as a null graph. -/
lemma sheet_null {h : Geometry.Sheet} {g : Met} (hv : h.Valid g)
    (hf : ∀ s x, 0 < h.facing s x) {z} (hz : h.gap z = 0) :
    Wav (g z) (grad h.gap z) := by
  let t := z 0
  let x := angle (sp z)
  have eq : h.pt t x = z := by
    rw [h.pt_eq _ (rad_angle _)]
    exact RadGraph.proj_eq hz
  rw [← eq]
  have hs : Sliced (g (h.pt t x)) := (hv.lives t x t).start.1.sliced
  have w : Wav (g (h.pt t x)) (h.cov g t x) := wav_spec hs (hv.p_ne t x)
  have n : grad h.gap (h.pt t x) = (h.facing t x)⁻¹ • h.cov g t x := by
    funext i
    have e : grad h.gap (h.pt t x) ⬝ᵥ (Pi.single i 1) =
        ((h.facing t x)⁻¹ • h.cov g t x) ⬝ᵥ (Pi.single i 1) := by
      rw [grad_dot, smul_dotProduct, hv.conormal, smul_eq_mul,
        inv_mul_cancel_left₀ (hf t x).ne']
    simpa using e
  rw [n]
  exact w.smul (inv_pos.mpr (hf t x))

variable [SiteCore] [HeaderFace] [Sheet.BasinAPI]
  {φ : Farm} {r : ℝ} {s : Shell}

/-- Read the certificate from the good chamber, restricted to the
disk. -/
lemma horizon (hs : Header φ r s) {R} {g : Met} {S}
    (hr : R ∈ Icc 0.104 Sector.R)
    (eq : EqOn g s.i {z | rad (sp z) ≤ R})
    (hin : ∀ z ∈ S, s.sheet.gap z < 0) :
    Horizon s.P R g S s.sheet.radGraph := by
  have move {z y} (h : (Lor.ofSlice g).Causal {q | rad (sp q) ≤ R} z y) :
      (Lor.ofSlice s.i).Causal (shell 0 Sector.R) z y := by
    refine Lor.Causal.mono (h.change ?_) (fun q hq => ?_)
    · intro x hx v
      change (Cone.ofSlice (g x)).causal v → (Cone.ofSlice (s.i x)).causal v
      rw [eq hx]
      exact id
    · exact ⟨rad_nonneg _, le_trans hq hr.2⟩
  have hv := hs.setting.valid
  refine ⟨?_, ?_, fun _ _ hc => (Sheet.BasinAPI.gap_causal hv hs.setting.facing
    (move hc)).2, ?_, hin⟩
  · intro t x hx
    exact ⟨(hv.reg t hx).fst, hs.front.band _ _,
      congrArg (fun h : Geometry.Sheet => h.r t x) hs.setting.periodic.sheet⟩
  · intro z hz
    have ez : rad (sp z) = s.sheet.r (z 0) (angle (sp z)) := sub_eq_zero.mp hz
    rw [eq (show rad (sp z) ≤ R from ez.trans_le
      ((hs.front.band ..).2.le.trans hr.1))]
    exact sheet_null hv hs.setting.facing hz
  · -- Two-sided trapping test is needed for lifetime only on the
    -- overlap side. There, the dirt exception of the test is absent.
    have only : s.sheet.Only s.i (shell 0 Sector.R ∩ s.sheet.exterior (-1)) := by
      intro t e runs
      refine hs.only t e (fun u => (runs u).mono ?_)
      intro z hz
      refine ⟨hz.1, hs.notMem_dirty ?_⟩
      have hout : 0 ≤ - -1 * s.sheet.gap z := hz.2
      rw [neg_neg, one_mul] at hout
      have tiny : φ.rho ≤ s.sheet.r (z 0) (angle (sp z)) :=
        hs.farm.rho_lt.le.trans (le_trans (by norm_num) (hs.front.band _ _).1.le)
      exact tiny.trans (sub_nonneg.mp hout)
    intro ε he
    obtain ⟨T, bound⟩ := Sheet.BasinAPI.lifetime hs.setting (.inl rfl)
      (Sheet.BasinAPI.gentle_strict hs.gentle) only ε he
    exact ⟨T, fun z y hc hz => bound z y (move hc) (fun _ => hz) (by norm_num)⟩

lemma horizon_i (hs : Header φ r s) {u v} {S}
    (mantle : Mantle 0.196 s.g u v) (hin : ∀ z ∈ S, s.sheet.gap z < 0) :
    Horizon s.P 0.133 (met u) S s.sheet.radGraph :=
  horizon hs (by norm_num [Sector.R]) (fun z hz => (mantle.i z hz).symm) hin

variable [HeaderWorld]

lemma inside_e (hs : Header φ r s) {u v} {S}
    (mantle : Mantle 0.196 s.g u v) (hin : ∀ z ∈ S, s.rev.sheet.gap (Cyl.revT z) < 0) :
    Inside s.P (rflip 0.123) .e v S := by
  refine ⟨_, horizon hs.rev (by norm_num [Sector.R, rflip]) ?_ ?_⟩
  · have e : s.rev.i = Cyl.revMet (Cyl.geP s.g) := by
      rw [Cyl.geP_mirror, Cyl.revMet_revMet]
      rfl
    rw [e]
    intro z hz
    unfold Cyl.revMet
    rw [mantle.e]
    · rfl
    · rw [Cyl.sp_revT]
      exact ⟨(le_radF_iff (by norm_num) (by norm_num)).mpr hz,
        (radF_lt _).le.trans (by norm_num)⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hin z hz

section Continuity

omit [SiteCore] [HeaderFace] [HeaderWorld] [Sheet.BasinAPI]

variable {m k : ℕ} {u : U}

lemma cd_iso (h : (Iso k univ).mem u) (hm : m + 1 ≤ k) :
    ContDiff ℝ m u.uncurry := by
  obtain ⟨_, hu⟩ := h
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    (Iso_class (Iso_of_le hu hm) isOpen_univ).at trivial

lemma tends_iso {f : ℝ → U} (h : (Iso k univ).mem u)
    (hf : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Iso k univ (f δ - u) δ) (hm : m + 1 ≤ k) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ContDiff ℝ m (f δ).uncurry) ∧
    TendsCOn m (𝓝[>] (0 : ℝ)) (fun δ => (f δ).uncurry) u.uncurry univ := by
  constructor
  · filter_upwards [hf] with δ hd
    have hh : (Iso k univ).mem (f δ) := by
      obtain ⟨_, hu⟩ := h
      have := Iso_valid.add hd hu
      rw [sub_add_cancel] at this
      exact ⟨_, this⟩
    exact cd_iso hh hm
  · intro z hz
    refine TendsCAt.of_near (cd_iso h hm).contDiffAt fun δ hδ => ?_
    have hi : f δ - u ≺₀g[Iso k univ] 1 := by
      apply Iso_valid.evValid.little_one.mpr
      intro ε he
      refine hδ (show ∀ᶠ d in 𝓝[>] (0 : ℝ), Iso k univ (f d - u) ε from ?_)
      filter_upwards [hf, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he)] with d hd hde
      exact Iso_valid.mono hd hde
    exact hi.iso_tendsCOn_sub hm h z hz

end Continuity

variable [HeaderStrong]

/-- Robustness by persisting a full header (no vacuum requirement). -/
theorem clearance (hs : Header φ r s) {u v} {i e : Ha.Setup} {j k}
    (mantle : Mantle 0.196 s.g u v)
    (ri : i.RightI j s.P) (re : e.RightE k s.P)
    (hi : ∀ z ∈ i.locus, s.sheet.gap z < 0)
    (he : East.Inside s e)
    (pu : Function.Periodic u s.P) (pv : Function.Periodic v s.P)
    (iu : (Iso (branchLevel φ.θ) univ).mem u)
    (iv : (Iso (branchLevel φ.θ) univ).mem v) :
    Robust φ.θ s.P u v i.locus e.locus := by
  by_contra h
  unfold Robust RadiusWorks at h
  push Not at h
  choose! u' v' pu' pv' cuff close1 close2 fail using h
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  let g := fun δ => plant s.g u v (u' δ) (v' δ)
  have strong : StrongShell φ (𝓝[>] (0 : ℝ)) (fun δ => s.move (g δ)) s := by
    have lo : φ.j + 1 ≤ branchLevel φ.θ := by upar at hs.farm.turf.tower
    have cu := cd_iso iu lo
    have cv := cd_iso iv lo
    obtain ⟨cu', tu⟩ := tends_iso iu (pos.mono close1) lo
    obtain ⟨cv', tv⟩ := tends_iso iv (pos.mono close2) lo
    have hj : (φ.j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    apply hs.coated.strong_move
    · exact pos.mono fun δ hd => echo_plant hs.echo pu pv (pu' δ hd) (pv' δ hd)
    · exact (cu'.and cv').mono fun _ h => isCd_plant hj hs.isCd cu cv h.1 h.2
    · have ht : TendsCOn φ.j (𝓝[>] (0 : ℝ)) g (plant s.g u v u v) Cyl.X :=
        tendsCOn_plant hj (fun _ hx => (hs.isCd.contDiffAt hx).tendsCAt)
          (fun _ _ => cu.contDiffAt.tendsCAt) (fun _ _ => cv.contDiffAt.tendsCAt) tu tv
      rwa [plant_self] at ht
  obtain ⟨α, ha, hi'⟩ := East.clearance_i hs strong ri hi
  obtain ⟨β, hb, he'⟩ := East.clearance_e hs strong re he
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ min α β :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (lt_min ha hb))
  obtain ⟨δ, hd, small, hs', hi', he'⟩ :=
    (pos.and (small.and ((hs.strong strong).and (hi'.and he')))).exists
  have mant := mantle.plant_mantle (by norm_num) (cuff δ hd)
  obtain ⟨hi, he⟩ := le_min_iff.mp small
  apply fail δ hd
  exact ⟨⟨_, horizon_i hs' mant (fun z hz => hi' z (Metric.thickening_mono hi _ hz))⟩,
    inside_e hs' mant (fun z hz => he' z (Metric.thickening_mono he _ hz))⟩

end

open SmoothBranching.Stab Stabilization.Branching.Stab

local notation "Op" d:arg => V d →L[ℝ] V d

/-! ## Variation preliminaries -/

section

variable {X : Type} [PseudoMetricSpace X] {x : X}

lemma iso_lip {k : ℕ} {p : X → U} {C}
    (h : ∀ᶠ y in 𝓝 x, Iso k univ (p y - p x) (C * dist y x))
    {y : Hy X} (hy : Near (𝓝 x) y) :
    p y - p x ≺₀g[Iso k univ] 1 := by
  refine Iso_valid.evValid.little_one.mpr fun ε he => ?_
  have small : Tendsto (fun y => C * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using (show Continuous (fun y => C * dist y x) from by fun_prop).tendsto x
  exact hy.eventually ((h.and (small.eventually (ge_mem_nhds he))).mono
    fun _ hy => Iso_valid.mono hy.1 hy.2)

end

/-! ## A single station -/

variable {n : ℕ}

/-- Retain the west field exactly. Use the canonical torus extension
from the config instead of the original east extension. -/
def rider (c : East.Config n) (P : ℝ) {θ} (s : Show θ) : Cylinder where
  west := s.setup
  east := c.setup P (met s.v)
  u := s.u
  v := c.u P (met s.v)

variable [SiteCore] [SiteData] [Cusp.Engine] [Tracks] {e : Env} {s : Show e.θ}
  {c : East.Config n} {P : ℝ}

@[upar_def] abbrev full (e : Env) := e.θ.S * 90 / 100

lemma hall (h : Headliner e s) :
    HallE s.east s.xi 0.196 s.v (full e) s.P :=
  h.cap ▸ h.fort.hallE

lemma mant (h : Headliner e s) : Mantle 0.196 s.site.g s.u s.v :=
  h.cap ▸ h.mantle

lemma met_agree (h : Headliner e s) :
    EqOn s.site.e (met s.v) Stab.eastWindow :=
  fun _ hz => (mant h).e _ (East.mem_eastWindow.mp hz)

lemma valid (h : Headliner e s) : e.θ.Valid :=
  h.header.farm.turf

lemma hz_i [HeaderFace] [Geometry.Sheet.BasinAPI] (h : Headliner e s) :
    Horizon s.P 0.133 (met s.u) s.setup.locus s.site.shell.sheet.radGraph := by
  rw [h.period]
  exact horizon_i h.header (mant h) h.deck.cues.hem.laid.inside

lemma high_frame [East.MarkerAPI] (h : Headliner e s) (live : c.Live e.θ P (met s.v)) :
    East.Frame e.θ c.γ P (level e.θ) (rider c P s).east (rider c P s).v c.β c.R := by
  have ht := (valid h).tower
  refine live.level (by upar at ht) (by upar at ht) fun z _ => Reduced.decode_cd ?_
  exact (hall h).profile.cd.contDiffAt.of_le (by
    exact_mod_cast show level e.θ + 1 ≤ full e by upar at ht)

/-- After transfer, both the prototype and the reduction with
`C=0` agree on the chamber with the temporary setup in `s`,
as regards local fields. -/
def Aligned (c : East.Config n) (P : ℝ) {θ} (s : Show θ) : Prop :=
  c.prototype.localS = s.east.localS ∧
  EqOn (rider c P s).east.localS.uncurry s.east.localS.uncurry (sp ⁻¹' East.core)

omit [SiteCore] [SiteData] [Cusp.Engine] [Tracks] in
lemma Aligned.agrees (ha : Aligned c P s) :
    Agrees c.prototype (rider c P s).east := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ha.1]
  exact fun _ hz => ha.2 ⟨hz, (radF_lt _).le.trans (by norm_num)⟩

section
variable [Bank.LoadAPI]

lemma agrees (h : Headliner e s) (hp : s.P = P) (live : c.Live e.θ P (met s.v)) :
    EqOn (rider c P s).v.uncurry s.v.uncurry (sp ⁻¹' East.core) := by
  subst P
  exact fun z hz => live.clear.decoded (hall h).periodic (hall h).studio.good _ _ hz

lemma rider_mantle (h : Headliner e s) (hp : s.P = P) (live : c.Live e.θ P (met s.v)) :
    Mantle 0.196 s.site.g (rider c P s).u (rider c P s).v where
  i := (mant h).i
  e z hz := by rw [agrees h hp live hz]; exact (mant h).e z hz

/-- Transfer station facts when replacing the east extension. Vacuum
is local (no delay settings) so transfers automatically, including
at the equation edge by continuity from the interior. -/
lemma rider_vacuum
    (h : Headliner e s) (hp : s.P = P) (live : c.Live e.θ P (met s.v)) :
    Physics.Vacuum (rider c P s).v := by
  subst P
  have ht := (valid h).tower
  intro z hz
  refine (weft_congr _ (closure_sp_ke (by norm_num) hz) ?_ ?_ (agrees h rfl live)).trans ?_
  · exact live.frame.hall.profile.cd.contDiffAt.of_le (by decide)
  · exact (hall h).profile.cd.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ _ from by
        exact_mod_cast show 2 ≤ full e by upar at ht))
  · exact h.vac.e z (h.cap.symm ▸ hz)

variable [HeaderFace] [Geometry.Sheet.BasinAPI]

lemma stage [Physics.API]
    (h : Headliner e s) (hp : s.P = P) (live : c.Live e.θ P (met s.v))
    (ha : Aligned c P s) :
    Final.Stage e.θ P (rider c P s) := by
  subst P
  have i := h.fort.hallI
  have setup := h.deck.duet.union.cipher.west
  have ht := (valid h).tower
  refine ⟨?_, setup.of_le le_top,
    fun z hz => i.out z ⟨(show (0.112 : ℝ) ≤ 0.123 by norm_num).trans hz.1, hz.2⟩,
    (rider_mantle h rfl live).cuff (by norm_num),
    ?_, c.C _ _, rider_vacuum h rfl live⟩
  · exact Physics.API.west (height (valid h)) (valid h) live.frame.one
      { i with
        setup := setup.of_le le_top
        profile := i.profile.of_le
          (by exact_mod_cast show level e.θ ≤ full e by upar at ht) }
      h.fort.armorI h.fort.west_eq ⟨_, hz_i h⟩
  · obtain ⟨ε, he, eq⟩ := h.fort.cipher.compatible
    exact fun z hz => (ha.2 ⟨hz.1, (radF_lt _).le.trans (by norm_num)⟩).trans
      (eq _ ⟨(sub_le_self _ he.le).trans hz.1,
        hz.2.trans (le_add_of_nonneg_right he.le)⟩)

lemma robust [East.MarkerAPI] [HeaderWorld] [HeaderStrong]
    (h : Headliner e s) (hp : s.P = P) (live : c.Live e.θ P (met s.v))
    (hin : East.Inside s.site.shell c.prototype) :
    Robust e.θ P (rider c P s).u (rider c P s).v s.setup.locus c.prototype.locus := by
  subst P
  have hper : s.P = s.site.shell.P := h.period
  have i := h.fort.hallI
  have j := (high_frame h live).hall
  have pos : 0 < s.P := zero_lt_one.trans_le live.frame.one
  conv => arg 2; rw [hper]
  refine clearance h.header (rider_mantle h rfl live)
    (hper ▸ i.setup) (hper ▸ live.sound.right) h.deck.cues.hem.laid.inside hin
    (hper ▸ i.periodic) ?_ ?_ ?_
  · rw [← hper]
    exact j.periodic
  · exact (i.profile.of_le
      (by exact_mod_cast show branchLevel e.θ ≤ full e by upar at (valid h).tower)).iso
      i.periodic pos
  · exact (j.profile.of_le
      (by exact_mod_cast show branchLevel e.θ ≤ level e.θ from Nat.sub_le ..)).iso
      j.periodic pos

end

/-! ## Variation on the disk -/

lemma v_iso (h : Headliner e s) {k : ℕ} (lo : k ≤ full e) :
    (Iso k univ).mem s.v :=
  ((hall h).profile.of_le (by exact_mod_cast lo)).iso (hall h).periodic
    (hall h).studio.setup.periodic.pos

lemma pitch (h : Headliner e s) : full e ≤ e.θ.pitch := by
  unfold Turf.pitch Turf.sound Turf.cash
  upar at (valid h).tower

variable [East.MarkerAPI]

/-- The disk fields are Lipschitz in both torus extensions, so we
can directly apply east continuity and Lipschitz recoil results. -/
lemma varies {t : (Op n) → Show e.θ} {M}
    (h : Headliner e (t M))
    (live : c.Live e.θ P (met (t M).v))
    {S} (hs : S ∈ 𝓝 M) (lip : Headliner.Lip e t S) :
    Varies e.θ P (rider c P ∘ t) M ∧
    ∃ K, ∃ D ∈ 𝓝 M, LipschitzOnWith K (fun N => c.square P (met (t N).v)) D := by
  have ht := live.frame.valid.tower
  have high : level e.θ + 101 ≤ full e := by upar at ht
  obtain ⟨C, -, lip⟩ := lip
  constructor
  · intro y hy
    have hev : (t y).v - (t M).v ≺₀g[Iso (level e.θ + 101) univ] 1 := by
      refine iso_lip (p := fun N => (t N).v) (C := C) ?_ hy
      filter_upwards [hs] with N hN
      exact Iso_of_le (lip hN (mem_of_mem_nhds hs)).2 (high.trans (pitch h))
    refine ⟨?_, live.sound.close (by upar at ht) fun z _ =>
      (hev.iso_tendsCOn_sub (j := level e.θ + 100) le_rfl (v_iso h high) z trivial).andThen
        (Reduced.decode_cd contDiffAt_id).tendsCAt⟩
    refine iso_lip (p := fun N => (t N).u) (C := C) ?_ hy
    filter_upwards [hs] with N hN
    exact Iso_of_le (lip hN (mem_of_mem_nhds hs)).1 (le_trans (by upar at ht) (pitch h))
  · have lo : 600100 ≤ full e := by upar at ht
    exact live.lip_square (C := C) (v := fun N => (t N).v) (v_iso h lo) hs
      (fun _ hy _ hz => Iso_of_le (lip hy hz).2 (lo.trans (pitch h)))

/-! ## Reading a matrix disk -/

def common (c : East.Config n) {θ} (s : Show θ) (C : ℝ) : Common where
  P := s.P
  γ := c.γ
  rates := s.rates
  decay := s.γ
  C := C
  west := s.setup
  east := c.prototype

variable {G : Network} {d : ℕ}

def Goal (G : Network) (d : ℕ) (θ : Turf) : Prop :=
  ∃ (c : Common) (β : ℝ) (n : ℕ) (R : East.Reader n) (p : (Op n) → Cylinder),
    Avenue G d θ c β R p

lemma transfer_lip {t : (Op n) → Show e.θ} {b : East.Spec}
    (h : Headliner e (t 1))
    (sound : b.Sound P)
    {S} (hs : S ∈ 𝓝 1) (lip : Headliner.Lip e t S) :
    Transfer.Lip (fun M => b.setup P (met (t M).v)) (fun M => b.u P (met (t M).v)) := by
  have lo : 600100 ≤ full e := by upar at (valid h).tower
  obtain ⟨C, -, lip⟩ := lip
  exact sound.disk_lip (C := C) (v := fun M => (t M).v) (v_iso h lo) hs
    (fun _ hy _ hz => Iso_of_le (lip hy hz).2 (lo.trans (pitch h)))

omit [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [East.MarkerAPI] in
lemma lip_comp {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → Show e.θ} {g : X → Y} {S T K}
    (hf : Headliner.Lip e f T) (hg : LipschitzOnWith K g S) (hs : MapsTo g S T) :
    Headliner.Lip e (f ∘ g) S := by
  obtain ⟨C, hC, lip⟩ := hf
  refine ⟨C * (K + 1), by positivity, ?_⟩
  intro x hx y hy
  obtain ⟨i, j⟩ := lip (hs hx) (hs hy)
  have cost : C * dist (g x) (g y) ≤ C * (K + 1) * dist x y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hg.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)) hC.le
  exact ⟨Iso_valid.mono i cost, Iso_valid.mono j cost⟩

/-- Success at one prescribed matrix M. -/
structure Score (e : Env) (s : Show e.θ) (G : Network) (C : ℝ)
    (c : East.Config n) (t : Show e.θ) (M : Op n) : Prop where
  sync : Headliner.Sync e s t
  west : West G e.θ s.rates t.P s.γ C t.setup t.u
  live : c.Live e.θ s.P (met t.v)
  mat : c.mat s.P (met t.v) = M

section

variable [HeaderFace] [Geometry.Sheet.BasinAPI]
  [HeaderWorld] [HeaderStrong]
  [Bank.LoadAPI] [Physics.API] [Distinguish.HeaderAPI]

/-- Readout when success uses reduction settings already aligned. -/
lemma finish {t : (Op n) → Show e.θ} {C : ℝ} (h₀ : Headliner e s)
    (disk : ∀ᶠ M in 𝓝 1, Score e s G C c (t M) M ∧ Aligned c s.P (t M) ∧
      East.Inside (t M).site.shell c.prototype)
    (armed : Armed (width d) (c.square s.P (met (t 1).v)))
    {S} (hs : S ∈ 𝓝 1) (lip : Headliner.Lip e t S) :
    Goal G d e.θ := by
  refine ⟨common c s C, c.β, n, c.R, rider c s.P ∘ t, ?_⟩
  have live := disk.self_of_nhds.1.live
  have head := disk.self_of_nhds.1.sync.headliner
  refine ⟨live.negative, ?_, armed, (varies head live hs lip).2⟩
  have ht := (valid h₀).tower
  have crit : |s.rates.s - e.θ.Splan| < 0.01 := by
    rw [h₀.story.rates]
    refine h₀.header.rates_s.trans ?_
    rw [inv_lt_comm₀ (by upar at ht) (by norm_num)]
    norm_num; upar at ht
  filter_upwards [disk, eventually_eventually_nhds.mpr hs] with M h hs'
  obtain ⟨⟨sync, west, live, hit⟩, aln, ins⟩ := h
  have h := sync.headliner
  rw [sync.period] at west
  exact ⟨⟨stage h sync.period live aln, crit, west, sync.setup,
      h₀.deck.duet.union.cipher.west, live.sound.right, aln.agrees,
      robust h sync.period live ins,
      Distinguish.HeaderAPI.noKilling h.header (rider_mantle h sync.period live).e⟩,
    (varies h live hs' lip).1, high_frame h live, hit⟩

end

/-! ## Transfer from carried gauge to console gauge -/

variable [Bank.LoadAPI] [ClipAPI]

def revise (c : East.Config n) (a : Setup) (β : ℝ) (R : East.Reader n) : East.Config n :=
  { c with prototype := a.mute, β := β, R := R }

omit [East.MarkerAPI] in
lemma Score.temp {C : ℝ} {t M} (score : Score e s G C c t M)
    (β : ℝ) (R : East.Reader n) :
    let k := revise c s.east β R
    k.Sound s.P ∧ Aligned k s.P t ∧
    East.Inside t.site.shell k.prototype ∧
    East.Stable e.θ c.γ s.P 600000 (k.setup s.P (met t.v)) (k.u s.P (met t.v)) := by
  rw [← score.sync.east, ← score.sync.period]
  have h := score.sync.headliner
  have live : c.Live e.θ t.P (met t.v) := score.sync.period.symm ▸ score.live
  have l : (601000 : ℕ∞) ≤ (full e : ℕ∞) := by
    exact_mod_cast show 601000 ≤ full e by upar at (valid h).tower
  obtain ⟨right, stable, loc⟩ := Transfer.MuteAPI.ok live
    h.deck.duet.union.cipher.east
    ⟨{ (hall h).studio with setup := (hall h).studio.setup.of_le l },
      (hall h).profile.of_le l, (hall h).periodic⟩ h.fort.out_zero
    (show ∀ t' x, x ∈ ke 0.196 → _ from h.cap ▸ h.clearE) (h.cap ▸ h.fort.armorE)
  refine ⟨⟨live.sound.valid, right, rfl⟩, ⟨rfl, fun _ hz => loc _ _ hz⟩, ?_, stable⟩
  exact fun z hz => h.deck.cues.hem.laid.east z (Transfer.MuteAPI.locus _ hz)

variable [HeaderFace] [Geometry.Sheet.BasinAPI]
  [HeaderWorld] [HeaderStrong]
  [Physics.API] [Distinguish.HeaderAPI]
  [Transfer.API]

/-- Read out after transferring to the smooth station gauge.
The carried gauge is used to certify exact measurement on the
disk; the transfer gives a fixed new configuration and a new
parameterization for the same family near the disk center. -/
lemma transfer {t : (Op n) → Show e.θ} {C : ℝ} (h₀ : Headliner e s)
    (disk : ∀ᶠ M in 𝓝 1, Score e s G C c (t M) M)
    (armed : Armed (width d) (c.square s.P (met (t 1).v)))
    {S} (hs : S ∈ 𝓝 1) (lip : Headliner.Lip e t S) :
    Goal G d e.θ := by
  let c' := revise c s.east c.β c.R
  have one := disk.self_of_nhds
  have sound : c'.Sound s.P := (one.temp ..).1
  have head := one.sync.headliner
  have result := Transfer.API.change (θ := e.θ)
    (transfer_lip head one.live.sound hs lip)
    (transfer_lip (b := c'.toSpec) head sound hs lip)
    one.live.negative
    (disk.mono fun _ score =>
      ⟨⟨score.live.frame, score.mat⟩, (score.temp c.β c.R).2.2.2, c.C _ _, c'.C _ _,
        rider_vacuum score.sync.headliner score.sync.period score.live⟩)
    armed
  obtain ⟨β, neg, R, m, hm, ⟨K, set', hU, lipm⟩, armed, disk'⟩ := result
  have hm' : Tendsto m (𝓝 1) (𝓝 1) :=
    by simpa only [ContinuousAt, hm] using lipm.continuousOn.continuousAt hU
  let k := revise c s.east β R
  refine finish (c := k) (C := C) (t := t ∘ m) h₀ ?_ ?_ (inter_mem hU (hm' hs))
    (lip_comp lip (lipm.mono inter_subset_left) (fun _ h => h.2))
  · filter_upwards [hm'.eventually disk, disk'] with M score ok
    have data := score.temp β R
    exact ⟨⟨score.sync, score.west, ⟨data.1, score.live.clear, ok.1, neg⟩, ok.2⟩,
      data.2.1, data.2.2.1⟩
  · rw [Function.comp_apply, hm]; exact armed

/-! ## Calibration -/

variable [Stab.Stage] [KickDiskAPI] [Interior.ReadAPI]

lemma forward {s : Console e.θ} (hc : e.circuit = G.circuit)
    (policy : e.policy = c.policy e.θ (width d))
    (fit : Fitted e true s) (render : Rendered e true s.toShow) (stable : s.Stable) :
    Goal G d e.θ := by
  have key := fit.latch.keyed
  have holds : c.Holds e.θ (width d) s.site.shell :=
    (show (c.policy e.θ (width d)).Supports s.site from policy ▸ key.east.supports)
  have device : s.cmd.device = c.device e.θ s.P := by
    rw [fit.latch.deck.duet.story.period]
    change (c.policy e.θ (width d)).Mount s.site s.cmd.device s.cmd.knobs
    exact policy ▸ key.east.mount
  have disk := KickDiskAPI.disk render key stable
  rw [device] at disk
  obtain ⟨t, S, hS, center, lip, lim, ready⟩ := disk
  obtain ⟨C, west⟩ := Interior.ReadAPI.disk hc center
    (mem_of_superset hS fun _ hx => (ready _ hx).1) lim
  -- Reparametrize by actual matrices.
  let f := fun M => East.flat n (M - 1)
  have f1 : f 1 = 0 := by simp [f]
  have nd : Tendsto f (𝓝 1) (𝓝 0) := f1 ▸ (show Continuous f from
    (East.flat n).continuous.comp (continuous_id.sub continuous_const)).tendsto 1
  have h₀ : Headliner e s.toShow :=
    center ▸ (ready _ (mem_of_mem_nhds hS)).1.headliner
  refine transfer (c := c) (C := C) (t := t ∘ f) h₀ ?_ ?_ (nd hS) ?_
  · filter_upwards [nd hS, nd.eventually west] with M hM hW
    obtain ⟨sync, z, live, val⟩ := ready (f M) hM
    have g := met_agree sync.headliner
    exact ⟨sync, ⟨⟨_, hz_i sync.headliner, hW.1⟩, hW.2⟩, East.Config.Live.congr live g,
      (c.mat_congr g).symm.trans (c.prescribed e.θ _ _ z M val)⟩
  · have center' : (t ∘ f) 1 = s.toShow := (congrArg t f1).trans center
    rw [center', ← c.square_congr (met_agree h₀), h₀.period]
    exact holds.armed
  · exact lip_comp lip (((East.flat n).toContinuousLinearMap.lipschitzWith.comp
      ((LipschitzWith.id (α := Op n)).sub (LipschitzWith.const 1))).lipschitzOnWith)
      (fun _ hx => hx)

public theorem avenueAPI [BuildAPI] : AvenueAPI where
  build G d M := by
    have high : Ev (M ≤ Param.turf.Splan) := by
      filter_upwards [(Ultra.Std.const M).lt_giant_real (by decide : 0 < 2000)] with i hi
      change M ≤ ((@giant 2000 i + 1 : ℕ) : ℝ) - 0.2
      push_cast
      linarith
    obtain ⟨_, hM, e, s, n, c, turf, hc, -, policy, fit, render, stable⟩ :=
      (high.and (BuildAPI.forward G (width d))).exists
    obtain ⟨k, β, n, R, p, avenue⟩ := forward hc policy fit render stable
    exact ⟨_, _, _, _, _, _, turf.symm ▸ hM, avenue⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Final.avenueAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final
