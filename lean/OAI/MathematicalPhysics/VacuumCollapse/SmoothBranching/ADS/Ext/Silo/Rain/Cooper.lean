module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Record
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.MoonStone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderIris
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Completing the cask

Here we define the final metric on the shell, sewing the main result,
the results on the private disks (in their respective frames), and a
quiet central field. There is exact agreement as germs on overlaps.
We also extend slightly below using the final chamber response.

* Equation and regularly sliced disk/main sectors;
* Evaluation certificate, for further estimates;
* Gluing of low-energy tests;
* Identification with the main field away from the disks;
* Overlap identities with the stationary and outer results.

See ADS, final annulus of `tglide`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set Ultra Stage T T.Fill Ell Room.Station Harbor Sky.Photon
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

theorem outer_buffer {x} (hx : Outer x) : Buffer x := by
  exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩

theorem buffer_nhds {x} (hx : Outer x) : ∀ᶠ y in 𝓝 x, Buffer y := by
  have h : Continuous (fun p : V 4 => |Hall.radius p - 3|) :=
    (Ax.continuous_srad.sub continuous_const).abs
  exact h.continuousAt (ge_mem_nhds (abs_lt.mpr ⟨by linarith only [hx.1],
    by linarith only [hx.2]⟩))

theorem buffer_shell {x} (hx : Buffer x) : x ∈ shell := by
  obtain ⟨h,k⟩ := abs_le.mp hx
  constructor
  · linarith only [h]
  · linarith only [k]

theorem band_outer {x} (hx : x ∈ Band) : Outer x := by
  obtain ⟨h,k⟩ := abs_le.mp (show |Hall.radius x - 3| ≤ 0.1 from hx)
  exact ⟨by linarith only [h], by linarith only [k]⟩

theorem screw_buffer [Screw.Theory] (c : Screw ℝ) {x} (hx : Buffer x) :
    Buffer (c.map x) := by
  change |rad (sp _) - 3| ≤ _
  rw [Turn.map_rad]
  exact hx

/-! ## Patch fields -/

def patch (b : Board) (g : Lane → Cloth ℝ) : Sector → Cloth ℝ
  | none => b.q
  | some .main => g .main
  | some (.disk i) => (b.screw i).unwind.pull (g (.disk i))

def finish (b : Board) (g : Lane → Cloth ℝ) (w : Cloth ℝ) : Cloth ℝ :=
  fun x => if Hall.radius x ≤ 2.75 then w x else
    glue (b.Elected x) (fun l => patch b g l x)

section
variable [Request] [Design] [Block]

def metricOf [UIdx] [River] [Lakes] : Lane → Cloth ℝ
  | .main => River.g
  | .disk i => Lakes.g i

section
variable [Forecast] [Aperture] [Vista] [Play] [MainEnv] [DiskEnv] [Table] [River] [Lakes]
  [Respond] [Backdrop] [Script] [MainLog] [DawnStock] [Wink]

@[instance_reducible]
def makeCask : Cask :=
  ⟨finish ours metricOf (finalMetric Wink.S)⟩

end

/-! ## Joining sectors -/

section
variable [UIdx]

/-- After completing all runs. `w` final compact response, `u` upper field.
`k` assembled metric. -/
structure Join (b : Board) (g : Lane → Cloth ℝ) (w u k : Cloth ℝ) : Prop where
  lane (l) : (b.hall l).lane = l
  d_eq (l) : (b.hall l).d = d
  width (l) : (b.hall l).s = photonWidth
  lam (l) : (b.hall l).lam = -3 * m ^ 2
  covers : b.Covers (g .main)
  sleeve (l) : Sleeve (b.hall l)
  state (l) : State (b.hall l) (b.venue l) (g l)
  stitch : Stitch (b.hall .main) (g .main) w u
  finished : k = finish b g w

namespace Join

variable {b : Board} {g : Lane → Cloth ℝ} {w u k : Cloth ℝ}
  (h : Join b g w u k) {x : V 4}
include h

theorem depth {l} (he : b.Elected x (some l)) :
    -0.27 * span (b.hall l) < (b.hall l).level x := by
  have hin : b.Inside l x := by
    cases l with
    | main => exact he.2
    | disk => exact he
  exact lt_trans (mul_lt_mul_of_pos_right (by norm_num) (h.sleeve l).tube) hin

theorem outside {l} (ho : b.Outside l x) : (b.hall l).level x ≤ 0 :=
  le_of_lt (lt_trans ho (mul_neg_of_neg_of_pos (by norm_num) (h.sleeve l).tube))

theorem slot_ok (hx : Buffer x) {l} (he : b.Elected x (some l)) :
    slot (b.hall l) x := by
  refine ⟨(h.depth he).le, ?_⟩
  rw [h.lane]
  rintro rfl
  exact (h.covers.floor hx he).trans (by norm_num)

theorem seam_ok (hx : Buffer x) {l} (he : b.Elected x (some l))
    {e} (he' : b.Elected x e) (hne : some l ≠ e) : seam (b.hall l) x := by
  rcases l with _ | i
  · rcases e with _|(_|j)
    · exact Or.inl (h.outside he'.2)
    · exact (hne rfl).elim
    · exact Or.inr ⟨h.lane _, le_trans (by norm_num) (h.covers.joins hx he' he).1⟩
  · rcases e with _|(_|j)
    · exact Or.inl (h.outside (he'.1 i))
    · exact Or.inl (h.outside (he'.1 i))
    · obtain rfl := h.covers.unique hx he he'
      exact (hne rfl).elim

variable [Screw.Theory]

private theorem disk_edge (hx : Buffer x) {i} (he : b.Elected x (some (.disk i)))
    (ho : b.Outside (.disk i) x) : patch b g (some (.disk i)) x =
      (b.screw i).unwind.pull (b.hall (.disk i)).ann.gCart x := by
  have heq := (h.state _).peaceful ((b.screw i).unwind.map x)
    (buffer_shell (screw_buffer _ hx)) (by
      rw [quiet, h.covers.invariant i x]
      exact ⟨h.depth he, h.outside ho⟩)
  rw [patch, Screw.pull, Screw.pull, heq]

theorem compatible (hx : Buffer x) {l l'} (he : b.Elected x l) (he' : b.Elected x l') :
    patch b g l x = patch b g l' x := by
  have mq (m : b.Elected x (some .main)) (q : b.Elected x none) : g .main x = b.q x := by
    rw [← h.covers.central]
    exact (h.state _).peaceful _ (buffer_shell hx) ⟨h.depth m, h.outside q.2⟩
  have dq {i} (d : b.Elected x (some (.disk i))) (q : b.Elected x none) :
      patch b g (some (.disk i)) x = b.q x :=
    (h.disk_edge hx d (q.1 i)).trans (h.covers.overlap hx d q).symm
  have dm {i} (d : b.Elected x (some (.disk i))) (m : b.Elected x (some .main)) :
      patch b g (some (.disk i)) x = g .main x :=
    (h.disk_edge hx d (m.1 i)).trans (h.covers.joins hx d m).2.2.2.symm
  rcases l with _|(_|i) <;> rcases l' with _|(_|j)
  · rfl
  · exact (mq he' he).symm
  · exact (dq he' he).symm
  · exact mq he he'
  · rfl
  · exact (dm he' he).symm
  · exact dq he he'
  · exact dm he he'
  · rw [h.covers.unique hx he he']

omit [Screw.Theory] in
theorem elected (hx : Buffer x) (hr : 1e-4 ≤ |R photonWidth x - 0.005|) :
    b.Elected x (some .main) := by
  obtain ⟨l,he⟩ := h.covers.cover x
  have hr' : 1e-4 ≤ |(b.hall .main).R x - 0.005| := by
    rw [Hall.R, h.width]
    exact hr
  exact h.covers.edge hx hr' he ▸ he

omit [Screw.Theory] in
private theorem matchLow (hx : Buffer x) (hlow : Hall.radius x ≤ 2.78) {l} (he : b.Elected x l) :
    patch b g l x = w x := by
  have hr : (b.hall .main).R x ≤ 0 := by
    rw [Hall.R, h.width]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hlow]) photonWidth_pos.le
  have hfar : 1e-4 ≤ |(b.hall .main).R x - 0.005| :=
    le_trans (by linarith only [hr]) (neg_le_abs _)
  obtain rfl := h.covers.edge hx hfar he
  exact h.stitch.low _ (buffer_shell hx) (Or.inl (hr.trans (by norm_num)))

theorem patch_eq (hx : Buffer x) {l} (he : b.Elected x l) :
    k x = patch b g l x := by
  rw [h.finished, finish]
  split
  · rename_i hlow
    exact (h.matchLow hx (hlow.trans (by norm_num)) he).symm
  · exact glue_at he fun _ he' => h.compatible hx he' he

theorem germ (hx : Outer x) {l} (he : b.Elected x l) :
    k =ᶠ[𝓝 x] patch b g l := by
  have hl : ∀ᶠ y in 𝓝 x, b.Elected y l := (h.covers.isOpen l).mem_nhds he
  filter_upwards [buffer_nhds hx, hl] using fun _ hy hey => h.patch_eq hy hey

theorem main (hx : Outer x) (hr : 1e-4 ≤ |R photonWidth x - 0.005|) :
    k =ᶠ[𝓝 x] g .main :=
  h.germ hx (h.elected (outer_buffer hx) hr)

omit [Screw.Theory] in
theorem below (hr : Hall.radius x < 2.75) : k =ᶠ[𝓝 x] w := by
  rw [h.finished]
  have hc : Continuous (fun y : V 4 => Hall.radius y) := Ax.continuous_srad
  have : ∀ᶠ y in 𝓝 x, Hall.radius y ≤ 2.75 := hc.continuousAt (ge_mem_nhds hr)
  filter_upwards [this] with y hy
  rw [finish, ite_eq_left hy]

theorem lower (hr : Hall.radius x ≤ 2.78) : k x = w x := by
  rcases lt_or_ge (Hall.radius x) 2.74 with hlt|hle
  · exact (h.below (hlt.trans (by norm_num))).eq_of_nhds
  · have hx := outer_buffer ⟨hle,hr.trans (by norm_num)⟩
    obtain ⟨l,he⟩ := h.covers.cover x
    exact (h.patch_eq hx he).trans (h.matchLow hx hr he)

theorem upper (hx : Hall.radius x ∈ Icc 3.2 3.26) : k x = u x := by
  have ho : Outer x := ⟨le_trans (by norm_num) hx.1,hx.2⟩
  have hr : 0.2 ≤ R photonWidth x := by
    change 0.2 ≤ (Hall.radius x - 3) / photonWidth
    rw [le_div_iff₀ photonWidth_pos]
    linarith only [hx.1, photonWidth_lt_one]
  rw [(h.main ho (le_trans (by linarith only [hr]) (le_abs_self _))).eq_of_nhds]
  exact h.stitch.high _ (buffer_shell (outer_buffer ho))
    (le_trans (by norm_num) hx.1)

theorem low [Forecast] [Play] (power : ∀ l, Power (b.hall l) (g l))
    (slice : ∀ x ∈ Band, Sliced (k x))
    (hs : photonWidth ≤ 0.1) (hb : base d ≤ 0.00005)
    {η : ℝ} (hη : η ≤ 0.000001) (hη' : ∀ l, η ≤ (b.hall l).eta / 4) :
    Low photonWidth η k := by
  refine low_of_sectors photonWidth_pos hs hη hb (patch b g) b.hall h.width hη'
    ?_ b.Elected (fun x _ => h.covers.cover x)
    (fun _ _ l he => (h.covers.isOpen l).mem_nhds he)
    (fun _ hx _ => h.germ (band_outer hx)) ?_
    (fun _ hx _ => h.slot_ok (outer_buffer (band_outer hx)))
    (fun _ hx _ he _ => h.seam_ok (outer_buffer (band_outer hx)) he)
  · rintro (_|i)
    · exact power .main
    · exact (power (.disk i)).turn (h.state _) (by rw [h.lane]; simp)
        _ (inv_pos.mpr (h.covers.screw i)) (fun x _ => h.covers.invariant i x)
  · intro x hx he
    refine ⟨(h.germ (band_outer hx) he).eq_of_nhds ▸ slice x hx, ?_⟩
    rw [patch, ← h.covers.central]
    exact ⟨(h.sleeve .main).smooth.contDiffAt.differentiableAt (by simp),
      (h.sleeve .main).toric _⟩

/-! ## Evaluation and equation -/

omit h [Request] [Design] [Block] [UIdx] in
private theorem rotate [CurvatureAPI] {Λ : ℝ} {v : Cloth ℝ} (c : Screw ℝ)
    (ha : c.a ≠ 0) (hg : Coord.IsMetricAt ∞ v (c.map x))
    (he : Coord.ricci v (c.map x) = Λ • v (c.map x)) :
    ContDiffAt ℝ ∞ (c.pull v) x ∧ Coord.ricci (c.pull v) x = Λ • c.pull v x := by
  have hp : c.pull v = Coord.pullback c.map v := by
    funext y; rw [Coord.pullback, Screw.Theory.jacmat_eq]; rfl
  rw [hp]
  refine ⟨Coord.contDiffAt_pullback hg.contDiffAt (Screw.Theory.smooth _).contDiffAt, ?_⟩
  have hd : (jacmat c.map x).det ≠ 0 := by
    rw [Screw.Theory.jacmat_eq, Screw.Theory.real.det]; exact ha
  rw [(hg.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).ricci_pullback (Screw.Theory.smooth _).contDiffAt hd,
    Coord.pullback, he, Coord.pullback]
  simp [pull]

theorem equation [CurvatureAPI] (hx : Outer x) :
    (k x).IsSymm ∧ ContDiffAt ℝ ∞ k x ∧ Coord.ricci k x = (-3 * m ^ 2) • k x := by
  obtain ⟨e,he⟩ := h.covers.cover x
  have hb := outer_buffer hx
  have hl := h.germ hx he
  rw [hl.eq_of_nhds, Coord.ricci_congr hl]
  rcases e with _|(_|i)
  · have hm := h.covers.metric hb he
    rw [← h.lam .main]
    exact ⟨hm.isSymm, hm.contDiffAt.congr_of_eventuallyEq hl, h.covers.vacuum hb he⟩
  · have hs := buffer_shell hb
    have st := h.state .main
    rw [← h.lam .main]
    exact ⟨(st.sliced x hs).isSymm, (st.cd x hs).congr_of_eventuallyEq hl,
      st.equation x hs (fun _ => (h.covers.floor hb he).trans_lt (by norm_num)) (h.depth he)⟩
  · let c := (b.screw i).unwind
    have hs := buffer_shell (screw_buffer c hb)
    have st := h.state (.disk i)
    have hm : Coord.IsMetricAt ∞ (g (.disk i)) (c.map x) :=
      ⟨st.cd _ hs, ((eventually_mem_set.mpr (isOpen_shell.mem_nhds hs)).mono
        (fun y hy => (st.sliced y hy).isSymm)), (st.sliced _ hs).det_ne⟩
    rw [← h.lam (.disk i)]
    have hc : clear (b.hall (.disk i)) (c.map x) := by simp [clear, h.lane]
    obtain ⟨cd,eq⟩ := rotate c (inv_ne_zero (h.covers.screw i).ne') hm
      (st.equation _ hs hc ((h.depth he).trans_eq (h.covers.invariant i x).symm))
    exact ⟨c.pull_symm hm.isSymm, cd.congr_of_eventuallyEq hl, eq⟩

theorem evaluates [CurvatureAPI] : b.Evaluates k := by
  have near (l x) (hx : Buffer x) : b.NearVenue l (g l) x := by
    have hs := buffer_shell hx
    refine ⟨(h.state _).cd _ hs, ((h.state l).close x hs).trans ?_⟩
    rw [h.d_eq, h.lane]
    refine pow_le_pow_of_le_one d_pos.le d_lt_one.le ?_
    cases l with
    | disk => exact le_rfl
    | main =>
      change s 555 ≤ s 640
      exact (Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide))
  intro x hx
  obtain ⟨e,he⟩ := h.covers.cover x
  have cd := (h.equation hx).2.1
  have hb := outer_buffer hx
  have hl := h.germ hx he
  refine ⟨cd, e, he, ?_⟩
  rcases e with _|(_|i)
  · exact hl
  · refine ⟨cd, (jnorm_congr (hl.sub (EventuallyEq.refl _ _))).trans_le (near .main x hb).2⟩
  · exact ⟨_, near (.disk i) _ (screw_buffer _ hb), hl⟩

theorem sliced (band : ∀ y ∈ Band, Sliced (k y)) (hx : Outer x) : Sliced (k x) := by
  rcases le_total 1e-4 |R photonWidth x - 0.005| with hr|hr
  · rw [(h.main hx hr).eq_of_nhds]
    exact (h.state _).sliced _ (buffer_shell (outer_buffer hx))
  · apply band
    have ha : |R photonWidth x| ≤ 0.1 := by
      rw [abs_le] at *
      constructor <;> linarith only [hr.1, hr.2]
    rw [R, abs_div, abs_of_pos photonWidth_pos, div_le_iff₀ photonWidth_pos] at ha
    exact ha.trans (mul_le_of_le_one_right (by norm_num) photonWidth_lt_one.le)

end Join
end

/-! ## Delivery -/

variable [Forecast] [Aperture] [Vista] [Play] [MainEnv] [DiskEnv] [Table]
  [River] [Lakes] [Respond] [Backdrop] [Script] [MainLog] [DawnStock] [Wink] [Shed]

class Fidelity [Cask] : Prop where
  oak : Ev (Join ours metricOf (finalMetric Wink.S) Shed.g Cask.g)

section
attribute [local instance] makeCask

theorem fidelity [Forecast.Ready] [Flow] [Warden.Home] [DiskLog] [Still] [LoopMain] [LoopDisk]
    (cov : Ev (ours.Covers River.g)) : Fidelity where
  oak := by
    filter_upwards [cov, Flow.state, Flow.stitch, LoopMain.ev, LoopDisk.ev,
      eventually_all.mpr Still.disk] with _ c s st sm sd dsk
    refine ⟨?_, ?_, ?_, ?_, c, ?_, ?_, st, rfl⟩
    · rintro (_|i) <;> rfl
    · rintro (_|i) <;> rfl
    · rintro (_|i) <;> rfl
    · rintro (_|i) <;> rfl
    · rintro (_|i)
      · exact sm
      · exact sd i
    · rintro (_|i)
      · exact s
      · exact (dsk i).state

end
end

/-! ## Reading optical tests -/

section
open RSky

private theorem window_mono {ε ε' s L L' : ℝ} {g}
    (w : window ε s L g) (he : ε ≤ ε') (pos : 1 ≤ L') (h : L' ≤ L) : window ε' s L' g := by
  obtain ⟨G,w⟩ := w
  have b := inv_anti₀ (zero_lt_one.trans_le pos) h
  refine ⟨G, ?_⟩
  intro z a r u j p t y
  have g := w z a r u j p (t.trans h) (y.trans h)
  exact ⟨g.diff, g.position, g.close.trans he, g.first.trans he,
    g.euler.trans b, le_trans g.drift b⟩

def slicedBand (g : Cloth ℝ) : Prop := ∀ x ∈ Band, Sliced (g x)

variable [Request] [Design] [Block]

theorem narrow [UIdx] : photonWidth ≤ d := by
  have gap : 2 ≤ s 300 :=
    (show 1 ≤ Request.k from Request.pos).trans_lt
      ((Slot.lt_step _).trans_le (s_start (by decide)))
  refine photonWidth_lt_ridgeRatio.le.trans ?_
  exact (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    ((le_div_iff₀ zero_lt_two).mpr (by rw [one_mul, S_eq_s]; exact_mod_cast gap))).trans_eq
      (Real.rpow_one _)

variable [Forecast] [Aperture]

def eye [UIdx] : ℝ := Aperture.slow ^ 3

structure OpenEye [UIdx] : Prop where
  lo : 0 < Aperture.slow
  hi : Aperture.slow ≤ Aperture.eta
  small : d ≤ 1e-6

theorem awake [Aperture.Valid] : Ev OpenEye := by
  filter_upwards [Aperture.Valid.bounds, tiny (c := 1e-6) (by norm_num)] with _ b s
  exact ⟨(one_div_pos.mpr (neg_pos.mpr (Real.log_neg d_pos d_lt_one))).trans_le b.1, b.2, s⟩

namespace OpenEye
variable [UIdx] (h : OpenEye)
include h

theorem pos : 0 < eye := pow_pos h.lo _
theorem fit : eye ≤ Aperture.slow / 4 := by
  have hb : Aperture.slow ≤ 1/2 := h.hi.trans (Aperture.tiny.le.trans (by norm_num))
  rw [eye, pow_succ _ 2]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.lo.le hb 2) h.lo.le).trans
    (by ring_nf; exact le_rfl)
theorem tiny : eye ≤ 1e-7 :=
  h.fit.trans (by linarith only [h.hi, Aperture.tiny])

end OpenEye

variable [Vista] [Play] [MainEnv] [DiskEnv] [Table]
  [River] [Lakes] [Respond] [Backdrop] [Script] [MainLog] [DawnStock] [Wink] [Shed]
  [Cask] [Screw.Theory] [Fidelity]

section
variable [Warden.Home] [DiskLog] [Still]

theorem low [Forecast.Ready] [Aperture.Valid] :
    Ev (slicedBand Cask.g → Low photonWidth eye Cask.g) := by
  filter_upwards [Fidelity.oak, Still.main, eventually_all.mpr Still.disk, awake]
    with _ h main disk eye slice
  have aperture (l) :
      Aperture.slow ≤ (ours.hall l).eta ∧ (ours.hall l).eta ≤ Aperture.eta := by
    have he : (ours.hall l).eta = if l = .main then Aperture.eta else Aperture.slow := by
      cases l <;> rfl
    rw [he]
    split
    · exact ⟨eye.hi,le_rfl⟩
    · exact ⟨le_rfl,eye.hi⟩
  have hb : d ^ s 400 ≤ 0.000001 := (bound (s_pos (by decide))).trans eye.small
  have guard (l) : Guard (ours.hall l) := by
    rw [Guard,h.d_eq]
    exact ⟨(aperture l).2.trans (Aperture.tiny.le.trans (by norm_num)), hb⟩
  apply h.low _ slice (narrow.trans (eye.small.trans (by norm_num)))
    (by rw [base]; linarith only [hb]) (eye.tiny.trans (by norm_num))
    (fun l => eye.fit.trans (by gcongr; exact (aperture l).1))
  rintro (_|i)
  · exact main.power (guard .main)
  · exact (disk i).power (guard (.disk i))

theorem high [Stone.Read] (ε : ℝ) (hε : 0 < ε) : Ev (High ε photonWidth Cask.g) := by
  filter_upwards [Fidelity.oak, Still.main, MainLog.sound, tiny hε,
    tiny (c := 0.01) (by norm_num)] with _ h main sound small size L hL
  obtain ⟨i,hi,hi0⟩ := (((year_due .main (p := 219) (by decide)).eventually_le_const
    (inv_pos.mpr (zero_lt_one.trans_le hL))).and (eventually_gt_atTop 0)).exists
  have hrob : robust (d ^ s 190) photonWidth (due (year .main i) 219)⁻¹
      (due (year .main i) 220) (path i) := by
    have hp : 0 < (Play.input .main MainEnv.env i).mark.i := Int.natCast_pos.mpr hi0
    rw [due, inv_inv, path, trace, page, ite_eq_right hp.ne']
    exact Stone.Read.get _ _ _ _ _ (sound i (Int.natCast_nonneg _)).note rfl hp
  refine window_mono (hrob _ ?_) ((bound (s_pos (by decide))).trans small) hL
    (by simpa using inv_anti₀ due_pos hi)
  intro x hl hr _
  have ho : Outer x := by
    change 0.089 ≤ (Hall.radius x - 3) / photonWidth at hl
    change (Hall.radius x - 3) / photonWidth ≤ 2.01 at hr
    constructor
    · linarith only [(le_div_iff₀ photonWidth_pos).mp hl, photonWidth_pos]
    · linarith only [(div_le_iff₀ photonWidth_pos).mp hr, narrow.trans size]
  have germ : Cask.g =ᶠ[𝓝 x] River.g :=
    h.main ho (le_trans (by linarith only [hl]) (le_abs_self _))
  have hs := buffer_shell (outer_buffer ho)
  have cd : ContDiffAt ℝ ∞ River.g x := (h.state .main).cd x hs
  refine ⟨(cd.congr_of_eventuallyEq germ).differentiableAt (by simp), ?_⟩
  rw [jnorm_congr (germ.sub (EventuallyEq.refl _ (path i))), main.path_eq]
  exact main.run.tail hs i
end

/-- Stationarity test at the early edge of the pitch range, via
the exact lower overlap. -/
theorem early [Ell.RawTheory] :
    Ev (∀ x ∈ Band, R photonWidth x ≤ 0.0004 → Ax.StationaryAt Cask.g x) := by
  filter_upwards [Fidelity.oak, Wink.afterRun, raw_ok] with _ h w ok x hx hr
  have eq (y : V 4) (hy : Ax.srad y = Ax.srad x) :
      Cask.g y = finalMetric Wink.S y := by
    have ho := band_outer (show y ∈ Band from show |Ax.srad y - 3| ≤ _ by rw [hy]; exact hx)
    have hy' : R photonWidth y ≤ 0.0004 := by
      change (Ax.srad y - 3) / _ ≤ _
      rw [hy]
      exact hr
    have e := h.main ho (le_trans (by linarith only [hy']) (neg_le_abs _))
    refine e.eq_of_nhds.trans (h.stitch.low _ (buffer_shell (outer_buffer ho)) (Or.inl ?_))
    rw [Hall.R, h.width]
    exact hy'.trans (by norm_num)
  have hb : x ∈ belt := by
    obtain ⟨lo,hi⟩ := band_outer hx
    exact ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩
  intro t
  rw [eq _ (Ax.srad_shiftT ..), eq x rfl]
  exact ((ok.sol w.safe).toric x hb).time t
end

/-! ## Extending over the lower collar -/

variable [Request] [Design] [Block]

section

theorem slicedBand_ev [Cask] [Kerr.BLTheory]
    (close : Ev (∀ x ∈ Band, (Cask.g x).IsSymm ∧
      ‖Cask.g x - Kerr.bl 0 x‖ ≤ d ^ s 190)) :
    Ev (slicedBand Cask.g) := by
  obtain ⟨δ,hδ,h⟩ := kerr_safety
  filter_upwards [close, tiny hδ] with _ c small x hx
  obtain ⟨lo,hi⟩ := band_outer hx
  exact h _ ⟨le_rfl,by norm_num⟩ x ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩
    _ (c x hx).1 ((c x hx).2.trans ((bound (s_pos (by decide))).trans small))

private theorem fee [UIdx] {q : ℚ} (hq : Slot.Valid q) (qlt : q < 350) (small : d ≤ 1/2) :
    d ^ s 799 + h ^ 2 * d ^ (-(s q : ℝ)) ≤ h ^ 2 * d ^ (-(s 350 : ℝ)) := by
  have h2 : 2 ≤ s 400 :=
    (show 1 ≤ Request.k from Request.pos).trans_lt
      ((Slot.lt_step _).trans_le (s_start (by decide)))
  have large : s 400 * 2 ≤ s 799 := calc
    _ ≤ (s 400) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ h2
    _ ≤ (s 400) ^ (s 400 + 2 ^ 4096) :=
      Nat.pow_le_pow_right (s_pos (by decide)) (h2.trans (Nat.le_add_right ..))
    _ ≤ _ := (Slot.pow_step _).le.trans (s_step (by decide) (by decide) (by decide))
  have hd : d ^ s 799 ≤ h ^ 2 * d ^ (-(s q : ℝ)) := by
    refine le_trans (pow_le_pow_of_le_one d_pos.le d_lt_one.le large) ?_
    rw [h, S_eq_s, Real.rpow_natCast, pow_mul]
    exact le_mul_of_one_le_right (sq_nonneg _)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos d_pos d_lt_one.le
        (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have step : d ^ (-(s q : ℝ)) ≤ 1/2 * d ^ (-(s 350 : ℝ)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (Real.rpow_nonneg d_pos.le _))
    have he : d ^ (1 + -(s 350 : ℝ)) = d * d ^ (-(s 350 : ℝ)) := by
      rw [Real.rpow_add d_pos, Real.rpow_one]
    rw [← he]
    apply Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    have hreal : (s q : ℝ) + 1 ≤ (s 350 : ℝ) := by
      exact_mod_cast show s q + 1 ≤ s 350 from
        (Slot.lt_step _).trans_le (s_step hq (by decide) qlt)
    linarith only [hreal]
  linarith only [hd, mul_le_mul_of_nonneg_left step (sq_nonneg h)]

def kept [UIdx] (n : ℚ) (g : Cloth ℝ) (x : V 4) : Prop :=
  jnorm (s 210) (g - Kerr.bl holeSpin) x ≤ h ^ 2 * d ^ (-(s n : ℝ))

open Ax

variable [Forecast] [Aperture] [Vista] [Play] [MainEnv] [DiskEnv] [Table]
  [River] [Lakes] [Respond] [Backdrop] [Script] [MainLog] [DawnStock] [Wink] [Shed]
  [Cask] [Screw.Theory] [Kerr.BLTheory] [Fidelity]

theorem cellar [CurvatureAPI] [Flow]
    (cd : Ev (ContDiff ℝ ∞ dawnVenue)) (slice : Ev (slicedBand Cask.g))
    (away : Ev (∀ x, Outer x → (s 210 : ℝ)⁻¹ ≤ Seed.Chamber.gap x → kept 350 Cask.g x))
    {q : ℚ} (hq : Slot.Valid q) (hlt : q < 350)
    (below : Ev (∀ x, srad x ∈ Icc 2.69 2.74 → kept q dawnVenue x)) :
    Cellar where
  ok := by
    filter_upwards [cd, slice, away, below, Fidelity.oak, Wink.afterRun, Flow.source,
      tiny (c := 1/2) (by norm_num)] with _ cd slice away below join w src small
    have raw {x} (hx : srad x ∈ Icc 2.69 2.74) : x ∈ rawShell 0.36 := by
      change |srad x - 3| ≤ _
      exact abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have vac {x} (hx : srad x ∈ Icc 2.69 2.74) :=
      (src x (raw hx)).mpr (w.source_inner x (hx.2.trans (by norm_num)))
    refine ⟨?_, ?_, ?_, fun _ => join.upper⟩
    · intro x hx
      rcases le_total (srad x) 2.74 with lo|hi
      · have v := vac ⟨hx.1,lo⟩
        have e := join.below (lo.trans_lt (by norm_num))
        exact ⟨v.cd.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ v.lorentz,
          by rw [Coord.ricci_congr e, v.ricci, e.eq_of_nhds]⟩
      · have ho : Outer x := ⟨hi,hx.2⟩
        have eq := (join.equation ho).2
        exact ⟨eq.1, (join.sliced slice ho).toLorentz, eq.2⟩
    · intro x hx gap
      rcases le_total 2.74 (srad x) with hi|lo
      · exact away x ⟨hi,hx.2⟩ gap
      have hb : srad x ∈ Icc 2.69 2.74 := ⟨hx.1,lo⟩
      have e := join.below (lo.trans_lt (by norm_num))
      rw [jnorm_congr (e.sub (EventuallyEq.refl _ _)), jnorm_le_iff, S_eq_s, S_eq_s]
      intro j hj
      have hj' : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hk : ContDiffAt ℝ (j : ℕ∞ω) (Kerr.bl holeSpin) x := by
        have ha : |holeSpin| < 1 := by
          rw [abs_of_pos holeSpin_pos, holeSpin, div_lt_iff₀ zero_lt_two]
          exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) photonWidth_lt_one.le).trans_lt
            ((Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num))
        have hr := (Kerr.rplus_le holeSpin).trans_lt
          ((show (2:ℝ) < 2.69 by norm_num).trans_le hx.1)
        exact ((Kerr.contDiffAt_bl ha hr).comp x
          (contDiffAt_const.prodMk contDiffAt_id)).of_le le_top
      rw [iteratedFDeriv_sub_apply ((vac hb).cd.of_le hj') hk,
          ← sub_add_sub_cancel _ (iteratedFDeriv ℝ j dawnVenue x)]
      refine (norm_add_le _ _).trans ((add_le_add (w.drift j ?_ x (raw hb)) ?_).trans
        (fee hq hlt small))
      · exact hj.trans ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
      · rw [← iteratedFDeriv_sub_apply (cd.contDiffAt.of_le hj') hk]
        exact jnorm_le_iff.mp (below x hb) j hj
    · refine ⟨Wink.S, Backdrop.H, ?_, fun _ hx => join.lower hx.2⟩
      exact ⟨w.safe, fun x hx => ⟨w.source_inner x (hx.trans (by norm_num)),
        w.gauge_inner x (hx.trans (by norm_num))⟩, fun x _ => congrFun w.div x⟩

end

/-! ## Putting it together -/

theorem space [UIdx] {a : Hall ℝ} {v} (s : Sleeve a) (h : Stable v) (eq : a.d = d) :
    Space a v where
  safety p hp b hb hk := h.shell a.lane p hp b hb (eq ▸ hk)
  level := s.level
  floor _ := s.floor
  quiet_eq x hx hq := by
    have hr : |Hall.radius x - 3| ≤ 0.37 :=
      abs_le.mpr ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
    have hl : -0.27 * a.tube < a.level x := hq.1
    exact sub_eq_zero.mpr (s.quiet x hr (by rw [abs_of_nonpos hq.2]; linarith only [hl,s.tube]))

variable [Forecast] [Vista]

theorem safeVenue [Bridge.Outlook] [Kerr.BLTheory] (l : Lane) :
    Ev (Stable (Vista.venue l)) := by
  refine stable _ ?_
  filter_upwards [Bridge.Outlook.real l] with _ close x hx
  change |Ax.srad x - 3| ≤ 0.36 at hx
  exact (close x (hx.trans (by norm_num))).trans (bound (s_pos (by decide)))

variable [Aperture] [Play] [MainEnv]

section
variable [Bridge.Outlook] [Kerr.BLTheory] [LoopMain]

theorem space_main : Ev (Space mainHall dawnVenue) := by
  filter_upwards [LoopMain.ev, safeVenue .main] with _ s h
  exact space s h rfl

variable [Warden.Home] [Script] [Respond] [Backdrop] [DawnStock] [Shed] [credit.Read] [MainLog]

attribute [local instance] makeRiver makeLakes

theorem makeFlow [Forecast.Ready] [Wink] [RawTheory] : Flow :=
  mainFlow space_main (source_law (safeVenue .main))

theorem makeStill [DiskEnv] [DiskLog] [LoopDisk] : Still := by
  refine both space_main fun i => ?_
  filter_upwards [LoopDisk.ev, safeVenue (.disk i)] with _ s h
  exact space (s i) h rfl
end

variable [DiskEnv] [Table] [River] [Lakes] [Respond] [Backdrop] [Script] [MainLog]
  [DawnStock] [Wink] [Shed]

section
attribute [local instance] makeCask

theorem makeFidelity [Forecast.Ready] [Flow] [Warden.Home] [DiskLog] [Still]
    [LoopMain] [LoopDisk] [Ridge] [Glide.Loop] [Kit] : Fidelity :=
  fidelity Kit.ev

end

variable [Cask] [Fidelity] [Screw.Theory] [CurvatureAPI] [Cipher]

theorem wax : Ev (Wax Cask.g) := by
  filter_upwards [Cipher.stamp, Fidelity.oak] with _ stamp h
  exact stamp _ h.evaluates

theorem makeSeal : Barrel.Seal where
  loaded := by
    filter_upwards [wax] with _ w
    exact w.loaded

variable [Kerr.BLTheory]

theorem slice : Ev (slicedBand Cask.g) := by
  refine slicedBand_ev ?_
  filter_upwards [wax, Fidelity.oak] with _ w join x hx
  exact ⟨(join.equation (band_outer hx)).1,
    by simpa only [S_eq_s, Real.rpow_natCast] using w.close x hx⟩

theorem makeCellar [Flow] [Bridge.Outlook] : Cellar := by
  have le : s 210 ≤ s 215 :=
    (Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide))
  refine cellar (Bridge.Outlook.view .main).firm.smooth slice ?_
    (q := 340) (by decide) (by decide) ?_
  · filter_upwards [wax] with _ w x hx gap
    have h := w.away x hx.1 hx.2 (by rw [one_div,S_eq_s]; exact gap)
    rw [S_eq_s, S_eq_s] at h
    refine (jnorm_mono le).trans (h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)))
    apply Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    exact neg_le_neg (Nat.cast_le.mpr ((Slot.lt_step _).le.trans
      (s_step (by decide) (by decide) (by decide))))
  · filter_upwards [Cipher.lower] with _ lower x hx
    have h := lower x (le_trans (by norm_num) hx.1) (hx.2.trans (by norm_num))
    rw [S_eq_s, S_eq_s] at h
    exact (jnorm_mono le).trans h

open RSky

theorem makeWhirls [Forecast.Ready] [ApertureSpec] [Aperture.Valid] [RawTheory]
    [Warden.Home] [DiskLog] [Still] [Stone.Read] : WhirlsAPI where
  whirls ε hε := by
    filter_upwards [wax, Fidelity.oak, awake, slice, early, low, high ε hε, tiny hε,
      ApertureSpec.captures] with _ w join eye sl early lo hi dε capture
    have ε' : d ^ (S 190 : ℝ) ≤ ε := by
      rw [S_eq_s, Real.rpow_natCast]
      exact (bound (s_pos (by decide))).trans dε
    have world : World ε photonWidth Cask.g := {
      symm := fun hx => (sl _ hx).isSymm
      cd := fun hx => (join.equation (band_outer hx)).2.1.of_le (by decide)
      close := fun hx => (w.close _ hx).trans ε'
      bounded := w.bounded
      early := early _
      far := fun hx a b => (w.far _ hx (le_trans (by norm_num) a)
        (b.trans (by norm_num))).trans ε' }
    refine ⟨_, _, ⟨photonWidth_pos, narrow.trans dε, eye.pos, eye.tiny⟩, world, ?_, lo sl, hi⟩
    rw [ridgeRatio_sq, ← Real.rpow_neg d_pos.le] at capture
    obtain ⟨c,hc,h⟩ := w.envelope
    exact capture c hc _ (fun x hx => ⟨world.cd hx, world.symm hx, h _ hx⟩) _ le_rfl

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Rain.makeCask
  SmoothBranching.ADS.Ext.Silo.Rain.makeFlow
  SmoothBranching.ADS.Ext.Silo.Rain.makeStill
  SmoothBranching.ADS.Ext.Silo.Rain.makeFidelity
  SmoothBranching.ADS.Ext.Silo.Rain.makeSeal
  SmoothBranching.ADS.Ext.Silo.Rain.makeCellar
  SmoothBranching.ADS.Ext.Silo.Rain.makeWhirls

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
