module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Crew
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachBeaconLights
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Relay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Twins
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Twin sweep through exact attachment

We roll a Lyric family fitted with twin-channel stations. The splicing
schedule and seam data are coordinated across each dial turn; the single-reel
tracking guarantees eventual beacon signals **and** subsequent doors,
uniformly. Thus the chamber costs at this stage are the true, still tunable
costs. Tune via `PairAPI` and then read off the tie at the deck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.Attach SmoothBranching.Cyl SmoothBranching.Attach.Setup SmoothBranching.Middle SmoothBranching.World _root_.Filter _root_.Set
open scoped Topology Matrix.Norms.Elementwise

/-! ## Selection interface

`Selection.entry` will be used to provide `Fleet.Admission`, in place of
`Fleet.admit_c`.
-/

public section

class Selection [Target] [Attach.Setup] [ECore] where
  entry : Fleet.Admission
  colored : Colored (ge entry.ship.v.g) entry.portal.P.T entry.portal.r entry.portal.a

theorem both [Target] [Attach.Setup] [ECore] [Selection]
    [BaseStation] [RestMass] [Deck] [DeckOK] [DeckStatic]
    [c : @Registry.CameBy _ Selection.entry.ship Selection.entry.portal _] : Both where
  colors := Selection.colored _ _ _ _ (by omega) DeckOK.geom DeckStatic.tail c.agree c.route

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Twin.both

end

open SmoothBranching.Attach.Beacon

variable [Target] [Attach.Setup] [ECore]

/-! ## The epoch of the split

In a reel, locate the schedule value just before the desired station.
The epoch is far out (after the detuning plateau), but far from the
seam (thanks to the terminal waiting period).
-/

abbrev pace (s : ℝ) := s ^ 2

section
variable [Lyric] {R : Reel}

lemma epoch (h : R.Unspools pace) (hp : 0 < P) (T D : ℝ) :
    ∃ n : ℕ → ℤ, Tendsto (fun j => R.s j (n j)) atTop (𝓝 0.75) ∧
      ∀ᶠ j in atTop, (n j : ℝ) * P ∈ Ioo D (R.top j * P + T - D) := by
  have e : ∀ᶠ j in atTop, ∃ m,
      R.s j m ∈ Icc (0.75 - pace (R.δ j)) 0.75 ∧
      m ∈ Icc (R.off j) (R.top j - j) := by
    filter_upwards [h.δ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 0.75))] with j hj
    have lo : R.s j (R.off j) ≤ 0.75 := (h.early j _ le_rfl).trans_le hj.le
    have bd (m) (hm : R.s j m ≤ 0.75) : m ≤ R.top j - j := by
      by_contra! hn
      rw [h.late j _ hn.le] at hm
      norm_num at hm
    obtain ⟨m, hm, greatest⟩ := Int.exists_greatest_of_bdd ⟨_, bd⟩ ⟨_, lo⟩
    have next : 0.75 < R.s j (m + 1) := not_le.mp fun h =>
      (lt_add_one m).not_ge (greatest _ h)
    exact ⟨m, ⟨sub_le_comm.mpr ((sub_le_sub_right next.le _).trans (h.slow j m)), hm⟩,
      greatest _ lo, bd _ hm⟩
  obtain ⟨n, hn⟩ := e.choice
  have lo : Tendsto (fun j => 0.75 - pace (R.δ j)) atTop (𝓝 0.75) := by
    simpa using (h.δ_lim.pow 2).const_sub 0.75
  have off := (tendsto_intCast_atTop_atTop.comp h.off_lim).atTop_mul_const hp
  refine ⟨n, tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (hn.mono fun _ h => h.1.1) (hn.mono fun _ h => h.1.2), ?_⟩
  filter_upwards [hn, off.eventually (eventually_gt_atTop D),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop (D-T))]
    with j hj far very
  have hi : (n j : ℝ) ≤ R.top j - (j : ℝ) := by exact_mod_cast hj.2.2
  refine ⟨far.trans_le (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hj.2.1) hp.le),
    (mul_le_mul_of_nonneg_right hi hp.le).trans_lt ?_⟩
  rw [sub_mul]; linarith only [very]

lemma window [LyricOK] (h : R.Unspools pace) {n : ℕ → ℤ}
    (hn : Tendsto (fun j => R.s j (n j)) atTop (𝓝 0.75)) :
    TendsCOn 0 atTop (fun j => Bichar.shift (n j * P) (ge (R.g j)))
      (ge (Lyric.g 0.75)) univ := by
  have err := h.err_ge atTop id n (fun _ => 1) tendsto_id
    (.inl (by simpa using h.δ_lim)) (fun _ => .inr rfl)
  have base := (LyricOK.cont _).reindex hn
  have ha := (err.of_le bot_le).add (tendsCOn_back bot_le (base.of_le bot_le) .e)
  simp only [one_smul, Pi.sub_apply, Pi.zero_apply, id_eq, ge, sub_add_cancel, zero_add] at ha
  exact ha

end

/-! ## Uniform admission (including the split test) -/

open SmoothBranching.Attach.Beacon.Radio

omit [Target] [Attach.Setup] [ECore] in
lemma split [Lor.PathTheory] {G d D t T} (hD : 0 < D) (ht : t ∈ Ioo D (T - D))
    (test : Cal.TwinTest (Bichar.shift t G) d D)
    (x y z : V 4) (hx : x 0 = 0) (hy : y 0 = t) (hz : z 0 = T)
    (c : (Lor.ofSlice G).Causal room x y) (c' : (Lor.ofSlice G).Causal room y z) :
    (0.01 < sp y 2 ∧ d ≠ 1) ∨ (sp y 2 < -0.01 ∧ d ≠ 0) := by
  have cx : J G 0 (sp x) t (sp y) := by rwa [← hx, ← hy, J, tx_sp, tx_sp]
  have cz : J G t (sp y) T (sp z) := by rwa [← hz, ← hy, J, tx_sp, tx_sp]
  obtain ⟨u, -, cu⟩ := cx.cut (show 0 ≤ -D + t by linarith only [ht.1]) (by linarith only [hD])
  obtain ⟨v, cv, -⟩ := cz.cut (le_add_of_nonneg_left hD.le)
    (by linarith only [ht.2])
  have a : J (Bichar.shift t G) (-D) u 0 (sp y) := by rwa [J.shifted_iff, zero_add]
  have b : J (Bichar.shift t G) 0 (sp y) D v := by rwa [J.shifted_iff, zero_add]
  simpa only [sp_tx] using test _ _ _ (tx_zero ..) (tx_zero ..) (tx_zero ..) a b

variable [Front]

/-- Seam data at a given album index are independent of where we are on the dial,
apart from the chamber metric. Everything further (quiet caps etc.)
can vary freely, even discontinuously. -/
def Admitted (G : V 4 → Mat 4 4) (T : ℝ) : Prop :=
  ∃ u : Fleet.Admission, ge u.ship.v.g = G ∧
    u.portal.P.T = T ∧ u.portal.r = Front.r ∧ u.portal.a = Front.a

lemma Admitted.shines [CreaseCase] {G T} (h : Admitted G T) :
    Shines G T Front.r Front.a P (ECore.src 0) := by
  obtain ⟨u, rfl, rfl, hr, ha⟩ := h
  rw [← hr, ← ha]
  exact (u.lit CreaseCase.branch).shines

lemma Admitted.early [CreaseCase] {G T} (h : Admitted G T) :
    EqOn G (ge g) eCoords := by
  obtain ⟨u, rfl, -⟩ := h
  exact fun x hx => (u.lit CreaseCase.branch).near x (hx.2.2.trans (by norm_num [stop]))
    (hx.1.trans zero_le_one)

variable [SetupOK] [CreaseCase] [BaseStation] [Placement] [FrontOK] [Door.API]
  [Lor.PathTheory] [Geometry.BeaconAPI] [Geometry.TubeAPI] [Signal.FlashAPI]

/-- Roll and get the eventual conclusions *uniformly* over the dial; this is
important for the tuning step in `PairAPI`. -/
lemma dial {L : unitInterval → Lyric} (ok : ∀ d, @LyricOK _ (L d))
    {A : Album} (hg : A.Good L pace) {D : ℝ} (hD : 0 < D)
    (test : ∀ d, Cal.TwinTest (ge (@Lyric.g (L d) 0.75)) d D) :
    ∃ G T t, Dial G T Front.r Front.a t ∧ ∀ d, Admitted (G d) T := by
  let G j d := ge (A.g j d)
  let T j := (A.top j : ℝ) * P + Front.P.T
  -- The schedule is independent of the dial, so pick the splitting time once.
  obtain ⟨n, hn, interior⟩ :=
    letI : Lyric := L 0
    epoch (hg.takes _ 0 tendsto_const_nhds) SetupOK.P_pos Front.P.T D
  let t j := (n j : ℝ) * P
  have ev : ∀ᶠ j in atTop, ∀ d, Admitted (G j d) (T j) ∧
      Cal.TwinTest (Bichar.shift (t j) (G j d)) d D := by
    -- Uniformity by testing all convergent takes.
    apply eventually_uniform
    intro x d hd
    have roll := hg.takes x d hd
    let : Lyric := L d
    have : LyricOK := ok d
    have : SetupBasic := SetupOK.basic
    have : TrackAPI := Wiring.trackAPI
    -- Door and beacon signals from single-reel tracking.
    have a : ∀ᶠ j in atTop, Admitted (G j (x j)) (T j) := by
      filter_upwards [Fleet.admitting_c roll] with j hj
      obtain ⟨u, eu, ep, h⟩ := hj
      refine ⟨u, congrArg ge eu, ?_, h⟩
      rw [ep, Reel.c, FrontOK.valid.door.anchor.good.scale_T (Real.exp_pos _), Real.log_exp]
    -- Test transfers at the splitting epoch, by stability.
    have w := window roll hn
    refine a.and ((test d).stable ((LyricOK.floor _).setup SetupOK.proper)
      (w.tendstoLocallyUniformlyOn.mono (subset_univ _)) ?_ hd)
    filter_upwards [a] with j hj
    obtain ⟨_, _, _, reach⟩ := hj.shines
    exact Venue.shifted reach.tube _
  obtain ⟨j, (ht : t j ∈ Ioo D (T j - D)), h⟩ := (interior.and ev).exists
  refine ⟨G j, T j, t j, {
    lights := fun d => ⟨_, _, (h d).1.shines⟩
    early := fun d => (h d).1.early.trans (h 0).1.early.symm
    cont := ?_
    aperture := FrontOK.valid.door.anchor.width
    range := FrontOK.valid.door.inBand
    height := fun x hx => (FrontOK.valid.door.cd x hx).continuousAt
    time := ⟨hD.trans ht.1, ht.2.trans (sub_lt_self _ hD)⟩
    split := fun d => split hD ht (h d).2 }, fun d => (h d).1⟩
  intro d
  have cf : TendsCOn 2 (𝓝 d) (A.g j) (A.g j d) X := by
    intro x hx
    refine (((hg.cont CreaseCase.branch j d) x hx).andThen
      EAlg.ten.contDiff.contDiffAt.tendsCAt).congr
      (.of_forall fun _ => EAlg.ten_mat _) (.of_forall fun _ => EAlg.ten_mat _)
  exact (tendsCOn_back bot_le (cf.of_le bot_le) .e).mono (subset_univ _)

/-! ## Picking the twin return -/

@[instance_reducible]
public def pick [Lyric] [LyricOK] [SpoolAPI] [PairAPI] : Selection := by
  apply Classical.choice
  obtain ⟨L, ok, cont, same, D, hD, test⟩ := twins CreaseCase.branch
  have tunes : Roll.Tunes L := by
    refine ⟨fun d => @LyricOK.basic _ (L d) (ok d), cont, fun x y s h => same x y s ?_⟩
    rw [CreaseCase.branch] at h
    exact h.resolve_right (by decide)
  obtain ⟨_, hg⟩ := SpoolAPI.album tunes pace (fun _ h => pow_pos h.1 _)
  obtain ⟨_, _, _, h, admitted⟩ := dial (L := L) ok hg hD test
  obtain ⟨d, c⟩ := PairAPI.dial h
  obtain ⟨u, eq, et, er, ea⟩ := admitted d
  refine ⟨u, ?_⟩
  rwa [eq, et, er, ea]

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Twin.pick

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin
