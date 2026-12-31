module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Lyric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Roots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Track.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Track
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Join
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Threshold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AttachDeckTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.DeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueTrims
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon.Cross
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Attachment at the tangent station

Assembly through both stationary splices. See Ak, Id (and Ae on
access). We start by extruding the calibration access to a Lyric,
with derivative control for departure from the degenerate end.
Then we also manage the splice choices (notably the order of horizon
or signal tests vs return to the anchor).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

noncomputable section

open Setup Cyl World Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Making the Lyric

We first pack walks into continuous motion (in the crease case
continuous up to the permitted jumps of marks). For joins we can
simply wait at the intermediate root.
-/

namespace Extrude
open SmoothBranching.Extensions
open scoped Ultra.UPar
open Cal

variable [Setup]

@[expose] public def C (f : ℝ → Root) (t : ℝ) :=
  TendsCOn θ.M (𝓝 t) (fun u => (f u).g) (f t).g X

@[expose] public def Sound (f : ℝ → Root) (t : ℝ) :=
  Handle z p (f t) ∧ (z.crease = true →
    Geometry.VoiceAt P (ge (f t).g) (fun u => (f u).y) t)

lemma C.congr {f f'} {t} (h : C f t) (e : f =ᶠ[𝓝 t] f') : C f' t := by
  unfold C
  rw [← e.eq_of_nhds]
  intro x hx
  exact (h x hx).congr ((tendsto_fst.eventually e).mono fun _ eq => by rw [eq]) .rfl

lemma Sound.congr {f f'} {t} (h : Sound f t) (e : f =ᶠ[𝓝 t] f') : Sound f' t := by
  unfold Sound
  rw [← e.eq_of_nhds]
  exact ⟨h.1, fun b => (h.2 b).congr (e.fun_comp Root.y)⟩

def join (f g : ℝ → Root) (c t : ℝ) := if t < c then f t else g t

omit [Setup] in
lemma join_left (f g : ℝ → Root) {t c : ℝ} (h : t < c) : f =ᶠ[𝓝 t] join f g c :=
  (gt_mem_nhds h).mono fun _ e => (ite_eq_left e).symm

omit [Setup] in
lemma join_right {f g : ℝ → Root} {a t c : ℝ} (ha : a < c)
    (e : EqOn f g (Icc a c)) (h : c ≤ t) :
    g =ᶠ[𝓝 t] join f g c := by
  filter_upwards [lt_mem_nhds (ha.trans_le h)] with s hs
  unfold join
  split
  · rename_i h
    exact (e ⟨hs.le, h.le⟩).symm
  · rfl

public lemma stretch {x y} (h : Walk z p x y) {a b : ℝ} (hab : a < b) :
    ∃ f, (∀ t, C f t ∧ Sound f t) ∧ (∀ t ≤ a, f t = x) ∧ (∀ t ≥ b, f t = y) := by
  induction h generalizing a b with
  | trans _ _ i j =>
    obtain ⟨d, ha, hd⟩ := exists_between hab
    obtain ⟨c, hdc, hc⟩ := exists_between hd
    obtain ⟨f, hf, hl, hf'⟩ := i ha
    obtain ⟨g, hg, hg', hr⟩ := j hc
    have e : EqOn f g (Icc d c) := fun t ht =>
      (hf' t ht.1).trans (hg' t ht.2).symm
    refine ⟨join f g c, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rcases lt_or_ge t c with ht | ht
      · exact ⟨(hf t).1.congr (join_left f g ht), (hf t).2.congr (join_left f g ht)⟩
      · exact ⟨(hg t).1.congr (join_right hdc e ht), (hg t).2.congr (join_right hdc e ht)⟩
    · rw [join, ite_eq_left (ht.trans_lt (ha.trans hdc)), hl t ht]
    · rw [join, ite_eq_right (hc.trans_le ht).not_gt, hr t ht]
  | @jump x y hx hy hxy hand =>
    let f (t : ℝ) : Root := ⟨x.g, if t < b then x.y else y.y⟩
    have l t (h : t < b) : f t = x := by simp only [f, ite_eq_left h]
    have r t (h : b ≤ t) : f t = y := by simp only [f, ite_eq_right h.not_gt, hxy]
    refine ⟨f, fun t => ⟨?_, ?_, ?_⟩, fun t ht => l _ (ht.trans_lt hab), r⟩
    · exact fun u hu => (hx.floor.cd.contDiffAt hu).tendsCAt
    · rcases lt_or_ge t b with ht | ht
      · exact (l t ht).symm ▸ hx
      · exact (r t ht).symm ▸ hy
    · intro B
      exact Geometry.VoiceAt.jump (hx.pilot B) (hxy.symm ▸ hy.pilot B) (hand B) b
  | path f hf cont guide =>
    let k t := max 0 (min 1 ((t - a) / (b - a)))
    have kc : Continuous k := continuous_const.max (continuous_const.min
      ((continuous_id'.sub continuous_const).div_const _))
    have ki t : k t ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
    have kt t : Tendsto k (𝓝 t) (𝓝[Icc 0 1] (k t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨kc.continuousAt, .of_forall ki⟩
    refine ⟨fun t => f (k t), fun t => ⟨?_, hf _ (ki t), fun B => ?_⟩,
      fun t ht => ?_, fun t ht => ?_⟩
    · exact fun u hu => (cont _ (ki t) u hu).reindex (kt t)
    · exact Geometry.VoiceAt.of_cont ((hf _ (ki t)).pilot B)
        ((guide B _ (ki t)).tendsto.comp (kt t))
    · exact congrArg f (max_eq_left ((min_le_right ..).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hab.le))))
    · have h := (one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a)
      simp only [k, min_eq_left h, max_eq_right zero_le_one]

/-- Roll out a short path from the tangent end as long as its roots
possess walks. -/
lemma extend (f : ℝ → Root) (h₀ : C f 0)
    (h : ∀ᶠ t in 𝓝[>] 0, C f t ∧ Walk z p (f t) anchor ∧
      (z.crease = true → ContinuousAt (fun u => (f u).y) t)) :
    ∃ r, (∀ t, C r t) ∧ (∀ t > 0, Sound r t) ∧
      (∀ t ≤ 0, r t = f 0) ∧ (∀ t ≥ 1, r t = anchor) ∧
      f =ᶠ[𝓝[>] 0] r := by
  have lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨a, (ha : 0 < a), ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h.and lt)
  have hend := ha' (right_mem_Ioc.mpr ha)
  obtain ⟨b, hb, hb'⟩ := exists_between hend.2
  -- Stop and wait
  let k t := max 0 (min t a)
  have kc : Continuous k := continuous_const.max (continuous_id'.min continuous_const)
  have kl t (ht : t ≤ 0) : k t = 0 := max_eq_left ((min_le_left ..).trans ht)
  have kr t (ht : a ≤ t) : k t = a := by unfold k; rw [min_eq_right ht, max_eq_right ha.le]
  have ki t (ht : 0 < t) : k t ∈ Ioc 0 a :=
    ⟨(lt_min ht ha).trans_le (le_max_right ..), max_le ha.le (min_le_right ..)⟩
  have fc t : C (f ∘ k) t := by
    have hc : C f (k t) := by
      rcases le_or_gt t 0 with ht | ht
      · rwa [kl _ ht]
      · exact (ha' (ki _ ht)).1.1
    exact fun u hu => (hc u hu).reindex kc.continuousAt
  have fs t (ht : 0 < t) : Sound (f ∘ k) t := by
    obtain ⟨hw, hy⟩ := (ha' (ki _ ht)).1.2
    exact ⟨hw.left, fun B => Geometry.VoiceAt.of_cont (hw.left.pilot B)
      ((hy B).tendsto.comp kc.continuousAt)⟩
  -- Join
  obtain ⟨j, hj, jl, jr⟩ := stretch hend.1.2.1 hb'
  have e : EqOn (f ∘ k) j (Icc a b) := fun t ht =>
    (congrArg f (kr _ ht.1)).trans (jl t ht.2).symm
  refine ⟨join (f ∘ k) j b, fun t => ?_, fun t hpos => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · rcases lt_or_ge t b with ht | ht
    · exact (fc t).congr (join_left _ _ ht)
    · exact (hj t).1.congr (join_right hb e ht)
  · rcases lt_or_ge t b with ht | ht
    · exact (fs t hpos).congr (join_left _ _ ht)
    · exact (hj t).2.congr (join_right hb e ht)
  · rw [join, ite_eq_left (ht.trans_lt (ha.trans hb)), Function.comp_apply, kl _ ht]
  · rw [join, ite_eq_right (hb'.trans_le ht).not_gt, jr t ht]
  · filter_upwards [Ioc_mem_nhdsGT ha] with t ht
    rw [join, ite_eq_left (ht.2.trans_lt hb), Function.comp_apply]
    simp only [k, min_eq_left ht.2, max_eq_right ht.1.le]

/-! ### Detune -/

variable [Target] [SetupOK]

lemma rise : ∃ e d line slope, Rank z p g e d line slope ∧
    (∀ᶠ t in 𝓝 0, TendsCOn θ.M (𝓝 t) line (line t) X) ∧
    0 < deriv (fun t => d.read (ge (line t)) P) 0 := by
  obtain ⟨e, d, line, slope, h, hc⟩ := SetupOK.ripe
  rcases lt_or_gt_of_ne h.ne with hm | hp
  · have hp : 0 < deriv (fun t => d.read (ge (line (-t))) P) 0 := by
      rw [deriv_comp_neg (fun t => d.read (ge (line t)) P), neg_zero, neg_pos]
      exact hm
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using tendsto_id (α := ℝ) (x := 𝓝 0) |>.neg
    refine ⟨e, d, fun t => line (-t), -slope,
      ⟨h.tangent, h.centered, by simpa using h.zero, hn.eventually h.output, ?_, hp.ne'⟩,
      ?_, hp⟩
    · intro x hx
      have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hn.mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono (fun _ ht => neg_ne_zero.mpr ht)⟩
      simpa only [neg_zero, inv_neg, neg_smul, Pi.neg_apply, neg_neg] using!
        ((h.secant x hx).reindex ht).neg
    · filter_upwards [hn.eventually hc] with t ht
      exact fun x hx => (ht x hx).reindex tendsto_id.neg
  · exact ⟨e, d, line, slope, h, hc, hp⟩

omit [Target] [SetupOK] in
/-- In C we use a handoff from a path of pilots; in A we can
change marks freely. -/
lemma lead {a : Root} {x : V 3} (h : Walk z p a anchor)
    (link : z.crease = true →
      ∃ w : ℝ → V 3, ContinuousOn w (Icc 0 1) ∧ w 0 = x ∧
        (∀ r ∈ Icc (0 : ℝ) 1, Geometry.Pilot P (ge a.g) (w r)) ∧
        Geometry.Hand P (ge a.g) (w 1) a.y) :
    Walk z p ⟨a.g, x⟩ anchor := by
  have hroot (y) (hy : z.crease = true → Geometry.Pilot P (ge a.g) y) :
      Handle z p ⟨a.g, y⟩ := ⟨h.left.floor, h.left.edge, hy⟩
  refine .trans ?_ h
  by_cases b : z.crease = true
  · obtain ⟨w, hc, rfl, hw, hwd⟩ := link b
    have hh r (hr : r ∈ Icc (0 : ℝ) 1) : Handle z p ⟨a.g, w r⟩ :=
      hroot _ fun _ => hw r hr
    refine .trans (.path (fun r => ⟨a.g, w r⟩) hh ?_ (fun _ => hc))
      (.jump (hh _ (right_mem_Icc.mpr zero_le_one)) h.left rfl (fun _ => hwd))
    exact fun _ _ u hu => (h.left.floor.cd.contDiffAt hu).tendsCAt
  · exact .jump (hroot x (fun e => (b e).elim)) h.left rfl (fun e => (b e).elim)

variable [Pin.RootsAPI]
open Bichar

open Ultra in
lemma near_root {e} (he : Tangency z p g e)
    {gs : ℝ → Met} (symm : ∀ t x, (gs t x).IsSymm) (ht : TendsCOn 2 (𝓝[>] 0) gs (ge g) univ)
    {f : ℝ → Phase} (hf : ∀ᶠ t in 𝓝[>] 0, Pin.Trapped (gs t) z.K (f t)) :
    Tendsto f (𝓝[>] 0) (𝓝 e) := by
  let U := {u : V 4 | 0.112 < rad (sp u)}
  have ho : IsOpen U :=
    isOpen_lt continuous_const (continuous_rad.comp continuous_sp)
  have hc : Pin.cage z.K ⊆ U := fun _ hu =>
    lt_of_lt_of_le (by norm_num [rim]) (SetupOK.proper.subset hu).1
  apply tendsto_iff_near.mpr
  intro t hn
  have ht' : TendsCOn 2 uf (fun [_i : UIdx] => gs t) (ge g) U :=
    fun _ _ => (ht _ trivial).reindex hn.tendsto
  have base := baseLimit_of_symm ho ht'
    (fun _ hu => SetupOK.stage.floor.base.sliced_e (le_of_lt (show 0.112 < _ from hu)))
    (fun _ _ => .of_forall fun _ => symm _ _)
  have hl := lite_of_tends base (fun _ hx => (ht' _ hx).of_le (by norm_num))
  obtain ⟨e', he', hn'⟩ :=
    Pin.trapped_limit SetupOK.proper.compact hc hl (hn.tendsto.eventually hf)
  rwa [he.uniq e' he'] at hn'

variable [AccessAPI] [Beacon.SongAPI]

public theorem lyric_exists : ∃ L : Lyric, @LyricOK _ L := by
  obtain ⟨e, d, line, slope, h, hc, hp⟩ := rise
  let m t := ge (line t)
  let y t := (d.state (m t) P).1
  let f t : Root := ⟨line t, y t⟩
  have ctr : d.Centered (m 0) P (Pin.cage z.K) e := by
    unfold m; rw [h.zero]; exact h.centered
  have shot := h.shot_diff SetupOK.proper SetupOK.stage
  have sd : DifferentiableAt ℝ (fun t => d.state (m t) P) 0 := shot.fst
  have rd : DifferentiableAt ℝ (fun t => d.read (m t) P) 0 := shot.snd
  have spur := h.detune_faces SetupOK.proper SetupOK.stage hp SetupOK.access
  obtain ⟨phase, hphase⟩ := Eventually.choice (spur.mono fun _ ht => ht.2.2)
  -- Obtain marks along the upward line
  have guides :
      (z.crease = true → Beacon.VoiceNear P m y e) ∧
      ∀ᶠ t in 𝓝[>] 0, Walk z p (f t) anchor ∧ (z.crease = true → ContinuousAt y t) := by
    by_cases b : z.crease = true
    swap
    · refine ⟨fun e => (b e).elim, ?_⟩
      filter_upwards [hphase] with t ht
      obtain ⟨_, hw⟩ := Eventually.exists ht.2
      exact ⟨lead hw (fun e => (b e).elim), fun e => (b e).elim⟩
    -- Crease: traps are compact (thus pins converge), so we sing
    have full := SetupOK.proper.full b
    have ct : ∀ᶠ t in 𝓝 0, TendsCOn 2 (𝓝 t) m (m t) univ := by
      filter_upwards [hc] with t ht
      apply tendsCOn_back (by decide)
      have large : 2 ≤ θ.M := by upar at SetupOK.valid.tower
      exact fun u hu => (ht u hu).of_le (by exact_mod_cast large)
    have lim : TendsCOn 2 (𝓝[>] 0) m (ge g) univ := by
      rw [← h.zero]
      exact fun u hu => (ct.self_of_nhds u hu).filter_mono nhdsWithin_le_nhds
    have near := near_root h.tangent (fun _ => back_symm .e _) lim
      (hf := hphase.mono fun _ ht => ht.1.split.toTrapped)
    have persists : ∀ᶠ t in 𝓝 0, Cal.Stage z p (line t) := by
      have he := SetupOK.stage.persists SetupOK.proper
        (h.output.filter_mono nhdsWithin_le_nhds) h.tends
      filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
      rcases eq_or_ne t 0 with rfl | ht'
      · rw [h.zero]; exact SetupOK.stage
      · exact ht ht'
    have geom : ∀ᶠ t in 𝓝 0, TendsCOn 2 (𝓝 t) m (m t) (Pin.cage annulus) ∧
        Geometry.Setup (m t) rim stop ∧ Bichar.shift P (m t) = m t := by
      filter_upwards [persists, ct] with t ht hct
      exact ⟨fun u _ => hct u trivial, ht.floor.setup SetupOK.proper,
        funext (ht.floor.reg.echo.back .e)⟩
    obtain ⟨voice, link⟩ := Beacon.SongAPI.sing SetupOK.P_pos (full ▸ ctr)
      rd.hasDerivAt hp sd geom (hphase.mono fun _ ht => full ▸ ht.1) near
    refine ⟨fun _ => voice, ?_⟩
    filter_upwards [hphase, link] with t ht hlink
    obtain ⟨_, hw, -, path⟩ := (Eventually.and ht.2 hlink.2.2).exists
    exact ⟨lead hw (fun _ => path), fun _ => hlink.1⟩
  -- Extend on the right using a walk. Upstream secants are
  -- unchanged, since this only changes the curve away from zero.
  obtain ⟨r, hrc, hrs, left, right, germ⟩ :=
    extend f hc.self_of_nhds
      ((hc.filter_mono nhdsWithin_le_nhds).and guides.2)
  let : Lyric := ⟨r, slope⟩
  have line_germ : line =ᶠ[𝓝[>] 0] Lyric.g := germ.fun_comp Root.g
  have head t (ht : t ≤ 0) : Lyric.g t = g :=
    (congrArg Root.g (left _ ht)).trans h.zero
  refine ⟨inferInstance, {
    floor := fun u => ?_
    handle := fun hu => (hrs _ hu).1
    zero := head _ le_rfl
    left := fun hu => (left _ hu).trans (left _ le_rfl).symm
    right := fun hu => right _ hu
    cont := hrc
    secant := ?_
    voice := fun b _ hu => (hrs _ hu).2 b
    onset := ?_ }⟩
  · rcases le_or_gt u 0 with hu | hu
    · rw [head _ hu]
      exact SetupOK.stage.floor
    · exact (hrs _ hu).1.floor
  · intro x hx
    refine ((h.secant x hx).filter_mono (nhdsGT_le_nhdsNE 0)).congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually line_germ] with u hu
    rw [hu, h.zero]
  · refine ⟨e, d, h.tangent, h.centered, ?_, ?_, ?_, ?_, ?_⟩
    · have hr := hasDerivAt_iff_tendsto_slope_zero.mp rd.hasDerivAt
      refine ⟨_, hp, (hr.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_⟩
      filter_upwards [line_germ] with u hu
      rw [zero_add, ctr.read_zero, sub_zero, smul_eq_mul, ← hu]
      exact (div_eq_inv_mul _ _).symm
    · have hs := hasDerivAt_iff_tendsto_slope_zero.mp sd.hasDerivAt
      refine ⟨_, (hs.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_⟩
      filter_upwards [line_germ] with u hu
      rw [zero_add, ctr.state_eq, ← hu]
    · filter_upwards [line_germ, spur] with u hu hs
      obtain ⟨hs, hp, e', hb, -⟩ := hs
      rw [← hu]
      exact ⟨hs, hp, _, hb⟩
    · exact (congrArg Root.y (left _ le_rfl)).trans (congrArg Prod.fst ctr.state_eq)
    · intro b
      exact (guides.1 b).congr (line_germ.fun_comp ge) (germ.fun_comp Root.y)

@[instance_reducible, expose]
public def song : Lyric := lyric_exists.choose

public theorem song_ok : @LyricOK _ song := lyric_exists.choose_spec

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Attach.Extrude.song SmoothBranching.Attach.Extrude.song_ok

end Extrude

/-! ## Vessel selection

A: we track in the vessel sequence. The return of the metric at the
anchor is from the Reel. Return of the horizon is from Track.

C: the apparatus of fixed-anchor doors with specific width lets us
verify the crease signals **before** we go through the doors to deck
construction.
-/

namespace Fleet

variable [Target] [Setup] [ECore]

omit [Target] in
/-- Through a creased vessel: chamber signals for the seam return to
the anchor, and exact seating back in the tangent station. -/
public class Lit [Ship] [Portal] : Prop where
  shines : Beacon.Shines (ge Ship.v.g) Portal.P.T Portal.r Portal.a P (ECore.src 0)
  near : ∀ u, rad (sp u) ≤ 0.21 → u 0 ≤ 1 → ge Ship.v.g u = ge g u

/-- Record the *chosen* ship and portal (so one can, for instance,
produce the class with extra requirements on this choice). -/
public class Admission where
  ship : Ship
  portal : Portal
  ship_ok : ShipOK
  portal_ok : PortalOK
  lit : z.crease = true → Lit

omit [ECore] in
lemma order [SetupBasic] : vesselOrder ≤ θ.W := by
  have h := SetupBasic.large
  unfold vesselOrder
  omega

section
variable [Lyric]

def stop : RadGraph := ⟨fun _ => wide⟩

lemma ready_c [CreaseCase] {pace} {R : Reel} (h : R.Unspools pace) (j) :
    (R.vessel (fun _ => stop) j).Ready := by
  have no : z.crease ≠ false := by rw [CreaseCase.branch]; decide
  refine {
    base := h.base j
    cd := fun hx => (h.cd _ hx).of_le ?_
    reg := ⟨fun _ _ => by show 0 < wide; norm_num [wide], fun _ _ => contDiffAt_const⟩
    bound := fun _ => ⟨by show 0.136 < wide; norm_num [wide], le_rfl⟩
    vac := fun hu => h.vacC CreaseCase.branch j _ (sub_nonpos.mp hu)
    core := h.core j
    null := fun e => (no e).elim
    top := fun e => (no e).elim
    below := fun e => (no e).elim
    stop := fun _ _ => rfl }
  exact_mod_cast (show vesselOrder ≤ reelOrder from Nat.add_le_add_left (by decide) _)

variable [SetupBasic] [Front] [FrontOK] [Door.API]

@[instance_reducible]
public def admit_a [LyricBasic] [SpoolAPI] [RoundCase] [Track.API] : Admission := by
  apply Classical.choice
  obtain ⟨pace, hp, track⟩ := Track.API.round
  obtain ⟨R, roll⟩ := exists_unspools pace hp
  obtain ⟨H, ready, sends⟩ := track R roll
  have doors := Door.API.join SetupBasic.anchorFloor.base.good FrontOK.valid.wards
    order FrontOK.valid.door (roll.sends _) ready (fun _ => ⟨_, sends, FrontOK.valid.section_eq⟩)
  obtain ⟨j, hr, door⟩ := (ready.and doors).exists
  let : Ship := ⟨R.vessel H j⟩
  obtain ⟨D, ok, -⟩ := door
  exact ⟨inferInstance, D, ⟨hr⟩, ok, by rw [RoundCase.branch]; simp⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Attach.Fleet.admit_a

variable [CreaseCase] [Beacon.TrackAPI]

public lemma admitting_c {R : Reel} (roll : R.Unspools (fun x => x ^ 2)) :
    ∀ᶠ j in atTop, ∃ u : Admission,
      u.ship.v.g = R.g j ∧ u.portal.P = Front.P.scale (R.c j) ∧
      u.portal.r = Front.r ∧ u.portal.a = Front.a := by
  have signal := Beacon.TrackAPI.shines roll FrontOK.valid.door.anchor.width.1
  have doors := Door.API.join SetupBasic.anchorFloor.base.good FrontOK.valid.wards
    order FrontOK.valid.door (roll.sends _) (.of_forall (ready_c roll))
    (by rw [CreaseCase.branch]; simp)
  filter_upwards [signal, doors] with j hs door
  let : Ship := ⟨R.vessel (fun _ => stop) j⟩
  obtain ⟨D, ok, hP, info⟩ := door
  refine ⟨⟨inferInstance, D, ⟨ready_c roll j⟩, ok, fun b => ⟨?_, roll.coreE j⟩⟩,
    rfl, hP, info CreaseCase.branch⟩
  rw [hP, (info b).1, (info b).2]
  exact hs

@[instance_reducible]
public def admit_c [LyricBasic] [SpoolAPI] : Admission := by
  apply Classical.choice
  obtain ⟨R, roll⟩ := exists_unspools (fun x => x ^ 2) (fun _ h => pow_pos h.1 _)
  obtain ⟨_, u, -⟩ := (admitting_c roll).exists
  exact ⟨u⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Attach.Fleet.admit_c

end

variable [Admission]

public theorem lit [CreaseCase] : @Lit _ _ Admission.ship Admission.portal :=
  Admission.lit CreaseCase.branch

attribute [instance_reducible] Admission.ship Admission.portal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Attach.Fleet.Admission.ship SmoothBranching.Attach.Fleet.Admission.portal
  SmoothBranching.Attach.Fleet.Admission.ship_ok SmoothBranching.Attach.Fleet.Admission.portal_ok

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Attach.Fleet.lit

end Fleet

/-! ## Deck choice -/

namespace Registry
open Middle World.Panel

/-- In the crease case: cost-splitting through the original vessel. -/
public class CameBy [BaseStation] [Ship] [Portal] [Deck] : Prop where
  route : Beacon.Route (ge Ship.v.g) Portal.P.T Portal.r Portal.a Deck.ref
  agree : EqOn (ge Ship.v.g) BaseStation.e eCoords

public class Manifest [Target] [Setup] [BaseStation] [LaunchBase] [ECore]
    [Ship] [Portal] [RestMass] where
  deck : Deck
  ok : DeckOK
  fixed : DeckStatic
  far : DeckFar
  data : DeckMatch
  round : z.crease = false → DeckOpt
  chosen : Model.Chosen
  crease : z.crease = true → DeckStop ∧ DeckTests ∧ CameBy

/-- There is room to pose data a bit past the threshold. -/
lemma room [ECore] (hc : 0 < ECore.clearance)
    {f} (hf : ∀ θ, rad θ = 1 →
      f θ ∈ Icc rim (min stop (ECore.Γ.r (0, θ))))
    {A : V 3 → ℝ} (ha : Continuous A)
    (hs : ∀ z, 0 ≤ A z ↔ 0 ≤ lip f z) (hp : ∀ z, 0 < A z ↔ 0 < lip f z) :
    ∃ ε > 0, ∀ z, -ε < A z → z ∈ foldDomain := by
  have h θ hθ : f θ ∈ Icc rim 0.19 :=
    ⟨(hf θ hθ).1, (le_min_iff.mp (hf θ hθ).2).1.trans (by norm_num [stop])⟩
  obtain ⟨ε, he, margin⟩ := lip_margin h ha hs hp (half_pos hc)
  refine ⟨ε, he, fun z hz => exterior_mono ?_ (margin z hz)⟩
  intro x hx
  exact ⟨hx.1, hx.2.trans (by gcongr; exact (hf _ (rad_angle _)).2)⟩

lemma room_c [ECore] [StopCore] (hc : 0 < ECore.clearance)
    {B : Middle.Base} {k : ℕ} (ok : B.Ok 1 k)
    (edge : IsLevel (fun _ => stop) B.A B.last) :
    ∃ q ∈ Ioo B.last B.hi, B.region q ⊆ foldDomain := by
  have hs : rim ≤ stop := by norm_num [rim, stop]
  have h θ (_ : rad θ = 1) : stop ∈ Icc rim (min stop (ECore.Γ.r (0, θ))) :=
    ⟨hs, le_min le_rfl (by rw [StopCore.eq]; linarith only [hc])⟩
  let r := 1 / (64 * stop)
  have pos : 0 < stop := rim_pos.trans_le hs
  have hr : 0 ≤ r := by unfold r; positivity
  have ray z : B.A (r • angle z) = B.last := by
    let x := invert (stop • angle z)
    have hrad : rad x = r :=
      sub_eq_zero.mp (lip_edge (f := fun _ => stop) (rad_angle z) hs)
    have ha : angle x = angle z := by
      unfold x; rw [angle_invert, angle_smul pos, angle_eq (rad_angle _)]
    rw [← ha, ← hrad, rad_smul_angle]
    exact edge _ (rad_angle z)
  have inrange z : B.A (r • angle z) ≤ B.hi := (ray z).le.trans ok.gap.le
  obtain ⟨ε, he, margin⟩ := room hc (f := fun _ => stop) h
    (A := fun z => B.last - B.A z) (continuous_const.sub ok.radial.cont)
    (fun z => by
      rw [lip, sub_nonneg, sub_nonneg]
      simpa only [rad_smul_angle, ray] using ok.radial.ray_le hr (rad_nonneg z) (inrange z))
    (fun z => by
      rw [lip, sub_pos, sub_pos]
      simpa only [rad_smul_angle, ray] using ok.radial.ray_lt hr (rad_nonneg z) (inrange z))
  obtain ⟨q, hq, hq'⟩ := exists_between (lt_min ok.gap (lt_add_of_pos_right B.last he))
  refine ⟨q, ⟨hq, (lt_min_iff.mp hq').1⟩, ?_⟩
  intro z (hz : B.A z < q)
  exact margin z (by linarith only [hz, (lt_min_iff.mp hq').2])

lemma narrow {B : Middle.Base} {k : ℕ} (ok : B.Ok 1 k)
    {q} (hq : q ∈ Ioo B.last B.hi) :
    Middle.Base.Ok { B with hi := q } 1 k := {
  ok with
  gap := hq.1
  radial := ok.radial.mono hq.2.le
  vac := fun hp => ok.vac ⟨hp.1, hp.2.trans hq.2⟩
  exit := fun h hp => ok.exit h ⟨hp.1, hp.2.trans hq.2⟩
  mark := ok.mark_at (ok.lo_le.trans hq.1.le) hq.2.le
  match_side := fun hz => ok.match_side (hz.trans hq.2)
  dn := fun hx => ok.dn ⟨hx.1, hx.2.trans hq.2⟩
  bridge := fun hz => ok.bridge (hz.trans hq.2) }

lemma recheck {g g'} {B : Middle.Base} {a y}
    (safe : Safe g a y B) (e : ∀ x ∈ eCoords, g =ᶠ[𝓝 x] g') (q) :
    Safe g' a y { B with hi := q } := by
  obtain ⟨w, v, safe⟩ := safe
  refine ⟨w, v.transport e q, fun D hD => ?_⟩
  filter_upwards [safe D hD] with _ hk
  obtain ⟨m, h⟩ := hk
  refine ⟨m, h.transport ?_ ?_ q⟩ <;> ext <;> constructor <;> intro h <;>
    exact h.change fun x hx _ => by
      simp only [Lor.causal, Lor.time, Lor.ofSlice, (e x hx).eq_of_nhds, imp_self]

variable [Target] [Setup] [BaseStation] [LaunchBase] [ECore]

section
variable [Ship] [Portal] [RestMass] [Manifest]

attribute [instance_reducible] Manifest.deck

public theorem deck_opt [RoundCase] : @DeckOpt _ Manifest.deck :=
  Manifest.round RoundCase.branch

public theorem deck_stop [CreaseCase] : @DeckStop Manifest.deck :=
  (Manifest.crease CreaseCase.branch).1

public theorem deck_tests [CreaseCase] : @DeckTests _ _ Manifest.deck :=
  (Manifest.crease CreaseCase.branch).2.1

public theorem came_by [CreaseCase] : @CameBy _ _ _ Manifest.deck :=
  (Manifest.crease CreaseCase.branch).2.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Attach.Registry.Manifest.deck SmoothBranching.Attach.Registry.Manifest.ok
  SmoothBranching.Attach.Registry.Manifest.fixed SmoothBranching.Attach.Registry.Manifest.far
  SmoothBranching.Attach.Registry.Manifest.data SmoothBranching.Attach.Registry.Manifest.chosen

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance]
  SmoothBranching.Attach.Registry.deck_opt

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance]
  SmoothBranching.Attach.Registry.deck_stop SmoothBranching.Attach.Registry.deck_tests
  SmoothBranching.Attach.Registry.came_by

end

open Cuts
variable [BiGauge] [Merger.EBase] [Ship] [Portal] [Form] [PortalOK] [FormOK]

@[instance_reducible]
public def enter_a [RoundCase] [WrappedStation] [WrapAPI] :
    @Manifest _ _ _ _ _ _ _ restMass := by
  apply Classical.choice
  obtain ⟨α, w⟩ := WrappedStation.ready
  obtain ⟨ε, he, inner⟩ := room Merger.EBase.clearance_pos
    (fun x hx => ⟨(w.radius x hx).1, le_min (w.radius x hx).2 le_rfl⟩)
    (w.smooth.continuous.comp Form.futureX.continuous)
    (fun z => (w.sign z).nonneg) (fun z => (w.sign z).1)
  obtain ⟨_, _, _, _, -, -, -, _, _, _, b, r, opt, wide⟩ := WrapAPI.wrap w he
  let := restMass
  let : Deck := ⟨b.B⟩
  refine ⟨inferInstance, ⟨r.deck.geom⟩, ⟨PortalOK.common.mass, r.deck.static⟩,
    ⟨r.deck.far⟩, ⟨fun z hz => inner z (wide z hz), ?_⟩,
    fun _ => ⟨opt⟩, r.deck.chosen, by rw [RoundCase.branch]; simp⟩
  rw [← FormOK.fold]
  exact r.deck.data

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.A] attribute [instance] SmoothBranching.Attach.Registry.enter_a

open Host Beacon

@[instance_reducible]
public def enter_c [CreaseCase] [StopCore] [Fleet.Lit] [PlacementBasic] [Seated]
    [CapAPI] [CrossAPI] :
    @Manifest _ _ _ _ _ _ _ restMass := by
  apply Classical.choice
  let leg (c : Cartan.Cap) : Kite :=
    ⟨future, Portal.a, Portal.d.m, Portal.d.R, c, Portal.Kp, Portal.h, Portal.α,
      Portal.d.plus, Form.futureData, Form.futureX⟩
  have hl : Target.r + 13000 + 2 ≤ cutOrder := by unfold cutOrder; omega
  have hd : Target.r + 13000 + 2 ≤ doorOrder := by unfold doorOrder; omega
  have start : (leg Portal.cp).Start (Target.r + 13000 + 2) :=
    ⟨FormOK.future_fine.of_le hl, FormOK.future_meets,
      PortalOK.future.of_le (by exact_mod_cast hd), PortalOK.aligned_p, PortalOK.static_p,
      FormOK.futureX, ⟨PortalOK.crease, PortalOK.width.2.trans (by norm_num)⟩, PortalOK.large,
      by change Portal.P.D ≤ _
         linarith only [PortalOK.common.room, PortalOK.good.D_pos]⟩
  obtain ⟨c, ok⟩ := CapAPI.finish (by omega) start
  change (leg c).Ok _ at ok
  obtain ⟨B, gd, edge, safe, route⟩ := CrossAPI.cross ok PortalOK.common.mass
    (FormOK.sound.of_le (by omega)) Fleet.Lit.shines
  obtain ⟨q, hq, inner⟩ := room_c Merger.EBase.clearance_pos gd.geom edge
  obtain ⟨T, hT, far⟩ := gd.far
  let := restMass
  let : Deck := ⟨{ B with hi := q }⟩
  have agree : ∀ u ∈ eCoords, ge Ship.v.g =ᶠ[𝓝 u] BaseStation.e := by
    intro u hu
    have r : Icc 0.12 0.20 ∈ 𝓝 (rad (sp u)) :=
      Icc_mem_nhds (lt_of_lt_of_le (by norm_num [rim]) hu.2.1)
        (hu.2.2.trans_lt (by norm_num [stop]))
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt r,
      (continuous_apply 0).continuousAt (ge_mem_nhds (hu.1.trans_lt zero_lt_one))]
      with x (hx : rad (sp x) ∈ Icc 0.12 0.20) ht
    exact (Fleet.Lit.near x (hx.2.trans (by norm_num)) ht).trans (PlacementBasic.e_on x hx).symm
  refine ⟨inferInstance, ⟨narrow gd.geom hq⟩,
    ⟨PortalOK.common.mass, { gd.static with }⟩,
    ⟨T, hq.2.le.trans hT, far⟩, ⟨inner, ?_⟩, by rw [CreaseCase.branch]; simp,
    Model.trim gd.chosen hq.2.le, fun _ =>
      ⟨⟨edge⟩, ⟨?_⟩, route.trim q, fun u hu => (agree u hu).eq_of_nhds⟩⟩
  · rw [← FormOK.fold]
    intro z (hz : B.A z < q)
    exact gd.data (hz.trans hq.2)
  · rw [Seated.period]
    exact recheck safe agree q

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.C] attribute [instance] SmoothBranching.Attach.Registry.enter_c

end Registry

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
