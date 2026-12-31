module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Site
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondLineup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
-- begin internal
import Mathlib.Analysis.Convex.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.PolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve.Lab
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorSweep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Carving
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedChart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Presented
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedTransfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSoftAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationNearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondTailRestrict
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobRNegl

-- end internal

/-!
# High-order injection (Carve)

Send a packet to focus at a chosen site of a stable station, to steer
a finite metric jet. Only fixed-geometric hypotheses on the beam are
needed. The result used for installing a flat site in Foundry.

We set up a disk of approximate solutions, smooth their incoming
profiles in the disk parameter, then do the correction and exterior
return. The readings are as targeted and internally continuous.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate -- internal

-- begin internal

section
open scoped Dominance EvRW Price Sat.Tactic Source.Config
open Set Filter Topology
open Focus ER Veil Aug
open Surgery Tail

variable {c : Source.Config} {m : ℕ} {j : Job c} {v : j.Venue} {i : j.Id}
    {K N : Scale} {u : ℋ (Payload m)} {p q : ℋ (Play c)} {B : Set (X 3)}

/-! ## Smoothing the incoming message as a function of disk parameters -/

local notation "k" => K.val

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ℋ (E → F)}

lemma full_cones : CommonCones ({univ} : Set (Set E)) 1 := by
  intro x
  refine ⟨0, by simp, ?_⟩
  simp only [mem_singleton_iff, forall_eq, InwardAt, interior_univ, mem_univ, implies_true]

lemma pair_pds (hf : ∀ n, CMod K n f) (hg : ∀ n, CMod K n g)
    (hh : ∀ x : ℋ E, K.Negl ((f-g) x)) (w : List ι) (x : ℋ E) :
    K.Negl (pds w (f-g) x) := by
  obtain ⟨a, ha, hf⟩ := hf (w.length+1)
  obtain ⟨b, hb, hg⟩ := hg (w.length+1)
  have h := (hf.and hg).mono fun ⟨hf, hg⟩ => hf.sub hg
  refine K.negl_interp one_pos (Ev.all full_cones)
    (h.mono fun h _ _ => h.cAt _) ?_ (fun x _ => hh x) x (Ev.all trivial) w (Nat.lt_succ_self _)
  intro y _ w hw
  dominance only [ha, hb, h.mono fun h => h.bound w hw y]

end

def Tiny (K : Scale) (φ : ℋ Source.Profile) : Prop :=
  ∀ (n : ℕ) (r : ℝ), Ev (CBd n φ (K.val^r))

lemma pair_cost {f g : ℋ Source.Profile} (hf : ∀ n, CMod K n f) (hg : ∀ n, CMod K n g)
    (hh : ∀ y : ℋ (X 3), K.Negl ((f-g) y)) : Tiny K (f-g) := by
  refine fun n r => Ev.cBd (fun y => ?_) (.all (Real.rpow_nonneg K.pos.le _)) (fun w _ y _ => ?_)
  · obtain ⟨_, _, hf⟩ := hf n
    obtain ⟨_, _, hg⟩ := hg n
    evt [hf, hg]; exact (hf.sub hg).cAt _
  · exact pair_pds hf hg hh w y (r-1) r (by price)

lemma pinhole (K : Scale) : ∃ ε : ℋ ℝ, Ev (0 < ε) ∧ K.Negl ε := by
  obtain ⟨L, hL, -⟩ := K.exists_bigger (fun _ => True) (.const _) (fun _ _ => trivial)
  exact ⟨L.val⁻¹, Ev.all (inv_pos.mpr L.pos),
    .of_boost hL (a := -1) (by dominance only) (by norm_num)⟩

lemma mixConvex (n : ℕ) (φ : Source.Profile) (r : ℝ) :
    Convex ℝ {x : Psy c B | CBd n (x.funOf - φ) r} := by
  intro x hx y hy a b ha hb hab
  have hm := ((show CBd _ _ _ from hx).const_smul a).add
    ((show CBd _ _ _ from hy).const_smul b)
  rw [← add_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hab, one_mul] at hm
  change CBd n ((a • x.funOf + b • y.funOf) - φ) r
  convert hm using 1
  change _ = a • (x.funOf - φ) + b • (y.funOf - φ)
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]

variable {d : ℕ}
def disk (d : ℕ) := Metric.closedBall (0 : X d) 1
local notation "ball" => disk d

def fiber (φ : X d → Source.Profile) (δ : ℝ) (x : X d) : Set (Psy c B) :=
  {a | x ∈ ball → ∀ n r, (∀ y ∈ ball, dist y x < δ → CBd n (φ y - φ x) r) →
    CBd n (a.funOf - φ x) r}

lemma smear {φ : X d → Source.Profile} {δ : ℝ} (hd : 0 < δ)
    (hv : ∀ z ∈ ball, Source.Valid (φ z) ∧ tsupport (φ z) ⊆ B) (c : Source.Config) :
    ∃ g : C(X d, Psy c B), ∀ x, g x ∈ fiber φ δ x := by
  have ht (x : X d) : Convex ℝ (fiber (c := c) (B := B) φ δ x) :=
    fun _ ha _ hb _ _ hp hq he hx n r h => mixConvex n _ r (ha hx n r h) (hb hx n r h) hp hq he
  refine exists_continuous_forall_mem_convex_of_local_const ht fun z => ?_
  by_cases hz : z ∈ ball
  · refine ⟨Psy.pack c B (φ z), ?_⟩
    filter_upwards [Metric.ball_mem_nhds z hd] with x hx _ n r h
    rw [Psy.fun_pack (hv z hz).1 (hv z hz).2]
    exact h z hz (by rw [dist_comm]; exact hx)
  · have hc : IsClosed ball := Metric.isClosed_closedBall
    refine ⟨0, ?_⟩
    filter_upwards [hc.isOpen_compl.mem_nhds hz] with y hy hy'
    exact (hy hy').elim

/-- Continuous smoothing at K-negligible radius. Ordinary partition of unity
in `smear` preserves all the local convex constraints (`fiber`). -/
lemma smoothing (φ : ℋ (X d → Source.Profile))
    (hv : Ev (∀ z ∈ ball, Source.Valid (φ z) ∧ tsupport (φ z) ⊆ B))
    (hm : ∀ z z' : ℋ (X d), Ev (z ∈ ball) → Ev (z' ∈ ball) → K.Negl (z-z') →
      Tiny K (φ z - φ z')) (c : Source.Config) :
    ∃ g : ℋ C(X d, Psy c B), ∀ z : ℋ (X d), Ev (z ∈ ball) → Tiny K ((g z).funOf - φ z) := by
  obtain ⟨δ, hd, ht⟩ := pinhole K
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp ((hd.and hv).mono fun ⟨hd, hv⟩ => smear hd hv c)
  refine ⟨g, fun x hx n r => ?_⟩
  apply Ev.mp _ ((hg.and hx).mono fun ⟨hg, hx⟩ => hg x hx n _)
  refine Ev.forall_imp.mpr fun y hy => Ev.imp_iff.mpr fun he => ?_
  simp only [dist_eq_norm] at he
  exact hm y x hy hx (by dominance only [he, ht]) _ _

/-! ## Single-message retuning -/

local notation "Msg" => Psy c (B ∩ j.box)
def aim (j : Job c) {C : Set (X 3)} (z : Psy c C) : Feed ℝ :=
  (j.root.v, j.root.profile + z.funOf, 0)

lemma aim_add (z : Msg) : j.base.feed + Feed.ofProfile z.funOf = aim j z :=
  Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))

/-- From `launch`, at one disk point: geometry, raw approximation, retuned message. -/
structure Tune (m : ℕ) (v : j.Venue) (i : j.Id) (K N : Scale)
    (u : ℋ (Payload m)) (p : ℋ (Play c)) (z : ℋ Msg) : Prop
    extends Gig m v i K N u p where
  introP : Presented v K p
  tiny : Tiny K (z.funOf - (p.profile - j.base.profile))

variable {z : ℋ (Psy c (B ∩ j.box))}

namespace Tune
variable (h : Tune m v i K N u p z)
include h

lemma support [Cur] : tsupport (aim j z).profile ⊆ j.box :=
  (tsupport_add j.root.profile z.funOf).trans
    (union_subset h.cover (z.support.trans inter_subset_right))

lemma cost (x : ℋ (X 3)) :
    K.g.Sym ⊤ z.funOf x (fun _ => k) ((k^m)⁻¹) := by
  have ha := h.lead.msg x
  evrw [h.size (K := K)] at ha
  refine Gauge.Sym.along_add ?_ ha
  refine ⟨fun n _ => (h.tiny n 0).mono (fun h => h.cAt _), fun w _ _ => ?_⟩
  have hb := (h.tiny w.length (-m)).mono fun h => h.bound _ (le_refl w.length) x
  simp only [List.map_const', List.prod_replicate]
  exact Gauge.Dom.trans (.of_le (hb.mono fun h => h.trans (le_abs_self _))) (by dominance only)

lemma size_hyp : j.order = 1 → Robust.required ≤ c.r := by
  have := h.big
  omega

variable [c.Ready]
lemma poly : PolyHost K j.base.toStage p :=
  h.introP.polyHost h.size_hyp

lemma pin : Pin K p := h.introP.pin h.size_hyp

lemma retune {f : ℋ (Feed ℝ)} (he : Ev (f = aim j z)) : Retune K p f := by
  have hv : Ev (Source.Valid (aim j z).profile) :=
    .all (h.deck.good.host.feed.profile.add z.valid)
  refine h.introP.retune he hv (.all (fun hx => h.support hx)) fun a => ?_
  change Ev (CBd _ (j.base.profile + z.funOf - p.profile) _)
  simpa only [sub_sub_eq_add_sub, add_comm j.base.profile] using h.tiny (profileReg c) a

lemma recut : Retune K p (aim j z) := h.retune (Ev.all rfl)

lemma edited_concert (hq : Edited K p (aim j z) q) :
    Concert m v i K N u p q := by
  have ht := h.retune hq.feed
  have hc := h.poly.corrected h.pin ht {hq with feed := Ev.all rfl}
  refine ⟨h.toGig, ⟨h.introP, h.forge, h.cover, ht, ?_, ?_, hc⟩, ?_⟩
  · exact hq.feed.mono fun he => by rw [Play.force, he]; rfl
  · exact hq.feed.mono fun he => by rw [Play.profile, he]; exact h.support
  · intro x
    have he : Ev (q.profile - j.root.profile = z.funOf) :=
      hq.feed.mono fun he => by rw [Play.profile, he]; exact add_sub_cancel_left ..
    evrw [he]; exact h.cost x

end Tune

/-! ## Casting the disk -/

/-- A finished performance at one disk point. -/
structure Cast (m : ℕ) (v : j.Venue) (i : j.Id) (K N : Scale)
    (u : ℋ (Payload m)) (p : ℋ (Play c)) (z : ℋ Msg)
    (q : ℋ (Play c)) (T : ℋ (Station c)) : Prop
    extends Tune m v i K N u p z where
  edit : Edited K p (aim j z) q
  done : Ev (Return j q T)
  soft (ε : ℝ) (_ : 0 < ε) : Ev (j.root.soft ε T)

variable {T : ℋ (Station c)}

/-- At each disk point we can correct and finish; hence do it across
the disk by internal choice, since only countably many conditions matter. -/
lemma reroll [c.Ready] {u : ℋ (X d → Payload m)} {p : ℋ (X d → Play c)}
    {z : ℋ (X d → Msg)}
    (h : ∀ x : ℋ (X d), Ev (x ∈ ball) → Tune m v i K N (u x) (p x) (z x)) :
    ∃ (q : ℋ (X d → Play c)) (T : ℋ (X d → Station c)),
      ∀ x : ℋ (X d), Ev (x ∈ ball) → Cast m v i K N (u x) (p x) (z x) (q x) (T x) := by
  let : Nonempty (Play c × Station c) := ⟨j.base, j.root⟩
  obtain ⟨g, hg⟩ := Sat.selector (R := fun (x : ℋ (X d)) (w : ℋ (Play c × Station c)) =>
    Edited K (p x) (aim j (z x)) w.1 ∧ Ev (Return j w.1 w.2) ∧
    ∀ ε : ℚ, (0 : ℝ) < ε → Ev (j.root.soft ε w.2)) (by sati)
  refine ⟨fun x => (g x).1, fun x => (g x).2, fun x hx => ?_⟩
  have h := h x hx
  obtain ⟨q, hq⟩ := h.poly.correct h.pin h.recut
  obtain ⟨T, hT, hs⟩ := (h.edited_concert hq.toEdited).finish
  obtain ⟨he, hd, hs⟩ := hg x ⟨(q, T), hq.toEdited, hT, fun ε => hs ε⟩
  refine ⟨h, he, hd, fun ε hε => ?_⟩
  obtain ⟨r, hr, he⟩ := exists_rat_btwn hε
  exact (hs r hr).mono fun h => h.mono he.le

structure Ensemble (m : ℕ) (v : j.Venue) (i : j.Id) (K N : Scale)
    (u : ℋ (Fin d → Payload m)) (p : ℋ (X d → Play c)) (z : ℋ (X d → Msg))
    (q : ℋ (X d → Play c)) (T : ℋ (X d → Station c)) : Prop where
  cast (x : ℋ (X d)) (_ : Ev (x ∈ ball)) :
    Cast m v i K N (Payload.mix u x) (p x) (z x) (q x) (T x)
  together : Together j K p
  cont : Ev (Continuous z)

lemma ball_norm {x : ℋ (X d)} (hx : Ev (x ∈ ball)) : Ev (‖x‖ ≤ 1) := by
  simpa [disk] using hx

/-- Raw construction, message smoothing, correction and exterior return. -/
lemma launch [c.Ready] (h : Stage m v i)
    (hb : v.patch i (32*j.w) ⊆ B) {u : ℋ (Fin d → Payload m)}
    (hu : ∀ l : Fin d, Payload.OK (port v i) K (u l)) :
    ∃ N p z q T, Ensemble (B := B) m v i K N u p z q T := by
  obtain ⟨N, hd, hN⟩ := duty hu
  obtain ⟨p, ht, hp⟩ := carving h.big h.toSound h.toSeams h.deck h.cover h.stable
    (fun l => harp j k N.val⁻¹ (u l)) (fun l => h.harp_ok hd (hN l))
  have hz (x : ℋ (X d)) (hx : Ev (x ∈ ball)) :
      Gig m v i K N (Payload.mix u x) (p x) ∧ Presented v K (p x) := by
    obtain ⟨ho, hl⟩ := hp x (ball_norm hx)
    simp only [harp_mix] at hl
    exact ⟨⟨h, hd, Payload.OK.mix hN (ball_norm hx), hl⟩,
      ho, h.deck, h.toGuarded, Play.Stable.controlled h.stable h.deck.good.host,
      .inr h.big, fun e => False.elim (by have := h.big; omega)⟩
  let φ : ℋ (X d → Source.Profile) := fun x => (p x).profile - j.root.profile
  have hv : Ev (∀ x ∈ ball, Source.Valid (φ x) ∧ tsupport (φ x) ⊆ B ∩ j.box) := by
    refine Ev.forall_imp.mpr fun x hx => ?_
    obtain ⟨hg, ha⟩ := hz x hx
    evt [ha.approx.feed, hg.lead.support] with hf hs
    refine ⟨hf.profile.sub h.deck.good.host.feed.profile, hs.trans (iUnion_subset fun i' => ?_)⟩
    rw [h.eq i']
    exact subset_inter hb ((h.patch i).trans interior_subset)
  have hm (x y : ℋ (X d)) (hx : Ev (x ∈ ball)) (hy : Ev (y ∈ ball))
      (hn : K.Negl (x-y)) : Tiny K (φ x - φ y) := by
    unfold φ
    simp only [sub_sub_sub_cancel_right]
    exact pair_cost (hz x hx).2.approx.msg (hz y hy).2.approx.msg
      (ht x y (ball_norm hx) (ball_norm hy) hn).1
  obtain ⟨g, hg⟩ := smoothing φ hv hm c
  have ha (x : ℋ (X d)) (hx : Ev (x ∈ ball)) :
      Tune m v i K N (Payload.mix u x) (p x) (g x) :=
    ⟨(hz x hx).1, (hz x hx).2, hg x hx⟩
  obtain ⟨q, T, hq⟩ := reroll ha
  exact ⟨_, _, _, _, _, hq, ht, Ev.all g.continuous⟩

/-! ## Reading the returned station, and uniqueness when the pulse is small -/

local notation "spot" => site j i
variable [c.Ready]

namespace Cast
variable (h : Cast m v i K N u p z q T)
include h

lemma concert : Concert m v i K N u p q := h.edited_concert h.edit

lemma germ : Ev (T.G .inner =ᶠ[𝓝 spot] tensor q.g) := by
  evt [h.done, h.concert.around_lab (x := spot) cv_const] with hd hx
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact congrArg unpack (hd.agree hy)

omit [c.Ready] in
lemma profile : Ev (T.profile - j.root.profile = z.funOf) := by
  evt [h.done, h.edit.feed] with hd he
  rw [hd.profile, Play.profile, he]
  exact add_sub_cancel_left ..

lemma psy_small (hm : 10*c.r ≤ m) (ε : ℝ) (he : 0 < ε) :
    Ev (CBd (profileReg c) z.funOf ε) := by
  obtain ⟨_, hc, hs⟩ := CBd.tender h.cost (show profileReg c < m by budget c [hm])
  evt [hs, hc.ev (eventually_lt_nhds he)] with hs hc
  exact hs.mono hc.le

lemma silent : K.Negl (listened j q - listened j p) :=
  h.concert.prov.companion.silent

lemma small (hm : 10*c.r ≤ m) :
    Cv (j.base.delta q) 0 := by
  have hp := h.introP.delta_cv (by rw [h.order]; omega)
  have hd : Cv (dist (listened j p) (listened j q)) 0 := by
    simp only [dist_eq_norm', cv_zero_iff]
    dominance only [h.silent]
  have ha := hp.add hd
  rw [add_zero] at ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha
    (fun _ => dist_nonneg) (fun _ => dist_triangle ..)

lemma high (V : ℋ (Station c)) (hm : 10*c.r ≤ m) (hv : Station.Cvg V j.root)
    (hg : Ev (V.Good ∧ V.v = j.root.v ∧ V.profile = T.profile)) :
    Ev (localJet m V spot = localJet m T spot) := by
  have hvd := h.deck.host.stage
  have hδ := hv.delta_crop h.deck.good (hg.mono fun h => h.1) hvd.small hvd
  obtain ⟨r, hr, hu⟩ := h.deck.host.uniq_change (h.deck.stable_iff.mpr h.stable) h.introP.box
  have twins : Ev (q.Twin (V.deckPlay j.D)) := by
    evt [hg, hv.stage_crop j.D.wedge, hδ.ev (eventually_lt_nhds hr), h.profile,
      h.edit.feed, h.edit.candidate, h.concert.host.stage, (small h hm).ev (eventually_lt_nhds hr),
      h.psy_small hm r hr] with hg he hl hp hf hc hs hq hp'
    have hv : (V.orbit.crop j.D.wedge).Candidate :=
      Play.Crop.candidate hvd.small hg.1.host.candidate
    refine hu _ z.valid (z.support.trans inter_subset_right) hp' _ _
      hs (hf.trans (aim_add z).symm) hc he ?_ hv hq.le hl.le
    refine Eq.trans ?_ (aim_add z).symm
    exact Prod.ext hg.2.1 (Prod.ext (hg.2.2.trans (sub_eq_iff_eq_add'.mp hp)) rfl)
  evt [twins, h.germ, h.concert.around_lab (x := spot) cv_const] with ht he hx
  have hgeom : tensor q.g =ᶠ[𝓝 spot] V.G .inner := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    obtain ⟨x, hx, he⟩ := hy
    exact congrArg unpack (ht.same.g ⟨_, ⟨hx, trivial⟩, he⟩)
  exact tape_congr (hgeom.symm.trans he.symm)

lemma read : Ev (localJet m T spot = tape m (tensor q.g) spot) :=
  h.germ.mono fun hg => tape_congr hg

lemma carved : Carved m j.root spot B (port v i) K u T := by
  refine ⟨h.done.mono (fun h => ⟨h.good, h.stable⟩), ?_, h.soft,
    ?_, ?_, ?_, fun l hl => ?_, high h⟩
  · evt [h.done, h.concert.prov.rates] with hd he
    exact ⟨hd.period, hd.rates.trans he, hd.par⟩
  · exact h.profile.mono fun he => he.symm ▸ z.support.trans inter_subset_left
  · intro y; evrw [h.profile]; exact h.cost y
  · evt [h.germ, h.concert.reg] with hg hr
    exact hr.congr hg
  · refine Cv.congr_ev (h.concert.jet l hl) ?_
    exact h.germ.mono fun hg => by rw [jump, htape_congr hg]; rfl

end Cast

/-! ## Quantitative cohesion in aligned coordinates -/

/-- What we will extract from `Together` for the continuity argument.
Tiny differences at the level of aligned values. -/
structure Pairing (v : j.Venue) (K : Scale) (p q : ℋ (Play c)) : Prop where
  left : Presented v K p
  right : Presented v K q
  slots (t : ℋ ℝ) : K.Negl ((p.slots - q.slots) t)
  pull (x : ℋ Pt) : Ev (x ∈ j.arena) → K.Negl ((p.pull - q.pull) x)

namespace Pairing

variable (h : Pairing v K p q)
include h

omit [c.Ready] in
lemma slots_negl (w : List Unit) (t : ℋ ℝ) : K.Negl (pds w (p.slots - q.slots) t) :=
  pair_pds h.left.approx.slots h.right.approx.slots h.slots w t

lemma tiny (t : ℋ ℝ) (r : ℝ) :
    K.g.Sym (watch c) (p.slots - q.slots) t 1 (k^r) :=
  .along_mk ((h.left.refl.slotsK t).sub (h.right.refl.slotsK t)).uc
    fun w _ => (h.slots_negl w _ r).dom

lemma chart (x : ℋ Pt) (r : ℝ) :
    ChartsDelta K.g (watch c) x q p (k^r) := by
  obtain ⟨-, z, hz, hv⟩ := h.left.origin (x 0)
  exact ChartsDelta.pair _ hv (h.right.refl.originCv _ hz) (h.left.refl.originCv _ hz)
    (h.right.refl.slotsK _) (h.left.refl.slotsK _) (h.tiny _ r)

variable {x : ℋ Pt}

-- Convert pulled metric to lab components (still read at corresponding
-- aligned points): apply the transfer lemma, using our chart bounds.

lemma lab_val (hx : Ev (x ∈ j.arena)) : K.Negl ((p.G - q.G) x) := by
  have hx' := hx.mono fun hx => hx.1
  have hp := h.left.approx.solves
  have hl : (0:ℕ∞)+1 ≤ watch c := by budget c []
  -- Move q's lab field onto p's chart.
  let tmp : ℋ TenF := q.G ∘ p.psi
  have he : Ev (tmp ∘ p.phi = q.g ∘ q.phi) :=
    hp.mono fun h => funext fun y => congrArg q.G (h.charts.psi_phi y)
  intro r
  obtain ⟨a, ha⟩ := h.right.G_poly
  have hc := h.chart x (r-a)
  have hreg : Ev (CAt 0 (p.pull - q.pull) x) := by
    evt [hx', h.left.refl.reg_pull, h.right.refl.reg_pull] with hx hp hq
    exact CAt.lower ((hp _ hx).sub (hq _ hx)) (by simp)
  have hs : K.g.Sym 0 (p.pull - q.pull) x 1 (k^r) :=
    sym_val (.of_ev hreg) (h.pull x hx r).dom
  have hum : Ev (Differentiable ℝ p.phi) :=
    hp.mono fun h _ => (h.charts.phi_reg _).diff (by budget c [])
  have ht := hs.along_transfer (w := tmp)
    (by evrw [he]; simp only [sub_self]; exact .zero) ((ha _).lower (by simp))
    hc.phi (h.right.refl.chart x).phi hc.sub.drift (h.left.refl.chart _).psi hum
    (hp.mono fun h => h.charts.psi_phi) (hp.mono fun h => h.charts.phi_psi)
    hl (by dominance only)
  refine (ht.along_bd [] (by simp)).congr ?_
  exact he.mono fun h => congrArg₂ (· - ·) rfl (congrFun h x)

lemma field (hx : Ev (x ∈ j.D.wedge)) (r : ℝ) :
    K.g.Sym (watch c) (p.G - q.G) x 1 (k^r) := by
  obtain ⟨a, ha⟩ := h.left.G_poly
  obtain ⟨b, hb⟩ := h.right.G_poly
  have hp (y : ℋ Pt) : K.g.Sym (mid c) (p.G - q.G) y 1 (k^max a b) :=
    ((ha y).mono (by dominance only)).sub ((hb y).mono (by dominance only))
  have hg : Ev (COn (mid c) (p.G - q.G) j.D.wedge) :=
    Ev.forall_imp.mpr fun y _ => (hp y).uc.ev_nat
  have hv := h.left.deck.host.stage
  obtain ⟨δ, hd, hc⟩ := hv.cones
  refine .along_mk ((hp x).uc.lower (by budget c [])) fun w hw => ?_
  suffices K.Negl (pds w (p.G - q.G) x) from (this r).dom
  have hw : w.length ≤ watch c := by exact_mod_cast hw
  refine K.negl_interp hd (Ev.all hc.common) hg
    (fun y _ w hw => ⟨_, (hp y).along_bd w (by exact_mod_cast hw)⟩)
    ?_ _ hx _ (by budget c [hw])
  intro y hy r s hrs
  have he : Ev (∀ y ∈ j.arena, ‖(p.G - q.G) y‖ ≤ k^s) :=
    Ev.forall_imp.mpr fun _ hy => h.lab_val hy r s hrs
  evt [hy, he, hg]
  have hy' : y ∈ closure j.arena := closure_mono interior_subset (j.wedge_dense h.left.deck hy)
  exact ContinuousWithinAt.closure_le hy'
    (hg _ hy).continuousAt.norm.continuousWithinAt continuousWithinAt_const he

lemma monitor : K.Negl (listened j p - listened j q) := by
  intro r
  obtain ⟨hp, hp'⟩ := h.left.refl.displays
  obtain ⟨hq, hq'⟩ := h.right.refl.displays
  have a := (hp.sub hq).bd.mpr (fun x hx => h.field (hx.mono fun h => h.1) r)
  have b := (hp'.sub hq').bd.mpr (fun t _ => h.tiny t r)
  exact a.prodMk b

end Pairing

/-! ## Locking the branch -/

def Hits (z : Msg) (w : Play c) : Prop :=
  w.toStage = j.base.toStage ∧ w.feed = aim j z ∧ w.Candidate

lemma near {x : X d} {z : X d → Msg} (hc : Continuous z)
    {q : Play c} (hh : q.Host) (hs : q.Stable)
    (hq : q.toStage = j.base.toStage) (hf : q.feed = aim j (z x))
    (hbox : Box j.box) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ y, dist y x < r →
      ∃ w, Hits (z y) w ∧ ‖listened j w - listened j q‖ < ε := by
  obtain ⟨δ, hd, hh⟩ := hh.exists_change hs hbox ε he
  obtain ⟨r, hr, hc⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) δ hd
  refine ⟨_, hr, fun y hy => ?_⟩
  have hu := hc hy
  rw [dist_eq_norm] at hu
  obtain ⟨w, hs, hf', hw, he⟩ := hh _ (Psy.valid (z y - z x))
    ((Psy.support _).trans inter_subset_right) ((Psy.cBd _).mono hu.le)
  rw [Play.delta, hq, dist_eq_norm'] at he
  refine ⟨w, ⟨hs.trans hq, ?_, hw⟩, he⟩
  rw [hf', hf]
  refine Prod.ext (add_zero _) (Prod.ext ?_ (add_zero _))
  change _ + (z x).funOf + ((z y).funOf - (z x).funOf) = _ + (z y).funOf
  abel

namespace Ensemble

variable {u : ℋ (Fin d → Payload m)} {p q : ℋ (X d → Play c)}
    {z : ℋ (X d → Psy c (B ∩ j.box))} {T : ℋ (X d → Station c)}
    (h : Ensemble m v i K N u p z q T) {x y : ℋ (X d)}
    (hx : Ev (x ∈ disk d)) (hy : Ev (y ∈ disk d))
include h hx hy

omit [c.Ready] in
lemma paired (hn : K.Negl (y-x)) : Pairing v K (p y) (p x) :=
  let ht := h.together _ _ (ball_norm hy) (ball_norm hx) hn
  ⟨(h.cast _ hy).introP, (h.cast _ hx).introP, ht.2.1, ht.2.2⟩

-- The witness solution near q(x) with inputs at y (from local
-- stability) also qualifies as an edited correction at y.

lemma locked (hn : K.Negl (y-x)) {w : ℋ (Play c)} (hw : Ev (Hits (z y) w))
    (he : K.Negl (listened j w - listened j (q x))) :
    Ev (listened j (q y) = listened j w) := by
  have hb : K.Negl (listened j w - listened j (p y)) := by
    have hp := (h.paired hx hy hn).monitor
    simpa using (he.add (h.cast _ hx).silent).sub hp
  have b := h.cast _ hy
  have hed : Edited K (p y) (aim j (z y)) w := by
    refine ⟨?_, hw.mono fun h => h.2.1, hw.mono fun h => h.2.2, ?_⟩
    · evt [hw, b.poly.stage] with hw hst
      exact hw.1.trans hst.symm
    · simp only [Play.delta]
      evrw [b.poly.stage]
      simp only [dist_eq_norm']
      change K.Negl ‖listened j w - listened j (p y)‖
      dominance only [hb]
  evt [b.poly.unique b.pin b.recut b.edit hed, b.concert.host.stage,
    b.concert.host.host, hed.candidate] with ht hst hq hw
  have he := (hq.solves.twin_iff hq.stage hw.solves ht.stage.symm ht.feed.symm).mp ht
  rwa [Play.delta, hst, dist_eq_zero] at he

omit hy
lemma radius (H : Scale) (hl : H.Bd 0 k) :
    ∃ r : ℋ ℝ, Ev (0 < r) ∧ ∀ y : ℋ (X d), Ev (y ∈ ball) → Ev (dist y x < r) →
      H.Negl (listened j (q y) - listened j (q x)) := by
  have a := h.cast _ hx
  obtain ⟨ε, he, hne⟩ := pinhole H
  have hr : Ev (∃ r > 0, ∀ y, dist y x < r →
      ∃ w, Hits (z y) w ∧ ‖listened j w - listened j (q x)‖ < ε) := by
    evt [h.cont, he, a.edit.feed, a.concert.host.stage, a.concert.host.host,
      a.concert.prov.correction.stable] with hc he hf hst hh hs
    exact near hc hh hs hst hf a.introP.box he
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp hr
  refine ⟨min r ε, (hr.and he).mono (fun ⟨h, h'⟩ => lt_min h.1 h'), fun y hy hd => ?_⟩
  simp only [lt_min_iff, Ev.and_iff] at hd
  obtain ⟨w, hw, hb⟩ := Ev.exists_and.mp ((hr.and hd.1).mono fun ⟨h, h'⟩ => h.2 y h')
  have ht : H.Negl (listened j w - listened j (q x)) := by dominance only [hb, hne]
  simp only [dist_eq_norm] at hd
  have hc : H.Negl (y-x) := by dominance only [hd.2, hne]
  evrw [h.locked hx hy (hc.change_scale ⟨_, hl⟩) hw (ht.change_scale ⟨_, hl⟩)]
  exact ht

omit hx

/-- Given any internal tolerance, take H large enough that H-negligible
would suffice. Monitor closeness then gives readings closeness. -/
lemma listen :
    Ev (ContinuousOn (fun x => localJet m (T x) spot) ball) := by
  simp only [ContinuousOn, Metric.continuousWithinAt_iff, Ev.forall_iff,
    Ev.imp_iff, Ev.exists_iff, Ev.and_iff]
  intro x hx ε he
  obtain ⟨H, hH, -⟩ := (K.enlarge ε⁻¹).exists_bigger (fun _ => True) (.const _) (fun _ _ => trivial)
  have ha : Ev (k ≤ (K.enlarge ε⁻¹).val) := Ev.all (le_max_left ..)
  have hb : Ev (ε⁻¹ ≤ (K.enlarge ε⁻¹).val) := Ev.all (le_max_right ..)
  have hl : H.Bd 0 k := by dominance only [hH, ha, Ev.all K.pos]
  obtain ⟨r, hr, ht⟩ := h.radius hx H hl
  refine ⟨r, hr, fun y hy hd => ?_⟩
  simp only [dist_eq_norm]
  let a := h.cast x hx
  let b := h.cast y hy
  evrw [b.read, a.read]
  have hg := a.concert.listens b.concert hl (ht y hy hd)
  dominance only [hH, he, hb, hg]

end Ensemble

end

-- end internal

/-- Given a suitable ray through the site, obtain a whole patch of
directions from which a packet focused there can carve the metric jet.
Simultaneous for disks of inputs. -/
public theorem carve {c : Source.Config} [c.Ready] (m : ℕ) (hm : 2 ≤ m)
    {S : Station c} (hS : S.Good) (hs : S.Stable)
    (q : Kernel.Port) (hd : S.Defensible (fun _ : Fin 1 => q))
    (B : Set (X 3)) (hb : S.record q ∈ interior B) :
    ∃ p : Port, p.Serves m S (S.orbit.phi q.1) B := /-impl-/ by
  obtain ⟨j, v, i, h, rfl, hq, hb⟩ := stage hm hS hs q hd B hb
  rw [← hq]
  refine ⟨port v i, h.good, fun _ _ _ hu => ?_⟩
  obtain ⟨_, _, _, _, _, he⟩ := launch h hb hu
  exact ⟨_, he.listen, fun x hx => (he.cast x (by simpa [disk])).carved⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
