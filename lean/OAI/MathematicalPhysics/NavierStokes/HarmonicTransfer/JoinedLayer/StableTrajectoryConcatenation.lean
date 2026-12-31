module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.ParticleEquationsAndPersistence
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.TimeRates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Flow.RoomAPI
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.Thicken

/-!
# Building the story

Read the stage budgets on each part of the joined solution and
concatenate stable trajectories. For this, we use passage *on each
part*, and in particular propagation of seeds. The budgets give two
stories: one starting from the beginning, one from parking (cheap).
We also get the material circles on the assembled motion.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters PotentialTheory.BiotSavart
open scoped AsymptoticField.Hyperfinite AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.JoinedLayer

open Set AsymptoticField Material HyperfiniteJoining ChamberSolution BufferedCylinder
open scoped Topology

/-! ## Concatenation -/

private theorem middle {X : Type} [LinearOrder X] (s m t : X) :
    ∃ z, z ∈ uIcc s m ∧ z ∈ uIcc m t ∧ z ∈ uIcc s t := by
  -- Clamp m to the interval from s to t.
  let z := max (min s t) (min m (max s t))
  have h {x} (hx : x ∈ uIcc s t) : z ∈ uIcc m x :=
    ⟨le_max_of_le_right (min_le_min_left m hx.2),
      max_le (le_max_of_le_right hx.1) (le_max_of_le_left (min_le_left ..))⟩
  rw [uIcc_comm s m]
  exact ⟨z, h left_mem_uIcc, h right_mem_uIcc, le_max_left ..,
    max_le (min_le_max ..) (min_le_right ..)⟩

namespace Chronicle

variable [Scale] [Params] [Page] {I J : Set 𝓡} {A B C : ℝ}

private theorem raise (h : Chronicle A C I) (l : A ≤ B) : Chronicle B C I :=
  { h with
    large := h.large.trans l
    carries := by
      intro s t hi x hx
      obtain ⟨_, d, e, st⟩ := h.carries hi hx
      exact ⟨_, d, e, st.weaken l⟩ }

variable [Evolving] [NearlyInternal.ColKernelTheory]

private theorem passage (h : Chronicle A C I) : Page.layer.Passage Page.v I :=
  Evolving.evolving.passage h.ord h.openI
    ⟨_, Metric.ball_mem_nhds _ (Real.exp_pos _), scope_mono h.sub⟩
    (fun _ _ => zero_mul _) h.carries

private theorem cross (h : Chronicle A C I) (k : Chronicle B C J)
    {m s t x} (mi : m ∈ I) (mj : m ∈ J)
    (hs : s ∈ I) (ht : t ∈ J) (hx : Page.layer.Seed s x) :
    ∃ y, CTraj (Page.layer.current Page.v) y (uIcc s t) ∧ y s = x ∧
      LinStable (clin (Page.layer.current Page.v) y) s t (A * B) := by
  obtain ⟨z, zs, zt, zm⟩ := middle s m t
  have zi := h.ord.uIcc_subset hs mi zs
  have zj := k.ord.uIcc_subset mj ht zt
  obtain ⟨y, d, e, l⟩ := h.carries (h.ord.uIcc_subset hs zi) hx
  have seed : Page.layer.Seed z (y z) := by
    rw [(h.passage.good hs zi hx).eq d e right_mem_uIcc]
    exact (h.passage.arrival hs zi hx).seed
  obtain ⟨_, d', e', l'⟩ := k.carries (k.ord.uIcc_subset zj ht) seed
  obtain ⟨w, dw, q, q'⟩ := d.splice d' zm e'.symm
  exact ⟨w, dw, (q left_mem_uIcc).trans e, (l.clin_congr q).trans (l'.clin_congr q') zm⟩

private theorem merge (h : Chronicle A C I) (k : Chronicle B C J)
    {m} (mi : m ∈ I) (mj : m ∈ J) : Chronicle (A * B) C (I ∪ J) where
  large := one_le_mul_of_one_le_of_one_le h.large k.large
  openI := h.openI.union k.openI
  ord := ordConnected_of_uIcc_subset_left (x := m) (fun _ hx =>
    hx.elim (fun i => (h.ord.uIcc_subset mi i).trans subset_union_left)
      (fun j => (k.ord.uIcc_subset mj j).trans subset_union_right))
  sub := union_subset h.sub k.sub
  carries := by
    intro s t hi x hx
    rcases hi left_mem_uIcc with hs | hs <;> rcases hi right_mem_uIcc with ht | ht
    · exact (h.raise (le_mul_of_one_le_right (zero_le_one.trans h.large) k.large)).carries
        (h.ord.uIcc_subset hs ht) hx
    · exact h.cross k mi mj hs ht hx
    · rw [mul_comm]
      exact k.cross h mj mi hs ht hx
    · exact (k.raise (le_mul_of_one_le_left (zero_le_one.trans k.large) h.large)).carries
        (k.ord.uIcc_subset hs ht) hx
  write s hs := hs.elim (h.write s) (k.write s)

/-- Prepend a stage. -/
private theorem prepend {a b}
    (k : Chronicle B C (after b ∩ Slot.collar)) (h : Chronicle A C (stage a b))
    (l : a ≤ b) (r : before b ⊆ Slot.collar) :
    Chronicle (A * B) C (after a ∩ Slot.collar) := by
  rw [← union_end l r]
  have m := right_mem_stage l
  exact h.merge k m ⟨after_self _, (h.sub m).1⟩

end Chronicle

/-! ## Importing costs at joins -/

section
open Filter Slot Metric

variable [Scale] [p : Params] [Page]

private theorem seed_clears [Contained] {s x} (hs : s ∈ Page.day) (hx : Page.layer.Seed s x) :
    ‖x‖ ≤ 1 ∧ (1 ≤ s → ‖rStar‖ ≤ ‖x - Slot.center s‖) := by
  have n : ∀ᶠ σ in 𝓝 0, (s, σ) ∈ Page.domain :=
    (eventually_mem_set.mpr (ball_mem_nhds 0 (Real.exp_pos _))).mono fun _ h => ⟨hs, h⟩
  constructor
  · exact hx.mem_of_closed (isClosed_le continuous_norm continuous_const)
      (n.mono fun _ q _ hy => (Contained.contains _ q _ hy).1)
  intro l
  have c : IsClosed {y : AsymptoticVector3 | ‖rStar‖ ≤ ‖y - Slot.center s‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  refine hx.mem_of_closed c (n.mono fun _ q _ hy => ?_)
  have v := AsymptoticField.norm_mono (div_nonneg rStar_pos.le (by norm_num))
    ((Contained.contains _ q _ hy).2 l)
  rwa [norm_div, norm_ofNat_col, div_one, norm_cmag] at v

variable [FarApart] [Contained] [Material.Air] [Evolving] [NearlyInternal.ColKernelTheory]
variable {A B : ℝ}

private theorem write (l : lateRate ≤ B) {s : 𝓡} (hs : s ∈ Page.day)
    (hp : Page.layer.Price B (spanWidth s) (s, 0)) :
    Writeup (B ^ 30) s := by
  have d := (spanWidth_pos s).le
  have a (x) (hx : Page.layer.Seed s x) :
      Bill B (spanWidth s) (Function.uncurry Page.v) s x := by
    have c := seed_clears hs hx
    have lr : ‖Nscl‖⁻¹ < ‖rStar‖ := by tfast
    exact (Air.bill s hs x c.1 (fun j => lr.trans_le (c.2 j))).weaken
      (Real.exp_pos _) d l
  have m := zero_mem_scope hs
  have evo := Evolving.evolving
  have bills := Vortex.Evolving.rates (v := Page.v) (γ := Page.gamma) evo m d hp
    ((evo.isOpen.eventually_mem m).mono fun _ q _ hx =>
      mem_closedBall_zero_iff.mpr ((Contained.contains _ q _ hx).1.trans hp.large))
    ((Evolving.amplitude s).trans hp.large) (fun x hx => (a x hx).freeze hp.pos d)
  exact ⟨bills, fun x hx => (a x hx).weaken hp.pos d (le_self_pow₀ hp.large (by decide))⟩

private theorem Shows.record {I L v γ} (h : Shows I L v γ)
    (ho : IsOpen I) (hi : I.OrdConnected) (hs : I ⊆ Page.day)
    (z : 1 ≤ A) (l : lateRate ≤ B) (m : A ≤ B)
    (hp : ∀ s ∈ I, L.Price A (spanWidth s) (s, 0))
    (c : L.Carries A v I) :
    Chronicle A B I where
  large := z
  openI := ho
  ord := hi
  sub := hs
  carries := by
    intro s t u x hx
    obtain ⟨_, d, e, st⟩ := c u (h.seed (u left_mem_uIcc) hx)
    exact ⟨_, d.congr_field (fun _ ht => congrFun (h.flow (u ht)) _), e,
      st.congr (fun _ ht => by unfold clin; rw [h.flow (u ht)])⟩
  write s u := by
    apply write l (hs u)
    exact ((hp s u).weaken m le_rfl (spanWidth_pos s).le).price_congr
      (h.layer.symm.eventuallyEq_of_mem ((isOpen_scope ho).mem_nhds (zero_mem_scope u)))

private theorem Shows.warm {a b L v γ C w} (h : Shows (stage a b) L v γ)
    (p : Ambient (stage a b) v γ A C w L) (hs : stage a b ⊆ Page.day)
    (z : 1 ≤ A) (l : lateRate ≤ B) (m : A ≤ B) :
    Chronicle A B (stage a b) := by
  refine h.record isOpen_stage (ordConnected_thicken ordConnected_Icc) hs z l m
    (fun _ u => (p.price _ (zero_mem_scope u)).weaken le_rfl (spanWidth_le _) zero_le_one)
    ?_
  intro s t i x hx
  have e := hx.mem_of_closed isClosed_closedBall
    ((eventually_mem_set.mpr (ball_mem_nhds 0 (Real.exp_pos _))).mono fun _ v =>
      p.confined _ ⟨i left_mem_uIcc, v⟩)
  have hx' : ‖x‖ ≤ workspace := (mem_closedBall_zero_iff.mp e).trans (by tfast)
  obtain ⟨_, d, rfl⟩ := p.room.exists_traj i hx'
  exact ⟨_, d, rfl, p.room.stable i d hx'⟩

end

/-! ## Schedules -/

section
variable [Scale] [Params]

private abbrev tailPrice := HyperfiniteJoining.budget *
    (HyperfiniteJoining.budget * (parcelCost * parcelCost))

wvariable FarApart Tock Evolving Contained Material.Air PromptSet FromArchive ParcelLaw
variable [NearlyInternal.ColKernelTheory] {B : ℝ}

private theorem archive (l : lateRate ≤ B) :
    Chronicle (parcelCost * parcelCost) B hours := by
  have p := ParcelLaw.parcel PromptSet.ok
  have z : 1 ≤ parcelCost := by tfast
  have m : parcelCost ≤ B := le_trans (by tfast) l
  have a := (FromArchive.shows.mono first_hours).record open_first.isOpen ord_first
    (first_hours.trans Tock.archive) z l m
    (fun _ u => (p.price_first _ ⟨u, zero_mem_disk⟩).weaken le_rfl (spanWidth_le _) zero_le_one)
    p.carries_first
  have b := (FromArchive.shows.mono second_hours).record open_second.isOpen ord_second
    (second_hours.trans Tock.archive) z l m
    (fun s u => p.price_second (s, 0) ⟨u, zero_mem_disk⟩) p.carries_second
  rw [hours_split]
  exact a.merge b seam_first seam_second

wvariable Tick FromTip FromFold SeasonSet Tip.TaleLaw FoldingLayer.TaleLaw

private theorem suffix_book (l : lateRate ≤ B) :
    Chronicle tailPrice B (after tEnd ∩ Slot.collar) := by
  have z : 1 ≤ HyperfiniteJoining.budget := by tfast
  have m : HyperfiniteJoining.budget ≤ B := le_trans (by tfast) l
  have a := FromTip.shows.warm (Tip.TaleLaw.ambient SeasonSet.valid)
    Tock.tip z l m
  have b := FromFold.shows.warm (FoldingLayer.TaleLaw.ambient PromptSet.ok)
    Tock.fold z l m
  exact ((archive l).prepend b Tick.fold.le before_entry).prepend a Tick.tip.le before_flip

end

open Day

public theorem story [NearlyInternal.ColKernelTheory] :
    WStep (FarApart Tick Tock Evolving Contained Material.Air
      PromptSet SeasonSet FromRT FromTip FromFold FromArchive
      Dates AppointmentOK TaleLaw BufferedCylinder.Pieces Tip.TaleLaw FoldingLayer.TaleLaw ParcelLaw)
      (: Story) := by
  filter_upwards
  intros
  have p : Signal.launch ≤ park := AppointmentOK.launch.trans_le (Dates.launch_lt le_rfl).le
  have e : park ≤ tEnd := Dates.park_lt.le
  have end_cap := (before_mono Tick.tip.le).trans before_flip
  have full : Chronicle dayRate dayRate Page.day := by
    have l : lateRate ≤ dayRate := by tfast
    have f := FromRT.shows.warm (TaleLaw.ambient SeasonSet.valid)
      Tock.rt (by tfast) l (by tfast)
    rw [Page.day, Tock.launch, inter_comm]
    exact ((suffix_book l).prepend f (p.trans e) end_cap).raise (by tfast)
  refine ⟨full, ?_, full.passage, ?_, ?_, ?_, fun _ hs _ hx => (seed_clears hs hx).1⟩
  · have sub := stage_subset p (le_refl tEnd)
    have f := (FromRT.shows.mono sub).warm (Pieces.late SeasonSet.valid)
      (sub.trans Tock.rt) (by tfast) le_rfl (by tfast)
    have day_eq : lateDay = after park ∩ Slot.collar := by
      rw [lateDay, Page.day, Tock.launch, inter_assoc]
      change Slot.collar ∩ (after Signal.launch ∩ after park) = _
      rw [inter_eq_self_of_subset_right (after_mono p), inter_comm]
    rw [day_eq]
    exact ((suffix_book le_rfl).prepend f e end_cap).raise (by tfast)
  · exact ⟨Tock.rt (Icc_subset_stage ⟨p, e⟩), Or.inl le_rfl⟩
  · have l : park ≤ Slot.last :=
      le_trans (le_trans e Tick.tip.le) <|
        le_trans Tick.fold.le (le_trans Tick.arch.le Slot.onset_lt_last.le)
    exact ⟨Tock.interval ⟨Tock.launch.trans_le (p.trans l), le_rfl⟩, Or.inl l⟩
  · intro s hs t ht
    have c {s} (h : s ∈ Page.day) : ‖s‖ ≤ 1 :=
      Slot.norm_le_one h.1 (((Tick.turn.trans Tock.past).right h.2).le)
    exact um_sub (c ht) (c hs)

public theorem historic :
    WStep (FarApart Evolving Story FromArchive ChamberSolution.AnnalsLaw PromptSet Tock)
      (: Historic) := by
  filter_upwards
  intros
  have stime := first_hours seam_first
  have f : (Asymptotic.Raw.Frame (Page.layer.base seam)) := by
    rw [(FromArchive.shows.agrees stime).base]
    exact (AnnalsLaw.historic PromptSet.ok).frame (seam, 0) ⟨stime, zero_mem_disk⟩ rfl
  refine ⟨Evolving.evolving, ?_⟩
  rintro ⟨t, σ⟩ ht (rfl : σ = _)
  exact Story.passage.frame (Tock.archive stime) ht.1
    (Evolving.evolving.reg.holdLeft (zero_mem_scope (Tock.archive stime)))
    (Evolving.evolving.reg.holdLeft ht) f

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
