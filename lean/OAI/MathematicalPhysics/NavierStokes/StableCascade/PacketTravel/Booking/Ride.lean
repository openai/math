module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Seats
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AssemblyCost
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Service
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketJourneySegments
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.VectorRepresentatives
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compiling journeys

Here are tasks common to the ToMain and Side trips.

* A piece on two calendars: an exact hyperreal time slot and its image
  in Col. Seams here are genuine instants. The log uses the position at
  Col time; when a velocity has a jump, which velocity formula it uses
  depends on the actual side of the seam in the finer calendar.
* Re-parametrizing charts, concatenating, and checking the costs and
  determinant law for a leg.
* Stitching legs together; also joining the real lifts, to provide
  the literal endpoint contracts on pods.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.PacketTravel.Booking

open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl Return Set Metric
open HarmonicTransfer.TwoRegionControl.Assembly (Affordable)
open scoped FastVector FastCol Matrix Matrix.Norms.Elementwise

/-! ### Using the two calendars -/

variable [Scale] {a b c : Hyper ℝ} {x y : 𝓡}

@[expose] public section

abbrev Plan := Hyper ℝ → AsymptoticVector3 → AsymptoticVector3

def log (F : Wind) (v : Plan) : Logbook where
  pos t := F t.col
  vel t := v t ∘ F t.col

end

/-! ### Records

This is the key realization device. We need it in two spaces
(center vectors; arm matrices). -/

omit [Scale] in
lemma glue {P : Hyper ℝ → Prop} (l : ∀ t ∈ Icc a b, P t) (r : ∀ t ∈ Icc b c, P t)
    (t) (ht : t ∈ Icc a c) : P t :=
  (le_total t b).elim (fun h => l t ⟨ht.1, h⟩) (fun h => r t ⟨h, ht.2⟩)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Set AsymptoticVector3} {P W : Hyper ℝ → AsymptoticVector3 → Col E}

/-- The velocity has NI histories. Integrating gives
the change of position. -/
structure Record (S : Set AsymptoticVector3) (P W : Hyper ℝ → AsymptoticVector3 → Col E)
    (a b : Hyper ℝ) : Prop where
  lt : a < b
  pos (t) (ht : t ∈ Icc a b) : NearlyInternalOn (P t) S
  has : ∃ V : AsymptoticVector3 → MCad (Col E), NearlyInternalOn V S ∧
    ∀ s ∈ S, ∀ t ∈ Ico a b, V s t = W t s
  jump (s) (hs : s ∈ S) (g : MCad (Col E))
      (hg : ∀ t ∈ Ico a b, g t = W t s) (t) (ht : t ∈ Icc a b) :
    P t s = P a s + MCad.ii a.col t.col g

lemma Record.join (r : Record S P W a b) (k : Record S P W b c) : Record S P W a c := by
  refine ⟨r.lt.trans k.lt, glue r.pos k.pos, ?_, ?_⟩
  · obtain ⟨v, hv, hv'⟩ := r.has
    obtain ⟨w, hw, hw'⟩ := k.has
    refine ⟨fun s => MCad.before b (v s) + MCad.fromTime b (w s), ?_, ?_⟩
    · exact (NearlyInternalOn.before hv (.const _)).add (NearlyInternalOn.fromTime hw (.const _))
    · intro s hs t ht
      rw [MCad.add_apply, MCad.before_apply, MCad.fromTime_apply]
      rcases lt_or_ge t b with lt | ge
      · rw [ite_eq_left lt, ite_eq_right lt.not_ge, add_zero, hv' _ hs t ⟨ht.1, lt⟩]
      · rw [ite_eq_right ge.not_gt, ite_eq_left ge, zero_add, hw' _ hs t ⟨ge, ht.2⟩]
  · intro s hs g hg t ht
    have l := r.jump _ hs g fun _ hx => hg _ ⟨hx.1, hx.2.trans k.lt⟩
    rcases le_total t b with lb | lb
    · exact l t ⟨ht.1, lb⟩
    have u := k.jump _ hs g fun _ hx => hg _ ⟨r.lt.le.trans hx.1, hx.2⟩
    rw [u t ⟨lb, ht.2⟩, l b (right_mem_Icc.mpr r.lt.le), add_assoc, MCad.ii_add]

variable [CompleteSpace E]

/-- Obtain records from a differentiable family on the closed interval.
Postcompose by L to extract a coefficient of interest. -/
lemma Record.piece (d : Dates a b x y)
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {F G : 𝓡 → AsymptoticVector3 → X}
    (hp : NearlyInternalOn (Function.uncurry F) (uIcc x y ×ˢ S))
    (hv : NearlyInternalOn (Function.uncurry G) (uIcc x y ×ˢ S))
    (hd : ∀ s ∈ S, ∀ t ∈ uIcc x y, HasDerivWithinAt (F · s) (G t s) (uIcc x y) t)
    (L : X →L[𝓡] Col E) (speed : ∀ t ∈ Ico a b, W t = L ∘ G t.col) :
    Record S (fun t => L ∘ F t.col) W a b := by
  obtain ⟨rfl, rfl⟩ := And.intro d.left.col.symm d.right.col.symm
  have pos := hp.clm L
  let U t := L ∘ G t
  have vel : NearlyInternalOn (Function.uncurry U) (uIcc a.col b.col ×ˢ S) := hv.clm L
  let V s := MCad.ofCurve a.col b.col (U · s)
  have ni s (hs : s ∈ S) : NearlyInternalOn (U · s) (uIcc a.col b.col) :=
    vel.comp (NearlyInternalOn.id.prod (.const s)) (fun _ ht => ⟨ht, hs⟩)
  have tr s hs := MCad.traces_ofCurve (ni s hs)
  have matchVel s (hs : s ∈ S) t (ht : t ∈ Ico a b) :
      V s t = W t s := by
    rw [speed t ht]
    exact tr s hs t ⟨d.left.moderate.between d.right.moderate ht.1 ht.2.le,
      Icc_subset_uIcc (d.active ht)⟩
  refine ⟨d.slot, ?_, ⟨V, ?_, matchVel⟩, ?_⟩
  · exact fun _ ht => pos.comp ((NearlyInternalOn.const _).prod .id) (fun _ hs =>
      ⟨Icc_subset_uIcc (d.mem ht), hs⟩)
  · apply MCad.niOn
    have clamp : NearlyInternalOn (fun q => Hyper.clipCol a.col b.col q.2) (S ×ˢ univ) := by
      have trio : NearlyInternalOn
        (fun q : AsymptoticVector3 × Hyper ℝ => (a.col, b.col, q.2)) (S ×ˢ univ) :=
        (NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).prod NearlyInternalOn.id.snd)
      have := Hyper.ni_clipCol.after trio
      exact this
    exact (vel.comp (clamp.prod NearlyInternalOn.id.fst)
      (fun _ hz => ⟨Hyper.clipCol_mem .., hz.1⟩)).congr
      (fun _ hz => MCad.ofCurve_apply (ni _ hz.1) _)
  · intro s hs g hg t ht
    have sub := uIcc_subset_uIcc_left (Icc_subset_uIcc (d.mem ht))
    have cong : EqOn g (V s) (uIoo a t) := by
      rw [uIoo_of_le ht.1]
      intro r hr
      have hr' : r ∈ Ico a b := ⟨hr.1.le, hr.2.trans_le ht.2⟩
      exact (hg r hr').trans (matchVel s hs r hr').symm
    have tr' : (V s).Traces (U · s) (Hyper.colRange (uIcc a.col t.col)) :=
      (tr s hs).mono fun _ hr => ⟨hr.1, sub hr.2⟩
    rw [MCad.ii_congr_hyper d.left.moderate
      (d.left.moderate.between d.right.moderate ht.1 ht.2) cong, tr'.ii_eq_intervalIntegral_colRange]
    have n : NearlyInternalOn (fun r => L (F r s)) (uIcc a.col t.col) :=
      pos.comp (NearlyInternalOn.id.prod (.const s)) (fun _ hr => ⟨sub hr, hs⟩)
    exact sub_eq_iff_eq_add'.mp (intervalIntegral_eq_sub n fun _ hr =>
      (L.hasFDerivAt.comp_hasDerivWithinAt _ (hd s hs _ (sub hr))).mono sub).symm

/-! ### Bridge over a record

In the raw history space, fix endpoints by correcting the velocity
by a constant; also freeze outside the leg. -/

open Filter _root_.MeasureTheory

structure Track (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pos : ℝ → E
  vel : Cad E
  cont : Continuous pos
  regular : IsCad pos
  deriv (t) : HasDerivWithinAt pos (vel t) (Ici t) t

def motion (a b : ℝ) (c : E) (g : Cad E) : Track E := by
  let v := Cad.segment a b g
  let f t := c + ∫ x in a..t, v x
  have hc : Continuous f :=
    continuous_const.add (intervalIntegral.continuous_primitive v.intervalIntegrable a)
  have constant x y (le : x ≤ y) (h : ∀ z ∈ Ioo x y, z ∉ Ico a b) : f x = f y := by
    have hz : EqOn v (fun _ => 0) (uIoo x y) := by
      rw [uIoo_of_le le]
      intro z hz
      exact (Cad.segment_apply ..).trans (ite_eq_right (h _ hz))
    unfold f
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (v.intervalIntegrable a x) (v.intervalIntegrable x y),
      intervalIntegral.integral_congr_uIoo hz, intervalIntegral.integral_zero, add_zero]
  refine ⟨f, v, hc, .ofContinuous hc ⟨f b, tendsto_const_nhds.congr' ?_⟩
    ⟨f a, tendsto_const_nhds.congr' ?_⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop b] with x hx
    exact constant _ _ hx fun _ hz hin => hz.1.not_gt hin.2
  · filter_upwards [eventually_le_atBot a] with x hx
    exact (constant _ _ hx fun _ hz hin => hz.2.not_ge hin.1).symm
  · intro t
    apply HasDerivWithinAt.const_add
    exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t)
      (v.intervalIntegrable a t) v.stronglyMeasurable.stronglyMeasurableAtFilter
      ((v.right t).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))

def fix (a b : ℝ) (c d : E) (v : Cad E) : Cad E :=
  v + Cad.const ((b - a)⁻¹ • (d - (c + Cad.ii a b v)))

omit [Scale] in
lemma reaches {a b : ℝ} (lt : a < b) (c d : E) (v : Cad E) :
    let m := motion a b c (fix a b c d v)
    m.pos a = c ∧ m.pos b = d := by
  have ii (g : Cad E) : Cad.ii a b (Cad.segment a b g) = Cad.ii a b g := by
    rw [Cad.ii_apply, Cad.ii_apply]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le lt.le]
    exact fun _ ht => (Cad.segment_apply ..).trans (ite_eq_left (Ioo_subset_Ico_self ht))
  have constant (x : E) : Cad.ii a b (Cad.const x) = (b - a) • x :=
    intervalIntegral.integral_const x
  constructor
  · simp [motion]
  · change c + Cad.ii a b (Cad.segment a b (fix a b c d v)) = d
    rw [ii, fix, map_add, constant, smul_inv_smul₀ (sub_ne_zero.mpr lt.ne'),
      ← add_assoc, add_sub_cancel]

/-- Raw realization of a (coefficient-)field on a box of labels. -/
def Prints (S : Set AsymptoticVector3) (f : RepresentativeSequence (R3 → E))
    (p : AsymptoticVector3 → Col E) : Prop :=
  ∀ ⦃s z⦄, VRep s z → z ∈ S → Represents (fun k => f k (s k)) (p z)

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma prints {p : AsymptoticVector3 → Col E} (hp : NearlyInternalOn p S) : ∃ f, Prints S f p :=
  let ⟨g, hg⟩ := hp
  ⟨fun k s => g k s.ofLp, fun _ _ hs hz => hg hz hs⟩

/-- Produce literal histories from the sharp record.
Both literal endpoints can be prescribed, if they represent the sharp endpoints. -/
lemma Record.bridge {l : Leg} {f g} (r : Record S P W (dep l) (arr l))
    (left : Prints S f (P (dep l))) (right : Prints S g (P (arr l))) :
    ∃ m : RepresentativeSequence (R3 → Track E),
      (∀ k s, (m k s).pos l.start = f k s ∧ (m k s).pos l.stop = g k s) ∧
      ∀ ⦃s z⦄, VRep s z → z ∈ S → ∀ ⦃t : RepresentativeSequence ℝ⦄ ⦃u : Hyper ℝ⦄, Represents t u →
        (u ∈ l.full → Represents (fun k => (m k (s k)).pos (t k)) (P u z)) ∧
        (u ∈ l.active → Represents (fun k => (m k (s k)).vel (t k)) (W u z)) := by
  obtain ⟨V, ⟨v, hv⟩, matchVel⟩ := r.has
  let w k s := fix l.start l.stop (f k s) (g k s) (v k s.ofLp)
  refine ⟨fun k s => motion l.start l.stop (f k s) (w k s), fun _ _ =>
    reaches l.start_lt_stop .., ?_⟩
  intro s z hs hz
  have inc {h : RepresentativeSequence (Cad E)} {H : MCad (Col E)} (hr : Represents h H)
      (eq : ∀ t ∈ l.active, H t = W t z) {t u} (ht : Represents t u) (hu : u ∈ l.full) :
      Represents (fun k => f k (s k) + Cad.ii l.start (t k) (h k)) (P u z) := by
    change Hyper.mk t = u at ht
    subst u
    rw [r.jump z hz H eq _ hu]
    exact (left hs hz).add (MCad.represents_ii
      (Hyper.projectsTo_mk.mp (Hyper.moderate_std l.start).represents)
      (Hyper.projectsTo_mk.mp (Leg.full_mod hu).represents) hr)
  -- Reaching the raw endpoint costs zero in Col.
  have hw : Represents (fun k => w k (s k)) (V z) := by
    have hb := inc (hv hz hs) (matchVel z hz) (u := arr l) (t := fun _ => l.stop) rfl
      (right_mem_Icc.mpr r.lt.le)
    have dt := represents_fixed (l.stop - l.start)⁻¹
    have rp := (hv hz hs).add (Rep.cadConst (dt.smul ((right hs hz).sub hb)))
    have zero : MCad.const 0 = (0 : MCad (Col E)) := MCad.ext fun t => by simp
    rw [sub_self, smul_zero, zero, add_zero] at rp
    exact rp
  have eq t (ht : t ∈ l.active) : MCad.segment (dep l) (arr l) (V z) t = W t z := by
    rw [MCad.segment_apply, ite_eq_left ht, matchVel z hz t ht]
  have seg := Rep.segment hw (show Represents (fun _ => l.start) (dep l) from rfl)
    (show Represents (fun _ => l.stop) (arr l) from rfl)
  exact fun t u ht => ⟨inc seg eq ht, fun hu => eq u hu ▸ (Rep.atCad seg) ht⟩

end

/-! ### Safety of a log -/

variable [Params] {h : House} {p : Logbook}

/-- Constant coefficient, targeted for realizing in real vectors. -/
def row (f : AsymptoticVector3 → AsymptoticVector3) : AsymptoticVector3 → Col R3 :=
  toVc.symm ∘ f

/-- Linear coefficient, targeted for realizing in real CLMs. -/
def seat (h : House) (f : AsymptoticVector3 → AsymptoticVector3) :
    AsymptoticVector3 → Col (Mat 3 3) :=
  toMc.symm ∘ cradleBar h f

structure Paid (h : House) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn f (abroad h)
  jet : Assembly.Affordable (abroad h) toll f

structure Safeguards (h : House) (p : Logbook) (a b : Hyper ℝ) : Prop where
  centers : Record (abroad h) (row ∘ p.pos) (row ∘ p.vel) a b
  arms : Record (abroad h) (seat h ∘ p.pos) (seat h ∘ p.vel) a b
  pos (t) (ht : t ∈ Icc a b) : Paid h (p.pos t)
  vel (t) (ht : t ∈ Ico a b) : Paid h (p.vel t)
  extent (t) (ht : t ∈ Icc a b) (s) (hs : s ∈ abroad h) :
    ‖p.pos t s‖ ≤ ‖spanW (-7)‖
  det (t) (ht : t ∈ Icc a b) (s) (hs : s ∈ abroad h) :
    (jacobianWithin univ (p.pos t) s).det = (jacobianWithin univ (p.pos a) s).det

/-- Cost, integration and determinant checks on a log. Keeping
the last in relative form means we don't have to do separate
determinant accounting at any switch. -/
public def Safe (h : House) (p : Logbook) (a b : Hyper ℝ) : Prop :=
  Safeguards h p a b

public theorem Safe.join (r : Safe h p a b) (s : Safe h p b c) : Safe h p a c := by
  refine ⟨r.centers.join s.centers, r.arms.join s.arms, glue r.pos s.pos, ?_,
    glue r.extent s.extent, glue r.det ?_⟩
  · exact fun t ht => (lt_or_ge t b).elim
      (fun h => r.vel t ⟨ht.1, h⟩) (fun h => s.vel t ⟨h, ht.2⟩)
  · exact fun _ ht _ hx =>
      (s.det _ ht _ hx).trans (r.det _ (right_mem_Icc.mpr r.centers.lt.le) _ hx)

/-! ### Safety on a piece

A chart of trajectories gives not just the motion of centers but
also, by the variational equation, that of arms. -/

section
variable {F G u : Wind} {v : Plan} {I : Set 𝓡}

lemma centers (d : Dates a b x y) (c : CFlowChart u F (uIcc x y) (abroad h))
    (speed : ∀ t ∈ Ico a b, v t = u t.col) :
    Record (abroad h) (row ∘ (log F v).pos) (row ∘ (log F v).vel) a b := by
  refine Record.piece d c.base.ni c.velocity.ni c.ode
    toVc.symm.toContinuousLinearEquiv.toContinuousLinearMap ?_
  intro t ht
  change row (v t ∘ F t.col) = row (u t.col ∘ F t.col)
  rw [speed t ht]

def mount (h : House) : AsymptoticMatrix3 →L[𝓡] Col (Mat 3 3) :=
  toMc.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (pitch • (LinearMap.mulRight 𝓡 (slope h)⁻¹).toContinuousLinearMap)

lemma arms (d : Dates a b x y) (c : CFlowChart u F (uIcc x y) (abroad h))
    (speed : ∀ t ∈ Ico a b, v t = u t.col) :
    Record (abroad h) (seat h ∘ (log F v).pos) (seat h ∘ (log F v).vel) a b := by
  have ni {g} (r : CNIDiff g (uIcc x y) (abroad h)) :
      NearlyInternalOn (Function.uncurry (jacobianWithin univ ∘ g)) (uIcc x y ×ˢ abroad h) := by
    apply NearlyInternalOn.of_entry
    intro i j
    simp only [Function.uncurry, Function.comp_apply,
      jacobianWithin_apply, dirDerivWithin, fderivWithin_univ]
    exact (r.ni_d _).apply i
  refine Record.piece d (ni c.base) (ni c.velocity) ?_ (mount h) ?_
  · intro s hs t ht
    have der := c.jacobianWithin_deriv ordConnected_uIcc hs ht
    rw [← jacobianWithin_comp (c.diff t ht s hs) (c.base.diff t ht s hs)] at der
    exact der
  · intro t ht
    change seat h (v t ∘ F t.col) = seat h (u t.col ∘ F t.col)
    rw [speed t ht]

/-- Labels to use for riding an existing chart. -/
public structure Stamp (h : House) (L : Set AsymptoticVector3)
    (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  maps : MapsTo f (abroad h) L
  reg : RegularOn f (abroad h)
  jet : Assembly.Affordable (abroad h) (fee 340) f

variable [FarApart] {f : AsymptoticVector3 → AsymptoticVector3} {L : Set AsymptoticVector3} {A : ℝ}

lemma size (h) {s} (hs : s ∈ abroad h) : ‖s‖ ≤ fee 340 := by
  cases h with
  | none => exact (mem_closedBall_zero_iff.mp hs).trans (by trop [])
  | some i => exact (InSlab.norm hs).trans (by trop [])

public theorem stampId (sub : abroad h ⊆ L) : Stamp h L id :=
  ⟨sub, .id, Affordable.id (by trop []) (fun _ hx => size h hx)⟩

public theorem Safe.piece (d : Dates a b x y) (r : Rides I L A u G)
    (ha : 1 ≤ A) (hc : A ≤ carryFee) (sub : Icc x y ⊆ I)
    (loc : ∀ t ∈ I, ∀ z ∈ L, ‖G t z‖ ≤ ‖spanW (-7)‖)
    (stamp : Stamp h L f)
    (path : ∀ t ∈ Icc x y, EqOn (F t) (G t ∘ f) (abroad h))
    (speed : ∀ t ∈ Ico a b, v t = u t.col) :
    Safe h (log F v) a b := by
  -- Relabel to obtain one ride in this room.
  have cost : 1 ≤ fee 350 := by trop []
  have ok := zero_lt_one.trans_le cost
  have ride : Rides (Icc x y) (abroad h) (fee 350) u F :=
    ((r.relabel stamp.maps stamp.reg stamp.jet ha (by trop []) (by trop [hc])).mono
      sub Subset.rfl ok le_rfl).congr_path (isOpen_abroad _) path
  have maps (t) : MapsTo (F t) (abroad h) (tube (abroad h) (fee 350)⁻¹ (F t)) :=
    fun _ hx => mem_tube (by positivity) hx
  have chart := ride.whole_chart ok (show 0 < toll⁻¹ by trop [])
    (fun _ hs => ball_subset_closedBall.trans (abroad_wide _ hs))
  have c := (uIcc_of_le d.lt.le).symm ▸ chart
  refine ⟨centers d c speed, arms d c speed, ?_, ?_, ?_, ?_⟩
  · have rd := ride.mono Subset.rfl Subset.rfl ok (show _ ≤ toll by trop [])
    exact fun _ ht => ⟨rd.reg _ (d.mem ht), rd.jet _ (d.mem ht)⟩
  · intro t ht
    change Paid h (v t ∘ F t.col)
    rw [speed t ht]
    have hu := d.active ht
    exact ⟨(ride.sound.reg _ hu).comp (ride.reg _ hu) (maps _),
      Affordable.after (ride.jet _ hu) (ride.sound.jet _ hu) (maps _) cost cost (by trop [])⟩
  · intro t ht s hs
    change ‖F t.col s‖ ≤ _
    rw [path _ (d.mem ht) hs]
    exact loc _ (sub (d.mem ht)) _ (stamp.maps hs)
  · exact fun _ ht _ hs => chart.det_eq ordConnected_Icc hs
      (fun _ hu => ride.sound.div _ hu _ (maps _ hs))
      (d.mem (left_mem_Icc.mpr d.slot.le)) (d.mem ht)

end

/-! ### Issuing tickets -/

variable {l : Leg}

@[expose] public section

abbrev SafeLeg (h) (l) (p) := Safe h p (dep l) (arr l)

def Clearance (h : House) (l : Leg) (p : Logbook) : Prop :=
  ∀ t ∈ l.full, ∀ ⦃s s'⦄, s ∈ abroad h → s' ∈ abroad h →
    ‖s - s'‖ ≤ toll * ‖ratio‖ * ‖p.pos t s - p.pos t s'‖

end

def CheckIn (h : House) (l : Leg) (p : Logbook) : Prop :=
  ∀ s ∈ abroad h, (jacobianWithin univ (p.pos (dep l)) s).det = magnify l ^ 3 * charge h

/-- Realization of both coefficients for a booked instant. -/
def Ink (h : House) (f : AsymptoticVector3 → AsymptoticVector3)
    (g : RepresentativeSequence (R3 → R3)) (M : RepresentativeSequence (R3 → Mat 3 3)) : Prop :=
  Prints (abroad h) g (row f) ∧ Prints (abroad h) M (seat h f)

lemma ink (r : SafeLeg h l p) {t} (ht : t ∈ l.full) :
    ∃ g M, Ink h (p.pos t) g M :=
  let ⟨_, c⟩ := prints (r.centers.pos t ht)
  let ⟨_, m⟩ := prints (r.arms.pos t ht)
  ⟨_, _, c, m⟩

/-- Realization over a leg. -/
public abbrev Fleet := RepresentativeSequence (House → R3 → Pod)

lemma issue (r : SafeLeg h l p) (cost : CheckIn h l p) (space : Clearance h l p)
    {f M g N} (left : Ink h (p.pos (dep l)) f M) (right : Ink h (p.pos (arr l)) g N) :
    ∃ d : Fleet, Entry.Ok ⟨p, d⟩ l h ∧ ∀ k s,
      (d k h s).center l.start = f k s ∧
      (d k h s).arm l.start = M k s ∧
      (d k h s).center l.stop = g k s ∧
      (d k h s).arm l.stop = N k s := by
  obtain ⟨c, lc, rc⟩ := r.centers.bridge left.1 right.1
  obtain ⟨m, lm, rm⟩ := r.arms.bridge left.2 right.2
  exact ⟨fun k _ s => ⟨(c k s).pos, (m k s).pos, (c k s).vel, (m k s).vel⟩, {
    extent := r.extent
    jet t ht := (r.pos t ht).jet
    jet_vel t ht := (r.vel t ht).jet
    det _ ht _ hs := (r.det _ ht _ hs).trans (cost _ hs)
    co ht _ _ hs := space _ ht hs
    reg_pos ht := (r.pos _ ht).reg
    reg_vel ht := (r.vel _ ht).reg
    carries k s := ⟨(c k s).cont, (m k s).cont, (c k s).regular, (m k s).regular,
      (c k s).vel.isCad, (m k s).vel.isCad, (c k s).deriv, (m k s).deriv⟩
    represents_center ht ha _ _ hs hz := VRep.iff_represents.mpr ((rc hs hz ht).1 ha)
    represents_velocity ht ha _ _ hs hz := VRep.iff_represents.mpr ((rc hs hz ht).2 ha)
    represents_arm ht ha _ _ hs hz := MRep.iff_represents.mpr ((rm hs hz ht).1 ha)
    represents_speed ht ha _ _ hs hz := MRep.iff_represents.mpr ((rm hs hz ht).2 ha)
  }, fun k s => ⟨(lc k s).1, (lm k s).1, (lc k s).2, (lm k s).2⟩⟩

local notation "root" => MemoryGeometry.Root.system

lemma jac {f g : AsymptoticVector3 → AsymptoticVector3}
    (e : EqOn f g (abroad h)) {s} (hs : s ∈ abroad h) :
    jacobianWithin univ f s = jacobianWithin univ g s :=
  jacobianWithin_congr (e.eventuallyEq_of_mem ((isOpen_abroad _).mem_nhds hs))

open MemoryGeometry.Fares

lemma Ink.zoom {g g' f M} (r : Ink h g f M) (e : EqOn g' (Nscl⁻¹ • g) (abroad h)) :
    Ink h g' (fun k s => (root k).n⁻¹ • f k s) (fun k s => (root k).n⁻¹ • M k s) := by
  have n := represents_n.inv (cpowN_pos _).ne'
  constructor
  · intro s z hs hz
    rw [row, Function.comp_apply, e hz, Pi.smul_apply, map_smul]
    exact n.smul (r.1 hs hz)
  · intro s z hs hz
    have cj : jacobianWithin univ g' z = Nscl⁻¹ • jacobianWithin univ g z :=
      (jac e hz).trans (jacobianWithin_smul_left g _)
    rw [seat, Function.comp_apply, cradleBar, cj, smul_mul_assoc, smul_comm, map_smul]
    exact n.smul (r.2 hs hz)

lemma strip (h) : slope h * (slope h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [slope_det]; exact isUnit_iff_ne_zero.mpr (charge_pos _).ne')

lemma inkStart [Offset] [ExactOffset] {g} (e : EqOn g (depart h) (abroad h)) :
    Ink h g (fun k => (root k).start h) (fun k _ => (root k).h (root k).Em • 1) := by
  constructor
  · intro s z hs hz
    rw [row, Function.comp_apply, e hz]
    exact (rep_start hs h).rep
  · intro s z hs hz
    rw [seat, Function.comp_apply, cradleBar, jac e hz, jacobianWithin_depart, strip]
    exact (MRep.one.smul represents_pitch).rep

lemma inkFinish {g} (e : EqOn g (land h) (abroad h)) :
    Ink h g (fun k => (root k).finish h) (fun k _ =>
      (if h = none then (root k).h (root k).Em else (root k).n * (root k).h (root k).Em) • 1) := by
  constructor
  · intro s z hs hz
    rw [row, Function.comp_apply, e hz]
    exact (rep_finish hs h).rep
  · intro s z hs hz
    rw [seat, Function.comp_apply, cradleBar, jac e hz, jacobianWithin_land, smul_mul_assoc, strip,
      smul_smul, mul_comm]
    by_cases hh : h = none
    · simp only [ite_eq_left hh, one_mul]
      exact (MRep.one.smul represents_pitch).rep
    · simp only [ite_eq_right hh]
      exact (MRep.one.smul (represents_n.mul represents_pitch)).rep

lemma check [Offset] (mag : magnify l = 1) (e : EqOn (p.pos (dep l)) (depart h) (abroad h)) :
    CheckIn h l p := by
  intro s hs
  rw [jac e hs, jacobianWithin_depart, slope_det, mag, one_pow, one_mul]

variable [Offset] [ExactOffset]

@[expose] public section

/-- Print the trip to Main, matching prescribed affine endpoints. -/
theorem printDirect (r : SafeLeg none .toMain p) (clear : Clearance none .toMain p)
    (left : EqOn (p.pos (dep .toMain)) (depart none) (abroad none))
    (right : EqOn (p.pos (arr .toMain)) (land none) (abroad none)) :
    ∃ d : Fleet, Entry.Ok ⟨p, d⟩ .toMain none ∧
      @DirectLands _ _ ⟨⟨p, d⟩⟩ := by
  obtain ⟨d, ok, trip⟩ := issue r (check rfl left) clear (inkStart left) (inkFinish right)
  let direct : Direct := ⟨⟨p, d⟩⟩
  refine ⟨d, ok, ⟨holds_of_all fun k s => ?_⟩⟩
  obtain ⟨a, b, c, e⟩ := trip k s
  exact ⟨a, b, c, e⟩

def pages (p q : Logbook) : Leg → Logbook
  | .arrive => q
  | _ => p

/-- Print one Side box on all three legs. The first two can use one
asymptotic log, lifted separately to two real fleets which join exactly. -/
theorem printSide {i} {q : Logbook}
    (rs : SafeLeg (some i) .sail p) (ri : SafeLeg (some i) .issue p)
    (ra : SafeLeg (some i) .arrive q)
    (clear : ∀ l, l ≠ .toMain → Clearance (some i) l (pages p q l))
    (left : EqOn (p.pos (dep .sail)) (depart (some i)) (abroad (some i)))
    (seam : EqOn (p.pos (arr .issue)) (Nscl⁻¹ • q.pos (dep .arrive)) (abroad (some i)))
    (right : EqOn (q.pos (arr .arrive)) (land (some i)) (abroad (some i))) :
    ∃ d : Leg → Fleet,
      (∀ l, l ≠ .toMain → Entry.Ok ⟨pages p q l, d l⟩ l (some i)) ∧
      (∀ k s, Returns (fun l => d l k (some i) s) (root k) i s) := by
  have start : CheckIn (some i) .sail p := check rfl left
  have next : CheckIn (some i) .issue p := fun s hs =>
    (rs.det _ (right_mem_Icc.mpr rs.centers.lt.le) s hs).trans (start s hs)
  have endCost : CheckIn (some i) .arrive q := by
    intro s hs
    rw [← ra.det _ (right_mem_Icc.mpr ra.centers.lt.le) s hs, jac right hs, jacobianWithin_land,
      ite_eq_right (by simp), Matrix.det_smul, slope_det, Fintype.card_fin]
    rfl
  -- Choose matching endpoint lifts.
  obtain ⟨_, _, tie⟩ := ink rs (right_mem_Icc.mpr rs.centers.lt.le)
  obtain ⟨_, _, child⟩ := ink ra (left_mem_Icc.mpr ra.centers.lt.le)
  obtain ⟨ds, hs, es⟩ := issue rs start (clear .sail (by decide)) (inkStart left) tie
  obtain ⟨di, hi, ei⟩ := issue ri next (clear .issue (by decide)) tie (child.zoom seam)
  obtain ⟨da, ha, ea⟩ := issue ra endCost (clear .arrive (by decide)) child (inkFinish right)
  let d (l) := match l with | Leg.arrive => da | .issue => di | _ => ds
  refine ⟨d, ?_, ?_⟩
  · intro l hl
    cases l
    · exact ha
    · contradiction
    · exact hs
    · exact hi
  intro k s
  obtain ⟨a, b, c, d⟩ := es k s
  obtain ⟨e, f, g, h⟩ := ei k s
  obtain ⟨u, v, y, z⟩ := ea k s
  exact ⟨a, b, c.trans e.symm, d.trans f.symm,
    g.trans (congrArg _ u.symm), h.trans (congrArg _ v.symm), y, z⟩

end
end StableCascade.PacketTravel.Booking

end

end OAI.MathematicalPhysics.NavierStokes
