module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rigid.Upgrade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Translation.ResultsFits

/-!
# Rigidity on the sensor scalar

We know rigidity by the two-axis method on the full active pool.
We extend our coherence comparison from smaller blocks to window
slots, giving rigidity there too. The comparisons use sections,
even though we'll need chart-by-chart equations: bump to high.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 P4 SharedCat _root_.CategoryTheory CategoryTheory Limits

namespace P4.Rigid

/-- Read a list action through a link by reading the generators. -/
theorem reads_code
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {p : Nat.Primes} {L : C ⥤ D} {X : C} {Y : D}
    (u : Link L X Y) {A : WindowActions p (End X)} {B : WindowActions p (End Y)}
    (h : ∀ k, u.Reads u (A.eval k).coeHom (B.eval k).coeHom)
    (a : Code p) :
    u.Reads u (code A a).coeHom (code B a).coeHom := by
  induction a with
  | nil => exact Link.Reads.id u
  | cons k a ih => exact ih.comp (h k)

theorem Sharp.detects
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {p : Nat.Primes} {L : C ⥤ D} [L.Faithful] {X X' : C} {Y Y' : D}
    {u : Link L X Y} {v : Link L X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {A : WindowActions p (End X)} {A' : WindowActions p (End X')}
    {B : WindowActions p (End Y)} {B' : WindowActions p (End Y')}
    {σ} {J : Slope} (h : Sharp σ J B B' g)
    (r : u.Reads v f g)
    (a : ∀ k, u.Reads u (A.eval k).coeHom (B.eval k).coeHom)
    (b : ∀ k, v.Reads v (A'.eval k).coeHom (B'.eval k).coeHom) :
    Sharp σ J A A' f := by
  intro w x y z e
  apply L.map_injective
  apply ((reads_code u a w).comp (r.comp (reads_code v b x))).detects
  rw [h e]
  exact (reads_code u a y).comp (r.comp (reads_code v b z))

end P4.Rigid

namespace P3.Mask.Test
open Rigid QSlot

variable {R : Realization} [R.World] {A : Finset ℝ} {U : R.sat.C} (t : Test R A U)
  {I : Type} [Finite I] [LinearOrder I] {p : Nat.Primes} (S : Sense R p I)
variable (lit : Ready A S)

variable (i : I)

abbrev alarm := (R.refine p).windowActs S.n S.B i

open Rigid.ScreenSlot

lemma reg_watch (d) : Regular S.mat (watch p i d) :=
  (R.refine p).window_regular p _ _ _ _

omit [LinearOrder I] in
lemma live_watch (d) : Live S.mat (watch p i 1) (watch p i d) :=
  window_live _ p i d


abbrev seat := seating S.B lit i

omit [R.World] [Finite I] [LinearOrder I] in
lemma hall_cut (d) : (hallMap S lit).cut (wcut p i d) = wcut p (seat S lit i) d :=
  Subtype.ext (Twist.extend_unary _ _ _)

omit [R.World] [Finite I] [LinearOrder I] in
lemma hall_corner {d e x y} (h : t.wcorner S i d e x y) :
    t.wcorner (hall A S) (seat S lit i) d e (hallMap S lit x) (hallMap S lit y) := by
  rw [wcorner,watch,watch,Corners.single_iff] at *
  refine ⟨t.hall_match S lit h.1,?_⟩
  rw [← hall_cut, ← hall_cut S lit i e]
  exact (by simpa only [TMap.sub] using! t.hall_match S lit h.2)

lemma hall_watch (d) :
    (hallTxn S lit).Descends (watch p i d) (watch p (seat S lit i) d) := by
  have s := S.fplus.isPMat S.B
  apply (hallTxn S lit).descends (Twist.inflateMap_rays _ _ _)
    s.toIsWeak ((hall A S).fplus.isSheaf _).toIsWeak s.conc_high
    (reg_watch S i d) (reg_watch (hall A S) (seat S lit i) d)
  simp [watch,hall_cut]

def watchTxn (d) := (hall_watch S lit i d).choose

lemma watchTxn_π (d) :
    (hallTxn S lit).NatRel (watchTxn S lit i d) (π _ _) (π _ _) :=
  (hall_watch S lit i d).choose_spec

lemma watch_tracks (d e) :
    (hallGate U S lit).Tracks (watchTxn S lit i d) (watchTxn S lit i e)
      ((t.refined S lit).qslot _ _).Γ ((t.crowd S).qslot _ _).Γ := by
  let setting := (R.refine p).setting S.n S.B
  refine (hallGate U S lit).tracks_slot _ _ _ _ (t.hall_tracks S lit)
    _ _ _ _ _ _ (watchTxn_π S lit i d) (watchTxn_π S lit i e)
    (openPath (setting.mat (reg_watch S i _)).toIsWeak)
    (setting.epi (reg_watch S i _)) ?_
  intro x y h c w
  have z := (t.rstable S).corners _ _ h.1 c w
  exact ⟨z,t.hall_corner S lit i z⟩

variable (U) in
lemma watch_reads (d x k) :
    let u := (hallGate U S lit).atSec (watchTxn S lit i d) x
    let H := hall A S
    let j := seat S lit i
    u.Reads u
      ((((alarm S i).map
        (TowerEnd.probe (Fr U S) _ (live_watch S i d) x)).eval k).coeHom)
      ((((alarm H j).map
        (TowerEnd.probe (Fr U H) _ (live_watch H j d) (hallMap S lit x))).eval k).coeHom) := by
  dsimp only
  rw [WindowActions.map_eval,WindowActions.map_eval]
  exact (hallGate U S lit).atSec_nat (watchTxn S lit i d) (watchTxn S lit i d)
    ((R.refine p).window_grow S.n _ (seated S.B lit) i k
      (reg_watch S i d) (reg_watch (hall A S) (seat S lit i) d) (live_watch S i d) (live_watch (hall A S) (seat S lit i) d)
      (watchTxn_π S lit i d)) x

private lemma enough_axes (A : Finset ℝ) : Nontrivial (Seats A) := by
  have h : 1 < ((pad A).erase 0).card := pad_many
  obtain ⟨x,hx,y,hy,n⟩ := Finset.one_lt_card.mp h
  exact ⟨⟨⟨x,hx⟩, ⟨y,hy⟩, fun e => n (congrArg Subtype.val e)⟩⟩

lemma watch_sharp {d e x y} (h : t.wcorner S i d e x y) :
    SharpWindow (live_watch S i d) (live_watch S i e) (t.refined S lit)
      closure t.band.slope (alarm S i) (alarm S i) h := by
  have : Nontrivial (Seats A) := enough_axes A
  have k := t.hall_corner S lit i h
  have hs := Timepiece.Two.sharp_obj k (t.crowd S) (t.full_refinable _ (lit_pool A))
  refine Sharp.detects (sharp_window _ _ _ _ _ _ _ hs) (t.watch_tracks S lit i d e x y h k)
    (watch_reads U S lit i d x) (watch_reads U S lit i e y)

lemma mat_watch (d) : IsPMat (rays p I) (QSlot S.mat (watch p i d)) :=
  ((R.refine p).setting S.n S.B).mat (reg_watch S i d)

/-!
Remove closure qualification on high sections. Time projections
are countably additive in rank. On high sections, i.e. actual
representatives, we can take rank limits even in the sliced
relation. The key fact for limits is that slicing preserves
joint kernels and cokernels. See `Rigid.through_rank` for
passage to rank limits and `Rigid.upgrade` for the alignment result.
-/

open Filter
open scoped ERankMetric

private abbrev gaugeRank := R.apply (p.val ^ S.n) S.support

open _root_.MeasureTheory MeasureTheory

/-- In particular, interval alignment can be tested on interiors. -/
lemma alarm_time_ae {U V} (m : MeasurableSet U) (n : MeasurableSet V)
    (h : U =ᵐ[Phase.uniform p 0] V) : (alarm S i).time U = (alarm S i).time V := by
  have e := ((R.refine p).phaseActions S.n S.B).event_ae i
    (m.preimage Phase.measurable_time) (n.preimage Phase.measurable_time)
    (Phase.measurePreserving_time.quasiMeasurePreserving.ae h)
  rw [((R.refine p).phase_fits ..).time _ _ m, ((R.refine p).phase_fits ..).time _ _ n] at e
  apply TowerEnd.slot_ext
  intro qs l
  exact congrArg (TowerEnd.slot qs (live_expPin_iff.mpr l)) e

private lemma clear (d) :
    ∀ᶠ x in (rays p I).high, ClearBand (gaugeRank S)
      ((alarm S i).map (TowerEnd.gamma _ (live_watch S i d) x)) := by
  have b := (R.refine p).broadcast S.n S.B i rfl
  let := TowerEnd.rank (gaugeRank S) S.mat (watch p i 1)
  filter_upwards [(mat_watch S i d).repr_high] with x hx
  exact ⟨hx,b.laws.map _,
    b.countable.map _ (b.setting.continuous_probe (reg_watch S i d) (live_watch S i d) x),
    fun m n e => congrArg (TowerEnd.gamma _ (live_watch S i d) x) (alarm_time_ae S i m n e)⟩

private def scalarRankIso (U : R.sat.C) :
    reps _ ⋙ Fr U S ≅ reps _ ⋙ gaugeRank S ⋙ R.sat.over U ⋙ reps _ :=
  Functor.isoWhiskerRight (R.applyReps (p.val ^ S.n) S.support).symm
    (R.sat.over U ⋙ reps _)

/-- Rigidity on the refined window, on charts. -/
theorem watch_sharp_chart {d e x y} (h : t.wcorner S i d e x y) :
    SharpChart (live_watch S i d) (live_watch S i e) (t.refined S lit)
      id t.band.slope (alarm S i) (alarm S i) h := by
  refine sharp_high _ _ _ _ _ _ _
    (densePath (mat_watch S i d).toIsSheaf) (openPath (mat_watch S i e).toIsWeak) h
    (fun c => ?_)
  have tend : Tendsto (fun w : Cut ℝ => w.val) atTop atTop :=
    tendsto_atTop_atTop.mpr fun r =>
      ⟨⟨max 0 r,le_max_left ..⟩,fun _ le => (le_max_right _ r).trans le⟩
  filter_upwards [tend.eventually ((rays p I).eventually_high.mp (clear S i d) x c),
    tend.eventually ((rays p I).eventually_high.mp (clear S i e) y c)] with w a b
  have hh := (t.rstable S).corners _ _ h c w
  exact ⟨hh,upgrade (gaugeRank S) (R.sat.over U) (Fr U S)
    (scalarRankIso S U) a b (t.watch_sharp S lit i hh)⟩

end P3.Mask.Test
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
