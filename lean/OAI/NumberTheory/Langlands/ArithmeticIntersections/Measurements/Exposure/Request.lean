module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Lens
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ExtendedTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Observation dossiers: approximation meaning through apertures
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Page Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X I J : Type} [Finite X]

structure Request (p : ℕ) [Fact p.Prime] (N X I J : Type) [Finite X] where
  a : Apt N
  t : ℝ
  v : J → Plane
  r : I → Reading p X
  f : I → Plane → ℝ≥0∞

namespace Request

variable (R : Request p N X I J)

structure Valid : Prop where
  zero : 0 ∈ Set.range R.v
  read : ∀ i, (R.r i).Valid
  depth : ∀ i, LowerSemicontinuous (R.f i)

def Snip := {z : I × Patch // z.2.val ≤ R.f z.1}

def recs (c : LocalScene p N) : State c.D.data X :=
  ⨆ j, c.D.record (R.a.atTime R.t (R.v j)) id

structure Agrees {L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds) (x : L → X) : Prop where
  records : ∀ j, Bits holds (R.a.atTime R.t (R.v j)) x
  bounds : ∀ i, ∀ q, q ≠ 0 → R.f i q ≤ S.profile R.a R.t x (R.r i) q

variable [Nontrivial N] [VerticalSystem] (c : LocalScene p N)

def clip (z : R.Snip) :=
  c.test R.a R.t (R.r z.val.1) z.val.2.depth

def rough (T : Finset R.Snip) :=
  R.recs c ⊔ T.sup (R.clip c)

def exactObs :=
  R.recs c ⊔ ⨆ i, c.etest R.a R.t (R.r i) (R.f i)

/-- Can approximate by a finite subpurchase, uniformly in local sample. -/
structure Managed : Prop extends R.Valid where
  approx : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ T, ∀ d : LocalScene p N, (R.rough d T).gap (R.exactObs d) ≤ ε

variable {R}
variable {L : Type}

omit [Nontrivial N] [VerticalSystem] in
lemma agrees_iff (h : R.Valid)
    {holds : Book N → Set L → Prop} {S : Spectrum p holds} {x : L → X} :
    R.Agrees S x ↔ (∀ j, Bits holds (R.a.atTime R.t (R.v j)) x) ∧
      ∀ z : R.Snip, S.Accepts R.a R.t x (R.r z.val.1) z.val.2.depth := by
  refine ⟨fun g => ⟨g.records, fun z => ⟨?_,fun q hq =>
    (z.property q).trans (g.bounds _ q hq)⟩⟩, fun g => ⟨g.1,fun i q hq => ?_⟩⟩
  · obtain ⟨j,hj⟩ := h.zero
    simpa [hj,Apt.atTime] using g.records j
  refine le_of_forall_lt_imp_le_of_dense fun b hb => ?_
  obtain ⟨r,hr,hb,hf⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb

  obtain ⟨C,hC,e⟩ := exists_chart hq (h.depth i q _ hf)
  let d : Patch := ⟨C,r,hr⟩
  have dec : d.val ≤ R.f i := d.val_le.mpr fun _ h => (e h).le
  exact hb.le.trans (((d.accepts ..).mp (g.2 ⟨(i,d),dec⟩)).2 q hC)

variable [TestAPI]

theorem exact_le [Finite L] [Nonempty L] (h : R.Valid)
    {s : State c.D.data L} {x : L → X} :
    (R.exactObs c).pull x ≤ s ↔ R.Agrees (c.spectrum s) x := by
  simp_rw [exactObs,recs,State.pull_sup,State.pull_iSup,Scene.pull_record,
    sup_le_iff,iSup_le_iff,← c.held_iff,LocalScene.etest,State.pull_iSup,iSup_le_iff]
  refine (and_congr_right fun _ => forall_congr' fun i => forall_congr' fun n =>
    c.test_le_iff (h.read i) (ExtendedTest.depth_clip (h.depth i) n)).trans ?_
  refine ⟨fun g => ⟨g.1,fun i q hq => ?_⟩, fun g => ⟨g.records,fun i n => ⟨?_,fun q hq => ?_⟩⟩⟩
  · exact (ExtendedTest.iSup_clip ..).ge.trans (iSup_le fun n => (g.2 i n).2 q hq)
  · obtain ⟨j,hj⟩ := h.zero
    simpa [hj,Apt.atTime] using g.records j
  · rw [ExtendedTest.ofReal_clip]
    exact (min_le_left ..).trans (g.bounds i q hq)


theorem exact_eq (h : R.Valid) :
    R.exactObs c = R.recs c ⊔ ⨆ z, R.clip c z := by
  obtain _|_ := isEmpty_or_nonempty X
  · exact Subsingleton.elim ..
  apply eq_of_forall_ge_iff
  intro s
  rw [← (R.exactObs c).pull_id, exact_le _ h, agrees_iff h, sup_le_iff]
  unfold recs clip
  simp_rw [iSup_le_iff,← c.held_iff]
  exact and_congr_right fun _ => forall_congr' fun z =>
    (c.test_le_iff_id (h.read _) z.val.2.isDepth).symm

theorem rough_le (h : R.Valid) (T) :
    R.rough c T ≤ R.exactObs c := by
  rw [exact_eq _ h]
  exact sup_le_sup le_rfl (Finset.sup_le fun z _ => le_iSup (R.clip c) z)


variable [Finite L] [Nonempty L] [VerticalSystem.Law] [DigitLaws]
variable (w : Window p N) {x : L → X} {s : w.State L}

lemma agrees_of_free (h : R.Valid)
    (g : w.Free s (w.pull x (fun n => R.exactObs (w.c n)))) : R.Agrees (w.spectrum s) x := by
  rw [agrees_iff h]
  refine ⟨fun j => w.held_iff.mpr (g.mono le_rfl ?_), fun z => ?_⟩
  · intro n
    have k := State.pull_mono x (le_trans
      (le_iSup (fun j => (w.c n).D.record (R.a.atTime R.t (R.v j)) id) j)
      (show R.recs (w.c n) ≤ R.exactObs _ from le_sup_left))
    rw [Scene.pull_record] at k
    exact k
  · refine (window_perfect _ _ (h.read _) z.val.2 w s x).mp
      (g.mono le_rfl (w.pull_mono x ?_))
    intro n
    change R.clip (w.c n) z ≤ R.exactObs (w.c n)
    rw [exact_eq _ h]
    exact le_sup_of_le_right (le_iSup _ z)


variable [Finite J]

lemma rough_free (h : R.Valid) (hx : R.Agrees (w.spectrum s) x) (T) :
    w.Free s (w.pull x (fun n => R.rough (w.c n) T)) := by
  let recSite j := R.a.atTime R.t (R.v j)
  let clips (z : R.Snip) : w.State X := fun n => R.clip (w.c n) z
  have e : (fun n => R.rough (w.c n) T) =
      (⨆ j, w.record (recSite j) id) ⊔ (⨆ z : T, clips z) := by
    funext n
    simp [rough,recs,clips,recSite,Window.record,Finset.sup_eq_iSup,iSup_subtype]
  rw [e,w.pull_sup,w.pull_iSup,w.pull_iSup,w.free_sup,w.free_iSup,w.free_iSup]
  refine ⟨fun j => ?_, fun z =>
    (window_perfect _ _ (h.read _) _ w s x).mpr (((agrees_iff h).mp hx).2 _)⟩
  rw [w.pull_record]
  exact w.held_iff.mp (hx.records j)

/-- Profile criterion, through arbitrary apertures at any window. -/
theorem free_iff (h : R.Managed) :
    w.Free s (w.pull x (fun n => R.exactObs (w.c n))) ↔ R.Agrees (w.spectrum s) x := by
  refine ⟨agrees_of_free w h.toValid, fun hx => nonpos_iff_eq_zero.mp ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨T,ht⟩ := h.approx ε hε.ne'
  refine ((rough_free w h.toValid hx T).gapLim_left _).trans ?_
  exact (w.gap_pull x _ _).trans (State.gapLim_le (Eventually.of_forall fun _ => ht _))

end Request
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
