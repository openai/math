module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Exact

/-!
# Wave recovery and decoding
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

def target (f : Plane → ℝ) (q : Plane) := ENNReal.ofReal (f q)

omit [VerticalSystem] in
lemma target_lsc (hf : IsDepth f) : LowerSemicontinuous (target f) := by
  intro q b hb
  obtain ⟨r,hr,hb',hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  filter_upwards [hf q r (not_le.mp fun h => hr'.not_ge (depth_ofReal_le.mpr
    ((le_posPart (f q)).trans (h.trans (le_posPart _)))))] with z hz
  exact hb'.trans_le (depth_ofReal_le.mpr hz.le)

omit [VerticalSystem] in
lemma hull_zero (v : Finset Patch) : hull v 0 = 0 := by
  rw [hull_eq]
  exact nonpos_iff_eq_zero.mp (iSup₂_le fun d _ => by simp [Patch.val,d.off d.chart.away])

/-- Partial page of tests. -/
def part (c : LocalScene p N) (a : Apt N) (t : ℝ) (r : Reading p X) (u : Finset Patch) :=
  c.D.record (0,t) id ⊔ ⨆ d : u, c.test a t r d.val.depth

lemma part_mono (c : LocalScene p N) (a t) (r : Reading p X) : Monotone (part c a t r) :=
  fun _ _ h => sup_le_sup le_rfl <|
    iSup_le fun d => le_iSup_of_le ⟨d.val,h d.property⟩ le_rfl

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

variable {u : ℕ → Finset Patch}
section Local
variable {c : LocalScene p N} {L : Type} [Finite L] [Nonempty L] {s : State c.D.data L} {x : L → X}

lemma part_le (hr : r.Valid) (v : Finset Patch) :
    (part c a t r v).pull x ≤ s ↔
    c.Held s (0,t) x ∧ hull v ≤ (c.spectrum s).profile a t x r := by
  rw [part,State.pull_sup,Scene.pull_record,
    State.pull_iSup,sup_le_iff,← c.held_iff,iSup_le_iff]
  simp only [(perfect a t hr _).realizes c s x,Patch.accepts,← Patch.val_le]
  refine and_congr_right fun h => ?_
  simp [hull,show Bits _ _ x from h]


lemma Wave.realizes (hw : Wave (target f) u) (hr : r.Valid) :
    Realizes c a t r f (⨆ n, part c a t r (u n)) := by
  intro L _ _ s x
  simp only [State.pull_iSup,iSup_le_iff,part_le hr]
  refine ⟨fun h => ⟨(h 0).1,fun q hq => (hw.recover q hq).trans (iSup_le fun n => (h n).2 q)⟩,
    fun h n => ⟨h.1,fun q => ?_⟩⟩
  by_cases hq : q = 0
  · simp [hq,hull_zero]
  exact (hw.le n q).trans (h.2 q hq)

lemma local_iff (hr : r.Valid) (hf : IsDepth f) :
    (c.test a t r f).pull x ≤ s ↔ (c.spectrum s).Accepts a t x r f := by
  obtain ⟨u,hw⟩ := exists_wave (target_lsc hf)
  exact (hw.realizes hr).test s x

lemma test_le [Nonempty X] (hr : r.Valid) (hf : IsDepth f) {z : State c.D.data X} :
    c.test a t r f ≤ z ↔ (c.spectrum z).Accepts a t id r f := by
  rw [← local_iff hr hf,State.pull_id]

lemma record_le (hr : r.Valid) (hf : IsDepth f) :
    c.D.record (0,t) id ≤ c.test a t r f := by
  rcases isEmpty_or_nonempty X with _|_
  · exact (Subsingleton.elim ..).le
  exact c.held_iff.mp ((test_le hr hf).mp le_rfl).1

lemma test_mono (hr : r.Valid) (hf : IsDepth f) {g} (hg : IsDepth g)
    (h : target f ≤ target g) :
    c.test a t r f ≤ c.test a t r g := by
  rcases isEmpty_or_nonempty X with _|_
  · exact (Subsingleton.elim ..).le
  apply (test_le hr hf).mpr
  have k := (test_le (c:=c) (a:=a) (t:=t) hr hg).mp le_rfl
  exact ⟨k.1,fun q hq => (h q).trans (k.2 q hq)⟩

end Local

omit [VerticalSystem] [VerticalSystem.Law] [DigitLaws] [ProfileAPI] in
lemma via_patches {f g : Plane → ℝ≥0∞} (hf : LowerSemicontinuous f)
    (h : ∀ d : Patch, d.val ≤ f → d.val ≤ g)
    (q) (hq : q ≠ 0) : f q ≤ g q := by
  obtain ⟨u,hw⟩ := exists_wave hf
  refine (hw.recover q hq).trans (iSup_le fun n => ?_)
  rw [hull_eq]
  exact iSup₂_le fun d hd => h d ((val_le_hull hd).trans (hw.le n)) q

variable {w : Window p N} {L : Type} [Finite L] [Nonempty L] {s : w.State L} {x : L → X}

lemma patch_free (hr : r.Valid) (d : Patch) :
    w.Free s (w.pull x (w.test a t r d.depth)) ↔
    w.Held s (0,t) x ∧ d.val ≤ (w.spectrum s).profile a t x r := by
  rw [window_perfect _ _ hr,d.accepts,d.val_le]

lemma necessary (hr : r.Valid) (hf : IsDepth f)
    (h : w.Free s (w.pull x (w.test a t r f))) :
    (w.spectrum s).Accepts a t x r f := by
  constructor
  · apply w.held_iff.mpr
    rw [← Function.id_comp x,← w.pull_record]
    exact h.mono le_rfl (w.pull_mono x fun _ => record_le hr hf)
  · apply via_patches (target_lsc hf)
    exact fun d hd => ((patch_free hr d).mp
      (h.mono le_rfl (w.pull_mono x fun _ => test_mono hr d.isDepth hf hd))).2

lemma persist (hx : w.Held s (0,t) x)
    {M : Type} [Finite M] [Nonempty M] {s' : w.State M}
    (g : M → L) (h : w.Free s' (w.pull g s)) (a) (hr : r.Valid) {q} (hq : q ≠ 0) :
    (w.spectrum s).profile a t x r q ≤ (w.spectrum s').profile a t (x ∘ g) r q := by
  refine via_patches ((w.spectrum s).profile_lsc _ _ _ hr) (fun d hd => ?_) q hq
  have hs := (patch_free hr d).mpr ⟨hx,hd⟩
  exact ((patch_free hr d).mp (by rw [w.pull_comp]; exact h.trans (hs.pull g))).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
