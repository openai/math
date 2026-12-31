module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Decoder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Window

/-!
# Patch tests represent spectral depth

In a single shape (constant depth on one noncentral cell), digit depth
tests have perfect decoding across windows, via a finite family of
polynomial upgrades. Hence so do all valid readings on patches.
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

/-- A state realizing the test. -/
def Realizes (c : LocalScene p N) (a : Apt N) (t : ℝ) (r : Reading p X) (f : Plane → ℝ)
    (z : State c.D.data X) : Prop :=
  ∀ ⦃L : Type⦄ [Finite L] [Nonempty L] (s : State c.D.data L) (x : L → X),
    z.pull x ≤ s ↔ (c.spectrum s).Accepts a t x r f

lemma Realizes.eq {c : LocalScene p N} {z} (h : Realizes c a t r f z) :
    c.test a t r f = z := by
  rcases isEmpty_or_nonempty X with _|_
  · exact Subsingleton.elim ..
  have e (s) : z ≤ s ↔ (c.spectrum s).Accepts a t id r f :=
    (State.pull_id z) ▸ h s id
  rw [c.test_def]
  exact le_antisymm (iInf₂_le z (fun _ => (e z).mp le_rfl))
    (le_iInf₂ fun s hs => (e s).mpr (hs _))

lemma Realizes.test {c : LocalScene p N} {z} (h : Realizes c a t r f z) :
    Realizes c a t r f (c.test a t r f) := by rw [h.eq]; exact h

/-- Perfect realization, through windows. -/
def Perfect (a : Apt N) (t : ℝ) (r : Reading p X) (f : Plane → ℝ)
    (z : ∀ c : LocalScene p N, State c.D.data X) : Prop :=
  ∀ (w : Window p N) {L : Type} [Finite L] [Nonempty L] (s : w.State L) (x : L → X),
    w.Free s (w.pull x (fun n => z (w.c n))) ↔ (w.spectrum s).Accepts a t x r f

lemma Perfect.realizes {z} (h : Perfect a t r f z) (c) :
    Realizes c a t r f (z c) :=
  by intro _ _ _ s x; exact c.free_const.symm.trans (h c.window (c.constState s) x)

lemma Perfect.test {z} (h : Perfect a t r f z) :
    Perfect a t r f (fun c => c.test a t r f) := by
  simp_rw [(h.realizes _).eq]
  exact h

omit [Nontrivial N] [VerticalSystem] in
lemma Patch.accepts (d : Patch)
    {L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds) (x : L → X) :
    S.Accepts a t x r d.depth ↔ Bits holds (0,t) x ∧
      ∀ q ∈ d.cell, ENNReal.ofReal d.b ≤ S.profile a t x r q := by
  unfold Spectrum.Accepts
  refine and_congr_right fun _ => ⟨fun h q hq => ?_, fun h q _ => ?_⟩
  · rw [← d.on hq]; exact h q (d.chart.ne_zero hq)
  · by_cases hq : q ∈ d.cell
    · rw [d.on hq]; exact h q hq
    · simp [d.off hq]

/-- Stage presentation. -/
def stage (c : LocalScene p N) (a : Apt N) (t : ℝ) (d : Patch) (h : ℕ)
    {k} (z : Fin k × X → QpBar p) : State c.D.data X :=
  c.D.record (0,t) id ⊔ ⨆ i : Fin k, upgrade c (program p X d.chart h k i) a t z (rate p h i * d.b)

omit [Nontrivial N] [VerticalSystem] in
lemma at_sites (w : Window p N) (t : ℝ)
    {ι : Type} (z : ι → w.State X) :
    (fun n => (w.c n).D.record (0,t) id ⊔ ⨆ i, z i n) =
      w.record (0,t) id ⊔ ⨆ i, z i := by funext; simp [Window.record]

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]
variable (a t)

lemma perfect_stage (d : Patch) {k h} {y : X → R} {z}
    (hr : Ready p h k d.b) (hcl : Close (k:=k) h y z) :
    Perfect a t (digit k y) d.depth (fun c => stage c a t d h z) := by
  intro w L _ _ s x
  dsimp only [stage]
  rw [at_sites w t (fun (i : Fin k) n => upgrade (w.c n) (program p X d.chart h k i.val) a t z _),
    w.pull_sup,w.pull_record,Function.id_comp,w.pull_iSup,w.free_sup,
    ← w.held_iff,w.free_iSup,d.accepts]
  refine and_congr_right fun hx => ?_
  rw [decode _ _ _ hx hcl le_rfl hr]
  exact ⟨fun g i hi => detect_upgrade w.hU (g ⟨i,hi⟩), fun g i =>
    (free_upgrade_iff w.hU).mpr ⟨w.held_iff.mp hx,g i i.isLt⟩⟩

lemma test_eq_stage (c : LocalScene p N) (d : Patch) {k h} {y : X → R} {z}
    (hr : Ready p h k d.b) (hcl : Close (k:=k) h y z) :
    c.test a t (digit k y) d.depth = stage c a t d h z :=
  ((perfect_stage a t d hr hcl).realizes c).eq

lemma perfect_digit (d : Patch) (k) (y : X → R) :
    Perfect a t (digit k y) d.depth (fun c => c.test a t (digit k y) d.depth) := by
  obtain ⟨h,hr⟩ := (ready p k d.b).exists
  obtain ⟨z,hcl⟩ := exists_close h k y
  exact (perfect_stage a t d hr hcl).test

lemma perfect_model (d : Patch) (hr : r.Valid) {ι : Type} [Finite ι]
    (k : ι → ℕ) (y : ι → X → R)
    (he : r.ball d.b = ⨅ i, (digit (k i) (y i)).ball d.b) :
    Perfect a t r d.depth (fun c =>
      c.D.record (0,t) id ⊔ ⨆ i, c.test a t (digit (k i) (y i)) d.depth) := by
  intro w L _ _ s x
  dsimp only
  rw [at_sites,w.pull_sup,w.pull_record,Function.id_comp,w.pull_iSup,w.free_sup,
    ← w.held_iff,w.free_iSup]
  simp only [perfect_digit a t d _ _ w,d.accepts,Spectrum.profile]
  have e (C : Capacity p (X → R)) :=
    C.depth_model (e := fun _ => d.b) hr (fun i => valid_digit (k i) (y i)) he
  simp only [e]
  exact and_congr_right fun hx =>
    ⟨fun g q hq i => (g i).2 q hq,fun g i => ⟨hx, fun q hq => g q hq i⟩⟩

lemma test_model (c : LocalScene p N) (d : Patch) (hr : r.Valid) {ι : Type} [Finite ι]
    (k : ι → ℕ) (y : ι → X → R)
    (he : r.ball d.b = ⨅ i, (digit (k i) (y i)).ball d.b) :
    c.test a t r d.depth = c.D.record (0,t) id ⊔ ⨆ i, c.test a t (digit (k i) (y i)) d.depth :=
  ((perfect_model a t d hr k y he).realizes c).eq

lemma perfect (hr : r.Valid) (d : Patch) :
    Perfect a t r d.depth (fun c => c.test a t r d.depth) := by
  obtain ⟨_,_,k,y,he⟩ := hr.model' d.b
  exact (perfect_model a t d hr k y (he _ le_rfl)).test

lemma window_perfect (hr : r.Valid) (d : Patch) (w : Window p N)
    {L : Type} [Finite L] [Nonempty L] (s : w.State L) (x : L → X) :
    w.Free s (w.pull x (w.test a t r d.depth)) ↔ (w.spectrum s).Accepts a t x r d.depth :=
  perfect a t hr d w s x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
