module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Colength
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.ObserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Reserve.Testable
import OAI.NumberTheory.Langlands.Tilt.Promotion

/-!
# Licensing digit tests

A bounded patch of a digit test is sold by finitely many
compatible upgrades. License them, match parameters via descent,
and use the integrable remainder estimate for general depths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page

open Filter MeasureTheory Reading VerticalSystem Template
open scoped ENNReal Topology

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {N : Type} [Nontrivial N] [VerticalSystem]
local notation "R" => AinfC p
variable {a : Apt N} {t : ℝ} {r : Reading p X} {f : Plane → ℝ}

omit [Finite X] [VerticalSystem] in
lemma Close.unit {h k} {y : X → R} {z} (hc : Close (k:=k) h y z) (v) : ‖z v‖ ≤ 1 := by
  let x := (y v.2).coeff v.1
  suffices ‖algebraMap _ (Cp p) (z v)‖ ≤ 1 by simpa [norm_algebraMap] using this
  rw [← sub_add_cancel (algebraMap _ (Cp p) (z v)) (x.val.val h)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((hc v).trans ?_) ?_)
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  exact (Tilt.norm_val_le_one_iff _ _).mpr x.property

variable {c : LocalScene p N} {G : Reserve c.frame c.reader} [Literal.Helpers]
variable (hc : Compatible c G)
variable {α : Type} {allow : Set (α → QpBar p → Prop)}

include hc

private lemma supTest (u v : α → State c.D.data X)
    (hu : G.Testable allow (fun z => (u z).val))
    (hv : G.Testable allow (fun z => (v z).val)) :
    G.Testable allow (fun z => (u z ⊔ v z).val) := by
  simp only [State.val_sup]; exact hu.mul hv hc.law

private lemma manyTest {I : Type} [Finite I] (u : α → I → State c.D.data X)
    (hu : ∀ i, G.Testable allow (fun z => (u z i).val)) :
    G.Testable allow (fun z => (⨆ i, u z i).val) := by
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, G.Testable allow (fun z => (s.sup (u z)).val) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sup_empty]
    exact hc.law.const _
  | cons i s _ ih =>
    simp only [Finset.sup_cons]
    exact supTest hc _ _ (hu i) ih

variable (a) (k : ℕ)

private lemma testStage (d : Patch) (h : ℕ) (x : α → Fin k × X → QpBar p)
    (hx : ∀ z i, ‖x z i‖ ≤ 1) :
    G.Testable (Set.range (fun j i y => y = x i j))
      (fun i => (stage c a 0 d h (x i)).val) := by
  unfold stage
  refine supTest hc _ _ (hc.law.const _) (manyTest hc _ (fun i => ?_))
  exact hc.testable_upgrade (program p X d.chart h k i) _ _ x ⟨1,hx⟩

def Eyes (y : α → X → R) (allow : Set (α → QpBar p → Prop)) : Prop :=
  ∀ (i : X), ∀ j < k, ∀ n : ℕ,
    (fun z t => ‖algebraMap _ _ t - ((y z i).coeff j).val.val n‖ ≤ (p : ℝ)⁻¹) ∈ allow

variable [VerticalSystem.Law] [DigitLaws] [ProfileAPI]

lemma testPatch {y : α → X → R} (hy : Eyes k y allow) (d : Patch) :
    G.Testable allow (fun z => (c.test a 0 (digit k (y z)) d.depth).val) := by
  intro ε hε
  obtain ⟨h,hr⟩ := (ready p k d.b).exists
  let β := {u : Fin k × X → QpBar p // ∀ v, ‖u v‖ ≤ 1}
  have t := (testStage a hc k d h (fun u : β => u.val) (fun u => u.property)).covers hε
  refine ⟨Fin k × X,inferInstance,fun v z t =>
    ‖algebraMap _ _ t - ((y z v.2).coeff v.1).val.val h‖ ≤ (p : ℝ)⁻¹,
    fun v => hy _ _ v.1.isLt _, t.descent id (fun z u hu => ?_)⟩
  have hcl : Close h (y z) u := hu
  refine ⟨⟨u,hcl.unit⟩,fun _ => rfl,?_⟩
  dsimp only
  rw [test_eq_stage a 0 c d hr hcl]
  exact ⟨le_rfl,le_rfl⟩

open scoped RealInnerProductSpace

omit hc [Literal.Helpers] in
lemma loop_error (v : Plane) (hr : r.Valid) (hf : IsDepth f)
    (hg : IsDepth (⟪v, ·⟫)) (w) :
    let recd := c.D.record (a.site v) (id : X → X)
    State.gap (recd ⊔ part c a 0 r w) (recd ⊔ c.test a 0 r f) ≤ error r.weight f (⟪v, ·⟫) w := by
  intro recd
  rcases isEmpty_or_nonempty X with _|_
  · rw [State.gap_eq_zero.mpr (Subsingleton.elim ..).le]; exact zero_le
  let s := recd ⊔ part c a 0 r w
  have hx : c.Held s (0,0) id := c.held_iff.mpr (le_trans le_sup_left le_sup_right)
  have hv : c.Held s (a.atTime 0 v) id := by
    rw [c.held_iff,Apt.atTime,zero_add]; exact le_sup_left
  change s.gap _ ≤ _
  refine (State.gap_mono le_rfl (sup_le_sup (show recd ≤ s from le_sup_left) le_rfl)).trans ?_
  rw [State.gap_sup, ← State.pull_id (c.test ..)]
  refine remainder hr hf hg ((local_iff hr hg).mpr ⟨hx,fun q _ => ?_⟩)
    (by rw [State.pull_id]; exact le_sup_right)
  exact ((c.spectrum s).baseline hx hv q).le_depth hr

theorem testLoop (v : Plane) {y : α → X → R} (hy : Eyes k y allow) (hf : IsDepth f)
    (hi : Integrable (fun q => (f q - ⟪v,q⟫⁺)⁺) (Λ Plane)) :
    G.Testable allow (fun z =>
      (c.D.record (a.site v) id ⊔ c.test a 0 (digit k (y z)) f).val) := by
  have hg : IsDepth (⟪v, ·⟫) := IsDepth.of_continuous (by fun_prop)
  obtain ⟨u,hw⟩ := exists_wave (target_lsc hf)
  refine Reserve.Testable.of_approx fun δ hδ => ?_
  obtain ⟨n,hn⟩ := ((hw.error_tendsto k hf hg hi).eventually_le_const
    (ENNReal.ofReal_pos.mpr hδ)).exists
  refine ⟨fun z => (c.D.record (a.site v) id ⊔ part c a 0 (digit k (y z)) (u n)).val,
    supTest hc _ _ (hc.law.const _)
      (supTest hc _ _ (hc.law.const _) (manyTest hc _ (fun d => testPatch a hc k hy _))),
    fun z => (Probe.gap_le_ofReal_iff hδ.le).mp
      ((loop_error a v (valid_digit ..) hf hg _).trans hn),
    fun z => (Probe.gap_le_ofReal_iff hδ.le).mp ?_⟩
  dsimp only
  rw [← State.gap,(hw.realizes (valid_digit ..)).eq,
    State.gap_eq_zero.mpr (sup_le_sup le_rfl (le_iSup _ n))]
  exact zero_le

omit hc in
theorem observeAPI : ObserveAPI where
  testable_digit h _ _ _ a v k _ _ hf hi _ hy := testLoop a h k v hy hf hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page
