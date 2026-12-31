module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Page.Decoder

/-!
# Counting queries

Reducing profile lower bounds to countable conjunctions of ordinary grade tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {X : Type}

/-- One question: does this polynomial satisfy this grade bound? -/
structure Question (p : ℕ) [Fact p.Prime] (X : Type) where
  P : UpgradeProgram p X
  rho : P.R → QpBar p
  b : ℝ

variable [Finite X]

def Question.Agrees (e : Question p X)
    {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
    (a : Apt N) (t : ℝ) (x : L → X) : Prop :=
  Grade (e.P.output S a t x e.rho) e.b

variable [DigitLaws] [ProfileAPI] {r : Reading p X}

open Page Reading

private theorem questions_for (hr : r.Valid) (d : Patch) :
    ∃ (I : Type) (_ : Finite I) (q : I → Question p X),
      ∀ {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
        (a : Apt N) {t : ℝ} {x : L → X}, Bits holds (0,t) x →
        (d.val ≤ S.profile a t x r ↔ ∀ i, (q i).Agrees S a t x) := by
  obtain ⟨J,_,k,y,he⟩ := hr.model' d.b
  choose h high using fun j => (ready p (k j) d.b).exists
  choose z hz using fun j => exists_close (h j) (k j) (y j)
  let Q j i : Question p X :=
    ⟨program p X d.chart (h j) (k j) i, z j, rate p (h j) i * d.b⟩
  refine ⟨Σ j, Fin (k j), inferInstance, fun s => Q s.1 s.2, ?_⟩
  intro N L g S a t x hx
  have lead (u) :
      ENNReal.ofReal d.b ≤ S.profile a t x r u ↔
      ∀ j, ENNReal.ofReal d.b ≤ S.profile a t x (digit (k j) (y j)) u :=
    Capacity.depth_model _ hr (fun j => valid_digit (k j) (y j)) (he _ le_rfl)
  have byColumn (j) :
      (∀ u ∈ d.cell, ENNReal.ofReal d.b ≤ S.profile a t x (digit (k j) (y j)) u) ↔
      ∀ i : Fin (k j), (Q j i).Agrees S a t x := by
    rw [decode _ _ _ hx (hz j) le_rfl (high j), Fin.forall_iff]
    rfl
  simp only [d.val_le,lead,Sigma.forall,← byColumn]
  exact ⟨fun g j u e => g u e j, fun g u e j => g j u e⟩

/-- Countable conjunction for a profile lower bound at arbitrary spectra. -/
theorem questions (hr : r.Valid) {f : Plane → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    ∃ (I : Type) (_ : Countable I) (q : I → Question p X),
      ∀ {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
        (a : Apt N) {t : ℝ} {x : L → X}, Bits holds (0,t) x →
        ((∀ u, u ≠ 0 → f u ≤ S.profile a t x r u) ↔ ∀ i, (q i).Agrees S a t x) := by
  obtain ⟨s,hs⟩ := exists_wave hf
  choose I fin q hq using questions_for hr
  refine ⟨Σ n, Σ d : s n, I d, inferInstance, fun i => q i.2.1 i.2.2, ?_⟩
  intro N L g S a t x hx
  simp only [Sigma.forall, ← hq _ _ _ hx]
  constructor
  · intro h n d
    refine d.val.val_le.mpr fun u eu => ?_
    rw [← d.val.on eu]
    exact ((val_le_hull d.property u).trans (hs.le n u)).trans (h u (d.val.chart.ne_zero eu))
  · intro h u e
    refine (hs.recover u e).trans (iSup_le fun n => ?_)
    rw [hull_eq]
    exact iSup₂_le fun d hd => h n ⟨d,hd⟩ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
