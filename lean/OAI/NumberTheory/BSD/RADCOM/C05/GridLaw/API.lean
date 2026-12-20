module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.HMat
public import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Law
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Mom

/-!
# Cloud observations API
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology

namespace OAI.NumberTheory.BSD.RADCOM.C05
public section

variable {l : Ultrafilter ℕ} {D : ℕ → Deck} {C : Cloud l D} {f g : View D}

namespace Cloud.Good

theorem mono (hg : C.Good g)
    (h : ∀ᶠ i in (l : Filter ℕ), ∀ a, |f i a| ≤ g i a) : C.Good f :=
  C.good_mono hg (h.mono fun _ h a ↦ (h a).trans (le_abs_self _))

theorem congr (hf : C.Good f)
    (h : ∀ᶠ i in (l : Filter ℕ), ∀ a, f i a = g i a) : C.Good g :=
  C.good_mono hf (h.mono fun _ h a ↦ by rw [h a])

theorem add (hf : C.Good f) (hg : C.Good g) :
    C.Good (fun i a ↦ f i a + g i a) := C.good_add hf hg

protected theorem abs (hf : C.Good f) : C.Good (fun i a ↦ |f i a|) :=
  C.good_mono hf (Eventually.of_forall fun _ _ ↦ by simp)

theorem neg (hf : C.Good f) : C.Good (fun i a ↦ -f i a) :=
  C.good_mono hf (Eventually.of_forall fun _ _ ↦ by simp)

theorem sub (hf : C.Good f) (hg : C.Good g) :
    C.Good (fun i a ↦ f i a - g i a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → View D}
    (h : ∀ j ∈ s, C.Good (F j)) : C.Good (fun i a ↦ ∑ j ∈ s, F j i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using C.good_const 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)))

theorem const_mul (hf : C.Good f) (c : ℝ) : C.Good (fun i a ↦ c * f i a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt |c|
  apply (sum (Finset.range n) (fun _ _ ↦ hf.abs)).mono
  filter_upwards with i a
  rw [abs_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)

theorem tends (hf : C.Good f) (x) :
    Tendsto (fun k ↦ f (C.index k) (C.draw k)) (C.u x) (𝓝 (C.lim f x)) :=
  C.tends hf x

theorem eq (hf : C.Good f) (x) {r : ℝ}
    (h : Tendsto (fun k ↦ f (C.index k) (C.draw k)) (C.u x) (𝓝 r)) :
    C.lim f x = r := tendsto_nhds_unique (hf.tends x) h

theorem lim_le (hf : C.Good f) (hg : C.Good g)
    (h : ∀ᶠ i in (l : Filter ℕ), ∀ a, f i a ≤ g i a) (x) :
    C.lim f x ≤ C.lim g x :=
  le_of_tendsto_of_tendsto
    (hf.tends x) (hg.tends x) (((C.index_tendsto x).eventually h).mono fun _ hk ↦ hk _)

theorem measurable (hf : C.Good f) : Measurable (C.lim f) := C.measurable hf

theorem integrable (hf : C.Good f) : Integrable (C.lim f) C.μ := C.integrable hf

theorem tends_avg (hf : C.Good f) :
    Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg C.μ (C.lim f))) :=
  C.tends_avg hf

theorem transfer (hf : C.Good f) {F : C.Ω → ℝ}
    (h : ∀ x, Tendsto (fun k ↦ f (C.index k) (C.draw k)) (C.u x) (𝓝 (F x))) :
    Measurable F ∧ Integrable F C.μ ∧
      Tendsto (fun i ↦ (D i).avg (f i)) l (𝓝 (avg C.μ F)) := by
  have : C.lim f = F := funext fun x ↦ hf.eq x (h x)
  exact this ▸ And.intro hf.measurable ⟨hf.integrable, hf.tends_avg⟩

end Cloud.Good

namespace GridLaw.Lift

variable {g : (i : ℕ) → (D i).α → HMat ℕ} {g' : C.Ω → HMat ℕ}

theorem good_comp (hg : Lift C g g') {f : HMat ℕ → ℝ} (hf : Pleasant f) :
    C.Good (fun i a ↦ f (g i a)) := by
  obtain ⟨B,j,_,h⟩ := hf.growth
  exact ((hg.good j).const_mul B).mono (Eventually.of_forall fun i a ↦ by
    simpa using h (g i a))

theorem lim_comp (hg : Lift C g g') {f : HMat ℕ → ℝ} (hf : Pleasant f)
    (hc : Continuous f) (x) :
    C.lim (fun i a ↦ f (g i a)) x = f (g' x) :=
  (hg.good_comp hf).eq x ((hc.tendsto _).comp (hg.tendsto x))

theorem tends_avg (hg : Lift C g g') {f : HMat ℕ → ℝ} (hf : Pleasant f)
    (hc : Continuous f) :
    Tendsto (fun i ↦ (D i).avg (fun a ↦ f (g i a))) l (𝓝 (avg C.μ (fun x ↦ f (g' x)))) :=
  ((hg.good_comp hf).transfer (fun x ↦ (hc.tendsto _).comp (hg.tendsto x))).2.2

end GridLaw.Lift

end
end OAI.NumberTheory.BSD.RADCOM.C05
