module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context

/-!
# Vanishing slacks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Filter Topology

variable {μ I : Type}

structure Vanishes (l : Filter I) (q : I → Base μ) : Prop where
  nonneg : ∀ᶠ i in l, 0 ≤ q i
  pin : ∃ h : I → ℝ, Tendsto h l (𝓝 0) ∧ ∀ i, (q i).1 = h i • Pin.H
  band (j) : Tendsto (fun i => (q i).2 j) l (𝓝 0)

namespace Vanishes
variable {l : Filter I} {q r : I → Base μ}

lemma zero (l) : Vanishes l (fun (_ : I) => (0 : Base μ)) where
  nonneg := .of_forall fun _ => le_rfl
  pin := ⟨fun _ => 0, tendsto_const_nhds, fun _ => (zero_smul ..).symm⟩
  band _ := tendsto_const_nhds

lemma add (h : Vanishes l q) (k : Vanishes l r) : Vanishes l (fun i => q i + r i) where
  nonneg := (h.nonneg.and k.nonneg).mono fun _ e => add_nonneg e.1 e.2
  pin :=
    let ⟨f, hf, e⟩ := h.pin
    let ⟨g, hg, u⟩ := k.pin
    ⟨_, (add_zero (0 : ℝ)) ▸ hf.add hg, fun i => by rw [Prod.fst_add, e, u, add_smul]⟩
  band j := by simpa only [add_zero] using! (h.band j).add (k.band j)

lemma mono (h : Vanishes l q) {v : Filter I} (k : v ≤ l) : Vanishes v q where
  nonneg := h.nonneg.filter_mono k
  pin := let ⟨f, hf, e⟩ := h.pin; ⟨f, hf.mono_left k, e⟩
  band j := (h.band j).mono_left k

variable [Finite μ]

lemma bound (h : Vanishes l q) : ∃ p, ∀ᶠ i in l, q i ≤ p := by
  obtain ⟨f, hf, e⟩ := h.pin
  use ((1 : ℝ) • Pin.H, fun _ => (1, 1))
  have eb : ∀ᶠ i in l, ∀ j, (q i).2 j ≤ (1, 1) := by
    rw [eventually_all]
    exact fun j => ((continuous_fst.continuousAt.tendsto.comp (h.band j)).eventually (ge_mem_nhds zero_lt_one)).and
      ((continuous_snd.continuousAt.tendsto.comp (h.band j)).eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [hf.eventually (ge_mem_nhds zero_lt_one), eb] with i hi k
  exact ⟨(e i).le.trans (smul_le_smul_of_nonneg_right hi Pin.H_nonneg), k⟩

lemma volume (h : Vanishes l q) (p : Base μ) {A : Anch} (a : A) :
    Tendsto (fun i => vol ((p + q i).attach a)) l (𝓝 (vol (p.attach a))) := by
  let := Fintype.ofFinite μ
  unfold vol
  apply Tendsto.mul
  · apply Tendsto.max _ tendsto_const_nhds
    apply Tendsto.add _ tendsto_const_nhds
    obtain ⟨f, hf, e⟩ := h.pin
    change Tendsto (fun i => Pin.width (p.1 + (q i).1)) l (𝓝 (Pin.width p.1))
    simpa [e] using (tendsto_const_nhds (x := Pin.width p.1)).add hf
  · simp_rw [bandVol_prod]
    apply tendsto_finsetProd
    intro j _
    have k : Tendsto (fun i => p.2 j + (q i).2 j) l (𝓝 (p.2 j)) :=
      by simpa using (tendsto_const_nhds (x := p.2 j)).add (h.band j)
    exact ((continuous_fst.continuousAt.tendsto.comp k).add (continuous_snd.continuousAt.tendsto.comp k)).max tendsto_const_nhds

end Vanishes
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
