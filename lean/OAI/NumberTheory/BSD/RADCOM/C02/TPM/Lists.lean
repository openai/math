module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Geometry

/-!
# Lists API
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Config (Flavor)
open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

variable {K : Type} [Field K]

namespace OAI.NumberTheory.BSD.RADCOM.TPM

variable {S S' X : Type}

lemma split_log_nonneg {T : X → K} (h : Split T) : 0 ≤ Real.log (Nat.card h.I) :=
  Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Nat.card_pos)

def Split.triv (T : X → K) : Split T where
  I := Unit
  piece _ := T
  total := by simp

lemma Split.exists_ne {T : X → K} (h : Split T) (hT : T ≠ 0) : ∃ i, h.piece i ≠ 0 := by
  by_contra! hz
  exact hT (h.total.symm.trans (Finset.sum_eq_zero fun i _ => hz i))

variable {T : X → K} {Δ Δ' : (X → K) → ℝ} {τ c : ℝ}
  {σ₀ : Arch K} {v : Flavor K}

lemma Offer.triv {z : ℝ} (h : Δ T + τ * v.mass (v.emb σ₀ ∘ T) < c) :
    Offer T Δ τ z σ₀ v c := by
  exact ⟨.triv T, fun _ _ => by simpa [Split.triv]⟩

lemma Balance.mono {z z' : ℝ → ℝ} (h : Balance T Δ z)
    (hΔ : ∀ U, U ≠ 0 → Δ U ≤ Δ' U)
    (hz : ∀ t, 0 ≤ t → z t ≤ z' t) :
    Balance T Δ' z' := by
  intro τ hτ σ₀ s hs cap hc
  refine h τ hτ σ₀ s hs cap fun v hv => ?_
  obtain ⟨l,hl⟩ := hc v hv
  exact ⟨l, fun i hi => lt_of_le_of_lt
    (add_le_add (add_le_add (hΔ _ hi) le_rfl)
      (mul_le_mul_of_nonneg_right (hz _ hτ) (split_log_nonneg l))) (hl i hi)⟩

lemma Offer.eventually {z : ℝ} (h : Offer T Δ τ z σ₀ v c)
    {ι : Type*} {f : Filter ι} {d : ι → (X → K) → ℝ} {w t : ι → ℝ}
    (hd : ∀ U, U ≠ 0 → Tendsto (fun i => d i U) f (𝓝 (Δ U)))
    (hw : Tendsto w f (𝓝 z)) (ht : Tendsto t f (𝓝 τ)) :
    ∀ᶠ i in f, Offer T (d i) (t i) (w i) σ₀ v c := by
  obtain ⟨l,hl⟩ := h
  refine Eventually.mono ?_ (fun i H => ⟨l,H⟩)
  rw [eventually_all]
  intro i; rw [eventually_imp_distrib_left]
  exact fun hi => (((hd _ hi).add (ht.mul_const _)).add
    (hw.mul_const _)).eventually (gt_mem_nhds (hl i hi))

lemma balance_limit {z : ℝ → ℝ}
    {ι : Type*} {f : Filter ι} [f.NeBot] {d : ι → (X → K) → ℝ} {w : ι → ℝ → ℝ}
    (hd : ∀ U, U ≠ 0 → Tendsto (fun i => d i U) f (𝓝 (Δ U)))
    (hw : ∀ t, 0 ≤ t → Tendsto (fun i => w i t) f (𝓝 (z t)))
    (h : ∀ᶠ i in f, Balance T (d i) (w i)) :
    Balance T Δ z := by
  intro τ hτ σ₀ s hs cap hc
  have g : ∀ᶠ i in f, ∀ v ∈ s, Offer T (d i) τ (w i τ) σ₀ v (cap v) :=
    (eventually_all_finset s).mpr fun v hv =>
      (hc v hv).eventually hd (hw τ hτ) tendsto_const_nhds
  obtain ⟨_,a,b⟩ := (h.and g).exists
  exact a _ hτ σ₀ s hs cap b

lemma postage_nn {r : S → ℝ} (hr : ∀ x, 0 ≤ r x) (s : Finset S) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ postage r s τ :=
  add_nonneg (Finset.sum_nonneg fun _ _ => hr _) (by positivity)

lemma postage_image [DecidableEq S] {r : S → ℝ} {r' : S' → ℝ}
    (hr : ∀ x, 0 ≤ r x) (f : S' → S) (hr' : ∀ x, r (f x) ≤ r' x)
    (s : Finset S') {τ : ℝ} (hτ : 0 ≤ τ) :
    postage r (s.image f) τ ≤ postage r' s τ :=
  add_le_add
    ((Finset.sum_image_le_of_nonneg (fun _ _ => hr _)).trans
      (Finset.sum_le_sum fun x _ => hr' x))
    (mul_le_mul_of_nonneg_right
      (add_le_add (by exact_mod_cast Finset.card_image_le) le_rfl) hτ)

lemma Lists.pull {H : Ice S K} {r : S → ℝ} (h : Lists r H)
    {r' : S' → ℝ} (hr : ∀ x, 0 ≤ r x) (f : S' → S) (hr' : ∀ x, r (f x) ≤ r' x) :
    Lists r' (H.pull f) := by
  classical
  intro X _ s hs L hL T hT hint
  have hl : (L.map f).supp ⊆ s.image f := by
    rw [Layout.supp_map, Finset.coe_image]
    exact Set.image_mono hL
  exact (h _ (hs.image f) _ hl T hT hint).mono (fun _ _ => le_rfl)
    (fun _ => postage_image hr f hr' s)

variable [MetricSpace S] [MetricSpace S'] [Zero S] [Zero S'] [SMul ℝ S] [SMul ℝ S']

def Frost.pull (H : Frost S K) (f : S' → S) (hf : ConeMap f) : Frost S' K where
  ice := H.ice.pull f
  exact_dist _ _ := by rw [QPrice.pull_dist, H.exact_dist, hf.isom.dist_eq]
  hom L T r hr := by
    rw [QPrice.pull_real, QPrice.pull_real, ← H.hom (L.map f) T hr, ← Layout.map_comp,
      ← Layout.map_comp, show f ∘ (r • ·) = (r • ·) ∘ f from funext (hf.smul _ hr.le)]

lemma Ready.pull (h : Ready S K) {f : S' → S} (hf : ConeMap f) : Ready S' K := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H.pull f hf, hH.pull (fun _ => dist_nonneg) f
    (fun _ => by rw [← hf.zero, hf.isom.dist_eq])⟩

variable [NumberField K]

theorem team_sum (s : Finset (FinPlace K)) :
    ∃ t : Finset (Flavor K), Team t ∧ ∀ g : Flavor K → ℝ,
      ∑ v ∈ t, g v = (∑ σ, g (.arch σ)) + ∑ v ∈ s, g (.fin v) := by
  classical
  refine ⟨Finset.univ.image Flavor.arch ∪ s.image Flavor.fin, ⟨by simp, by simp⟩, fun g => ?_⟩
  rw [Finset.sum_union, Finset.sum_image (fun _ _ _ _ => Flavor.arch.inj),
    Finset.sum_image (fun _ _ _ _ => Flavor.fin.inj)]
  simp [Finset.disjoint_left]

end OAI.NumberTheory.BSD.RADCOM.TPM
