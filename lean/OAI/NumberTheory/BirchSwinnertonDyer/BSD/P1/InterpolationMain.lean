module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Single
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Main

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


open Common Interpolation
open scoped Matrix.Norms.Frobenius ContDiff

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {a B C : ℝ}

/-- Full jet agreement throughout the zero divisor (positive part
of the divisor of Lambda), including holomorphy. -/
def AgreeAtArtinZeros (P f : Gal(K/ℚ) → ℝ → ℝ) : Prop :=
  ∀ (r : Irr Gal(K/ℚ)) (s : ℂ), 0 < (Lambda r.artin).ord s →
    (∀ g, LaplaceAt (fun x => (P g x : ℂ)) (s - 1/2)) ∧
    (∀ g, LaplaceAt (fun x => (f g x : ℂ)) (s - 1/2)) ∧
    AnalyticAt ℂ (fourier r P) s ∧ AnalyticAt ℂ (fourier r f) s ∧
    ∀ l : ℕ, (l : ℤ) < (Lambda r.artin).ord s →
      iteratedDeriv l (fourier r P) s = iteratedDeriv l (fourier r f) s

/-- Passage from the label-by-label jet condition of the positive
Hermite interpolation theorem to jet matching at Artin zeros. -/
theorem complete_jets {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {E : Set ℝ} {f P : Gal(K/ℚ) → ℝ → ℝ} (ha : 0 < a) (hB : 0 < B)
    (hf : HasDecay a f) (hE : IsClosed E) (hP : Interpolant B E (maxMult K) f P) :
    (∀ g, tsupport (P g) ⊆ E) ∧ AgreeAtArtinZeros K P f ∧
    SpectralEnergyConverges K P ∧ SpectralEnergyConverges K f ∧
    spectralEnergy K P = spectralEnergy K f := by
  have hj := hP.jets.artinMatch hB hP.decay ha hf
  refine ⟨?_, ?_, hP.decay.spectralEnergyConverges hB,
    hf.spectralEnergyConverges ha, hj.packetEq.spectralEnergy_eq⟩
  · exact fun g => closure_minimal (fun x hx => not_not.mp fun h => hx (hP.zero g x h)) hE
  intro r s hs
  obtain ⟨m,hm,hm'⟩ : ∃ m : ℕ, 0 < m ∧ (Lambda r.artin).ord s = m :=
    ⟨((Lambda r.artin).ord s).toNat, by omega, by omega⟩
  obtain ⟨y,rfl,rfl⟩ := (zeros_irr r s m hm).mp hm'
  rw [center_sub_half]
  exact ⟨hP.decay.ofReal.laplaceAt (iy_ok hB _),hf.ofReal.laplaceAt (iy_ok ha _),
    hP.decay.fourier_analyticAt_center hB _ _,hf.fourier_analyticAt_center ha _ _,
    fun l hl => hj r y l (by omega)⟩

theorem interpolation_at_artin_zeros_uniform {D : ℝ}
    (ha : 0 < a) (hB : a < B) (hC : 1 ≤ C) (hD : 0 < D) :
    ∃ (k : ℕ) (H : ℝ) (M : ℕ → ℝ), 0 < H ∧ (∀ j, 0 < M j) ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    ∀ {δ : ℝ}, LogSparse (maxMult K) D → ZeroGap (maxMult K) δ →
    ∀ {E : Set ℝ} {T : ℝ}, IsClosed E → Room E T C →
    ∀ {f : Gal(K/ℚ) → ℝ → ℝ}, HasDecay a f →
    ∃ P, HasDecay B P ∧ (∀ g x, 0 ≤ P g x) ∧ (∀ g, tsupport (P g) ⊆ E) ∧
      AgreeAtArtinZeros K P f ∧
      SpectralEnergyConverges K P ∧ SpectralEnergyConverges K f ∧
      spectralEnergy K P = spectralEnergy K f ∧
      ∀ j, decayNorm B j (fun g x => P g (T+x)) ≤
        M j * Real.exp (H/δ) * Real.exp (a*|T|) * decayNorm a (j+k) f := by
  obtain ⟨k,H,M,hH,hM,h⟩ := padding.{0} ha hB.le (zero_lt_one.trans_le hC) hD
  refine ⟨k,H,M,hH,hM,?_⟩
  intro K _ _ _ δ hm hg E T hE hT f hf
  obtain ⟨P,hP,-,hb⟩ := h (maxMult_neg K) hm hg hT hf
  obtain ⟨hs,hj,hc,hc',he⟩ := complete_jets ha (ha.trans hB) hf hE hP
  refine ⟨P,hP.decay,hP.nonneg,hs,hj,hc,hc',he,?_⟩
  rw [show (fun g x => P g (T+x)) = shift (-T) P by ext; simp [shift,add_comm]]
  exact hb

theorem interpolation_at_artin_zeros (ha : 0 < a) (hB : a < B) (hC : 1 ≤ C) :
    ∃ (k : ℕ) (M : ℕ → ℝ), (∀ j, 0 < M j) ∧
    ∀ {E : Set ℝ} {T : ℝ}, IsClosed E → Room E T C →
    ∀ {f : Gal(K/ℚ) → ℝ → ℝ}, HasDecay a f →
    ∃ P, HasDecay B P ∧ (∀ g x, 0 ≤ P g x) ∧ (∀ g, tsupport (P g) ⊆ E) ∧
      AgreeAtArtinZeros K P f ∧
      SpectralEnergyConverges K P ∧ SpectralEnergyConverges K f ∧
      spectralEnergy K P = spectralEnergy K f ∧
      ∀ j, decayNorm B j (fun g x => P g (T+x)) ≤
        M j * Real.exp (a*|T|) * decayNorm a (j+k) f := by
  obtain ⟨D,hD,hm⟩ := maxMult_sparse K
  obtain ⟨δ,hδ⟩ := hm.exists_zeroGap
  obtain ⟨k,H,M,-,hM,h⟩ := interpolation_at_artin_zeros_uniform ha hB hC hD
  exact ⟨k,fun j => M j * Real.exp (H/δ),fun j => mul_pos (hM j) (Real.exp_pos _),
    h K hm hδ⟩

theorem positive_interpolation_halfline
    {I : Set ℝ} (hI : ∃ T, I = Set.Ici T ∨ I = Set.Iic T)
    (hB : 0 < B) (h : Gal(K/ℚ) → ℝ → ℝ)
    (hs : ∀ g, ContDiff ℝ ∞ (h g))
    (hc : ∀ g, HasCompactSupport (h g)) :
    ∃ P : Gal(K/ℚ) → ℝ → ℝ,
      (∀ g x, 0 ≤ P g x) ∧
      (∀ g, ContDiff ℝ ∞ (P g)) ∧
      (∀ g, tsupport (P g) ⊆ I) ∧
      (∀ j : ℕ, ∃ C : ℝ, ∀ g x,
        |iteratedDeriv j (P g) x| ≤ C * Real.exp (-B*|x|)) ∧
      ∀ (r : Irr Gal(K/ℚ)) (s : ℂ), 0 < (Lambda r.artin).ord s →
        (∀ g, LaplaceAt (fun x => (P g x : ℂ)) (s - 1/2)) ∧
        (∀ g, LaplaceAt (fun x => (h g x : ℂ)) (s - 1/2)) ∧
        AnalyticAt ℂ (fourier r P) s ∧ AnalyticAt ℂ (fourier r h) s ∧
        ∀ l : ℕ, (l : ℤ) < (Lambda r.artin).ord s →
          iteratedDeriv l (fourier r P) s = iteratedDeriv l (fourier r h) s := by
  obtain ⟨_,_,_,h'⟩ :=
    interpolation_at_artin_zeros K (half_pos hB) (half_lt_self hB) le_rfl
  obtain ⟨T,hI⟩ := hI
  have ⟨hE,hT⟩ : IsClosed I ∧ Room I T 1 := by
    rcases hI with rfl|rfl
    · exact ⟨isClosed_Ici,.Ici _⟩
    · exact ⟨isClosed_Iic,.Iic _⟩
  obtain ⟨P,hP,hn,hs',hj,_⟩ :=
    h' hE hT (.of_compact (Set.finite_range h) hs hc)
  exact ⟨P,hn,hP.smooth,hs',fun j => ⟨_,hP.iteratedDeriv_le (le_refl j)⟩,hj⟩

theorem interpolation_one_mass
    (ha : 0 < a) {f : Gal(K/ℚ) → ℝ → ℝ} (hf : HasDecay a f)
    {c : ℝ} (hc : 0 < c) (B T₀ : ℝ) (left : Bool) :
    ∃ P, HasDecay (max B 1) P ∧ (∀ g x, 0 ≤ P g x) ∧
      (∀ g, tsupport (P g) ⊆ if left then Set.Iic T₀ else Set.Ici T₀) ∧
      AgreeAtArtinZeros K P f ∧ mass P (if left then 1/2 else -(1/2)) = c := by
  have hB : 1/2 < max B 1 := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  have hE : IsClosed (halfline left T₀) := by
    cases left
    · exact isClosed_Ici
    · exact isClosed_Iic
  obtain ⟨P,hP,hm⟩ := padding_mass left T₀ ha hB hc hf
  obtain ⟨hs,hj,_⟩ := complete_jets ha (by linarith) hf hE hP
  exact ⟨P,hP.decay,hP.nonneg,hs,hj,hm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
