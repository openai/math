module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.TariffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# Effective spectra (V.D1.1)

`PacketAPI` connects physical and Fourier descriptions of packets.

* Always work on the foundation `TReg`, or equivalently, sequences
  `Soft` (rapid decrease with constants polynomial at every fixed
  order), using exact Fourier series.
* Among these, a field is tiny iff its effective spectrum
  (`Spect`) is empty. The spectrum of a product is contained in the
  sum of spectra. Spectra of time slices agree with projection of
  spacetime spectra (taking the union over all times).
* `Low p` exactly amounts to `Speed p` plus periodicity, for
  `Scale p`. Reprojectable: effective spectra fit in a ball
  of radius `R ≐ₛ p`, even for an internal family.
* Bernstein for `Low p` and conversely Fourier coefficient decay
  from `Nice` bounds.

Also `Tariff` estimates. For slice estimates requiring smooth
frequency cutoffs see `SliceFeeAPI` below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

open Ultra Micro
open scoped FastInstances FastInstances.Normed

section

variable [Freq] {n : ℕ} {ι : Type}

/-- Rapid decay through all fixed orders, up to polynomial factors
(that may depend on order). -/
def Soft (u : Hy (Arr (Λ n))) : Prop :=
  ∀ (s : ℝ) (k : Hy (Λ n)), sob s k * ‖u k‖ ≲[poly] 1

/-- For fixed finite fibers. -/
def VSoft (u : Hy (FSeq n ι)) : Prop :=
  ∀ i : ι, Soft (pr i u)

end

class PacketAPI : Prop where
  /- Fourier series -/

  sob_bound [Freq] {n : ℕ} {u : Hy (Arr (Λ n))}
      (hu : Soft u) (s : ℝ) :
    OBall poly (sob s) u 1

  dust_iff [Freq] {n : ℕ} {u : Hy (Arr (Λ n))}
      (hu : Soft u) :
    Dust u ↔ ∀ k : Hy (Λ n), Tiny ‖u k‖

  soft [Freq] {n : ℕ} {f : Hy (V n → ℂ)}
      (hf : TReg f) :
    Soft (analyze f)

  synth_analyze [Freq] {n : ℕ} {f : Hy (V n → ℂ)}
      (hf : TReg f) :
    Ev (synth (analyze f) = f)

  reg_synth [Freq] {n : ℕ} {u : Hy (Arr (Λ n))}
      (hu : Soft u) :
    TReg (synth u)

  analyze_synth [Freq] {n : ℕ} {u : Hy (Arr (Λ n))}
      (hu : Soft u) :
    Ev (analyze (synth u) = u)

  vsob_bound [Freq] {n : ℕ} {ι : Type} [Fintype ι] {u : Hy (FSeq n ι)}
      (hu : VSoft u) (s : ℝ) :
    OBall poly (vsob s) u 1

  dust_iff_v [Freq] {n : ℕ} {ι : Type} [Fintype ι] {u : Hy (FSeq n ι)}
      (hu : VSoft u) :
    Dust u ↔ ∀ (k : Hy (Λ n)) (i : ι), Tiny ‖u (k, i)‖

  /- Spectral calculus -/

  spect_complex [Freq] {n : ℕ} {f : Hy (V n → ℂ)} {k : Hy (Λ n)} :
    Spect f k ↔ ¬ Tiny ‖analyze f k‖ ∨ ¬ Tiny ‖analyze f (-k)‖

  neg_freq [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V n → E)} {k : Hy (Λ n)}
      (h : Spect f k) :
    Spect f (-k)

  freq_poly [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V n → E)} {k : Hy (Λ n)}
      (h : Spect f k) (hf : TReg f) :
    ‖freq k‖ ≲[poly] 1

  fuzz_iff [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : Hy (V n → E)}
      (hf : TReg f) :
    f ≋ 0 ↔ ∀ k : Hy (Λ n), ¬ Spect f k

  of_shift [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V n → E)} {a : Hy (V n)} {k : Hy (Λ n)}
      (h : Spect (fun x => f (a + x)) k) (hf : TReg f) :
    Spect f k

  of_pd [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V n → E)} {k : Hy (Λ n)} {i : Fin n}
      (h : Spect (pd i f) k) (hf : TReg f) :
    Spect f k

  bilinear [Freq] {n : ℕ} {E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : Hy (V n → E)} {g : Hy (V n → F)} {k : Hy (Λ n)}
      (L : E →L[ℝ] F →L[ℝ] G)
      (h : Spect (fun x => L (f x) (g x)) k) (hf : TReg f) (hg : TReg g) :
    ∃ j : Hy (Λ n), Spect f j ∧ Spect g (k - j)

  slice_iff [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Hy (V (n + 1) → E)} {k : Hy (Λ n)}
      (hf : TReg f) :
    (∃ t : Hy ℝ, Spect (fun x => f (tx t x)) k) ↔
      ∃ m : Hy ℤ, Spect f (Fin.cons m k)

  /- Quantitative estimates -/

  decay {b : Budget} {p A : Hy ℝ} {n : ℕ} {f : Hy (V n → ℂ)}
      (hf : Nice b p A f) (hp : Ev (p ≠ 0)) (hper : Ev (TPer f))
      (m : ℕ) (k : Hy (Λ n)) :
    (1 + ‖freq k‖ / |p|) ^ m * ‖analyze f k‖ ≲[b] A

  low [Freq] {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : Hy ℝ} {f : Hy (V n → E)}
      (hf : Speed p f) (hp : Scale p) (hper : Ev (TPer f)) :
    Low p f

  nice [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {p A : Hy ℝ} {f : Hy (V n → E)}
      (hf : Low p f) (hp : Scale p) (hA : Tame A) (h : ∀ x : Hy (V n), ‖f x‖ ≲ₛ A) :
    Nice subpow p A f

  bernstein [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {p A : Hy ℝ} {f : Hy (V n → E)}
      (hf : Low p f) (hp : Scale p) (hA : Tame A)
      (h : ∀ L : E →L[ℝ] ℂ, OBall subpow 1 (analyze (L ∘ f)) A)
      (x : Hy (V n)) :
    ‖f x‖ ≲ₛ p ^ ((n : ℝ) / 2) * A

  /- Common spectral width -/

  width_low [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {I : Hy Type} [Testable I] {f : Family (I → V n → E)} {p : Hy ℝ}
      (hp : Scale p) (hf : ∀ i : Family I, Low p (f i)) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k → Ev (‖freq k‖ ≤ p * R)

  width_packet [Freq] {n : ℕ}
      {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {I : Hy Type} [Testable I] {f : Family (I → V n → E)} {p : Hy ℝ}
      (hp : Scale p) (hf : ∀ i : Family I, Packet p (f i)) :
    ∃ R : Hy ℝ, Ev (1 ≤ R) ∧ R ≲ₛ 1 ∧
      ∀ (i : Family I) (k : Hy (Λ n)), Spect (f i) k →
        Ev (p / R ≤ ‖freq k‖ ∧ ‖freq k‖ ≤ p * R)

  /- Local interpolation -/

  interpolate_niceAt [Freq]
      {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p A B : Hy ℝ} {f : Hy (X → E)} {x : Hy X}
      (hp : Ev (p ≠ 0)) (hA : A ≲[poly] B)
      (hf : ∀ y : Hy X, ‖y - x‖ * p ≺ₛ 1 → NiceAt subpow p A f y)
      (hv : ∀ y : Hy X, ‖y - x‖ * p ≺ₛ 1 → ‖f y‖ ≲ₛ B) :
    NiceAt subpow p B f x

  interpolate_tiny [Freq]
      {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      {r : Hy ℝ} {f : Hy (X → E)} {x : Hy X}
      (hr : Tame r)
      (hf : ∀ y : Hy X, ‖y - x‖ ≺ₛ r → AllJetAt poly 1 f y)
      (hv : ∀ y : Hy X, ‖y - x‖ ≺ₛ r → Tiny ‖f y‖)
      (k : ℕ) :
    Tiny ‖iteratedFDeriv ℝ k f x‖

  /- Absolute costs -/

  /-- A pointwise multiplier. -/
  vmul [Freq] {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
      {b : Budget} {I : Hy Type} [Testable I] {t : Tariff b I} {A B : Hy ℝ}
      {f : Family (I → V n → ι → ℂ)} {m : Hy (V n → Matrix κ ι ℂ)}
      (hf : t.FieldCost f A) (hB : Ev (B ≠ 0))
      (hc : ∀ i : Family I, Ev (Continuous (f i)))
      (hmc : Ev (Continuous m)) (hm : ∀ (x : Hy (V n)) (j : κ) (l : ι), ‖m x j l‖ ≲[b] B) :
    t.FieldCost (fun i x => (m x).mulVec (f i x)) (B * A)

  shift [Freq] {n : ℕ} {ι : Type} [Fintype ι]
      {b : Budget} {I : Hy Type} [Testable I] {t : Tariff b I} {A : Hy ℝ}
      {f : Family (I → V n → ι → ℂ)}
      (hf : t.FieldCost f A)
      (hc : ∀ i : Family I, TReg (f i)) (a : Hy (V n)) :
    t.FieldCost (fun i x => f i (a + x)) A

  vanalyze_oball_iff {n : ℕ} {ι : Type} [Fintype ι] {b : Budget}
      {f : Hy (V n → ι → ℂ)} {A : Hy ℝ} :
    OBall b 1 (vanalyze f) A ↔
      ∀ L : (ι → ℂ) →L[ℝ] ℂ, OBall b 1 (analyze (L ∘ f)) A

  fieldCost_iff [Freq] {n : ℕ} {ι : Type} [Fintype ι]
      {b : Budget} {I : Hy Type} {t : Tariff b I} {A : Hy ℝ}
      {f : Family (I → V n → ι → ℂ)} :
    t.FieldCost f A ↔ Ev (A ≠ 0) ∧
      ∀ j : ι, t.Cost (fun i => analyze (fun x => f i x j)) A

  fieldCost_twist [Freq] {n : ℕ} {ι : Type}
      {b : Budget} {I : Hy Type} {t : Tariff b I} {A : Hy ℝ}
      {f : Family (I → V n → ι → ℂ)} :
    t.twist.FieldCost f A ↔ t.FieldCost (star f) A

/-!
`SliceFeeAPI` will be implemented via absolute kernel estimates.
-/
class SliceFeeAPI : Prop where
  /-- Partial derivative of a low packet. -/
  sliceCost_pd [Freq] {n : ℕ} {ι : Type} [Fintype ι]
      {I : Hy Type} [Testable I] {t : Tariff subpow I} {A p : Hy ℝ}
      {f : Family (I → V (n + 1) → ι → ℂ)}
      (hf : t.SliceCost f A) (hA : Tame A) (hp : Scale p)
      (hl : ∀ i : Family I, Low p (f i)) (j : Fin (n + 1)) :
    t.SliceCost (fun i => pd j (f i)) (p * A)

  /-- Smooth frequency cutoff (possibly including zero). -/
  multiplier [Freq] {n : ℕ} {ι : Type} [Fintype ι]
      {I : Hy Type} [Testable I] {t : Tariff subpow I} {A B p q : Hy ℝ}
      {f : Family (I → V (n + 1) → ι → ℂ)} {m : Hy (V (n + 1) → ℂ)}
      (hf : t.SliceCost f A) (hA : Tame A) (hp : Scale p)
      (hl : ∀ i : Family I, Low p (f i))
      (hB : Tame B) (hq : Scale q)
      (hm : Nice subpow q⁻¹ B m)
      (hs : ∀ ξ : Hy (V (n + 1)), Ev (m ξ ≠ 0) → ‖ξ‖ ≲ₛ q) :
    t.SliceCost (fun i => vsynth (diagOp (fun k => m (freq k.1)) (vanalyze (f i)))) (B * A)

/-! ### Names -/

namespace Soft
export PacketAPI (sob_bound dust_iff reg_synth analyze_synth)
end Soft

namespace VSoft
export PacketAPI (vsob_bound)
alias dust_iff := PacketAPI.dust_iff_v
end VSoft

namespace TReg
export PacketAPI (soft synth_analyze fuzz_iff slice_iff)
end TReg

namespace Spect
export PacketAPI (neg_freq freq_poly of_shift of_pd bilinear)
end Spect

namespace Nice
export PacketAPI (decay)
end Nice

namespace Speed
export PacketAPI (low)
end Speed

namespace Low
export PacketAPI (nice bernstein)
end Low

namespace Tariff
export PacketAPI (fieldCost_iff fieldCost_twist)
end Tariff

namespace Tariff.FieldCost
export PacketAPI (vmul shift)
end Tariff.FieldCost

namespace Tariff.SliceCost
export SliceFeeAPI (multiplier)
protected alias pd := SliceFeeAPI.sliceCost_pd
end Tariff.SliceCost

export PacketAPI (spect_complex width_low width_packet interpolate_niceAt interpolate_tiny
  vanalyze_oball_iff)

variable {b : Budget} {p q A B : Hy ℝ} {n : ℕ}
variable {X E F G : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Hyperfinite sums -/

section

variable {J : Hy (Type*)} [Testable J] {s : Family (Finset J)}
  {w : Family (J → ℝ)} {f : Family (J → X → E)} {x : Hy X}

theorem hsum_jet
    (h : ∀ j : Family J, Ev (j ∈ s) → AllJetAt b (w j) (f j) x) :
    AllJetAt b (∑ j ∈ s, |w j|) (∑ j ∈ s, f j) x := by
  have hc (k : ℕ) : Ev (∀ j ∈ s, ContDiffAt ℝ k (f j) x) :=
    Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj k).cd
  apply allJet_of_iter
  · intro k
    filter_upwards [hc k] with i hi
    rw [show ∑ j ∈ s, f j = fun y => ∑ j ∈ s, f j y from funext fun y => Finset.sum_apply ..]
    exact .sum hi
  · intro k
    exact .trans (.of_ev_eq ((hc k).mono fun hi => congrArg norm (iteratedFDeriv_sum_apply hi)))
      (GRel.norm_hsum (fun j hj => (h j hj k).iter (.of_forall le_rfl)))

theorem NiceAt.hsum
    (h : ∀ j : Family J, Ev (j ∈ s) → NiceAt b p (w j) (f j) x) :
    NiceAt b p (∑ j ∈ s, |w j|) (∑ j ∈ s, f j) x := by
  refine (hsum_jet (f := fun j y => f j (x + p⁻¹ • y)) h).congr (.of_forall ?_)
  intro
  exact Filter.Eventually.of_forall fun y => by simp only [Finset.sum_apply]

theorem Nice.hsum
    (h : ∀ j : Family J, Ev (j ∈ s) → Nice b p (w j) (f j)) :
    Nice b p (∑ j ∈ s, |w j|) (∑ j ∈ s, f j) :=
  fun x => .hsum fun j hj => h j hj x

theorem NiceAt.hsum_const
    (hs : ↑s.card ≲[b] 1) (h : ∀ j : Family J, Ev (j ∈ s) → NiceAt b p A (f j) x) :
    NiceAt b p A (∑ j ∈ s, f j) x := by
  refine (NiceAt.hsum (w := fun _ => A) h).mono ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  fgrow [hs]

theorem Nice.hsum_const
    (hs : ↑s.card ≲[b] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Nice b p A (f j)) :
    Nice b p A (∑ j ∈ s, f j) :=
  fun x => .hsum_const hs fun j hj => h j hj x

variable [Freq]

theorem Moderate.hsum
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Moderate (f j)) :
    Moderate (∑ j ∈ s, f j) :=
  fun x => NiceAt.one_iff.mp (Nice.hsum_const hs (fun j hj => (h j hj).nice) x)

theorem tiny_norm_hsum {Y : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup Y] {v : Family (J → Y)}
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Tiny ‖v j‖) :
    Tiny ‖∑ j ∈ s, v j‖ := by
  rw [tiny_iff_little]
  exact GRel.post (GRel.norm_hsum_const (fun j hj => (h j hj).little)) (by simpa using hs)

theorem Fuzz.hsum {X : Type*} {E : Type*} [NormedAddCommGroup E]
    {f g : Family (J → X → E)}
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → f j ≋ g j) :
    (∑ j ∈ s, f j) ≋ ∑ j ∈ s, g j := by
  intro x
  simp only [dist_eq_norm, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact tiny_norm_hsum hs fun j hj => (h j hj).norm_sub x

variable {f : Family (J → V n → E)}

theorem TReg.hsum
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → TReg (f j)) :
    TReg (∑ j ∈ s, f j) := by
  refine ⟨?_, .hsum hs fun j hj => (h j hj).mod⟩
  have hc : Ev (∀ j ∈ s, TPer (f j)) :=
    Testable.ev_all fun j => ev_imp.mpr fun hj => (h j hj).per
  filter_upwards [hc] with i hi
  intro x k
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => hi j hj x k

theorem Spect.hsum {k : Hy (Λ n)}
    (h : Spect (∑ j ∈ s, f j) k) (hs : ↑s.card ≲[poly] 1) :
    ∃ j : Family J, Ev (j ∈ s) ∧ Spect (f j) k := by
  obtain ⟨L, h⟩ := h
  by_contra! h'
  have ht := tiny_norm_hsum (v := fun j => analyze (L ∘ f j) k) hs fun j hj =>
    not_spect_iff.mp (h' j hj) L
  refine h (ht.of_eq (.of_forall ?_))
  intro
  rw [show L ∘ (∑ j ∈ s, f j) = ∑ j ∈ s, L ∘ f j from funext fun _ => by
    simp only [Function.comp_apply, Finset.sum_apply, map_sum]]
  rw [map_sum, Finset.sum_apply]

theorem Low.hsum
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Low p (f j)) :
    Low p (∑ j ∈ s, f j) :=
  ⟨.hsum hs (fun j hj => (h j hj).reg), fun _ hk =>
    let ⟨j, hj, h'⟩ := hk.hsum hs
    (h j hj).spect h'⟩

theorem Packed.hsum
    (hs : ↑s.card ≲[poly] 1) (h : ∀ j : Family J, Ev (j ∈ s) → Packed b p (f j)) :
    Packed b p (∑ j ∈ s, f j) :=
  ⟨.hsum hs (fun j hj => (h j hj).reg), fun _ hk =>
    let ⟨j, hj, h'⟩ := hk.hsum hs
    (h j hj).spect h'⟩

end

variable [Freq] {ι κ : Type}

/-! ### Vector fields -/

section

variable [Fintype ι] {W : ι → Type} [∀ i, NormedAddCommGroup (W i)]
  [∀ i, NormedSpace ℝ (W i)]

theorem Moderate.apply {f : Hy (X → ∀ i, W i)} (h : Moderate f) (i : ι) :
    Moderate (fun x => f x i) :=
  fun x => (h x).apply i

theorem Moderate.pi {f : Hy (X → ∀ i, W i)} (h : ∀ i, Moderate (fun x => f x i)) :
    Moderate f :=
  fun x => .pi fun i => h i x

theorem TReg.apply {f : Hy (V n → ∀ i, W i)} (h : TReg f) (i : ι) :
    TReg (fun x => f x i) :=
  h.map (.proj (φ := W) i)

theorem TReg.pi {f : Hy (V n → ∀ i, W i)} (h : ∀ i, TReg (fun x => f x i)) :
    TReg f := by
  refine ⟨?_, .pi fun i => (h i).mod⟩
  have hc : Ev (∀ i, TPer (fun x => f x i)) :=
    Filter.eventually_all.mpr fun i => (h i).per
  exact hc.mono fun he x k => funext fun i => he i x k

end

omit [Freq] in
theorem uniform_norm {I : Hy (Type*)} [Testable I] {Y : Hy (Type*)}
    [∀ [UIdx], SeminormedAddCommGroup Y]
    {R : Hy ℝ → Hy ℝ → Prop} [hr : GRel R b]
    (f : Family (I → Y)) (A : Hy ℝ)
    (h : ∀ i : Family I, R ‖f i‖ A) :
    ∃ C : Hy ℝ, R C A ∧ Ev (0 ≤ C) ∧ Ev (∀ i, ‖f i‖ ≤ C) := by
  simpa only [mul_one] using Testable.uniform_mul (fun i => ‖f i‖) (fun _ => 1) A
    (by simpa only [mul_one]) (.of_forall fun _ => zero_le_one)

theorem Moderate.envelope {f : Hy (X → E)} (hf : Moderate f) :
    ∃ A : Hy ℝ, Tame A ∧ ∀ x : Hy X, ‖f x‖ ≲ₛ A := by
  obtain ⟨C, hC, _, he⟩ := uniform_norm f 1 hf.val
  obtain ⟨A, hA, h⟩ := exists_envelope hC
  exact ⟨A, hA, fun x => .trans (.of_le (.of_forall (norm_nonneg _)) (he.all x)) h⟩

/-! ### Sequence bounds -/

section

variable {u v : Hy (Arr (Λ n))}

namespace Soft

theorem congr (h : Soft u) (he : Ev (u = v)) : Soft v :=
  fun s k => .trans (.of_ev_eq (he.mono fun h => by simp only [h])) (h s k)

theorem point (h : Soft u) (k : Hy (Λ n)) : ‖u k‖ ≲[poly] 1 := by
  simpa only [sob_apply, Real.rpow_zero, one_mul] using h 0 k

theorem of_le (hu : Soft u) (h : ∀ k : Hy (Λ n), ‖v k‖ ≲[poly] ‖u k‖) :
    Soft v :=
  fun s k => (.trans (.mul .rfl (h k)) (hu s k))

end Soft

theorem sob_tame {k : Hy (Λ n)} (hk : ‖freq k‖ ≲[poly] 1) (s : ℝ) :
    Tame (sob s k) := by
  have hb : Tame (brk (freq k)) :=
    ⟨.trans (.of_le (.of_forall (brk_nonneg _)) (.of_forall (brk_le _)))
      (.add .rfl (.mul_left (.const _) hk)),
     .of_le (.of_forall zero_le_one) (.of_forall (one_le_brk _))⟩
  exact hb.rpow_posBase (.of_forall (brk_pos _)) _

theorem Soft.of_supported (h : ∀ k : Hy (Λ n), ‖u k‖ ≲[poly] 1)
    (hs : ∀ k : Hy (Λ n), Ev (u k ≠ 0) → ‖freq k‖ ≲[poly] 1) :
    Soft u := by
  intro s k
  by_cases he : Ev (u k = 0)
  · exact .trans (.of_ev_eq (he.mono fun h => by simp only [h, norm_zero, mul_zero])) .zero
  · exact .mul_left (sob_tame (hs k (ev_not.mpr he)) s).1 (h k)

end

namespace VSoft

variable {u v : Hy (FSeq n ι)}

theorem congr (h : VSoft u) (he : Ev (u = v)) : VSoft v :=
  fun i => (h i).congr (he.mono fun e => by simp only [e])

theorem point (h : VSoft u) (k : Hy (Λ n)) (i : ι) : ‖u (k, i)‖ ≲[poly] 1 :=
  (h i).point k

theorem of_le (hu : VSoft u)
    (h : ∀ (k : Hy (Λ n)) (i : ι), ‖v (k, i)‖ ≲[poly] ‖u (k, i)‖) :
    VSoft v :=
  fun i => (hu i).of_le fun k => h k i

theorem of_supported (h : ∀ (k : Hy (Λ n)) (i : ι), ‖u (k, i)‖ ≲[poly] 1)
    (hs : ∀ (k : Hy (Λ n)) (i : ι), Ev (u (k, i) ≠ 0) → ‖freq k‖ ≲[poly] 1) :
    VSoft u :=
  fun i => .of_supported (fun k => h k i) (fun k => hs k i)

end VSoft

variable [PacketAPI]

theorem Soft.ball {u : Hy (Arr (Λ n))} (h : Soft u) : OBall poly 1 u 1 := by
  simpa only [sob_zero] using h.sob_bound 0

/-! ### Inversion and fuzz -/

section

variable {f : Hy (V n → ℂ)}

theorem TReg.fuzz_complex (hf : TReg f) : f ≋ 0 ↔ Dust (analyze f) := by
  rw [hf.fuzz_iff, hf.soft.dust_iff]
  exact ⟨fun h k => by_contra fun hk => h k (spect_complex.mpr (.inl hk)),
    fun h _ hk => (spect_complex.mp hk).elim (· (h _)) (· (h _))⟩

end

section

variable [Fintype ι] {f : Hy (V n → ι → ℂ)} {u : Hy (FSeq n ι)}

theorem TReg.vsoft (hf : TReg f) : VSoft (vanalyze f) :=
  fun i => (hf.apply i).soft

theorem TReg.vsynth_vanalyze (hf : TReg f) : Ev (vsynth (vanalyze f) = f) := by
  have h : Ev (∀ i x, vsynth (vanalyze f) x i = f x i) :=
    Filter.eventually_all.mpr fun i => (hf.apply i).synth_analyze.mono fun e => congrFun e
  exact h.mono fun he => funext fun x => funext fun i => he i x

theorem VSoft.reg_vsynth (hu : VSoft u) : TReg (vsynth u) :=
  .pi fun i => (hu i).reg_synth

theorem VSoft.vanalyze_vsynth (hu : VSoft u) : Ev (vanalyze (vsynth u) = u) := by
  have h : Ev (∀ i k, vanalyze (vsynth u) (k, i) = u (k, i)) :=
    Filter.eventually_all.mpr fun i => (hu i).analyze_synth.mono fun e => congrFun e
  exact h.mono fun he => funext fun z => he z.2 z.1

theorem VSoft.ball (hu : VSoft u) : OBall poly 1 u 1 := by
  have h := hu.vsob_bound 0
  simp only [vsob, sob_zero] at h
  exact h

theorem spect_vector {k : Hy (Λ n)} :
    Spect f k ↔ ∃ i, ¬ Tiny ‖vanalyze f (k, i)‖ ∨ ¬ Tiny ‖vanalyze f (-k, i)‖ := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.pi
    exact ⟨i, spect_complex.mp hi⟩
  · rintro ⟨i, hi⟩
    exact Spect.map (.proj (φ := fun _ => ℂ) i) (spect_complex.mpr hi)

theorem TReg.fuzz_vector (hf : TReg f) : f ≋ 0 ↔ Dust (vanalyze f) := by
  rw [hf.fuzz_iff, hf.vsoft.dust_iff]
  constructor
  · exact fun h k i => by_contra fun hk => h k (spect_vector.mpr ⟨i, .inl hk⟩)
  · intro h k hk
    obtain ⟨i, hi⟩ := spect_vector.mp hk
    exact hi.elim (· (h _ _)) (· (h _ _))

theorem TReg.fuzz_dist {g : Hy (V n → ι → ℂ)} (hf : TReg f) (hg : TReg g) :
    f ≋ g ↔ Dust (vanalyze f - vanalyze g) := by
  simpa only [Fuzz.sub_zero_iff, map_sub] using (hf.sub hg).fuzz_vector

end

/-! ### Low packets and speeds -/

section

variable {f : Hy (V n → E)}

theorem Low.speed [FiniteDimensional ℝ E] (hf : Low p f) (hp : Scale p) :
    Speed p f := by
  obtain ⟨A, hA, h⟩ := hf.reg.mod.envelope
  exact ⟨A, hA, hf.nice hp hA h⟩

theorem Nice.low (hf : Nice subpow p A f) (hp : Scale p) (hA : A ≲[poly] 1)
    (hper : Ev (TPer f)) : Low p f :=
  (hf.speed hA).low hp hper

theorem Low.const (hp : Scale p) {v : Hy E} (hv : ‖v‖ ≲[poly] 1) :
    Low p (fun _ : V n => v) :=
  (Speed.const hv).low hp (.of_forall (.const _))

end

/-! ### Interpolation -/

section

variable {f g : Hy (X → E)}

theorem Nice.improve (hf : Nice subpow p A f) (hp : Ev (p ≠ 0)) (hA : A ≲[poly] B)
    (hv : ∀ y : Hy X, ‖f y‖ ≲ₛ B) :
    Nice subpow p B f :=
  fun _ => interpolate_niceAt hp hA (fun y _ => hf y) fun y _ => hv y

theorem Speed.nice (hf : Speed p f) (hp : Ev (p ≠ 0)) (hA : Tame A)
    (hv : ∀ y : Hy X, ‖f y‖ ≲ₛ A) :
    Nice subpow p A f :=
  let ⟨_, h, hf⟩ := hf
  hf.improve hp (h.1.trans hA.2) hv

theorem Moderate.iter_tiny (hf : Moderate f) (he : f ≋ 0) (x : Hy X) (k : ℕ) :
    Tiny ‖iteratedFDeriv ℝ k f x‖ :=
  interpolate_tiny .one (fun y _ => hf y) (fun y _ => he.norm y) k

theorem Moderate.nice_of_tiny (hf : Moderate f) (he : f ≋ 0) (hp : Tame p) (hA : Tame A) :
    Nice b p A f :=
  fun x => .of_iter hp.nz (fun k => (hf x k).cd)
    (fun k => b.of_bound (((hf.iter_tiny he x k).rel (hA.mul (hp.pow k))).strict.bound))

theorem Speed.fuzz (hf : Speed p f) (hp : Tame p) (hg : Moderate g) (he : f ≋ g) :
    Speed p g := by
  have hm := hf.moderate hp
  obtain ⟨A, hA, hf⟩ := hf
  have h : Nice subpow p A (f - g) :=
    (hm.sub hg).nice_of_tiny (Fuzz.sub_zero_iff.mpr he) hp hA
  exact ⟨A, hA, (hf.sub h).congr (.of_forall (sub_sub_cancel ..))⟩

end

/-! ### Spectral rules for packets -/

section

variable {f g : Hy (V n → E)}

theorem Spect.fuzz [FiniteDimensional ℝ E] {k : Hy (Λ n)}
    (h : Spect f k) (hf : TReg f) (hg : TReg g) (he : f ≋ g) : Spect g k := by
  have hn := (hf.sub hg).fuzz_iff.mp (Fuzz.sub_zero_iff.mpr he)
  have h' : Spect (f - g + g) k := by simpa only [sub_add_cancel] using h
  exact h'.add.resolve_left (hn k)

namespace Low

theorem fuzz [FiniteDimensional ℝ E]
    (hf : Low p f) (hg : TReg g) (he : f ≋ g) : Low p g :=
  ⟨hg, fun _ h => hf.spect (h.fuzz hg hf.reg he.symm)⟩

theorem shift (hf : Low p f) (a : Hy (V n)) : Low p (fun x => f (a + x)) :=
  ⟨hf.reg.shift a, fun _ h => hf.spect (h.of_shift hf.reg)⟩

protected theorem pd (hf : Low p f) (i : Fin n) : Low p (pd i f) :=
  ⟨hf.reg.pd i, fun _ h => hf.spect (h.of_pd hf.reg)⟩

protected theorem pds (hf : Low p f) (l : List (Fin n)) : Low p (pds l f) := by
  induction l with
  | nil => simpa only [pds_nil]
  | cons i l ih => simpa only [pds_cons] using ih.pd i

theorem bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V n → F)}
    (hf : Low p f) (hg : Low p g) : Low p (fun x => L (f x) (g x)) := by
  refine ⟨hf.reg.bilinear L hg.reg, fun k hk => ?_⟩
  obtain ⟨j, h, h'⟩ := hk.bilinear L hf.reg hg.reg
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
    intro
    rw [freq_sub, norm_sub_rev]
    exact norm_le_norm_add_norm_sub ..))) ((hf.spect h).add (hg.spect h'))

end Low

namespace Packed

theorem fuzz [FiniteDimensional ℝ E]
    (hf : Packed b p f) (hg : TReg g) (he : f ≋ g) : Packed b p g :=
  ⟨hg, fun _ h => hf.spect (h.fuzz hg hf.reg he.symm)⟩

theorem shift (hf : Packed b p f) (a : Hy (V n)) : Packed b p (fun x => f (a + x)) :=
  ⟨hf.reg.shift a, fun _ h => hf.spect (h.of_shift hf.reg)⟩

protected theorem pd (hf : Packed b p f) (i : Fin n) : Packed b p (pd i f) :=
  ⟨hf.reg.pd i, fun _ h => hf.spect (h.of_pd hf.reg)⟩

protected theorem pds (hf : Packed b p f) (l : List (Fin n)) : Packed b p (pds l f) := by
  induction l with
  | nil => simpa only [pds_nil]
  | cons i l ih => simpa only [pds_cons] using ih.pd i

end Packed

omit [Freq] [PacketAPI] [NormedSpace ℝ E] in
theorem norm_of_gap {x y : Hy E} (hx : ‖x‖ ≐[b] p) (he : ‖y - x‖ ≺[b] p) :
    ‖y‖ ≐[b] p := by
  have h : Ev (‖x‖ ≤ ‖y‖ + ‖y - x‖) := .of_forall (norm_le_norm_add_norm_sub ..)
  have h' : Ev (‖y‖ ≤ ‖x‖ + ‖y - x‖) :=
    .of_forall (by intro; rw [norm_sub_rev]; exact norm_le_norm_add_norm_sub ..)
  fgrow [hx, he, h, h']

omit [PacketAPI] in
theorem small_of_gap {r : Hy ℝ} (h : r ≲ₛ q) (hg : q ≺ₛ p) (hb : b ≤ subpow) :
    r ≺[b] p :=
  fun h' => hg ((h'.mono hb).trans h)

theorem Packed.bilinear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (V n → F)}
    (hf : Packed b p f) (hg : Low q g)
    (hp : q ≺ₛ p) (hb : b ≤ subpow) :
    Packed b p (fun x => L (f x) (g x)) := by
  refine ⟨hf.reg.bilinear L hg.reg, fun k hk => ?_⟩
  obtain ⟨j, h, h'⟩ := hk.bilinear L hf.reg hg.reg
  refine norm_of_gap (hf.spect h) ?_
  simpa only [freq_sub] using small_of_gap (hg.spect h') hp hb

end

/-! ### Spacetime -/

section

variable {f : Hy (V (n + 1) → E)}

omit [Freq] [PacketAPI] in
theorem freq_tail (k : Λ (n + 1)) : freq (Fin.tail k) = sp (freq k) := rfl

omit [Freq] [PacketAPI] in
theorem norm_freq_tail (k : Λ (n + 1)) : ‖freq (Fin.tail k)‖ ≤ ‖freq k‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (freq k) i.succ

theorem Spect.slice {k : Hy (Λ (n + 1))} (h : Spect f k) (hf : TReg f) :
    ∃ t : Hy ℝ, Spect (fun x => f (tx t x)) (Fin.tail k) :=
  hf.slice_iff.mpr ⟨k 0, h.congr_freq (.of_forall (Fin.cons_self_tail _).symm)⟩

theorem Spect.of_slice {t : Hy ℝ} {k : Hy (Λ n)}
    (h : Spect (fun x => f (tx t x)) k) (hf : TReg f) :
    ∃ m : Hy ℤ, Spect f (Fin.cons m k) :=
  hf.slice_iff.mp ⟨t, h⟩

theorem Low.slice (hf : Low p f) (t : Hy ℝ) :
    Low p (fun x => f (tx t x)) := by
  refine ⟨hf.reg.slice t, fun k hk => ?_⟩
  obtain ⟨m, hm⟩ := hk.of_slice hf.reg
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) (hf.spect hm)
  intro
  simpa only [Fin.tail_cons] using norm_freq_tail (Fin.cons m k)

theorem TReg.packed_slice_iff (hf : TReg f) :
    (∀ t : Hy ℝ, Packed b p (fun x => f (tx t x))) ↔
      (∀ k : Hy (Λ (n + 1)), Spect f k → ‖sp (freq k)‖ ≐[b] p) := by
  constructor
  · intro h k hk
    obtain ⟨t, ht⟩ := hk.slice hf
    exact (h t).spect ht
  · intro h t
    refine ⟨hf.slice t, fun k hk => ?_⟩
    obtain ⟨m, hm⟩ := hk.of_slice hf
    simpa only [← freq_tail, Fin.tail_cons] using h _ hm

theorem Low.packet_of_slice (hf : Low p f)
    (hs : ∀ t : Hy ℝ, Packet p (fun x => f (tx t x))) : Packet p f :=
  ⟨hf.reg, fun _ hk => ⟨hf.spect hk, (hf.reg.packed_slice_iff.mp hs _ hk).2.trans
    (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_freq_tail _)))⟩⟩

end

/-! ### Field costs -/

namespace Tariff

variable {I : Hy Type} {t : Tariff b I} [Fintype ι] [Fintype κ]

namespace FieldCost

variable {f g : Family (I → V n → ι → ℂ)}

theorem fuzz (hf : t.FieldCost f A) (hA : Tame A)
    (rf : ∀ i : Family I, TReg (f i)) (rg : ∀ i : Family I, TReg (g i))
    (he : ∀ i : Family I, f i ≋ g i) :
    t.FieldCost g A :=
  hf.cost.of_dust hA fun i => ((rg i).fuzz_dist (rf i)).mp (he i).symm

theorem component (hf : t.FieldCost f A) (j : ι) :
    t.Cost (fun i => analyze (fun x => f i x j)) A :=
  (fieldCost_iff.mp hf).2 j

omit [Fintype ι] in
protected theorem star (hf : t.FieldCost f A) (ht : t.IsReal) :
    t.FieldCost (star f) A :=
  fieldCost_twist.mp ⟨hf.nz, ht hf.2⟩

omit [Fintype ι] in
theorem re (hf : t.FieldCost f A) (ht : t.IsReal) :
    t.FieldCost (fun i x j => ((f i x j).re : ℂ)) A := by
  refine ((hf.add (hf.star ht)).smul₁ (c := 2⁻¹) (.const _)).congr (.of_forall ?_)
  intro
  funext i x j
  rw [Complex.re_eq_add_conj, div_eq_inv_mul]
  rfl

omit [Fintype ι] in
theorem im (hf : t.FieldCost f A) (ht : t.IsReal) :
    t.FieldCost (fun i x j => ((f i x j).im : ℂ)) A := by
  refine ((hf.sub (hf.star ht)).smul₁ (c := (2 * Complex.I)⁻¹) (.const _)).congr (.of_forall ?_)
  intro
  funext i x j
  rw [Complex.im_eq_sub_conj, div_eq_inv_mul]
  rfl

variable [Testable I]

private theorem image [DecidableEq ι] {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    {m : Hy (V n → (ι → ℂ) →L[𝕜] κ → ℂ)}
    (hf : t.FieldCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ x : Hy (V n), ‖m x‖ ≲[b] B) (z : ℂ) :
    t.FieldCost (fun i x =>
      (Matrix.of (fun j l => m x (Pi.single l z) j)).mulVec (f i x)) (B * A) := by
  refine hf.vmul hB hc ?_ fun x j l => ?_
  · exact hmc.mono fun h => continuous_matrix fun j l =>
      (continuous_apply j).comp (h.clm_apply continuous_const)
  · exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      ((norm_le_pi_norm (m x (Pi.single l z)) j).trans ((m x).le_opNorm _))))
      (.mul_right (hm x) (.const _))

theorem clm {m : Hy (V n → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (hf : t.FieldCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ x : Hy (V n), ‖m x‖ ≲[b] B) :
    t.FieldCost (fun i x => m x (f i x)) (B * A) := by
  classical
  refine (hf.image hB hc hmc hm 1).congr (.of_forall ?_)
  intro
  funext i x j
  nth_rw 2 [← Finset.univ_sum_single (f i x)]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  change m x (Pi.single l 1) j * f i x l = _
  rw [mul_comm, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul,
    ← Pi.single_smul, smul_eq_mul, mul_one]

theorem rclm {m : Hy (V n → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (hf : t.FieldCost f A) (ht : t.IsReal) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ x : Hy (V n), ‖m x‖ ≲[b] B) :
    t.FieldCost (fun i x => m x (f i x)) (B * A) := by
  classical
  refine (((hf.re ht).image hB ?_ hmc hm 1).add
    ((hf.im ht).image hB ?_ hmc hm Complex.I)).congr (.of_forall ?_)
  · exact fun i => (hc i).mono fun h => continuous_pi fun j =>
      Complex.continuous_ofReal.comp (Complex.continuous_re.comp ((continuous_apply j).comp h))
  · exact fun i => (hc i).mono fun h => continuous_pi fun j =>
      Complex.continuous_ofReal.comp (Complex.continuous_im.comp ((continuous_apply j).comp h))
  · intro
    funext i x j
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.sum_add_distrib]
    conv_rhs => rw [← Finset.univ_sum_single (f i x)]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_rhs =>
      rw [show f i x l = (f i x l).re • (1 : ℂ) + (f i x l).im • Complex.I from by
        rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]]
    rw [Pi.single_add, Pi.single_smul, Pi.single_smul, map_add, map_smul, map_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
    exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

end FieldCost

omit [Fintype ι] in
theorem sliceCost_twist {f : Family (I → V (n + 1) → ι → ℂ)} :
    t.twist.SliceCost f A ↔ t.SliceCost (star f) A :=
  forall_congr' fun _ => fieldCost_twist

namespace SliceCost

variable {f g : Family (I → V (n + 1) → ι → ℂ)}

theorem fuzz (hf : t.SliceCost f A) (hA : Tame A)
    (rf : ∀ i : Family I, TReg (f i)) (rg : ∀ i : Family I, TReg (g i))
    (he : ∀ i : Family I, f i ≋ g i) :
    t.SliceCost g A :=
  fun s => (hf s).fuzz hA (fun i => (rf i).slice s) (fun i => (rg i).slice s)
    fun i x => he i (tx s x)

omit [Fintype ι] in
protected theorem star (hf : t.SliceCost f A) (ht : t.IsReal) :
    t.SliceCost (star f) A :=
  fun s => (hf s).star ht

variable [Testable I]

omit [Freq] [PacketAPI] in
private theorem slice_cont {Y : Type} [TopologicalSpace Y]
    {v : V (n + 1) → Y} (h : Continuous v) (s : ℝ) :
    Continuous (fun x => v (tx s x)) :=
  h.comp ((txCLE n).continuous.comp (continuous_const.prodMk continuous_id))

theorem vmul {m : Hy (V (n + 1) → Matrix κ ι ℂ)}
    (hf : t.SliceCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ (x : Hy (V (n + 1))) (j : κ) (l : ι), ‖m x j l‖ ≲[b] B) :
    t.SliceCost (fun i x => (m x).mulVec (f i x)) (B * A) :=
  fun s => (hf s).vmul (m := fun x => m (tx s x)) hB
    (fun i => (hc i).mono fun h => slice_cont h s)
    (hmc.mono fun h => slice_cont h s)
    (fun x => hm (tx s x))

theorem shift (hf : t.SliceCost f A)
    (hc : ∀ i : Family I, TReg (f i)) (a : Hy (V (n + 1))) :
    t.SliceCost (fun i x => f i (a + x)) A := by
  intro s
  refine ((hf (a 0 + s)).shift (fun i => (hc i).slice _) (sp a)).congr (.of_forall ?_)
  intro
  funext i x
  rw [txPlus]
  simp

theorem clm {m : Hy (V (n + 1) → (ι → ℂ) →L[ℂ] κ → ℂ)}
    (hf : t.SliceCost f A) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ x : Hy (V (n + 1)), ‖m x‖ ≲[b] B) :
    t.SliceCost (fun i x => m x (f i x)) (B * A) :=
  fun s => (hf s).clm (m := fun x => m (tx s x)) hB
    (fun i => (hc i).mono fun h => slice_cont h s)
    (hmc.mono fun h => slice_cont h s)
    (fun x => hm (tx s x))

theorem rclm {m : Hy (V (n + 1) → (ι → ℂ) →L[ℝ] κ → ℂ)}
    (hf : t.SliceCost f A) (ht : t.IsReal) (hB : Ev (B ≠ 0))
    (hc : ∀ i : Family I, Ev (Continuous (f i)))
    (hmc : Ev (Continuous m)) (hm : ∀ x : Hy (V (n + 1)), ‖m x‖ ≲[b] B) :
    t.SliceCost (fun i x => m x (f i x)) (B * A) :=
  fun s => (hf s).rclm (m := fun x => m (tx s x)) ht hB
    (fun i => (hc i).mono fun h => slice_cont h s)
    (hmc.mono fun h => slice_cont h s)
    (fun x => hm (tx s x))

end SliceCost

end Tariff

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
