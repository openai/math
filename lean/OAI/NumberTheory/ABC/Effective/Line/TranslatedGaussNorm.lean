module

public import OAI.NumberTheory.ABC.Zero.Tangent
public import OAI.RingTheory.LogValuation.Gauss
import OAI.NumberTheory.ABC.Witt.Determinant
import OAI.NumberTheory.ABC.Effective.Line.Tangent
import OAI.NumberTheory.ABC.Witt.TranslateBounds

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Gauss

open ABC.Witt ABC.Zero OAI.RingTheory MvPolynomial

variable {σ K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {s : ℕ} (p : ℕ)

/-- Integral version of `wt`. -/
def wtNat (i : σ × Fin s) : ℕ := p ^ i.2.val

lemma cast_weight_wtNat (m : σ × Fin s →₀ ℕ) :
    (Finsupp.weight (wtNat p) m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt
  simp [← ABC.Witt.weight_natCast, wtNat]

/-- Log radius for each increment variable: `-p^j b` for slot `j`, enlarged to zero
from slot `n` on. -/
def radius (b : Γ) (n : ℕ) (i : σ × Fin s) : Γ :=
  if i.2.val < n then wtNat p i • (-b) else 0

lemma radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (i : σ × Fin s) :
    radius p b n i ≤ 0 := by
  unfold radius
  split
  · rw [smul_neg, Left.neg_nonpos_iff]
    exact nsmul_nonneg hb _
  · exact le_rfl

lemma weight_radius_nonpos {b : Γ} (hb : 0 ≤ b) (n : ℕ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b n) m ≤ 0 := by
  simpa [ABC.Witt.weight_zero] using ABC.Witt.weight_mono (v := 0) (radius_nonpos p hb n) m

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_wtNat_smul (t : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (fun i => wtNat p i • t) m = Finsupp.weight (wtNat p) m • t := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
lemma weight_radius (b : Γ) (m : σ × Fin s →₀ ℕ) :
    Finsupp.weight (radius p b s) m = -(Finsupp.weight (wtNat p) m • b) := by
  have he : radius (σ := σ) p b s = fun i : σ × Fin s => wtNat p i • (-b) := by
    ext i
    rw [radius, ite_eq_left i.2.isLt]
  rw [he, weight_wtNat_smul, smul_neg]

variable [Fact p.Prime]

/-- Formal Witt translation into polynomials in increments. -/
def translate : WP σ s K →+* WP σ s (WP σ s K) :=
  (shift (p := p) wx).toRingHom.comp (map (algebraMap K _))

lemma degree_translate {f : WP σ s K} {d : ℝ} (hf : Deg (wt p) d f) :
    Deg (wt p) d (translate p f) :=
  (hf.map _).shift wx

lemma coeff_translate (m : σ × Fin s →₀ ℕ) (f : WP σ s K) :
    coeff m (translate p f) = invDeriv p m f := by
  unfold translate
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    ← waeval_invDeriv_self, ← map_invDeriv]
  rw [waeval, aeval_map_algebraMap]
  exact waeval_wx _

lemma translate_D (i : σ) (k : Fin s) (f : WP σ s K) :
    translate p (D p i k f) = D p i k (translate p f) := by
  simp [translate, D_apply, map_invDeriv, shift_invDeriv]

variable (v : LogValuation (WP σ s K) Γ) (b : Γ)

/-- Log Gauss norm after translation, enlarged from slot `n` on. -/
def μ (n : ℕ) : LogValuation (WP σ s K) Γ :=
  (v.mvGauss (radius p b n)).comap (translate p)

lemma μ_le {n : ℕ} {f : WP σ s K} {c : WithBot Γ} (hb : 0 ≤ b)
    (h : ∀ m, v (invDeriv p m f) ≤ c) :
    μ p v b n f ≤ c := by
  rw [μ, LogValuation.comap_apply, v.mvGauss_le_iff]
  intro m
  change v (coeff m (translate p f)) + _ ≤ _
  rw [coeff_translate]
  exact (add_le_of_nonpos_right (by exact_mod_cast weight_radius_nonpos p hb n m)).trans (h m)

lemma le_μ (n : ℕ) : v ≤ μ p v b n := by
  intro f
  simpa [μ, coeff_translate] using v.le_mvGauss (radius p b n) (translate p f) 0

lemma μ_enlarge (hb : 0 ≤ b) (n : ℕ) :
    μ p v b s ≤ μ p v b n := by
  have h : radius (σ := σ) (s := s) p b s ≤ radius p b n := by
    intro i
    by_cases hi : i.2.val < n
    · simp [radius, hi, i.2.isLt]
    · exact (radius_nonpos p hb s i).trans (by rw [radius, ite_eq_right hi])
  exact fun f => LogValuation.mvGauss_mono (v := v) le_rfl h (translate p f)

/-- Translation makes the log norm faithful, even if `v` is not:
one increment coefficient is a nonzero constant. -/
lemma μ_faithful (n : ℕ) : (μ p v b n).Faithful := by
  constructor
  intro f
  refine ⟨?_, fun h => h.symm ▸ (μ p v b n).map_zero⟩
  intro hv
  by_contra h
  obtain ⟨m, hm, hd⟩ := f.support.exists_max_image (Finsupp.weight (wt p))
    (support_nonempty.mpr h)
  have hf : Deg (wt p) (Finsupp.weight (wt p) m) f := hd
  have hm' := hf.invDeriv m
  rw [sub_self] at hm'
  rw [μ, LogValuation.comap_apply] at hv
  have he := v.le_mvGauss (radius p b n) (translate p f) m
  change v (coeff m (translate p f)) + _ ≤ _ at he
  rw [hv, coeff_translate, eq_constant_of_degree (wt_pos p) hm', constantCoeff_invDeriv,
    le_bot_iff, WithBot.add_eq_bot] at he
  exact (v.comap C).ne_bot (mem_support_iff.mp hm) (he.resolve_right WithBot.coe_ne_bot)

lemma degree_invDeriv {d : ℝ} {f : WP σ s K} (hf : Deg (wt p) d f)
    (m : σ × Fin s →₀ ℕ) : Deg (wt p) d (invDeriv p m f) :=
  (hf.invDeriv m).mono (sub_le_self _ (ABC.Witt.weight_nonneg (wt_nonneg p) m))

variable [NeZero s]

/-- Genericity of the bases in residue. -/
def BaseGeneric : Prop :=
  ∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0

variable {v} in
lemma BaseGeneric.C_eq (hv : BaseGeneric v) {c : K} (hc : c ≠ 0) :
    v (C c) = 0 := by
  simpa using hv (g := C c) (C_ne_zero.mpr hc)

lemma μ_base (hv : BaseGeneric v) (hb : 0 ≤ b) {f : WP σ s K} {d : ℝ}
    (hd : d < (p : ℝ)) (hf : f ≠ 0) (hdeg : Deg (wt p) d f) (n : ℕ) :
    μ p v b n f = 0 := by
  have h0 (g : WP σ s K) (hg : g ≠ 0) (hg' : Deg (wt p) d g) : v g = 0 := by
    obtain ⟨r, rfl, -⟩ := hg'.exists_base hd
    exact hv (by rintro rfl; exact hg (map_zero _))
  apply le_antisymm
  · apply μ_le p v b hb
    intro m
    by_cases hm : invDeriv p m f = 0
    · simp [hm]
    · exact (h0 _ hm (degree_invDeriv p hdeg m)).le
  · exact (h0 f hf hdeg).ge.trans (le_μ p v b n f)

lemma trivial_mvGauss_le (hv : BaseGeneric v) {w : σ × Fin s → Γ} {c : WithBot Γ}
    {f : WP σ s K} (h : ∀ m ∈ f.support, ↑(Finsupp.weight w m) ≤ c) :
    (v.comap C).mvGauss w f ≤ c := by
  rw [LogValuation.mvGauss_apply]
  apply Finset.sup_le
  intro m hm
  rw [LogValuation.comap_apply, hv.C_eq (mem_support_iff.mp hm), zero_add]
  exact h m hm

omit [Fact p.Prime] in
lemma val_le_of_degree (hv : BaseGeneric v) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) : v f ≤ ↑(d • t) := by
  have h : v ≤ (v.comap C).mvGauss (fun i => wtNat p i • t) :=
    (LogValuation.le_mvGauss_iff _ _).mpr ⟨le_rfl, hX⟩
  refine (h f).trans (trivial_mvGauss_le v hv ?_)
  intro m hm
  rw [weight_wtNat_smul, WithBot.coe_le_coe]
  apply nsmul_le_nsmul_left ht
  rw [← Nat.cast_le (α := ℝ), cast_weight_wtNat]
  exact hf m hm

lemma μ_le_of_degree (hv : BaseGeneric v) (hb : 0 ≤ b) {t : Γ} (ht : 0 ≤ t)
    (hX : ∀ i, v (X i) ≤ ↑(wtNat p i • t)) {f : WP σ s K} {d : ℕ}
    (hf : Deg (wt p) d f) (n : ℕ) : μ p v b n f ≤ ↑(d • t) :=
  μ_le p v b hb fun m => val_le_of_degree p v hv ht hX (degree_invDeriv p hf m)

end OAI.NumberTheory.ABC.Effective.Line.Gauss
