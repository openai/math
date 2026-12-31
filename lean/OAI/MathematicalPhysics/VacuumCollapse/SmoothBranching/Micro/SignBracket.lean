module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator

/-!
# Poisson bracket and flux formulas

Basic commutator calculation to two orders. Implements EgAPI.
Includes some tools for direct use, e.g. to calculate commutators
of order-zero observables (`quant_comm_diag`, `quant_comm_scalars`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix RealArith

open Filter Set Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

/-! ## Scalar versus matrix Poisson brackets -/

section

variable {n : ℕ} {E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

section

variable {z : PS n}

lemma hamApply_map (L : E →L[ℝ] F) (p : PS n → ℝ) {a : PS n → E}
    (ha : DifferentiableAt ℝ a z) :
    hamApply p (fun x => L (a x)) z = L (hamApply p a z) :=
  DFunLike.congr_fun ((L.hasFDerivAt.comp z ha.hasFDerivAt).fderiv) _

section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

lemma hamApply_smul_const [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (p : PS n → ℝ) {f : PS n → R} (hf : DifferentiableAt ℝ f z) (e : E) :
    hamApply p (fun x => f x • e) z = hamApply p f z • e :=
  DFunLike.congr_fun (fderiv_smul_const hf e) _

variable [Module R ℂ] [IsBoundedSMul R ℂ] [IsScalarTower ℝ R ℂ]
variable [IsScalarTower R ℂ ℂ] [SMulCommClass R ℂ ℂ]

lemma hamInter_smul_one [DecidableEq I] (p : PS n → ℝ) (l : MSym n I I)
    {f : PS n → R} (hf : DifferentiableAt ℝ f z) :
    hamInter p l l (fun x => f x • 1) z = hamApply p f z • 1 := by
  rw [hamInter, hamApply_smul_const p hf, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, add_sub_cancel_right]

lemma pbracket_smul_one [DecidableEq I] [DecidableEq J]
    (a : MSym n I J) {f : PS n → R} (hf : DifferentiableAt ℝ f z) :
    pbracket a (fun x => f x • 1) z =
      -pbracket (fun x => f x • 1) a z := by
  simp only [pbracket, px, pξ, fderiv_smul_const hf,
    ContinuousLinearMap.smulRight_apply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, ← Finset.sum_neg_distrib, neg_sub]

end

variable {p : PS n → ℝ}

lemma pbracket_ham_left [DecidableEq J] (hp : DifferentiableAt ℝ p z) (a : MSym n I J) :
    pbracket (fun x => p x • 1) a z = hamApply p a z := by
  simp only [pbracket, hamApply_eq, px, pξ, fderiv_smul_const hp,
    ContinuousLinearMap.smulRight_apply, Matrix.smul_mul, Matrix.one_mul]

lemma pbracket_ham_right [DecidableEq I] (a : MSym n I J) (hp : DifferentiableAt ℝ p z) :
    pbracket a (fun x => p x • 1) z = -hamApply p a z := by
  classical
  rw [pbracket_smul_one a hp, pbracket_ham_left hp]

section

variable {a c : MSym n J K} {d e : MSym n I J}

lemma pbracket_add_left (ha : DifferentiableAt ℝ a z) (hc : DifferentiableAt ℝ c z)
    (d : MSym n I J) :
    pbracket (a + c) d z = pbracket a d z + pbracket c d z := by
  simp only [pbracket, px, pξ, fderiv_add ha hc, add_apply,
    Matrix.add_mul, add_sub_add_comm, Finset.sum_add_distrib]

lemma pbracket_add_right (a : MSym n J K)
    (hd : DifferentiableAt ℝ d z) (he : DifferentiableAt ℝ e z) :
    pbracket a (d + e) z = pbracket a d z + pbracket a e z := by
  simp only [pbracket, px, pξ, fderiv_add hd he, add_apply,
    Matrix.mul_add, add_sub_add_comm, Finset.sum_add_distrib]

lemma pbracket_const_smul_left (r : ℂ) (a : MSym n J K) (d : MSym n I J) :
    pbracket (r • a) d = r • pbracket a d := by
  funext z
  simp only [pbracket, px, pξ, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    Matrix.smul_mul, ← smul_sub, ← Finset.smul_sum]

lemma pbracket_const_smul_right (a : MSym n J K) (r : ℂ) (d : MSym n I J) :
    pbracket a (r • d) = r • pbracket a d := by
  funext z
  simp only [pbracket, px, pξ, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    Matrix.mul_smul, ← smul_sub, ← Finset.smul_sum]

end

lemma oscSym_real [DecidableEq I] (p : PS n → ℝ) :
    oscSym (I := I) p = (-Complex.I) • (fun z => p z • 1) := by
  funext z
  rw [oscSym, mul_smul, Complex.coe_smul, Pi.smul_apply]

lemma oscSym_skew [DecidableEq I] (p : PS n → ℝ) (z) :
    (oscSym (I := I) p z)ᴴ = -(oscSym p z) := by
  simp [oscSym]

lemma oscSym_neg [DecidableEq I] (p : PS n → ℝ) :
    oscSym (I := I) (-p) = -oscSym p := by
  funext z
  simp [oscSym]

private lemma coeff {A : Type} [AddCommGroup A] [Module ℂ A]
    (d e f g h v : A) :
    d + e + (2 * Complex.I)⁻¹ • ((-Complex.I) • (-v) + g) -
      (d + f + (2 * Complex.I)⁻¹ • ((-Complex.I) • v + h)) =
    v + e - f + (2 * Complex.I)⁻¹ • (g - h) := by
  rw [smul_add _ _ g, smul_add _ _ h, smul_smul, smul_smul,
    show (2 * Complex.I)⁻¹ * (-Complex.I) = -(2 : ℂ)⁻¹ from by
      rw [mul_neg, mul_inv, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one],
    smul_neg, neg_smul, neg_neg, smul_sub]
  have h : (2 : ℂ)⁻¹ • v + (2 : ℂ)⁻¹ • v = v := by
    rw [← add_smul]; norm_num
  conv_rhs => rw [← h]
  abel

lemma weylProd_inter [DecidableEq I] [DecidableEq J] (hp : DifferentiableAt ℝ p z)
    {l : MSym n I I} {k : MSym n J J}
    (hl : DifferentiableAt ℝ l z) (hk : DifferentiableAt ℝ k z) (a : MSym n I J) :
    weylProd a (genSym p l) z - weylProd (genSym p k) a z =
      hamInter p l k a z + (2 * Complex.I)⁻¹ • (pbracket a l z - pbracket k a z) := by
  have comm : oscSym p z * a z = a z * oscSym p z := by
    rw [oscSym, oscSym, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  rw [weylProd, weylProd, genSym, genSym, hamInter, Pi.add_apply, Pi.add_apply,
    Matrix.mul_add, Matrix.add_mul, comm, oscSym_real, oscSym_real,
    pbracket_add_right _ ((hp.smul_const _).const_smul _) hl,
    pbracket_add_left ((hp.smul_const _).const_smul _) hk,
    pbracket_const_smul_left, pbracket_const_smul_right]
  simp only [Pi.smul_apply]
  rw [pbracket_ham_left hp, pbracket_ham_right _ hp]
  exact coeff ..

section

variable {P : Type} [Fintype P]

lemma fderiv_sdiag {a : P → MSym n I J} (ha : ∀ q, DifferentiableAt ℝ (a q) z)
    (v : PS n) :
    fderiv ℝ (sdiag a) z v = mdiag (fun q => fderiv ℝ (a q) z v) :=
  DFunLike.congr_fun ((mdiagL (I := I) (J := J) (P := P)).hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr fun q => (ha q).hasFDerivAt)).fderiv v

lemma mdiag_sub' (x y : P → Matrix J I ℂ) :
    mdiag x - mdiag y = mdiag (fun q => x q - y q) :=
  (mdiagL.map_sub x y).symm

lemma mdiag_sum {ι : Type*} (s : Finset ι) (x : ι → P → Matrix J I ℂ) :
    ∑ i ∈ s, mdiag (x i) = mdiag (fun q => ∑ i ∈ s, x i q) := by
  simp only [← Finset.sum_apply]
  exact (map_sum mdiagL x s).symm

variable {a : P → MSym n J K} {d : P → MSym n I J}

lemma pbracket_sdiag (ha : ∀ q, DifferentiableAt ℝ (a q) z)
    (hd : ∀ q, DifferentiableAt ℝ (d q) z) :
    pbracket (sdiag a) (sdiag d) z =
      mdiag (fun q => pbracket (a q) (d q) z) := by
  simp only [pbracket, px, pξ, fderiv_sdiag ha, fderiv_sdiag hd, mdiag_mul,
    mdiag_sub', mdiag_sum]

lemma weylProd_sdiag (ha : ∀ q, DifferentiableAt ℝ (a q) z)
    (hd : ∀ q, DifferentiableAt ℝ (d q) z) :
    weylProd (sdiag a) (sdiag d) z =
      sdiag (fun q => weylProd (a q) (d q)) z := by
  rw [weylProd, sdiag_mul, pbracket_sdiag ha hd, ← mdiag_smul, sdiag_apply, ← mdiag_add]
  rfl

end

end

/-! ## Estimates -/

variable {b : Budget} {m t : ℝ}

namespace SymOn

variable {R : Prop} {D : Hy (PS n) → Prop}
variable {ρ δ : ℝ} {k j : ℕ∞}
variable {a : Hy (PS n → E)} {p : Hy (PS n → ℝ)}

lemma differentiableAt_of_one (ha : SymOn b R D ρ δ m k a)
    {z : Hy (PS n)} (hz : D z) (hk : 1 ≤ k := by decide) :
    Ev (DifferentiableAt ℝ a z) :=
  (ha.cdAt (j := 1) hz (by simpa using hk)).mono fun h => h.differentiableAt (by simp)

lemma hamApply_of_le (hp : SymOn b R D ρ δ t k p) (ha : SymOn b R D ρ δ m k a)
    (hk : j + 1 ≤ k) :
    SymOn b R D ρ δ (t + m - (ρ - δ)) j (hamApply p a) := by
  simp only [hamApply_eq]
  exact SymOn.sum_apply fun i _ =>
    (((hp.pξ_of_le i hk).smul (ha.px_of_le i hk)).cong_order (by rarith)).sub
      (((hp.px_of_le i hk).smul (ha.pξ_of_le i hk)).cong_order (by rarith))

variable [DecidableEq I]

lemma smul_one (hp : SymOn b R D ρ δ t k p) :
    SymOn b R D ρ δ t k (fun z => p z • (1 : Matrix I I ℂ)) :=
  (hp.smul (.const _)).cong_order (add_zero _)

protected lemma oscSym (hp : SymOn b R D ρ δ t k p) :
    SymOn b R D ρ δ t k (oscSym (I := I) p) := by
  simp only [oscSym_real]
  exact hp.smul_one.const_smul _

lemma weylLoose (ha : HighJet b 1 0 m k a) :
    HighJet b (199/200) (1/200) m k a :=
  ha.weaken (by rarith) (by rarith)

end SymOn

namespace Quant

variable {g : ℝ} {full : Bool} [QuantCompAPI]

lemma comp₂_classic {a : Hy (MSym n J K)} {c : Hy (MSym n I J)}
    {A : Hy (FOp n J K)} {C : Hy (FOp n I J)}
    (ha : Quant b m g a A full) (hc : Quant b t g c C full)
    (ja : HighJet b 1 0 m 2 a) (jc : HighJet b 1 0 t 2 c)
    (hg : g ≤ 198/100 := by rarith) :
    Quant b (m+t) g (weylProd a c) (A ∘ₗ C) full :=
  ha.comp₂ hc ja.weylLoose jc.weylLoose hg

variable [QuantBaseAPI] {P : Type} [Fintype P]
variable {a : Hy (P → MSym n J K)} {c : Hy (P → MSym n I J)}
variable {A : Hy (FOp n (P × J) (P × K))} {C : Hy (FOp n (P × I) (P × J))}

lemma comp₂_diag (ha : Quant b m g (sdiag a) A full) (hc : Quant b t g (sdiag c) C full)
    (ja : ∀ i, HighJet b (199/200) (1/200) m 2 (a i))
    (jc : ∀ i, HighJet b (199/200) (1/200) t 2 (c i))
    (hg : g ≤ 198/100 := by rarith) :
    Quant b (m+t) g (sdiag fun i => weylProd (a i) (c i)) (A ∘ₗ C) full :=
  (ha.comp₂ hc (.sdiag ja) (.sdiag jc) hg).congrHigh fun z hz => by
    have da : Ev (∀ i, DifferentiableAt ℝ (a i) z) :=
      eventually_all.mpr fun i => (ja i).differentiableAt_of_one hz
    have dc : Ev (∀ i, DifferentiableAt ℝ (c i) z) :=
      eventually_all.mpr fun i => (jc i).differentiableAt_of_one hz
    exact (da.and dc).mono fun h => weylProd_sdiag h.1 h.2

end Quant

end

/-! ## Quantized commutators -/

section

variable {n : ℕ} {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
variable {b : Budget} {full : Bool} {m t : ℝ}

namespace Quant

variable [QuantBaseAPI] {g : ℝ}
variable {a c : Hy (P → MSym n I J)} {A : Hy (FOp n (P × I) (P × J))}

lemma congr_diag (ha : Quant b m g (sdiag a) A full)
    (he : ∀ i, HighBd b (m-g) (a i - c i)) :
    Quant b m g (sdiag c) A full :=
  ha.congrRaw (by simp only [sdiag_sub]; exact .sdiag he)

lemma congrHigh_diag (ha : Quant b m g (sdiag a) A full)
    (he : ∀ i, ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev (a i z = c i z)) :
    Quant b m g (sdiag c) A full :=
  ha.congrHigh fun z hz => by
    have h : Ev (∀ i, a i z = c i z) := eventually_all.mpr fun i => he i z hz
    exact h.mono fun e => congrArg mdiag (funext e)

end Quant

variable [DecidableEq I] [DecidableEq J]

section

variable {ρ δ : ℝ} {r : ℕ∞} {R : Prop} {D : Hy (PS n) → Prop}
variable {p : Hy (PS n → ℝ)} {l : Hy (MSym n I I)} {k : Hy (MSym n J J)}
variable {a : Hy (MSym n I J)}

protected lemma SymOn.genSym (hp : SymOn b R D ρ δ t r p)
    (hl : SymOn b R D ρ δ (t-1) r l) :
    SymOn b R D ρ δ t r (genSym p l) :=
  hp.oscSym.add (hl.mono_order (by rarith))

omit [DecidableEq I] [DecidableEq J] in
lemma SymOn.hamInter_of_le (hp : SymOn b R D ρ δ t r p)
    (hl : SymOn b R D ρ δ (t-1) r l) (hk : SymOn b R D ρ δ (t-1) r k)
    (ha : SymOn b R D ρ δ m r a) {s : ℕ∞} (hr : s + 1 ≤ r)
    (hg : ρ - δ ≤ 1 := by rarith) :
    SymOn b R D ρ δ (m+t-(ρ-δ)) s (hamInter p l k a) := by
  have hs : s ≤ r := (le_add_of_nonneg_right zero_le_one).trans hr
  exact (((hp.hamApply_of_le ha hr).cong_order (by rarith)).add
    (((ha.mat_mul hl).of_le hs).mono_order (by rarith [hg]))).sub
    (((hk.mat_mul ha).of_le hs).mono_order (by rarith [hg]))

private lemma residual (hp : HighJet b (199/200) (1/200) t 2 p)
    (hl : HighJet b (199/200) (1/200) (t-1) 2 l) (hk : HighJet b (199/200) (1/200) (t-1) 2 k)
    (ha : HighJet b (199/200) (1/200) m 2 a) :
    HighBd b (m+t-198/100)
      ((weylProd a (genSym p l) - weylProd (genSym p k) a) - hamInter p l k a) := by
  have h₁ : HighBd b (m+t-198/100) (pbracket a l) :=
    (ha.pbracket_of_le hl (k' := 1) (by decide)).highBd.mono_order (by rarith)
  have h₂ : HighBd b (m+t-198/100) (pbracket k a) :=
    (hk.pbracket_of_le ha (k' := 1) (by decide)).highBd.mono_order (by rarith)
  refine ((h₁.sub h₂).const_smul (2 * Complex.I)⁻¹).congr_high fun z hz => ?_
  filter_upwards [hp.differentiableAt_of_one hz, hl.differentiableAt_of_one hz,
    hk.differentiableAt_of_one hz] with i hp hl hk
  rw [Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    weylProd_inter hp hl hk, add_sub_cancel_left]

variable [QuantBaseAPI] [QuantCompAPI]

lemma quant_inter {G : Hy (FOp n I I)} {H : Hy (FOp n J J)} {A : Hy (FOp n I J)}
    (hp : HighJet b (199/200) (1/200) t 2 p) (hl : HighJet b (199/200) (1/200) (t-1) 2 l)
    (hk : HighJet b (199/200) (1/200) (t-1) 2 k) (ha : HighJet b (199/200) (1/200) m 2 a)
    (hG : Quant b t (198/100) (genSym p l) G full) (hH : Quant b t (198/100) (genSym p k) H full)
    (hA : Quant b m (198/100) a A full) :
    Quant b (m+t) (198/100) (hamInter p l k a) (interFlux G H A) full :=
  ((hA.comp₂ hG ha (hp.genSym hl)).sub (hH.comp₂ hA (hp.genSym hk) ha).order).congrRaw
    (residual hp hl hk ha)

end

variable [QuantBaseAPI] [QuantCompAPI]

lemma quant_inter_diag
    {p : Hy (P → PS n → ℝ)} {l : Hy (P → MSym n I I)} {k : Hy (P → MSym n J J)}
    {a : Hy (P → MSym n I J)}
    {G : Hy (FOp n (P × I) (P × I))} {H : Hy (FOp n (P × J) (P × J))}
    {A : Hy (FOp n (P × I) (P × J))}
    (hp : ∀ i, HighJet b (199/200) (1/200) t 2 (p i))
    (hl : ∀ i, HighJet b (199/200) (1/200) (t-1) 2 (l i))
    (hk : ∀ i, HighJet b (199/200) (1/200) (t-1) 2 (k i))
    (ha : ∀ i, HighJet b (199/200) (1/200) m 2 (a i))
    (hG : Quant b t (198/100) (sdiag fun i => genSym (p i) (l i)) G full)
    (hH : Quant b t (198/100) (sdiag fun i => genSym (p i) (k i)) H full)
    (hA : Quant b m (198/100) (sdiag a) A full) :
    Quant b (m+t) (198/100) (sdiag fun i => hamInter (p i) (l i) (k i) (a i))
      (interFlux G H A) full :=
  ((hA.comp₂_diag hG ha (fun i => (hp i).genSym (hl i))).sub_diag
    (hH.comp₂_diag hA (fun i => (hp i).genSym (hk i)) ha).order).congr_diag
    (fun i => residual (hp i) (hl i) (hk i) (ha i))

variable {p : Hy (P → PS n → ℝ)}
variable {X Y : Hy (FOp n (P × I) (P × I))}

lemma quant_comm_diag {a : Hy (P → MSym n I I)}
    (hX : Quant b t (198/100) (sdiag fun i z => p i z • 1) X full)
    (hY : Quant b m (198/100) (sdiag a) Y full)
    (hp : ∀ i, HighJet b 1 0 t 2 (p i))
    (ha : ∀ i, HighJet b 1 0 m 2 (a i)) :
    Quant b (t+m-1) (98/100) (sdiag fun i => hamApply (p i) (a i))
      (Complex.I • (X ∘ₗ Y - Y ∘ₗ X)) full := by
  have g : Quant b t (198/100) (sdiag fun i => genSym (p i) 0) ((-Complex.I) • X) full := by
    simp only [genSym, add_zero, oscSym_real]
    exact hX.smul_diag (.const _)
  have h := quant_inter_diag (fun i => (hp i).weylLoose) (fun _ => .zero) (fun _ => .zero)
    (fun i => (ha i).weylLoose) g g hY
  have h' : Quant b (m+t) (198/100) (sdiag fun i => hamApply (p i) (a i))
      (Complex.I • (X ∘ₗ Y - Y ∘ₗ X)) full := by
    refine (h.congrHigh_diag ?_).congrOp ?_
    · exact fun i z _ => .of_forall (by simp [hamInter])
    · apply Ev.of_forall
      intro
      rw [interFlux, LinearMap.comp_smul, LinearMap.smul_comp]
      refine (smul_sub (-Complex.I) (Y ∘ₗ X) (X ∘ₗ Y)).symm.trans ?_
      rw [neg_smul, ← smul_neg, neg_sub]
  exact h'.improve (.sdiag fun i =>
    ((hp i).hamApply_of_le (ha i) (j := 1) (by decide)).highBd.cong_order (by rarith))

lemma quant_comm_scalars {f : Hy (P → PS n → ℝ)}
    (hX : Quant b t (198/100) (sdiag fun i z => p i z • 1) X full)
    (hY : Quant b m (198/100) (sdiag fun i z => f i z • 1) Y full)
    (hp : ∀ i, HighJet b 1 0 t 2 (p i))
    (hf : ∀ i, HighJet b 1 0 m 2 (f i)) :
    Quant b (t+m-1) (98/100) (sdiag fun i z => hamApply (p i) (f i) z • 1)
      (Complex.I • (X ∘ₗ Y - Y ∘ₗ X)) full :=
  (quant_comm_diag hX hY hp (fun i => (hf i).smul_one)).congrHigh_diag
    fun i _ hz => ((hf i).differentiableAt_of_one hz).mono fun h =>
      hamApply_smul_const _ h _

end

section

variable {n : ℕ} {P I J : Type}

/-! ## Sobolev shifts -/

lemma liftSob_eq (s : ℝ) (G : FOp n I I) :
    liftSob s G = G + interFlux G G (weightOp (vsob s)) ∘ₗ weightOp (vsob (-s)) := by
  rw [liftSob, interFlux, LinearMap.sub_comp, LinearMap.comp_assoc,
    LinearMap.comp_assoc, ← weightOp_mul, vsob_neg, mul_inv_cancel,
    weightOp_one, LinearMap.comp_id, add_sub_cancel]

lemma freqRad_neg (s : ℝ) (z : PS n) : freqRad (-s) z = (freqRad s z)⁻¹ :=
  Real.rpow_neg (rad_nonneg _) _

variable [Fintype I] [Fintype J] [Fintype P] [DecidableEq I] [DecidableEq J]

lemma hamInter_shift (s : ℝ) (p : PS n → ℝ) (l : MSym n I I) {z : PS n} (hz : z.2 ≠ 0) :
    genSym p l z +
      hamInter p l l (fun x => freqRad s x • 1) z * (freqRad (-s) z • 1) =
    genSym p (sobShift s p l) z := by
  have hd : DifferentiableAt ℝ (freqRad s) z :=
    ((HClass.freqRad (k := 1) s).cd hz).differentiableAt (by simp)
  rw [hamInter_smul_one _ _ hd, freqRad_neg, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [genSym, Pi.add_apply, sobShift, div_eq_mul_inv, add_assoc]

variable {b : Budget} {full : Bool}

lemma highJet_freqRad (s : ℝ) {k : ℕ∞} :
    HighJet b 1 0 s k (freqRad (n := n) s) :=
  ⟨False.elim, fun z hz j _ =>
    (UnitGrade.freqRad (k := j) s).jet.jetAt z hz j le_rfl⟩

lemma SymOn.sobShift_high {p : Hy (PS n → ℝ)} {l : Hy (MSym n I I)} {k j : ℕ∞}
    (hp : HighJet b 1 0 1 k p) (hl : HighJet b 1 0 0 j l)
    (hj : j + 1 ≤ k) (s : ℝ) :
    HighJet b 1 0 0 j (sobShift s p l) := by
  have h := (hp.hamApply_of_le (highJet_freqRad s) hj).mul (highJet_freqRad (-s))
  have h₀ := (h.cong_order (l := 0) (by rarith))
  simp only [freqRad_neg, ← div_eq_mul_inv] at h₀
  exact hl.add h₀.smul_one

/-! ## Multibranch -/

lemma genSym_neg (p : PS n → ℝ) (l : MSym n I I) :
    genSym (-p) (-l) = -genSym p l := by
  simp only [genSym, oscSym_neg, neg_add]

lemma genSym_dual (p : PS n → ℝ) (l : MSym n I I) (z) :
    genSym p (fun x => -(l x)ᴴ) z = -(genSym p l z)ᴴ := by
  rw [genSym, genSym, Pi.add_apply, Pi.add_apply, Matrix.conjTranspose_add,
    oscSym_skew, neg_add, neg_neg]

section

variable [QuantAPI]
variable {p : Hy (P → PS n → ℝ)} {l : Hy (P → MSym n I I)}
variable {G : Hy (FOp n (P × I) (P × I))}
variable {k : Hy (P → MSym n J J)} {H : Hy (FOp n (P × J) (P × J))}
variable {m : ℝ} {a : Hy (P → MSym n I J)} {A : Hy (FOp n (P × I) (P × J))}

private lemma interLoss (h : MultiGen b p l G full) (hh : MultiGen b p k H full)
    (ha : Quant b m (198/100) (sdiag a) A full)
    (ja : ∀ i, HighJet b (199/200) (1/200) m 2 (a i)) :
    Quant b (m+1/100) (99/100) (sdiag fun i => hamInter (p i) (l i) (k i) (a i))
      (interFlux G H A) full := by
  have hp i := ((h.jp i).of_le (k' := 2) (by decide)).weylLoose
  have hl i := ((h.jl i).cong_order (sub_self (1 : ℝ)).symm).weylLoose

  have hk i := ((hh.jl i).cong_order (sub_self (1:ℝ)).symm).weylLoose
  exact (quant_inter_diag hp hl hk ja h.quant hh.quant ha).improve
    (.sdiag fun i => ((hp i).hamInter_of_le (hl i) (hk i) (ja i) (s := 1)
      (by decide)).highBd.cong_order (by rarith))

private lemma interClassic (h : MultiGen b p l G full) (hh : MultiGen b p k H full)
    (ha : Quant b m (198/100) (sdiag a) A full)
    (ja : ∀ i, HighJet b 1 0 m 2 (a i)) :
    Quant b m (98/100) (sdiag fun i => hamInter (p i) (l i) (k i) (a i))
      (interFlux G H A) full :=
  (interLoss h hh ha fun i => (ja i).weylLoose).improve (.sdiag fun i =>
    (((h.jp i).of_le (k' := 2) (by decide)).hamInter_of_le
      ((h.jl i).cong_order (sub_self _).symm) ((hh.jl i).cong_order (sub_self _).symm)
      (ja i) (s := 1) (by decide)).highBd.cong_order (by rarith))

private lemma multiShift (h : MultiGen b p l G full) (s : ℝ) :
    MultiGen b p (fun i => sobShift s (p i) (l i)) (liftSob s G) full := by
  refine ⟨h.jp, fun i => (h.jp i).sobShift_high (h.jl i) (by decide) s, ?_⟩
  have hm := interClassic h h (((Quant.weightRad_diag s).gain _).asFull full)
    (fun _ => (highJet_freqRad s).smul_one)
  have hq := h.quant.add_diag
    ((hm.comp_diag (((Quant.weightRad_diag (-s)).gain _).asFull full)).weaken)
  simp only [liftSob_eq]
  exact hq.congrHigh_diag fun _ _ hz => (freq_ne_high hz).mono fun hz => hamInter_shift _ _ _ hz

lemma multiGenAPI : MultiGenAPI where
  principal h := (h.quant.gain 1).congr_diag fun i => by
    simp only [genSym, add_sub_cancel_left, sub_self]
    exact (h.jl i).highBd
  mono h _ hb := ⟨fun i => (h.jp i).high_mono_budget hb, fun i => (h.jl i).high_mono_budget hb,
    h.quant.mono hb⟩
  neg h := ⟨fun i => (h.jp i).neg, fun i => (h.jl i).neg, by
    simp only [Pi.neg_apply, genSym_neg]
    exact h.quant.neg_diag⟩
  dual h := ⟨h.jp, fun i => (h.jl i).conjTranspose.neg,
    h.quant.adj_diag.neg_diag.congrHigh_diag fun _ _ _ => .of_forall (genSym_dual ..).symm⟩
  shift := multiShift
  inter h hh := interClassic h hh
  inter_loss h hh := interLoss h hh

end

/-! ## Single via one diagonal block -/

lemma liftSob_bdiag {P I J : Type} (s : ℝ) (G : P → FOp n I J) :
    liftSob s (bdiag G) = bdiag (fun i => liftSob s (G i)) := rfl

lemma interFlux_bdiag {P I J : Type} (G : P → FOp n I I) (H : P → FOp n J J)
    (A : P → FOp n I J) :
    interFlux (bdiag G) (bdiag H) (bdiag A) =
      bdiag (fun i => interFlux (G i) (H i) (A i)) := rfl

variable [QuantAPI]

omit [DecidableEq I] [DecidableEq J] in
lemma Quant.from_diag {m g : ℝ} {a : Hy (P → MSym n I J)} {A : Hy (P → FOp n I J)}
    (h : Quant b m g (sdiag a) (Micro.bdiag A) full) (i : P) :
    Quant b m g (a i) (A i) full := by
  simpa only [sentry_sdiag, bentry_bdiag] using h.bentry i i

lemma MultiGen.from_diag {p : Hy (P → PS n → ℝ)} {l : Hy (P → MSym n I I)}
    {G : Hy (P → FOp n I I)} (h : MultiGen b p l (bdiag G) full) (i : P) :
    SingleGen b (p i) (l i) (G i) full :=
  ⟨h.jp i, h.jl i, h.quant.from_diag i⟩

lemma SingleGen.asMulti {p : Hy (PS n → ℝ)} {l : Hy (MSym n I I)} {G : Hy (FOp n I I)}
    (h : SingleGen b p l G full) :
    MultiGen b (fun _ : Unit => p) (fun _ => l) (bdiag fun _ => G) full :=
  MultiGen.diag fun _ => h

lemma singleGenAPI : SingleGenAPI where
  principal h := (multiGenAPI.principal h.asMulti).from_diag ()
  mono h _ hb := (multiGenAPI.mono h.asMulti hb).from_diag ()
  neg h := ⟨h.jp.neg, h.jl.neg, by simp only [genSym_neg]; exact h.quant.neg⟩
  dual h := ⟨h.jp, h.jl.conjTranspose.neg,
    h.quant.adj.neg.congrHigh fun _ _ => .of_forall (genSym_dual ..).symm⟩
  shift h s := by
    have hs := multiGenAPI.shift h.asMulti s
    simp only [liftSob_bdiag] at hs
    exact hs.from_diag ()
  inter h hh _ ha ja := by
    have hs := multiGenAPI.inter h.asMulti hh.asMulti (Quant.bdiag fun _ => ha) (fun _ => ja)
    simp only [interFlux_bdiag] at hs
    exact hs.from_diag ()
  inter_loss h hh _ ha ja := by
    have hs := multiGenAPI.inter_loss h.asMulti hh.asMulti (Quant.bdiag fun _ => ha) (fun _ => ja)
    simp only [interFlux_bdiag] at hs
    exact hs.from_diag ()

end

/-! ## Skew energy and assembly of Eg -/

section

variable {n : ℕ} {I : Type}

private lemma pair_skew {v w : Wt I} {T : Op I I} {c : ℝ} {x : Arr I}
    (h : Maps v w⁻¹ T) (hs : Bd w w⁻¹ (T + adj T) c)
    (hv : Fits v x) (hw : Fits w x) :
    |(pair x (T x)).re| ≤ c * (wpair w x x).re := by
  have he := (Complex.abs_re_le_norm _).trans (hw.self.pair_le' (hs.ap hw.self))
  rw [LinearMap.add_apply, pair_add_right, h.pair_adj hv (by rwa [inv_inv]),
    ← conj_pair x (T x), Complex.add_re, Complex.conj_re, ← two_mul,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  rw [hw.wpair_self, Complex.ofReal_re, sq, mul_left_comm]
  exact (le_mul_of_one_le_left (abs_nonneg _) one_le_two).trans he

variable {b : Budget} {full : Bool}

lemma skewGen_from_symbol [QuantAPI] [Fintype I]
    {a : Hy (MSym n I I)} {G : Hy (FOp n I I)}
    (h : Quant b 1 1 a G full) (ja : HighJet b 1 0 1 2 a)
    (hs : ∀ z : Hy (PS n), 1 ≺[b] brk z.2 → Ev ((a z)ᴴ = -a z)) :
    SkewGen b G := by
  classical
  refine ⟨h.ord, fun s => ?_⟩
  let T : Hy (FOp n I I) := weightOp (vsob (s+s)) ∘ₗ G
  have q := ((Quant.weight (s+s)).asFull full).comp₁ h
    ((SymOn.brk_power le_rfl _).smul_one) ja

  have q' : Quant b (s+s+1) 1 0 (T + adj T) full :=
    (q.add q.adj).congrHigh fun z hz => (hs z hz).mono fun e => by
      simp [e]
  obtain ⟨c, hc, hc'⟩ := q'.ordZero (-s)
  obtain ⟨d, _, hd⟩ := q.ord (-s)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hc', hd] with i hc' hd
  rw [show -s + (s+s+1-1) = s by rarith, vsob_neg] at hc'
  rw [show -s + (s+s+1) = s+1 by rarith, vsob_neg] at hd
  refine ⟨hc'.nonneg, fun u hu => ?_⟩
  rw [wpair_eq, ← pair_weightOp, ← vsob_add]
  exact pair_skew hd.maps hc' hu (hu.vmono (by rarith))

lemma egBaseAPI [QuantAPI] : EgBaseAPI where
  skewGen_of_quant := skewGen_from_symbol
  skewGen_of_osc h jp := skewGen_from_symbol h (jp.oscSym.of_le (by decide))
    (fun _ _ => .of_forall (oscSym_skew ..))
  skewGen_of_multi h jp := skewGen_from_symbol h
    (.sdiag fun i => (jp i).oscSym.of_le (by decide))
    (fun _ _ => .of_forall (by
      simp only [mdiag_star, oscSym_skew, sdiag_apply]
      exact mdiag_neg _))

theorem egAPI [QuantAPI] : EgAPI := ⟨egBaseAPI, singleGenAPI, multiGenAPI⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.egAPI

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
