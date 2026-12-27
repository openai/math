module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Parts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Sum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wavelet

/-!
# Assembling prices on sum lanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.P5.Windows

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

variable [Linear ℂ C] [CostLinear ℂ C]

namespace Atlas

variable {I : Type*}
  {J L : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (L i)]
  {X : ∀ i, J i → EntCat C} {Y : ∀ i, L i → EntCat C}

abbrev Page (J L : I → Type) := Σ i, J i × L i

abbrev part (W : ∀ i, (DCat.sum (X i)).obj ⟶ (DCat.sum (Y i)).obj)
    (p : Page J L) :=
  (DCat.sum (X p.1)).ι p.2.1 ≫ W p.1 ≫ (DCat.sum (Y p.1)).π p.2.2

abbrev locate (s : Sample (fun i => (DCat.sum (X i)).obj) (fun i => (DCat.sum (Y i)).obj)) :
    Sample (fun p : Page J L => X p.1 p.2.1) (fun p => Y p.1 p.2.2) :=
  ⟨⟨⟨s.i.i,s.x.1,s.y.1⟩,s.i.z,s.i.l⟩,s.x.2,s.y.2⟩

theorem fee_part (T B : I → ℝ)
    (W : ∀ i, (DCat.sum (X i)).obj ⟶ (DCat.sum (Y i)).obj)
    (s : Sample (fun i => (DCat.sum (X i)).obj) (fun i => (DCat.sum (Y i)).obj)) :
    fee (T ∘ Sigma.fst) (B ∘ Sigma.fst) (part W) (locate s) = fee T B W s := by
  simp only [fee,part,voucher_mat,Mat.smul_apply,Mat.coeff_apply,Mat.center_apply,
    MatSystem.mat_comp, Mat.inj_comp_apply,Mat.comp_proj_apply]
  rfl

end Atlas

open Atlas

theorem Prices.of_sum {I : Type*} {T u K B : I → ℝ}
    {J L : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (L i)]
    {X : ∀ i, J i → EntCat C} {Y : ∀ i, L i → EntCat C}
    {W : ∀ i, (DCat.sum (X i)).obj ⟶ (DCat.sum (Y i)).obj}
    (h : Prices (T ∘ Sigma.fst) (u ∘ Sigma.fst) (K ∘ Sigma.fst) (B ∘ Sigma.fst) (part W)) :
    Prices T u K B W :=
  (ScaledWeight.reindex h locate).congr (fee_part T B W)

theorem Prices.exists_sum {I : Type*} {T u v B : I → ℝ}
    {J L : I → Type} [∀ i, Finite (J i)] [∀ i, Finite (L i)]
    {X : ∀ i, J i → EntCat C} {Y : ∀ i, L i → EntCat C}
    {W : ∀ i, (DCat.sum (X i)).obj ⟶ (DCat.sum (Y i)).obj}
    (h : ∃ K, (∀ p, 1 ≤ K p) ∧ ExpLin (v ∘ Sigma.fst) K ∧
      Prices (T ∘ Sigma.fst) (u ∘ Sigma.fst) K (B ∘ Sigma.fst) (part W)) :
    ∃ K, (∀ i, 1 ≤ K i) ∧ ExpLin v K ∧ Prices T u K B W := by
  obtain ⟨K,one,hK,p⟩ := h
  obtain ⟨c,hc,g⟩ := hK.bound
  refine ⟨fun i => Real.exp (c * (1 + |v i|)), fun i => Real.one_le_exp (by positivity),
    (((Lin.const _ _).add (Lin.refl _).abs).const_mul _).exp, ?_⟩
  exact .of_sum (p.widen (fun q => zero_lt_one.trans_le (one q))
    (fun q => (le_abs_self _).trans (g q)))

/-! ### Prices from a wavelet -/

variable [Linear ℝ C] [CostLinear ℝ C]
variable {I : Type*} {T u v B : I → ℝ} {X Y : I → EntCat C}
  {W : ∀ i, X i ⟶ Y i}

theorem menu_charge
    (h : Wavelet u v (fun i => 0.08 * T i) (fun i => 2 * T i) 1 (fun i => (W i).mat))
    {g : OrderForm I → ℝ}
    (hg : WaveView (fun q => u q.i) (fun q => v q.i) (OrderForm.size u) g OrderForm.z)
    (hT : ∀ i, 0 ≤ T i) (hB : ∀ i, 2 * T i + 1 ≤ B i) :
    ∃ l, CruiseG (fun q => v q.i) (fun q => 0.08 * T q.i) (fun q => 2 * T q.i) g l ∧
      PWt (OrderForm.size u) l (fun q => slopeHeight q.z / g q) (menu T B W) := by
  have le (q : OrderForm I) : max |0.08 * T q.i| |2 * T q.i| + 1 ≤ B q.i := by
    rw [← max_add_add_right,max_le_iff]
    have t := hT q.i
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact ⟨by linarith [hB q.i], hB q.i⟩
  obtain ⟨l,c,p⟩ := (h.reindex OrderForm.i).coeff hg le OrderForm.l
  refine ⟨l,c, voucher_paid p (fun q => ?_) (fun q => ?_)⟩
  · linarith [hB q.i, hT q.i]
  · rw [wavePrice,one_mul,add_comm (typeShift ..)]
    exact le_rfl

theorem Prices.of_wavelet
    (h : Wavelet u v (fun i => 0.08 * T i) (fun i => 2 * T i) 1 (fun i => (W i).mat))
    (hv : Poly u v)
    (hy : ∀ i, (Y i).seq.toShape.Nonneg)
    (hT : ∀ i, 0 ≤ T i) (hB : ∀ i, 2 * T i + 1 ≤ B i) :
    ∃ K, (∀ i, 1 ≤ K i) ∧ ExpLin v K ∧ Prices T u K B W := by
  have hm : Moderate (OrderForm.size u) (fun q => slopeHeight q.z) :=
    (Poly.refl _).of_le' (fun q => by
      rw [abs_of_nonneg (ell_nonneg _)]
      exact le_add_of_nonneg_left (abs_nonneg _))
  have hu : Poly (OrderForm.size u) (fun q => u q.i) :=
    (Poly.refl _).of_le' (fun _ => le_add_of_nonneg_right (ell_nonneg _))
  obtain ⟨l,C,P⟩ := menu_charge h (g := fun _ => 1)
    ⟨hu, hu.trans (hv.comp OrderForm.i), fun _ => le_rfl, .const _ _, hm⟩ hT hB
  obtain ⟨m,D,Q⟩ := menu_charge h (g := fun q => slopeHeight q.z)
    ⟨hu, hu.trans (hv.comp OrderForm.i), fun _ => one_le_slopeHeight _, hm, hm⟩ hT hB
  obtain ⟨c,hc,p⟩ := C.budget.bound
  refine ⟨fun i => Real.exp (c * (1 + |v i|)), fun i => Real.one_le_exp (by positivity),
    (((Lin.const _ _).add (Lin.refl _).abs).const_mul _).exp,
    Prices.of_pair (P.of_le fun q => by simp)
      (Q.of_le_add (.const _ 1) fun q => by rw [div_self (slopeHeight_pos _).ne',zero_add])
      (fun q => (C.a q).ge) ?_ hy⟩
  exact fun q => by simpa using (le_abs_self _).trans (p q)

end BSD.P5.Windows

end OAI.NumberTheory.BirchSwinnertonDyer
