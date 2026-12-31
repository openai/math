module

public import OAI.NumberTheory.Langlands.FiniteRS.Classic
import OAI.NumberTheory.Langlands.FiniteRS.Criterion
import OAI.NumberTheory.Langlands.FiniteRS.Crossing

/-! # Bridge between pivot and classic -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory Matrix BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [MeasurableSpace K] [BorelSpace K]
  {m l : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL (m+(l+1)) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+(l+1)) K → ℂ} {W' : MGL m K → ℂ}
  {μ : Measure (MGL m K)} {Φ H : (Fin m → K) → ℂ}


open scoped _root_.Topology

local notation "vol" ψ:max => Measure.pi (fun _ : Fin m => AddCharacter.haar ψ)

def absorb (ψ : AddCharacter K) (W : MGL (m+(l+1)) K → ℂ) (H : (Fin m → K) → ℂ)
    (x : MGL (m+(l+1)) K) :=
  ∫ y, W (x * rad₂ m _ rfl (sweep 0 y)) * H y ∂(vol ψ)

lemma absorb_mem (hw : W ∈ Whittaker ψ π) (h : IsLocalSB H) :
    absorb ψ W H ∈ Whittaker ψ π := by
  let f (y : Fin m → K) := H y • R W (rad₂ m _ rfl (sweep 0 y))
  have lc : IsLocallyConstant f := (h.lc.prodMk ((Whittaker_right_lc hw).comp_continuous
    ((continuous_rad₂ _).comp (continuous_sweep _)))).comp (fun p => p.1 • p.2)
  have c := h.compactSupport
  obtain ⟨ι,_,x,w,_,e⟩ := quadrature lc c c.measurableSet (vol ψ) c.measure_lt_top.ne
  have eq : absorb ψ W H = ∑ i, w i • f (x i) := by
    ext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← e (fun y => f y g) (fun _ _ h => congrFun h g),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · simp [f, absorb, R, mul_comm]
    · intro y hy; simp [f, image_eq_zero_of_notMem_tsupport hy]
  rw [eq]
  exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Whittaker_right hw _)))

lemma absorb_self (hw : W ∈ Whittaker ψ π) :
    ∃ H, IsLocalSB H ∧ absorb ψ W H = W := by
  have t := ((continuous_rad₂ rfl).comp (continuous_sweep
    (0 : Matrix (Fin l) (Fin m) K))).tendsto 0
  rw [Function.comp_apply, sweep_zero, rad₂_zero] at t
  obtain ⟨H,b,h⟩ := bump (vol ψ) (t.eventually ((Whittaker_right_lc hw).eventually_eq 1))
  refine ⟨H, .inl ⟨b.lc,b.compact⟩, ?_⟩
  ext g
  calc
    _ = ∫ y, W g * H y ∂(vol ψ) := by
      unfold absorb
      apply integral_congr_ae
      filter_upwards with y
      by_cases e : H y = 0
      · simp [e]
      · simpa using congrArg (· * H y) (congrFun (h y e) g)
    _ = _ := by rw [integral_const_mul, b.integral, mul_one]

variable [Fourier K]

omit [IsUltrametricDist K] in
lemma absorb_ul (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (g : MGL m K) :
    absorb ψ W H (ul _ g) = W (ul _ g) * ψ⁻¹.fourierVec H (lastRow g) := by
  rw [AddCharacter.fourierVec, AddCharacter.fourierVecWith, Fourier.haar_inv hψ,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hz : m = 0
  · subst m
    rw [Subsingleton.elim (sweep _ y) 0]
    simp [rad₂_zero, dotProduct]
  rw [wh_ul_rad (by omega) (by omega) (Whittaker_isWhittaker hw)]
  have e : (fun i => sweep (l:=l) 0 y i 0) = -y :=
    (funext (mulVec_fstVec K _ (0 : Fin (l+1)) rfl)).symm.trans (sweep_fst ..)
  simp [vecMul, e, dotProduct_comm y]
  ring

lemma wh_row (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (hΦ : IsLocalSB Φ) :
    ∃ V ∈ Whittaker ψ π, ∀ g, V (ul _ g) = W (ul _ g) * Φ (lastRow g) :=
  ⟨_,absorb_mem hw (sb_hat hψ hΦ),fun g => by rw [absorb_ul hψ hw, inversion hψ hΦ]⟩

omit [IsUltrametricDist K] in
lemma front_absorb (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) :
    front (absorb ψ W H) W' = primal W W' (ψ⁻¹.fourierVec H) := by
  ext s g
  rw [front, absorb_ul hψ hw, primal, mul_right_comm _ _ (W' g)]
  push_cast
  rfl

lemma primal_as_front (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (hΦ : IsLocalSB Φ) :
    ∃ V ∈ Whittaker ψ π, primal W W' Φ = front V W' :=
  ⟨_,absorb_mem hw (sb_hat hψ hΦ), by rw [front_absorb hψ hw, inversion hψ hΦ]⟩


variable [Jacobian K]

omit [Fourier K] in
lemma Tests.dual_as_back (t : Tests ψ π τ W W' H)
    (hψ : ψ ≠ 1) (hμ : IsMeasure μ) {z : Mer} {s : ℂ}
    (h : Value (dualMeasure ψ μ (l+1)) (dual W W' H) z s) :
    Value (backMeasure ψ μ l) (back (absorb ψ W H) W') z s := by
  have := hμ.sigmaFinite
  have v : Value ((backMeasure ψ μ l).prod (vol ψ))
      (fun s p => dual W W' H s (flip p.1.1, sweep p.1.2 p.2)) z s :=
    let e := t.dual_equiv hψ hμ s
    let mp := ((MeasurePreserving.id μ).prod (preserving_sweep (m:=m) (l:=l) ψ)).comp
      (measurePreserving_prodAssoc ..)
    let e' := IntegralEquiv.measurePreserving mp e.right
    h.equiv (e.trans e')
  apply v.slice
  rintro ⟨g,X⟩
  rw [back, RS.tilde, absorb, ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [dual, columnTest_d _ _ (by omega), sweep_fst, neg_neg,
    sweep_sep X y, pivot_add, pivot_sweep, nu_flip,
    mul_right_comm _ _ (H y),
    show -(s-1+↑(l+1 : ℕ)/2) = 1-s-(↑l+1)/2 by push_cast; ring]
  rfl

lemma classic_as_pivot (hψ : ψ ≠ 1) (hμ : IsMeasure μ)
    (hw : W ∈ Whittaker ψ π) (hw' : W' ∈ Whittaker ψ⁻¹ τ) :
    ∃ Φ, IsLocalSB Φ ∧ front W W' = primal W W' Φ ∧
      ∀ z s, Value (dualMeasure ψ μ (l+1)) (dual W W' (ψ.fourierVec Φ)) z s →
        Value (backMeasure ψ μ l) (back W W') z s := by
  obtain ⟨H,h,e⟩ := absorb_self hw
  have t : Tests ψ π τ W W' H := ⟨hw,hw',h⟩
  have i := inversion (inv_ne_one.mpr hψ) h
  rw [inv_inv] at i
  refine ⟨_,sb_hat (inv_ne_one.mpr hψ) h,by rw [← front_absorb hψ hw,e],fun z s v => ?_⟩
  rw [i] at v
  rw [← e]
  exact t.dual_as_back hψ hμ v

lemma classicFE_of_pivot (hψ : ψ ≠ 1) (hμ : IsMeasure μ)
    (hw : W ∈ Whittaker ψ π) (hw' : W' ∈ Whittaker ψ⁻¹ τ) {γ : Mer}
    (hfe : ∀ Φ, Tests ψ π τ W W' Φ →
      (∀ᶠ s in rightHalf, Value μ (primal W W' Φ) (primalZ μ W W' Φ) s) ∧
      (∀ᶠ s in leftHalf, Value (dualMeasure ψ μ (l+1)) (dual W W' (ψ.fourierVec Φ))
        (γ * primalZ μ W W' Φ) s) ∧ primalZ μ W W' Φ ∈ rational (resCard K)) :
    ClassicFE ψ μ W W' γ := by
  obtain ⟨Φ,h,e,t⟩ := classic_as_pivot hψ hμ hw hw'
  obtain ⟨a,b,c⟩ := hfe Φ ⟨hw,hw',h⟩
  have f : frontZ μ W W' = primalZ μ W W' Φ := by rw [frontZ,e]; rfl
  constructor
  · rwa [f,e]
  · rw [f]; exact b.mono (t _)
  · rwa [f]
end OAI.NumberTheory.Langlands.FiniteRS
