module

public import OAI.NumberTheory.Langlands.FiniteRS.Measure
public import OAI.NumberTheory.Langlands.FiniteRS.Continuation
public import OAI.NumberTheory.Langlands.FiniteRS.PivotSupport
public import OAI.NumberTheory.Langlands.FiniteRS.SB
import OAI.NumberTheory.Langlands.FiniteRS.PrimalSeries
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-! # Continuation of primal integrals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open _root_.MeasureTheory Filter BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}

structure Tests (ψ : AddCharacter K) (π : SmRep (MGL (m+d) K)) (τ : SmRep (MGL m K))
    (W : MGL (m+d) K → ℂ) (W' : MGL m K → ℂ) (Φ : (Fin m → K) → ℂ) : Prop where
  hw : W ∈ Whittaker ψ π
  hw' : W' ∈ Whittaker ψ⁻¹ τ
  sb : IsLocalSB Φ


abbrev R {G : Type*} [Mul G] (f : G → ℂ) (g x : G) : ℂ := f (x * g)

variable {ψ : AddCharacter K} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

omit [LocalFld K] [IsUltrametricDist K] in
lemma Tests.right (t : Tests ψ π τ W W' Φ) (g : MGL m K) :
    Tests ψ π τ (R W (ul d g)) (R W' g) (vecT Φ g) :=
  ⟨Whittaker_right t.hw _, Whittaker_right t.hw' _, sb_vecT t.sb _⟩

lemma nu_unip (s : ℂ) {u} (hu : u ∈ unip m K) : nu s u = 1 := by
  rw [nu_dg, dg_unip hu, zpow_zero]

lemma nu_maxK (s : ℂ) {u} (hu : u ∈ maxK m K) : nu s u = 1 := by
  rw [nu_dg, dg_maxK hu, zpow_zero]

lemma Tests.primal_inv (t : Tests ψ π τ W W' Φ) (s : ℂ) : LeftInv (primal W W' Φ s) := by
  intro u hu g
  unfold primal
  rw [lastRow_mul_of_mem_unip hu, map_mul (nu _), nu_unip _ hu, one_mul]
  congr 2
  exact (wh_ul (Whittaker_isWhittaker t.hw)).mul_inv
    (Whittaker_isWhittaker t.hw') ⟨u,hu⟩ g

omit [IsUltrametricDist K] in
lemma primal_mul (s : ℂ) (x g : MGL m K) :
    primal W W' Φ s (x * g) =
      primal (R W (ul d g)) (R W' g) (vecT Φ g) s x * nu (s-d/2) g := by
  simp only [primal, R, vecT, map_mul, lastRow_mul, ul, ← mul_assoc]


lemma Tests.primal_right_lc (t : Tests ψ π τ W W' Φ) :
    IsLocallyConstant (fun g s x => primal W W' Φ s (x * g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  have h : IsLocallyConstant (fun g => R W (ul d g)) :=
    (Whittaker_right_lc t.hw).comp_continuous continuous_ul
  have h' : IsLocallyConstant (R W') := Whittaker_right_lc t.hw'
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp h g,
    (IsLocallyConstant.iff_eventually_eq _).mp h' g,
    (IsLocallyConstant.iff_eventually_eq _).mp (lc_vecT t.sb) g,
    (IsLocallyConstant.iff_eventually_eq _).mp lc_dg g] with x hx hx' hx'' hd
  funext s y
  rw [primal_mul, primal_mul, hx, hx', hx'', nu_dg, nu_dg _ g, hd]

lemma Tests.primal_lc (t : Tests ψ π τ W W' Φ) (s : ℂ) : IsLocallyConstant (primal W W' Φ s) := by
  simpa [Function.comp_def] using t.primal_right_lc.comp (fun f => f s 1)


private abbrev diagTerm (l : Fin m → ℤ) (f : MGL m K → ℂ) : ℂ :=
  let a := fun i => uniformizer K ^ l i
  (borelDelta a : ℂ)⁻¹ * f (diag a)

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

/-- Input: Iwasawa integration. -/
class SumTheory : Prop where
  integrate {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] {m} {μ : Measure (MGL m K)} (hm : IsMeasure μ) :
    ∃ (dk : Measure (maxK m K)) (C : ℂ), IsFiniteMeasure dk ∧
      ∀ (f : MGL m K → ℂ), Continuous f → LeftInv f → IsLocallyConstant (R f) →
      ∀ (S : maxK m K → ℂ),
        (∀ k, HasSum (fun l : Fin m → ℤ =>
          let a := fun i => uniformizer K ^ l i
          (borelDelta a : ℂ)⁻¹ * f (diag a * k.val)) (S k)) →
        Integrable f μ ∧ ∫ g, f g ∂μ = C * ∫ k, S k ∂dk


local notation "q" => resCard K

lemma primal_continue [SumTheory] (hm : IsMeasure μ)
    {k : ℕ} {b c : ℝ} (hψ : ψ ≠ 1) (hb : Growth π k b) (hc : Growth τ m c) :
    ∃ L : ℝ, ∀ ⦃W W' Φ⦄, Tests ψ π τ W W' Φ →
      (m ≤ k ∨ (m ≤ k+1 ∧ Φ 0 = 0)) →
      primalZ μ W W' Φ ∈ rational q ∧
      (∀ s : ℂ, s.re ≤ L → primalZ μ W W' Φ ∈ Mer.Reg s) ∧
      ∀ s : ℂ, b + c < s.re → Value μ (primal W W' Φ) (primalZ μ W W' Φ) s := by
  obtain ⟨dk,C,_,hi⟩ := SumTheory.integrate hm
  obtain ⟨L,hL⟩ := primal_series hψ hb hc
  refine ⟨L, fun W W' Φ t hk => ?_⟩
  let f := primal W W' Φ
  have cw (k : maxK m K) :
      ∃ z ∈ rational q, (∀ s : ℂ, s.re ≤ L → z ∈ Mer.Reg s) ∧
      ∀ s : ℂ, b+c < s.re → z ∈ Mer.Reg s ∧
        HasSum (fun l => diagTerm l (R (f s) k)) (z s) := by
    have e := t.right k.val
    obtain ⟨z,hz,hr,hs⟩ := hL _ e.hw _ e.hw' _ e.sb (by simpa [vecT] using hk)
    refine ⟨z,hz,hr,fun s h => ⟨(hs s h).1, ?_⟩⟩
    exact (hs s h).2.congr_fun fun l => by
      simp only [diagTerm, R, f, primal_mul, nu_maxK _ k.property, mul_one]

  choose Z hz hr hv using cw
  let S (k : maxK m K) (s : ℂ) := ∑' l, diagTerm l (R (f s) k)
  have E (k : maxK m K) (s : ℂ) (hs : b+c < s.re) : Z k s = S k s :=
    (hv k s hs).2.tsum_eq.symm
  have hS : IsLocallyConstant S :=
    (t.primal_right_lc.comp_continuous continuous_subtype_val).comp
      (fun F s => ∑' l, diagTerm l (F s))
  obtain ⟨w,hw,wr,wv⟩ := continue_lc q dk S hS isCompact_univ
    (fun x hx => (hx trivial).elim) (fun s => s.re ≤ L) (fun s => b+c < s.re)
    (fun k => ⟨Z k,hz k,hr k,fun s h => ⟨(hv k s h).1,E k s h⟩⟩)
  have val (s : ℂ) (hs : b+c < s.re) : Value μ f (Mer.const C * w) s := by
    have h := hi (f s) (t.primal_lc s).continuous (t.primal_inv s)
      (t.primal_right_lc.comp (fun F => F s)) (fun k => S k s)
      (fun k => (E k s hs) ▸ (hv k s hs).2)
    refine ⟨h.1, mul_mem (Mer.const_mem_Reg _ _) (wv s hs).1, ?_⟩
    rw [Mer.const_mul_apply, h.2, (wv s hs).2]
  rw [primalZ, cont_eq right_neBot ((eventually_right (b+c)).mono val)]
  exact ⟨mul_mem (const_mem_rational q _) hw, fun s hs => mul_mem
    (Mer.const_mem_Reg _ _) (wr s hs), val⟩

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-! # Continuation of dual integrals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Filter BZ MGL
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}
variable {ψ : AddCharacter K} {π : SmRep (MGL (m+d) K)} {τ : SmRep (MGL m K)}
  {W : MGL (m+d) K → ℂ} {W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

local notation "Mat" => Matrix (Fin m) (Fin d) K
local notation "q" => resCard K


lemma nu_flip (s : ℂ) (g : MGL m K) : nu s (flip g) = nu (-s) g := by
  rw [nu_neg, nu_dg, dg_flip, zpow_neg, nu_dg]

lemma dual_flip (s : ℂ) (g : MGL m K) (A : Mat) :
    dual W W' Φ s (flip g,A) = flipW W A (ul d g) * RS.tilde W' g *
      Φ (columnTest (flip g) A) * nu (1-s-d/2) g := by
  rw [dual, flipW_ul, show (1-s-d/2 : ℂ) = -(s-1+d/2) by ring, ← nu_flip]; rfl

lemma Tests.dual_lc (t : Tests ψ π τ W W' Φ) (s : ℂ) : IsLocallyConstant (dual W W' Φ s) :=
  ((((Whittaker_locallyConstant t.hw).comp_continuous continuous_pivot).mul
    ((Whittaker_locallyConstant t.hw').comp_continuous continuous_fst)).mul
    (t.sb.lc.comp_continuous continuous_columnTest)).mul
    ((lc_nu _).comp_continuous continuous_fst)


lemma Tests.dual_slice_lc (t : Tests ψ π τ W W' Φ) :
    IsLocallyConstant (fun A s g => dual W W' Φ s (g,A)) := by
  have h : IsLocallyConstant (fun A : Mat => Φ (-(A *ᵥ fstVec d K))) :=
    t.sb.lc.comp_continuous (continuous_id.matrix_mulVec continuous_const).neg
  rw [IsLocallyConstant.iff_eventually_eq] at h ⊢
  intro A
  filter_upwards [h A, (IsLocallyConstant.iff_eventually_eq _).mp (flipW_lc t.hw) A]
    with B e eq
  funext s g
  rw [← flip_flip g, dual_flip, dual_flip, eq]
  by_cases hd : d = 0
  · subst d; rw [columnTest_flip, columnTest_flip]
  · rw [columnTest_d _ _ (by omega), columnTest_d _ _ (by omega), e]

lemma Tests.dual_support (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) :
    ∃ S, IsCompact S ∧ ∀ A ∉ S, ∀ s g, dual W W' Φ s (g,A) = 0 := by
  obtain ⟨C,hC⟩ := sb_bound t.sb
  obtain ⟨S,hS,hs⟩ := pivot_support hψ t.hw C
  refine ⟨S,hS,fun A ha s g => ?_⟩
  by_contra hn
  simp only [dual, mul_ne_zero_iff] at hn
  exact ha (hs g A hn.1.1.1 (hC _ hn.1.2))


lemma Tests.dual_primal (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) (A : Mat) :
    ∃ F, Tests ψ⁻¹ (π.pull GK.theta) (τ.pull GK.theta) (flipW W A) (RS.tilde W') F ∧
      ∀ s g, dual W W' Φ s (g,A) = primal (flipW W A) (RS.tilde W') F (1-s) (flip g) := by
  have hf := flipW_mem t.hw A
  have hf' := tilde_mem_pull t.hw'
  by_cases hd : d = 0
  · subst d
    refine ⟨Φ, ⟨hf,hf',t.sb⟩, fun s g => ?_⟩
    rw [← flip_flip g, dual_flip, columnTest_flip, primal, flip_flip (flip g)]
  replace hd : 0 < d := by omega
  obtain ⟨C,hC⟩ := ul_row_bound (inv_ne_one.mpr hψ) hf hd
  obtain ⟨F,hF,h⟩ := sb_one m K C
  refine ⟨_, ⟨hf,hf',hF.smul_ultra (Φ (-(A *ᵥ fstVec d K)))⟩, fun s g => ?_⟩
  rw [← flip_flip g, dual_flip, columnTest_d _ _ hd, primal, flip_flip (flip g), Pi.smul_apply,
    smul_eq_mul, ← show ul d (flip g) = embedUL (Nat.le_add_right _ _) (flip g) from rfl]
  by_cases hy : flipW W A (ul d (flip g)) = 0
  · simp [hy]
  · rw [h _ (hC _ hy), mul_one]


lemma Tests.dual_inv (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) (s : ℂ) (A : Mat) :
    LeftInv (fun g => dual W W' Φ s (g,A)) := by
  obtain ⟨F,h,e⟩ := t.dual_primal hψ A
  intro u hu g
  dsimp only
  rw [e,e,flip_mul]
  exact h.primal_inv _ ((diagram_mem_unip _).mpr hu) _

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}
  [SumTheory] {b c : ℝ}

private lemma slice (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) (hm : IsMeasure μ)
    (hb : Growth (π.pull GK.theta) m b) (hc : Growth (τ.pull GK.theta) m c) (A : Mat) :
    ∃ z ∈ rational q, ∀ s : ℂ, b+c < (1-s).re →
      Value μ (fun s g => dual W W' Φ s (g,A)) z s := by
  obtain ⟨F,h,e⟩ := t.dual_primal hψ A
  obtain ⟨_,hv⟩ := primal_continue hm (inv_ne_one.mpr hψ) hb hc
  obtain ⟨hr,_,val⟩ := hv h (.inl le_rfl)
  refine ⟨_, reflect_mem_rational 1 hr, fun s hs => ?_⟩
  simp_rw [e]
  have v := val _ hs
  have i := hm.inv (h.primal_lc (1-s)).continuous.measurable (h.primal_inv _)
  exact ⟨i.integrable_iff.mpr v.integrable, (Mer.reflect_mem_Reg ..).mpr v.reg,
    ((Mer.reflect_apply ..).trans v.eq).trans i.integral_eq.symm⟩


lemma dual_continue (t : Tests ψ π τ W W' Φ) (hψ : ψ ≠ 1) (hm : IsMeasure μ)
    (hb : Growth (π.pull GK.theta) m b) (hc : Growth (τ.pull GK.theta) m c) :
    dualZ ψ μ W W' Φ ∈ rational q ∧ ∀ s : ℂ, b+c < (1-s).re →
      Value (dualMeasure ψ μ d) (dual W W' Φ) (dualZ ψ μ W W' Φ) s := by
  obtain ⟨S,hS,hs⟩ := t.dual_support hψ
  let := hm.sigmaFinite
  let ν : Measure Mat := matMeasure _ _ ψ.haar
  let F (A : Mat) (s : ℂ) := ∫ g, dual W W' Φ s (g,A) ∂μ
  choose z hz hv using slice t hψ hm hb hc
  obtain ⟨w,hw,_,wv⟩ := continue_lc q ν F
    (t.dual_slice_lc.comp (fun f s => ∫ g, f s g ∂μ)) hS
    (fun A ha s => by simp [F, hs A ha]) (fun _ => False) (fun s => b+c < (1-s).re)
    (fun A => ⟨z A,hz A,fun _ => False.elim,fun s h => ⟨(hv A s h).reg,(hv A s h).eq⟩⟩)
  have val (s : ℂ) (h : b+c < (1-s).re) : Value (μ.prod ν) (dual W W' Φ) w s := by
    have i : Integrable (dual W W' Φ s) (μ.prod ν) := integrable_prod_lc_right
      (t.dual_lc s).continuous.measurable (t.dual_slice_lc.comp (fun f => f s)) hS
      (fun A ha => hs A ha s) (fun A => (hv A s h).integrable)

    exact ⟨i, (wv s h).1, (wv s h).2.trans (integral_prod_symm _ i).symm⟩
  have : dualZ ψ μ W W' Φ = w := cont_eq left_neBot
    (((left_reflect 1).eventually (eventually_right (b+c))).mono val)
  rw [this]
  exact ⟨hw,val⟩

end OAI.NumberTheory.Langlands.FiniteRS
