module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Semict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.FiniteBlocks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter MeasureTheory BSD.P3.Vol BSD.P3.Potential
open scoped ENNReal Topology

universe u

variable {P : Probe.{u}} [P.Saturated]
variable {X : Ban ℂ P}

section

open ArcCat

private lemma column_fact {A : ArcCat ⊤ P} {f : A ⟶ A} (hf : Column f)
    {a : A.base ⟶ A.base} (ha : Nuclear a) :
    NColumn ((ArcCat.const ⊤).map a ≫ f) := by
  apply nColumn_of
  · intro D h
    refine ⟨_,ha.comp (hf.col D h),?_⟩
    rw [Germ.Impl.seq_pre, hf.seq_col, CategoryTheory.Functor.map_comp, expands_const]
  · intro D h z hz
    simpa using! ((hf.hasSum_eval D h hz.le).pre a)

private lemma monomial {a : X ⟶ X} (ha : Nuclear a) (n : ℕ) :
    ∃ b : (ArcCat.of X : ArcCat ⊤ P) ⟶ ArcCat.of X,
      NColumn b ∧ ∀ z : ℂ, (PV.atPt z).map b = z^n • a := by
  -- Factor out the nuclear coefficient on the source side;
  -- scalar monomials times identity are columns.
  let u : Entire.of X ⟶ Entire.of X := ⟨_, Germ.Impl.entire_mono n X⟩
  refine ⟨_, column_fact (column_ofEntire ⊤ u) ha, fun z => ?_⟩
  have hu : (Entire.eval z).map u = z^n • 𝟙 X := by
    rw [Entire.eval_map]
    simp [u, Formal.eval, Formal.monomial_apply, smul_ite]
  unfold PV.atPt
  rw [CategoryTheory.Functor.map_comp, eval_const, eval_ofEntire, hu,
    Linear.comp_smul]
  exact congrArg (z^n • ·) (Category.comp_id a)

private lemma quadratic {a b c : X ⟶ X}
    (ha : Nuclear a) (hb : Nuclear b) (hc : Nuclear c) :
    Subharmonic fun z : ℂ => D (𝟙 _ + (a + z • b + z^2 • c)) := by
  obtain ⟨p,hp,ep⟩ := monomial ha 0
  obtain ⟨q,hq,eq⟩ := monomial hb 1
  obtain ⟨r,hr,er⟩ := monomial hc 2
  simpa only [Functor.map_add, ep, eq, er, pow_zero, one_smul, pow_one] using!
    Jensen.JImpl.Local.global_add _ ((hp.add hq).add hr)

end

lemma subharmonic_line {f b : X ⟶ X} (hf : Pivot f) (hb : Nuclear b) :
    Subharmonic fun z : ℂ => D (f + z • b) := by
  simpa [← add_assoc] using quadratic hf.nuclear hb Nuclear.zero

private lemma tends_smul {a : X ⟶ X} (ha : Nuclear a) :
    Tendsto (fun z : ℂ => omegaCost (z • a) 0) (𝓝 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)
  obtain ⟨t,ht⟩ := (ENNReal.tendsto_nhds_zero.mp ha.tendsto_omegaCost ε hε).exists
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos t)] with z hz
  have hz' : ‖z‖ ≤ Real.exp t := (mem_ball_zero_iff.mp hz).le
  refine le_trans (dyadicSum_mono (fun x _ => ocost_smul _ _ ?_)) ht
  calc
    _ ≤ Real.exp t * Real.exp (-(t + Real.log x)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

private lemma tends_add {ι : Type*} {l : Filter ι} {f g : ι → (X ⟶ X)}
    (hf : Tendsto (fun i => omegaCost (f i) 0) l (𝓝 0))
    (hg : Tendsto (fun i => omegaCost (g i) 0) l (𝓝 0)) :
    Tendsto (fun i => omegaCost (f i + g i) 0) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => zero_le) (fun _ => omegaCost_add ..)
  simpa using ENNReal.Tendsto.const_mul (a := 2) (hf.add hg) (Or.inr (by simp))

/-- Plurisubharmonicity on finite-dimensional complex affine spaces of pivots,
in coordinates (upper semicontinuous, subharmonic on each line; −∞ allowed). -/
theorem D_affine {f : X ⟶ X} (hf : Pivot f) {ι : Type*} [Fintype ι]
    {a : ι → (X ⟶ X)} (ha : ∀ i, Nuclear (a i)) :
    let d := fun x : ι → ℂ => D (f + ∑ i, x i • a i)
    (∀ x : ι → ℂ, Pivot (f + ∑ i, x i • a i)) ∧
    UpperSemicontinuous d ∧ ∀ p q : ι → ℂ, Subharmonic (fun z : ℂ => d (p + z • q)) := by
  classical
  have hn (x : ι → ℂ) : Nuclear (∑ i, x i • a i) := Nuclear.sum (fun i _ => (ha i).smul _)
  have hp (x : ι → ℂ) : Pivot (f + ∑ i, x i • a i) := by
    rw [Pivot, add_sub_right_comm]
    exact hf.nuclear.add (hn x)
  dsimp only
  refine ⟨hp,?_,?_⟩
  · intro p b hb
    have h (s : Finset ι) :
        Tendsto (fun x : ι → ℂ => omegaCost (∑ i ∈ s, (x i - p i) • a i) 0) (𝓝 p) (𝓝 0) := by
      induction s using Finset.induction with
      | empty => simp [omegaCost, dyadicSum]
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        refine tends_add ((tends_smul (ha i)).comp ?_) ih
        simpa using (((continuous_apply i).tendsto p).sub_const (p i))
    refine D_usc_omega (hp p) (.of_forall hp) ?_ hb
    simpa [sub_smul, Finset.sum_sub_distrib] using h Finset.univ
  · intro p q
    simpa [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, add_assoc] using
      subharmonic_line (hp p) (hn q)

private lemma deform {a b : X ⟶ X} (ha : Nuclear a) (hb : Nuclear b) (w : ℂ) :
    D ((𝟙 _ + w • a) ≫ (𝟙 _ + w • b)) = D (𝟙 _ + w • a) + D (𝟙 _ + w • b) := by
  have h : Subharmonic fun z : ℂ => D ((𝟙 _ + z • a) ≫ (𝟙 _ + z • b)) := by
    convert quadratic Nuclear.zero (ha.add hb) (ha.comp b) using 1
    funext z
    congr 1
    simp [Preadditive.comp_add, Preadditive.add_comp, smul_add, Linear.comp_smul,
      Linear.smul_comp, sq, mul_smul, add_assoc]
  have h₁ := subharmonic_line Pivot.id ha
  have h₂ := subharmonic_line Pivot.id hb
  -- Approximate limits work also at −∞.
  refine tendsto_nhds_unique ((h.tendsto_ap w).congr' ?_) ((h₁.add h₂).tendsto_ap w)
  refine ap_le_ae w ?_
  filter_upwards [h₁.ae_ne_bot ⟨0, by simp⟩, h₂.ae_ne_bot ⟨0, by simp⟩] with z hza hzb
  have := (D_ne_bot_iff _).mp hza
  have := (D_ne_bot_iff _).mp hzb
  exact D_comp ((pivot_id_add _).mpr (ha.smul z)) ((pivot_id_add _).mpr (hb.smul z))

private lemma D_comp_complex {f g : X ⟶ X} (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g := by
  simpa using deform hf.nuclear hg.nuclear 1

variable {𝕜 : Type} [RCLike 𝕜] {A : Ban 𝕜 P} {f g : A ⟶ A}

private lemma pivot_real : Pivot f.real ↔ Pivot f := by
  unfold Pivot Nuclear
  change (∃ q, ∀ s : ℝ, 0 ≤ s → ocost (f - 𝟙 A).real (-s) ≤ _) ↔ _
  simp only [Ban.ocost_real]

private lemma pivot_complex {Y : Ban ℝ P} {u : Y ⟶ Y} (hu : Pivot u) :
    Pivot u.complex :=
  pivot_real.mp ((hu.prodMap hu).conjugate Y.complexIso.symm)

private lemma regular_real_complex (u : A ⟶ A) :
    D u.real.complex ≠ ⊥ ↔ D u ≠ ⊥ := by
  rw [D_ne_bot_iff, Ban.isIso_complex_iff, ← D_ne_bot_iff, D_real]

/-- Composition law, also with singular pivots. -/
theorem D_comp_any (hf : Pivot f) (hg : Pivot g) :
    D (f ≫ g) = D f + D g := by
  have h : D (f ≫ g) ≠ ⊥ ↔ D f + D g ≠ ⊥ := by
    rw [← regular_real_complex, Ban.comp_real, Ban.comp_complex,
      D_comp_complex (pivot_complex (pivot_real.mpr hf)) (pivot_complex (pivot_real.mpr hg)),
      EReal.add_ne_bot_iff, regular_real_complex, regular_real_complex, EReal.add_ne_bot_iff]
  by_cases hb : D f + D g = ⊥
  · rw [hb, (not_iff_not.mp h).mpr hb]
  · obtain ⟨hf',hg'⟩ := EReal.add_ne_bot_iff.mp hb
    have := (D_ne_bot_iff _).mp hf'
    have := (D_ne_bot_iff _).mp hg'
    exact D_comp hf hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
