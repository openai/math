module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Common
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Fixture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.AdeScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank

/-!
# Rational monicity from a rectangle test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Rectangle

open P3.Vol Probe QForm
open _root_.CategoryTheory CategoryTheory Limits
open scoped TensorProduct

variable {P : Probe.{0}} [P.Saturated]

variable {κ ι : Type} [Fintype κ] [Fintype ι]
  {W X U : Lat P} {f : κ → (W ⟶ X)} {w : κ → ℚ} {M : Matrix ι κ ℝ}

open TensorProduct in
private lemma relations {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V]
    (z : κ → V) (a : κ → K) :
    ∑ i, a i ⊗ₜ[ℚ] z i = 0 ↔
    a ∈ Submodule.span K ((fun t : κ → ℚ => fun i => (t i : K)) ''
      ((Fintype.linearCombination ℚ z).ker : Set _)) := by
  classical
  constructor
  · intro h
    let b := Module.Free.chooseBasis ℚ K
    let S := Finset.univ.biUnion (fun i => (b.repr (a i)).support)
    have e : ∑ j ∈ S, b j • (fun i => (b.coord j (a i) : K)) = a := by
      funext i
      have le : (b.repr (a i)).support ⊆ S :=
        fun _ hm => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩
      have e := b.linearCombination_repr (a i)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ le _ (by simp)] at e
      simpa [Rat.smul_def, mul_comm] using e
    rw [← e]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ <| Submodule.subset_span ?_)
    refine ⟨(fun i => b.coord j (a i)), ?_, rfl⟩
    simpa [Fintype.linearCombination_apply] using
      congrArg (fun t => TensorProduct.lid ℚ V ((b.coord j).rTensor V t)) h
  · intro h
    induction h using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨t, ht, rfl⟩ := ha
      simp [Fintype.linearCombination_apply] at ht
      simpa only [tmul_sum, ← smul_tmul, Rat.smul_def, mul_one, tmul_zero] using
        congrArg (fun x => (1 : K) ⊗ₜ[ℚ] x) ht
    | zero => simp
    | add _ _ _ _ hx hy => simp [add_tmul, Finset.sum_add_distrib, hx, hy]
    | smul _ _ _ hx =>
      simp only [Pi.smul_apply, ← smul_tmul', ← Finset.smul_sum, hx, smul_zero]

private lemma zero_test_aux (v : Place ℚ) (a : κ → v.Completion) :
    ∑ i, a i ⊗ₜ[ℚ] (f i).toQ = 0 ↔
    ∑ i, W.scalars v (a i) ≫ (f i).realize v = 0 := by
  rw [← (realizeTensor_injective v).eq_iff, ← (LocalHom.hom v).injective.eq_iff]
  simp only [map_sum, realizeTensor_tmul, LocalHom.hom_smul, map_zero]
  refine (iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl ?_)))
  intro i _
  rw [← Lat.realizeMap_toQ]
  exact (inter v _ _ _ _).symm

private lemma zero_test (p : Nat.Primes) (a : κ → ℚ_[p]) :
    ∑ i, a i ⊗ₜ[ℚ] (f i).toQ = 0 ↔
    ∑ i, W.padicScalars p (a i) ≫ (f i).adic p = 0 :=
  zero_test_aux (.finite p) a

/-- A period test. Input columns may be scaled by rational weights,
for example if denominators must be cleared for actual markings. -/
structure Periods (f : κ → (W ⟶ X)) (w : κ → ℚ) (M : Matrix ι κ ℝ) : Prop where
  dim : W.arch.dim = 1
  ne (i) : w i ≠ 0
  rows : ∀ j, ∃ r : X.arch ⟶ W.arch,
    ∀ i, (f i).arch ≫ r = ((w i : ℝ) * M j i) • 𝟙 _

private lemma arch_test (a : κ → ℝ)
    (h : ∑ i, a i ⊗ₜ[ℚ] (f i).toQ = 0) :
    ∑ i, a i • (f i).arch = 0 := by
  have e := (zero_test_aux (.infinite default) a).mp h
  apply Ban.hom_ext
  rw [Ban.sum_hom, Ban.zero_hom]
  refine Eq.trans (Finset.sum_congr rfl ?_) e
  intro i _
  rw [Ban.smul_hom, ← X.realScalars_eq]
  exact (inter (.infinite default) W.toQ X.toQ (f i).arch.hom (a i)).symm

omit [Fintype ι] [Fintype κ] in
private lemma Periods.nz (t : Periods f w M) : ¬ IsZero W.arch := by
  intro h
  exact zero_ne_one ((Ban.dim_of_isZero h).symm.trans t.dim)

open TensorProduct in
omit [Fintype ι] in
private lemma Periods.annihilates (t : Periods f w M) (s : κ → ℚ)
    (hs : ∑ i, s i • (w i)⁻¹ • (f i).toQ = 0) :
    ∑ i, s i • M.col i = 0 := by
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, Matrix.col_apply, Rat.smul_def]
  let a : κ → ℝ := fun i => s i / w i
  have E := congrArg (fun x => (1 : ℝ) ⊗ₜ[ℚ] x) hs
  simp only [tmul_sum, ← smul_tmul, tmul_zero] at E
  have h : ∑ i, a i • (f i).arch = 0 := arch_test a <| by
    simpa [a, Rat.smul_def, div_eq_mul_inv, mul_comm] using E
  obtain ⟨r, hr⟩ := t.rows j
  have e (i) : a i * ((w i : ℝ) * M j i) = (s i : ℝ) * M j i := by
    rw [← mul_assoc]
    exact congrArg (· * M j i) (div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr (t.ne i)))
  have H := congrArg (· ≫ r) h
  simp only [Preadditive.sum_comp, Linear.smul_comp, hr, smul_smul, e,
    ← Finset.sum_smul, zero_comp] at H
  exact (smul_eq_zero.mp H).resolve_right ((IsZero.iff_id_eq_zero _).not.mp t.nz)

/-- The finite test, written in the integral form used at the bridge. -/
def Chords (f : κ → (W ⟶ X)) (w : κ → ℚ) (p : Nat.Primes)
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (z : κ → V) : Prop :=
  ∀ a : κ → ℤ_[p],
    (∑ i, W.padicScalars p (a i) ≫ (f i).adic p) = 0 ↔
    ∑ i, (a i : ℚ_[p]) • (w i : ℚ_[p]) • z i = 0

private lemma Chords.cleared {p : Nat.Primes} {V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] {z : κ → V}
    (c : Chords f w p z) (hw : ∀ i, w i ≠ 0) (a : κ → ℚ_[p]) :
    ∑ i, a i • z i = 0 ↔
    ∑ i, W.padicScalars p (a i / w i) ≫ (f i).adic p = 0 := by
  classical
  let d : κ → ℚ_[p] := fun i => a i / w i
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm ℚ_[p] ‖d‖
  have pos := (norm_nonneg _).trans_lt hx
  have e := c (fun i => ⟨d i * x⁻¹, by
    rw [norm_mul, norm_inv, mul_inv_le_iff₀ pos, one_mul]
    exact (norm_le_pi_norm d i).trans hx.le⟩)
  change (∑ i, W.padicScalars p (d i * x⁻¹) ≫ (f i).adic p) = 0 ↔
    (∑ i, (d i * x⁻¹) • (w i : ℚ_[p]) • z i) = 0 at e
  have ne := inv_ne_zero (norm_pos_iff.mp pos)
  have := (W.padicScalars p).isIso (isUnit_iff_ne_zero.mpr ne)
  simp only [Scalars.mul, Category.assoc, ← Preadditive.comp_sum, smul_smul,
    show ∀ i, d i * x⁻¹ * w i = x⁻¹ * a i by
      intro i
      rw [mul_comm (d i), mul_assoc, show d i * w i = a i from
        div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr (hw i))]] at e
  simp only [mul_smul, ← Finset.smul_sum, smul_eq_zero_iff_right ne] at e
  rw [← cancel_epi (W.padicScalars p x⁻¹), comp_zero]
  exact e.symm

omit [Fintype ι] in
/-- Common rational relations, with containment at infinity. -/
theorem Periods.common (t : Periods f w M)
    {V : Nat.Primes → Type*} [∀ p, AddCommGroup (V p)] [∀ p : Nat.Primes, Module ℚ_[p] (V p)]
    {z : ∀ p, κ → V p} (c : ∀ p, Chords f w p (z p)) :
    CommonRelations z M.col := by
  refine ⟨(Fintype.linearCombination ℚ (fun i => (w i)⁻¹ • (f i).toQ)).ker,
    fun p a => ?_, fun s hs => ?_⟩
  · rw [(c p).cleared t.ne, ← zero_test, ← relations]
    simp only [← TensorProduct.smul_tmul, Rat.smul_def, Rat.cast_inv, div_eq_mul_inv, mul_comm]
  · exact t.annihilates s (by simpa only [LinearMap.mem_ker,
      Fintype.linearCombination_apply] using hs)

variable (u : Fixture κ W U)

/-- Period rectangle detects monicity in rational objects. -/
theorem Periods.mono (t : Periods f w M) (li : LinearIndependent ℝ M.col) :
    Mono (u.desc f).toQ := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective M.toLin'
    (LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff.mpr li))
  let N := LinearMap.toMatrix' L
  have hN : N * M = 1 := Matrix.toLin'.injective (by simp [N, hL])
  choose r hr using t.rows
  let R (k : κ) : X.arch ⟶ W.arch :=
    (w k : ℝ)⁻¹ • ∑ j, N k j • r j
  have e (i k) : (f i).arch ≫ R k = if i = k then 𝟙 _ else 0 := by
    simp only [R, Linear.comp_smul, Preadditive.comp_sum, hr, smul_smul,
      mul_left_comm (N k _), ← Finset.sum_smul, ← Finset.mul_sum, ← Matrix.mul_apply,
      hN, Matrix.one_apply]
    by_cases he : i = k
    · subst k
      simp [t.ne]
    · simp [he, Ne.symm he]
  let v := u.image (Lat.archFunctor P)
  have left : (u.desc f).arch ≫ v.lift R = 𝟙 _ := by
    refine v.col_ext (fun i => v.row_ext (fun k => ?_))
    have c : v.col i ≫ (u.desc f).arch = (f i).arch := by
      change (Lat.archFunctor P).map _ ≫ (Lat.archFunctor P).map _ = _
      rw [← Functor.map_comp, u.col_desc]
      rfl
    erw [← Category.assoc, c, Category.assoc, v.lift_row, Category.comp_id, v.col_row, e]
    rfl
  refine (Lat.mono_arch_hom_iff _).mp ?_
  exact mono_of_mono_fac (show _ ≫ (v.lift R).hom = 𝟙 _ from congrArg (fun f => f.hom) left)

include u in
theorem Periods.independent (t : Periods f w M) (li : LinearIndependent ℝ M.col)
    {p : Nat.Primes} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    {z : κ → V} (c : Chords f w p z) :
    LinearIndependent ℚ_[p] z := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let v := u.image (Lat.adicFunctor P p)
  have mem := (c.cleared t.ne a).mp ha
  have := (Lat.mono_adic_iff p _).mpr (t.mono u li)
  have e : (∑ i, W.padicScalars p (a i / w i) ≫ v.col i) = 0 := by
    rw [← cancel_mono ((u.desc f).adic p), Preadditive.sum_comp, zero_comp]
    refine Eq.trans (Finset.sum_congr rfl ?_) mem
    intro j _
    rw [Category.assoc]
    congr 1
    change (Lat.adicFunctor P p).map _ ≫ (Lat.adicFunctor P p).map _ = _
    rw [← Functor.map_comp, u.col_desc]
    rfl
  have k := congrArg (· ≫ v.row i) e
  rw [zero_comp, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at k
  · erw [Category.assoc, v.col_row_self, Category.comp_id] at k
    by_contra ne
    have := (W.padicScalars p).isIso
      (isUnit_iff_ne_zero.mpr (div_ne_zero ne (Rat.cast_ne_zero.mpr (t.ne i))))
    have hz : IsZero (W.adic p) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (W.padicScalars p (a i / w i))]
      rw [zero_comp, Category.id_comp]
      exact k
    exact t.nz ((Ban.isZero_iff _).mpr ((isZero_realize_iff (.finite p) W.toQ).mp hz))
  · intro j _ ne
    erw [Category.assoc, v.col_row_ne ne, comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Rectangle
