module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.WitnessDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Structure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact

/-!
# The geometric fork
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module P6.Higher
open scoped _root_.Topology

open Common Ell

variable {K : Type} [Field K] [NumberField K]

private theorem lift_arch (σ : K →+* ℂ) : ∃ b, arch b = σ := by
  let f := σ.codRestrict alg (fun x =>
    (map_mem_algebraicClosure_iff σ.toRatAlgHom).mpr
      (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic x)))
  refine ⟨qbarAlg.symm.toAlgHom.toRingHom.comp f, RingHom.ext (fun x => ?_)⟩
  exact congrArg Subtype.val (qbarAlg.apply_symm_apply (f x))

private theorem op (b : K →+* Qbar) :
    (fixer b : Set (GalAbs ℚ)) ∈ 𝓝 1 := by
  let e := finBasis ℚ K
  filter_upwards [eventually_all.mpr (fun i => Weight.Fr.eventually_fixed (b (e i)))] with g hg
  refine (mem_fixer ..).mpr (RingHom.ext fun x => ?_)
  exact DFunLike.congr_fun (e.ext (show ∀ i,
    (g.toLinearMap ∘ₗ b.toRatAlgHom.toLinearMap) (e i) = b.toRatAlgHom.toLinearMap (e i)
    from hg)) x

omit [NumberField K] in
private theorem read {E : EC K} {b : K →+* Qbar}
    {e : Basis (Fin 1) K E.Lie} {s : Tine E b}
    (hs : s.lin (E.lieBaseChange (arch b) (e 0)) = 1)
    {z : ℂ} (h : PeriodAt E e (arch b) z) :
    ∃ f, BC.row f s.v = z := by
  refine ⟨s.row ⟨_, h⟩, ?_⟩
  rw [s.per, map_smul, hs, smul_eq_mul, mul_one]

private theorem facing {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (dim : finrank ℚ V = 2) (v : ℂ ⊗[ℚ] V)
    {u t : ℝ} (hu : u ≠ 0) (ht : t ≠ 0)
    {f g : Dual ℚ V}
    (hf : BC.row f v = u) (hg : BC.row g v = (u : ℂ)*t*Complex.I) :
    ∃ b : Basis (Fin 2) ℚ V, (b.baseChange ℂ).repr v 0 ≠ 0 ∧
      (b.baseChange ℂ).repr v 1 = Complex.I * t * (b.baseChange ℂ).repr v 0 := by
  have smul (a : ℚ) (w : ℂ ⊗[ℚ] V) : BC.row (a • g) w = (a : ℂ) * BC.row g w := by
    induction w with
    | add _ _ ih jh => simp [ih, jh, mul_add]
    | tmul c x => simp [BC.row_tmul]; ring
  have lin : LinearIndependent ℚ ![f, g] := by
    refine linearIndependent_fin2.mpr ⟨fun h => ?_, fun a h => ?_⟩
    · have : BC.row g v = 0 := by
        rw [show g = (0:ℚ) • g by rw [zero_smul]; exact h, smul]
        simp
      simp [hg, hu, ht] at this
    · change a • g = f at h
      rw [←h, smul, hg] at hf
      exact hu (by simpa using congrArg Complex.re hf.symm)
  let d := basisOfLinearIndependentOfCardEqFinrank lin
    (by rw [Subspace.dual_finrank_eq, dim, Fintype.card_fin])
  let b := d.dualBasis.map (evalEquiv ℚ V).symm
  have coord (i) : b.coord i = ![f, g] i := by
    ext x
    simp [b, d, Basis.map_repr, Basis.dualBasis_repr]
  refine ⟨b, ?_⟩
  simp only [repr_row, coord, Matrix.cons_val_zero, Matrix.cons_val_one,
    hf, hg]
  exact ⟨by exact_mod_cast hu, by ring⟩

theorem reach {t : ℝ} (h : RatioWitness t) (ne : t ≠ 0) : Nonempty (Fork t) := by
  obtain ⟨k, _, _, E, σ, e, u, hb, hu, h, h'⟩ := h
  obtain ⟨b, rfl⟩ := lift_arch σ
  obtain ⟨s, hs⟩ := normalized E b e
  obtain ⟨f, hf⟩ := read hs h
  obtain ⟨g, hg⟩ := read hs h'
  have := (page E.toAV b).finite
  obtain ⟨a, ha, ratio⟩ := facing s.hol.dim s.v hu ne hf hg
  exact ⟨{
    toObj := ⟨_, page E.toAV b⟩
    hol := s.hol
    b := a
    v := s.v
    d := s.d
    f := s.f
    ne := ha
    ratio := ratio
    real := ⟨_, E.qp.isRealOp_conjN b hb 1⟩
    action := ⟨_, E.qp.realizeN_acts_fixer b 1,
      (Dia.conj_mem_fixer_iff b).mpr hb, op b⟩ }⟩

theorem achieved {ι : Type} [Finite ι] (t : ι → ℝ) (h : ∀ i, RatioWitness (t i))
    (sq : ∀ i, Irrational (t i ^ 2))
    (prod : Pairwise fun i j => Irrational (t i * t j))
    (div : Pairwise fun i j => Irrational (t i / t j)) :
    AlgebraicIndependent ℚ t := by
  have p (i j) : Irrational (t i * t j) := by
    by_cases e : i = j
    · rw [e, ←pow_two]; exact sq j
    · exact prod e
  let A i := (reach (h i) (left_ne_zero_of_mul (p i i).ne_zero)).some
  exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    ((Fork.independent t A p div).restrictScalars (algebraMap ℚ alg).injective)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
