module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Fan.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ExpSeq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeRank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open BSDSpec.P8.VII BSD.Common Set Filter
open scoped BSD.Common.Analytic Topology

namespace Fan

open scoped ComplexConjugate unitInterval

local notation "bar" => Complex.conjAe.restrictScalars ℚ

variable {s : Fan}

private theorem reflect (h : s.Good) {i} (e : Edge s (i, false)) :
    ∃ d : Edge s (i, true), bar • e.loop = d.loop := by
  have ct : Continuous (fun x : V => bar • x) :=
    (J.lieMapLinear Complex.conjAe.toAlgHom (Subsingleton.elim _ _)).continuous_of_finiteDimensional
  let p (t) := (e.p t).map Complex.conjAe.toRingEquiv.toRingHom
  have pc : Continuous p := embedXY.continuous_iff.mpr
    ((Complex.continuous_conj.comp (cx.comp e.p.continuous)).prodMk
      (Complex.continuous_conj.comp (cy.comp e.p.continuous)))
  have ap t : AJ (p t) = bar • AJ (e.p t) :=
    J.α.naturality _ (Subsingleton.elim _ _) _
  refine ⟨⟨⟨p, pc⟩, ?_, ⟨_, ct.comp e.log.continuous⟩, ?_, ?_⟩,
    (by change bar • (2 • e.log 1) = 2 • (bar • e.log 1); simp [two_smul])⟩
  · intro t
    change conj (e.p t).x = _
    rw [e.x]
    simp [arm, b, h.real, h.bars]
  · change bar • e.log 0 = _
    rw [e.start, smul_zero]
  · intro t
    change exp (bar • e.log t) = AJ (p t) - AJ (p 0)
    rw [ap, ap, ← smul_sub, ← e.wind]
    exact (J.conj_exp _).symm

open Module

private theorem basis (h : s.Good) (e : ∀ i, Edge s (i, false)) :
    ∃ B : Basis Ray ℤ J.betti, (∀ i, (B (i, false)).val = (e i).loop) ∧
      ∀ i, J.bettiConj (B (i, false)) = B (i, true) := by
  choose d eq using fun i => reflect h (e i)
  let a : ∀ j, Edge s j
    | (i, false) => e i
    | (i, true) => d i
  let b (j) : J.betti := ⟨(a j).loop, h.period _⟩
  have sp : ⊤ ≤ Submodule.span ℤ (range b) := by
    apply (Submodule.map_le_map_iff_of_injective J.betti.subtype_injective _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← range_comp]
    exact (h.lattice a).ge
  have card : Fintype.card Ray = finrank ℤ J.betti := by
    rw [J.finrank_betti_av, J.dim_eq]; decide
  refine ⟨basisOfTopLeSpanOfCardEqFinrank b sp card, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨fun _ => rfl, fun i => Subtype.ext (eq i)⟩

/-- Taking invariants in the exponential sequence. -/
private theorem daylight (B : Basis Ray ℤ J.betti)
    (w : ∀ i, J.bettiConj (B (i, false)) = B (i, true)) :
    J.realComponents = 1 ∧ ∃ b : Basis (Fin 2) ℤ J.realLattice,
      ∀ i, J.realToBetti (b i) = B (i, false) + B (i, true) := by
  let c := J.bettiConj
  have w' i : J.bettiConj (B (i, true)) = B (i, false) := by rw [← w]; simp
  let p := B.constr ℤ (fun i => cond i.2 0 (B i))
  have pid : p + c.comp (p.comp c) = LinearMap.id := by
    apply B.ext
    have hp (j : Ray) : p (B j) = cond j.2 0 (B j) := B.constr_basis ℤ _ j
    rintro ⟨i, _|_⟩ <;> simp [hp, c, w, w']
  have eq x : p x + c (p (c x)) = x := DFunLike.congr_fun pid x
  constructor
  · rw [J.realComponents_eq_index, AddSubgroup.index_eq_one, eq_top_iff]
    intro x _
    apply (QuotientAddGroup.eq_zero_iff x).mp
    obtain ⟨z, hz⟩ := J.surjective_expSeq (QuotientAddGroup.mk x)
    rw [← hz, J.expSeq_eq_zero]
    have nz : c z.val = -z.val := eq_neg_iff_add_eq_zero.mpr z.property
    refine ⟨-p z.val, ?_⟩
    specialize eq z.val
    rw [nz, map_neg, map_neg] at eq
    change c _ - _ = _
    rw [map_neg, sub_neg_eq_add, add_comm]; exact eq
  have hr i : B (i, false) + B (i, true) ∈ LinearMap.range J.realToBetti :=
    (J.mem_range_realToBetti _).mpr (by rw [map_add, w, w', add_comm])
  choose v hv using hr
  have sp : ⊤ ≤ Submodule.span ℤ (range v) := by
    apply (Submodule.map_le_map_iff_of_injective J.realToBetti_injective _ _).mp
    rw [Submodule.map_top, Submodule.map_span, ← range_comp]
    apply le_trans (b := LinearMap.range (LinearMap.id + c))
    · intro x hx
      have cx : c x = x := (J.mem_range_realToBetti _).mp hx
      exact ⟨p x, by simpa [cx] using eq x⟩
    rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨⟨i, _|_⟩, rfl⟩, rfl⟩
    · exact ⟨i, by simp [c, w, hv]⟩
    · exact ⟨i, by simp [c, w', hv, add_comm]⟩
  have card : Fintype.card (Fin 2) = finrank ℤ J.realLattice := by
    rw [J.finrank_realLattice_av, J.dim_eq]; decide
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v sp card, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact hv

theorem halo (h : s.Good) (e : ∀ i, Edge s (i, false))
    (b : Basis (Fin 2) ℚ J.Lie) (hb : J.IsNeronBasis b) :
    J.period = |(Matrix.of fun j i =>
      4 * (((J.lieBasisOver ℂ b).repr ((e i).log 1)) j).re).det| := by
  obtain ⟨B, up, dn⟩ := basis h e
  obtain ⟨one, R, real⟩ := daylight B dn
  have ex (i) : J.lieExtendOver ℝ ℂ (R i) = (e i).loop + bar • (e i).loop := by
    rw [← up]
    specialize real i
    rw [← dn] at real
    exact congrArg Subtype.val real
  rw [J.period_eq_det' R b hb, one, Nat.cast_one, one_mul, Basis.det_apply]
  congr 2
  ext j i
  rw [Basis.toMatrix_apply, Matrix.of_apply]
  have a := (J.lieBasisOver_repr_lieExtendOver (T := ℂ) b (R i).val j).symm
  rw [ex, map_add, Finsupp.add_apply, J.lieBasisOver_repr_smul, Edge.loop, two_smul, map_add,
    Finsupp.add_apply] at a
  generalize ((J.lieBasisOver ℂ b).repr ((e i).log 1)) j = z at *
  change (↑(_ : ℝ) : ℂ) = z+z+conj (z+z) at a
  have k := congrArg Complex.re a
  simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at k
  refine k.trans ?_
  ring

end Fan
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
