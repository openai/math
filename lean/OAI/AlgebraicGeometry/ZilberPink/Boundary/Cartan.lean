module

import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Symplectic
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.FixedPoints
import OAI.NumberTheory.Transcendence.MixedTate.Jets.Stab
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Cartan and noncompactness

Use compactness of the unitary group as in
MixedTate.Jets.Shimura.SiegelAxioms (`Sym.cartan`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)

private lemma posDef_of_dotProduct {M : Matrix n n ℂ}
    (h : ∀ v : n → ℂ, v ≠ 0 → 0 < star v ⬝ᵥ M *ᵥ v) : M.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, h⟩
  rw [← isSymmetric_toEuclideanLin_iff, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  rw [inner_conj_symm, ← inner_conj_symm ((toEuclideanLin M) v) v]
  refine (IsSelfAdjoint.of_nonneg ?_).star_eq.symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change 0 ≤ star v.ofLp ⬝ᵥ M *ᵥ v.ofLp
  by_cases hv : v.ofLp = 0
  · simp [hv]
  exact (h _ hv).le

private lemma positive : Matrix.PosDef (-(S.ψ * (S.h.rep iDel).val)) := by
  refine posDef_of_dotProduct (fun v hv => ?_)
  rw [neg_mulVec,dotProduct_neg,neg_pos,← mulVec_mulVec,← S.E_eq]
  exact S.pol v hv

lemma m_i : S.m (S.hG iDel) = 1 := by
  rw [S.m_hG]
  apply Units.ext
  simp [iDel]

lemma sq_i : S.hG iDel * S.hG iDel = S.scal (-1) := by
  rw [← map_mul]
  have : iDel * iDel = (-1,-1) := by ext <;> simp [iDel]
  rw [this]
  rfl

lemma compact_invol {a : S.D} (ha : S.incl a = S.hG iDel) : Compact a := by
  have e : a.val = S.h.rep iDel := congrArg Subtype.val ha
  have h := S.D.closed.isClosed_euclidean.isClosedEmbedding_subtypeVal.isCompact_preimage
    (OAI.NumberTheory.Transcendence.MixedTate.Jets.unitary_compact S.positive)
  refine h.of_isClosed_subset (isClosed_eq (invol_cont a) continuous_id) ?_
  intro d hd
  let b := S.D.gal cc d
  have hd' : a * b * a⁻¹ = d := hd
  have hm : a * d = b * a := by
    apply S.incl_inj
    rw [← hd', ← mul_assoc, ← mul_assoc, map_mul, map_mul, map_mul,
        map_mul, map_inv, ha, S.sq_i, (S.commute_scal ..).eq, ← S.sq_i]
    simp [mul_assoc]
  have hm' : a.val.val * d.val.val = b.val.val * a.val.val :=
    congrArg (fun g => g.val.val) hm
  have hb := S.sim_matr.mp b.property
  rw [Units.val_one, one_smul] at hb
  change b.val.valᵀ * (-(S.ψ * (S.h.rep iDel).val)) * d.val.val = _
  rw [← e, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ a.val.val, hm',
      ← mul_assoc, hb]

lemma D_noncompact : ¬ S.D.CompactType := by
  intro h
  have := S.nonempty
  obtain ⟨x,hx⟩ := S.nondeg (one_ne_zero (α := n → ℂ))
  let w := (S.E 1 x)⁻¹ • x
  have hw : S.E 1 w = 1 := by
    dsimp only [w]
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hx]
  let i : n := Classical.choice S.nonempty
  have hc : Continuous (fun d : S.D => (run d.val w i).re) :=
    Complex.continuous_re.comp <|
      ((run_regular regular_subtype_val regular_const).apply i).continuous_euclidean
  obtain ⟨b,hb⟩ := (IsCompact.image h hc).bddAbove
  let t := b - (w i).re + 1
  have hd : S.td 1 t ∈ S.D.pts ℝ := by
    rw [pts_real_iff]
    refine Subtype.ext ?_
    change twist cc (S.T 1 t) = S.T 1 t
    have : cc t = (t : ℂ) := Complex.conj_ofReal t
    rw [S.T_gal, twist_one, this]
  have : (run (S.td 1 t).val w i).re ≤ b := hb ⟨_,hd,rfl⟩
  rw [S.run_td,hw,mul_one] at this
  simp at this
  dsimp only [t] at this
  linarith

variable {A : QGrp} {q : S.G.Hom A}

lemma adj_finite (hq : q.Adjoint) : ((q.comp S.incl).hom.ker : Set S.D).Finite :=
  S.center_finite.subset fun _ hd => ((S.adj_incl hq).2 _).mp hd

lemma cartan (hq : q.Adjoint) : A.Cartan (q (S.hG iDel)) := by
  constructor
  · rw [← map_mul, S.sq_i, S.q_scal hq]
    exact Subgroup.one_mem _
  obtain ⟨a,ha⟩ := (S.range_incl _).mpr S.m_i
  rw [← ha]
  exact (compact_iff (q.comp S.incl) (S.adj_finite hq) (S.adj_incl hq).1 _).mp
    (S.compact_invol ha)

lemma noncompact (hq : q.Adjoint) : ¬ A.CompactType :=
  fun h => S.D_noncompact
    ((compactType_iff (q.comp S.incl) (S.adj_finite hq) (S.adj_incl hq).1).mpr h)

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
