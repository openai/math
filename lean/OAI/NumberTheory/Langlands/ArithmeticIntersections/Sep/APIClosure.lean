module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.CostAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Limit

/-!
# Cost laws

Reduce to archGram rules, then take limits.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped BigOperators Matrix Classical Topology
set_option autoImplicit false

open scoped Ac
namespace Assay

variable {F B : Type} [Field F] [NumberField F] (s : Assay F B)
  {A A' D E : Row s.C} {U : Ultrafilter ℕ+}

lemma cost_refl (A : Row s.C) : s.cost U (.refl A) = 0 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr
  intro K
  rw [costAt]
  change 0 = archGram (s.ev (aid A.obj) K) / _
  rw [s.ev_aid, archGram_one, zero_div]

variable (hU : U.toFilter ≤ atTop)
include hU

lemma cost_seq (p : A.Proj D) (e : D.Iso E) :
    s.cost U (p.seq e.proj) = s.cost U e.proj + s.cost U p := by
  apply Tendsto.limUnder_eq
  apply ((s.tendsto_cost hU e.proj).add (s.tendsto_cost hU p)).congr
  intro K
  unfold costAt
  rw [e.same.grade_eq, ← add_div]
  congr 1
  let f := Fintype.equivOfCardEq (s.card_eq e.same e.dim_eq K)
  have re : (s.ev (p.seq e.proj).hom K).submatrix f (Equiv.refl _) =
      (s.ev e.proj.hom K).submatrix f (Equiv.refl _) * s.ev p.hom K := by
    rw [show (p.seq e.proj).hom = p.hom ≫ₐ e.proj.hom from rfl, s.ev_seq]
    rfl
  rw [← archGram_reindex (s.ev (p.seq e.proj).hom K) f (Equiv.refl _), re,
    archGram_mul ((s.wide_ev e.proj K).reindex _ _) (s.wide_ev p K), archGram_reindex]

lemma cost_post (p : A.Proj D) (e : D.Iso E) :
    s.cost U (p.seq e.proj) = s.cost U p := by
  have h : s.cost U (e.proj.seq e.symm.proj) = s.cost U (.refl D) := by
    unfold cost costAt
    rw [show (e.proj.seq e.symm.proj).hom = (Row.Proj.refl D).hom from e.hom_inv]
  rw [s.cost_seq hU, s.cost_refl] at h
  rw [s.cost_seq hU, (add_eq_zero_iff_of_nonneg
      (s.cost_nonneg hU _) (s.cost_nonneg hU _)).mp h |>.2, zero_add]

lemma cost_sum (p : A.Proj D) (q : A'.Proj E) (h : A.Same A') (k : D.Same E) :
    s.cost U (p.sum q h k) = s.cost U p + s.cost U q := by
  apply Tendsto.limUnder_eq
  apply ((s.tendsto_cost hU p).add (s.tendsto_cost hU q)).congr
  intro K
  unfold costAt
  rw [k.left.grade_eq, k.right.grade_eq, ← add_div]
  congr 1
  have re : (s.ev (p.sum q h k).hom K).submatrix (s.bipI ..) (s.bipI ..) =
      Matrix.fromBlocks (s.ev p.hom K) 0 0 (s.ev q.hom K) :=
    Matrix.ext (s.ev_map _ _ _)
  rw [← archGram_block (s.wide_ev p K) (s.wide_ev q K), ← re, archGram_reindex]

open scoped Kronecker in
lemma cost_mul (p : A.Proj D) (q : A'.Proj E) :
    s.cost U (p.mul q) = E.dim * s.cost U p + D.dim * s.cost U q := by
  apply Tendsto.limUnder_eq
  apply (((s.tendsto_cost hU p).const_mul _).add ((s.tendsto_cost hU q).const_mul _)).congr
  intro K
  let f := Equiv.cast (congrArg₂ s.Mix p.same.grade_eq q.same.grade_eq)
  let g := (f.symm.prodCongr (Equiv.refl _)).trans (s.mulI A A' K)
  have re : (s.ev (p.mul q).hom K).submatrix (s.mulI D E K) g =
      (1 : Matrix _ _ F) ⊗ₖ (s.ev p.hom K ⊗ₖ s.ev q.hom K) := by
    ext ⟨m',i',j'⟩ ⟨m,i,j⟩
    calc
      _ = if m' = f (f.symm m) then s.ev p.hom K i' i * s.ev q.hom K j' j else 0 :=
        s.ev_tMap p.same q.same _ _ _ _ _ _ _ _ _
      _ = _ := by simp [Matrix.one_apply]
  rw [costAt_eq_dim, costAt_eq_dim, costAt_eq_dim, Row.dim_mul,
    ← archGram_reindex (s.ev (p.mul q).hom K) (s.mulI D E K) g, re,
    archGram_kronecker Wide.one ((s.wide_ev p K).kronecker (s.wide_ev q K)),
    archGram_one, archGram_kronecker (s.wide_ev p K) (s.wide_ev q K),
    mul_zero, zero_add]
  have c : Fintype.card (s.I (D * E).obj K) = _ := Fintype.card_congr (s.mulI D E K).symm
  rw [c, Fintype.card_prod, Fintype.card_prod]
  push_cast
  field_simp

open Matrix

omit [NumberField F] hU in
lemma ev_rows (h : D.Same E) (p : A.Proj h.sum) {f : Mor A.obj D.obj} {g : Mor A.obj E.obj}
    (hf : p.hom ≫ₐ bip.fst = f) (hg : p.hom ≫ₐ bip.snd = g) (K : ℕ+) :
    (s.ev p.hom K).submatrix (s.bipI D.obj E.obj K) (Equiv.refl _) =
      fromRows (s.ev f K) (s.ev g K) := by
  subst f g
  ext (i|i) j
  · exact (s.ev_seq_fst p.hom ..).symm
  · exact (s.ev_seq_snd p.hom ..).symm

lemma cost_subadd (h : D.Same E) (p : A.Proj h.sum) :
    s.cost U p ≤ s.cost U (p.seq (.fst h)) + s.cost U (p.seq (.snd h)) := by
  apply le_of_tendsto_of_tendsto' (s.tendsto_cost hU p)
    ((s.tendsto_cost hU _).add (s.tendsto_cost hU _))
  intro K
  unfold costAt
  rw [h.left.grade_eq, h.right.grade_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have w := (s.wide_ev p K).reindex (s.bipI D.obj E.obj K) (Equiv.refl _)
  rw [← archGram_reindex (s.ev p.hom K) (s.bipI D.obj E.obj K) (Equiv.refl _)]
  rw [s.ev_rows h p rfl rfl K] at w ⊢
  exact archGram_pair_le w

variable {X : Row s.C}

omit [NumberField F] hU in
lemma ev_rows_three (h : A.Same D) (k : D.Same E)
    (p : X.Proj (h.sumRight k).sum) (K : ℕ+) :
    ∃ e : (s.I A.obj K ⊕ s.I D.obj K) ⊕ s.I E.obj K ≃ s.I (h.sumRight k).sum.obj K,
    (s.ev p.hom K).submatrix e (Equiv.refl _) =
      fromRows (fromRows
        (s.ev (p.hom ≫ₐ bip.fst) K)
        (s.ev (p.hom ≫ₐ bip.snd ≫ₐ bip.fst) K))
        (s.ev (p.hom ≫ₐ bip.snd ≫ₐ bip.snd) K) := by
  refine ⟨(Equiv.sumAssoc ..).trans
    ((Equiv.sumCongr (Equiv.refl _) (s.bipI ..)).trans (s.bipI ..)), ?_⟩
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  ext ((i|i)|i) j <;>
    simp [s.ev_seq_fst, s.ev_seq_snd, -Mor.seq_assoc]
  all_goals rfl

omit [NumberField F] hU in
lemma ev_take (h : A.Same D) (k : A.Same E) (p : X.Proj h.sum)
    (q : X.Proj k.sum) (f : Mor D.obj E.obj) (eq : q.hom = p.hom ≫ₐ bip.map (aid _) f)
    (K : ℕ+) :
    (s.ev q.hom K).submatrix (s.bipI A.obj E.obj K) (Equiv.refl _) =
      fromRows (s.ev (p.hom ≫ₐ bip.fst) K) (s.ev (p.hom ≫ₐ bip.snd ≫ₐ f) K) := by
  apply s.ev_rows
  · rw [eq, Mor.seq_assoc, bip.map_fst, Mor.seq_aid]
  · rw [eq, Mor.seq_assoc, bip.map_snd]

lemma cost_three (h : A.Same D) (k : D.Same E) (p : X.Proj (h.sumRight k).sum) :
    s.cost U p + s.cost U (p.seq (.fst _)) ≤
      s.cost U (p.seq (.take₁₂ h k)) + s.cost U (p.seq (.take₁₃ h k)) := by
  apply le_of_tendsto_of_tendsto'
    ((s.tendsto_cost hU p).add (s.tendsto_cost hU _))
    ((s.tendsto_cost hU _).add (s.tendsto_cost hU _))
  intro K
  unfold costAt
  rw [← h.left.grade_eq, ← (h.trans k).left.grade_eq, ← (h.sumRight k).left.grade_eq,
    ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨f,re⟩ := s.ev_rows_three h k p K
  have w := (s.wide_ev p K).reindex f (Equiv.refl _)
  rw [← archGram_reindex (s.ev p.hom K) f (Equiv.refl _)]
  rw [re] at w ⊢
  let q := p.seq (.take₁₂ h k)
  let r := p.seq (.take₁₃ h k)
  have v := (s.wide_ev r K).reindex (s.bipI A.obj E.obj K) (Equiv.refl _)
  rw [← archGram_reindex (s.ev q.hom K) (s.bipI A.obj D.obj K) (Equiv.refl _),
    s.ev_take _ h p q bip.fst rfl,
    ← archGram_reindex (s.ev r.hom K) (s.bipI A.obj E.obj K) (Equiv.refl _)]
  rw [s.ev_take _ (h.trans k) p r bip.snd rfl] at v ⊢
  exact archGram_submod w v

lemma cost_rules : CostRules (s.cost U) where
  submod _ := ⟨s.cost_post hU, s.cost_three hU⟩
  subadd _ := s.cost_subadd hU
  refl := s.cost_refl
  nonneg := s.cost_nonneg hU
  sum := s.cost_sum hU
  mul := s.cost_mul hU

end Assay

public theorem costAPI : CostAPI where
  law s _ hU :=
    { tendsto := s.tendsto_cost hU
      rules := s.cost_rules hU
      pre_le := s.cost_pre_le hU
      graph := s.cost_graph hU }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
