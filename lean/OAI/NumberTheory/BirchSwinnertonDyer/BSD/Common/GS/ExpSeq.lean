module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BettiConj
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-!
# Real exponential boundary

Presenting components by H¹ of Betti for complex conjugation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open CategoryTheory Function

variable {R : Type} [CommRing R] [Algebra R ℝ] [Algebra R ℂ] [IsScalarTower R ℝ ℂ]
  (G : GS R) [G.IsSmooth]

local notation "c" => Complex.conjAe.restrictScalars R

/-- Crossed homomorphisms for conjugation on the Betti lattice,
read at the generator. -/
def bettiZ : Submodule ℤ G.betti := LinearMap.ker (G.bettiConj + 1)

lemma mem_bettiZ (x : G.betti) : x ∈ G.bettiZ ↔ G.bettiConj x + x = 0 := Iff.rfl

def coLog (x : G.bettiZ) : G.LieOver ℂ :=
  -((2 : ℂ)⁻¹ • x.val.val)

lemma two_coLog (x : G.bettiZ) :
    G.coLog x + G.coLog x = -x.val.val := by
  rw [coLog, ← two_smul ℂ, smul_neg,
    smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

lemma coLog_diff (x : G.bettiZ) :
    c • G.coLog x - G.coLog x = x.val.val := by
  have h : c • x.val.val = -x.val.val :=
    congrArg Subtype.val (eq_neg_of_add_eq_zero_left ((G.mem_bettiZ _).mp x.property))
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  beta_reduce
  rw [smul_sub, two_smul, two_smul, two_smul, ← smul_add, two_coLog, smul_neg, h]
  abel

lemma coLog_real (x : G.bettiZ) :
    ∃ y, G.extend ℝ ℂ y = G.expOver ℂ (G.coLog x) := by
  have h : c • G.expOver ℂ (G.coLog x) = G.expOver ℂ (G.coLog x) := by
    rw [conj_exp, ← sub_eq_zero, ← map_sub, coLog_diff]
    exact x.val.property
  exact G.space.exists_extend_eq_of_fixed _ (fun z hz =>
    ⟨z.re, Complex.conj_eq_iff_re.mp (hz _ h)⟩)

def coPoint : G.bettiZ →+ G.pts ℝ where
  toFun x := (G.coLog_real x).choose
  map_zero' := G.extend_injective ℝ ℂ (by
    rw [map_zero, (G.coLog_real 0).choose_spec]; simp [coLog])
  map_add' x y := G.extend_injective ℝ ℂ (by
    rw [map_add, (G.coLog_real _).choose_spec, (G.coLog_real _).choose_spec,
      (G.coLog_real _).choose_spec]; simp [coLog, add_comm])

lemma extend_coPoint (x : G.bettiZ) :
    G.extend ℝ ℂ (G.coPoint x) = G.expOver ℂ (G.coLog x) :=
  (G.coLog_real x).choose_spec

lemma two_coPoint (x : G.bettiZ) :
    (2 : ℕ) • G.coPoint x = 0 := by
  apply G.extend_injective ℝ ℂ
  rw [two_smul, map_add, extend_coPoint, ← map_add, two_coLog, map_neg, map_zero, neg_eq_zero]
  exact x.val.property

/-- From crossed homs back to π₀ by solving the coboundary equation in Lie. -/
def expSeq : G.bettiZ →+ G.pts ℝ ⧸ (G.expOver ℝ).range :=
  (QuotientAddGroup.mk' _).comp G.coPoint

lemma expSeq_eq (x : G.bettiZ) (y : G.pts ℝ) (z : G.LieOver ℂ)
    (hd : c • z - z = x.val.val) (he : G.expOver ℂ z = G.extend ℝ ℂ y) :
    G.expSeq x = ↑y := by
  have h : c • (G.coLog x - z) = G.coLog x - z := by
    rw [smul_sub]
    linear_combination (norm := abel) G.coLog_diff x - hd
  obtain ⟨a, ha⟩ := (G.conj_lie_eq _).mp h
  refine QuotientAddGroup.eq_iff_sub_mem.mpr ⟨a, G.extend_injective ℝ ℂ ?_⟩
  rw [G.extend_expOver, ha, map_sub, he, map_sub, extend_coPoint]

lemma expSeq_eq_zero (x : G.bettiZ) :
    G.expSeq x = 0 ↔ ∃ w : G.betti, G.bettiConj w - w = x.val := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (QuotientAddGroup.eq_zero_iff (G.coPoint x)).mp h
    have hw : G.coLog x - G.lieExtendOver ℝ ℂ z ∈ G.betti := by
      rw [mem_betti, map_sub, ← extend_expOver, hz, extend_coPoint, sub_self]
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    rw [Submodule.coe_sub, bettiConj_coe, smul_sub, conj_lieExtend_real,
      sub_sub_sub_cancel_right, coLog_diff]
  · rintro ⟨w, h⟩
    exact G.expSeq_eq x 0 w.val (congrArg Subtype.val h) ((G.mem_betti _).mp w.prop |>.trans
      (map_zero _).symm)

lemma surjective_expSeq [G.GeomConnected] : Surjective G.expSeq := by
  intro q
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨z, h⟩ := G.surjective_expOver_complex (G.extend ℝ ℂ y)
  have h₁ : c • z - z ∈ G.betti := by
    rw [mem_betti, map_sub, ← conj_exp, h, conj_extend_real, sub_self]
  have h₂ : (⟨_, h₁⟩ : G.betti) ∈ G.bettiZ := by
    refine (G.mem_bettiZ _).mpr (Subtype.ext ?_)
    simp [smul_sub, ← mul_smul, conj_sq]
  exact ⟨⟨_, h₂⟩, G.expSeq_eq _ _ _ rfl h⟩

private lemma eq_card_of_ker {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ B) (g : A →+ C) (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) : Nat.card B = Nat.card C := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv,
    show f.ker = g.ker from SetLike.ext h]

variable {X Y Z : GS R} [X.IsSmooth] [Y.IsSmooth] [Z.IsSmooth]
    [X.GeomConnected] [Y.GeomConnected] [Z.GeomConnected]

lemma realComponents_mul
    (e : (X.betti × Z.betti) ≃ₗ[ℤ] Y.betti)
    (he : ∀ x z, Y.bettiConj (e (x, z)) = e (X.bettiConj x, Z.bettiConj z)) :
    Y.realComponents = X.realComponents * Z.realComponents := by
  have hm (x z) : e (x, z) ∈ Y.bettiZ ↔ x ∈ X.bettiZ ∧ z ∈ Z.bettiZ := by
    rw [mem_bettiZ, he, ← map_add, EmbeddingLike.map_eq_zero_iff]
    exact Prod.ext_iff
  let j : X.bettiZ × Z.bettiZ →+ Y.bettiZ :=
    { toFun v := ⟨e (v.1.val, v.2.val), (hm _ _).mpr ⟨v.1.prop, v.2.prop⟩⟩
      map_zero' := Subtype.ext (map_zero e)
      map_add' a b := Subtype.ext (map_add e (a.1.val, a.2.val) (b.1.val, b.2.val)) }
  have hj : Surjective j := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨x, z⟩, rfl⟩ := e.surjective y
    obtain ⟨hx, hz⟩ := (hm x z).mp hy
    exact ⟨(⟨x, hx⟩, ⟨z, hz⟩), rfl⟩
  simp only [realComponents_eq_index, AddSubgroup.index_eq_card]
  rw [← Nat.card_prod]
  refine eq_card_of_ker (Y.expSeq.comp j) (X.expSeq.prodMap Z.expSeq)
    (Y.surjective_expSeq.comp hj) (X.surjective_expSeq.prodMap Z.surjective_expSeq) ?_
  rintro ⟨x, z⟩
  change Y.expSeq _ = 0 ↔ (X.expSeq x, Z.expSeq z) = (0, 0)
  rw [Prod.mk.injEq, expSeq_eq_zero, expSeq_eq_zero, expSeq_eq_zero,
    e.surjective.exists, Prod.exists]
  simp only [he, ← map_sub, j, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp

lemma SmoothExact.realComponents_of_split
    {i : X ⟶ Y} {p : Y ⟶ Z} (h : SmoothExact i p)
    (s : Z.betti →ₗ[ℤ] Y.betti)
    (hs : ∀ x, p.onBetti (s x) = x)
    (hc : ∀ x, Y.bettiConj (s x) = s (Z.bettiConj x)) :
    Y.realComponents = X.realComponents * Z.realComponents := by
  let e := (h.exact_onBetti.splitSurjectiveEquiv h.injective_onBetti
    ⟨s, LinearMap.ext hs⟩).val.symm
  have he (x z) : e (x, z) = i.onBetti x + s z := rfl
  exact realComponents_mul e (by simp [he, hc, NatHom.onBetti_bettiConj])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
