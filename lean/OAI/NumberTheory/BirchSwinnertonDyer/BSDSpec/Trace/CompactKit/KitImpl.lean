module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.Polar
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Proofs for [Kit](../Kit.lean): transport from the adjoint-stable coordinates. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

variable {n : Type} [Fintype n] [DecidableEq n] {M U K : Subgroup (GL n ℂ)}
  {c : GL n ℂ}

structure Good (M U : Subgroup (GL n ℂ)) : Prop where
  le : U ≤ M
  compact : IsCompact (U : Set (GL n ℂ))
  dense : M ≤ zcl U
  absorb {K : Subgroup (GL n ℂ)} (hk : K ≤ M) (hc : IsCompact (K : Set (GL n ℂ))) :
    ∃ g ∈ M, ∀ x ∈ K, twist g x ∈ U
  mirror {g : GL n ℂ} (hg : g ∈ M) :
    ∃ u ∈ U, ∀ x ∈ U, twist g x ∈ U → twist g x = twist u x

lemma SelfDual.good (h : SelfDual M) : Good M (axis M) :=
  ⟨axis_le, h.compact, h.dense, h.absorb, h.reflect_subset⟩

lemma turn_le : turn c M ≤ K ↔ M ≤ turn c⁻¹ K := by
  simp only [SetLike.le_def, mem_turn, inv_inv]
  constructor
  · exact fun h x hx => h ((twist_l c x).symm ▸ hx)
  · intro h x hx
    exact twist_r c x ▸ h hx

lemma turn_inv (c : GL n ℂ) (M : Subgroup (GL n ℂ)) : turn c⁻¹ (turn c M) = M := by
  ext
  rw [mem_turn, inv_inv, mem_turn, twist_l]

lemma twist_swap (c g a : GL n ℂ) : twist c (twist g a) = twist (twist c g) (twist c a) := by
  change twist c (g * a * g⁻¹) = _
  rw [map_mul, map_mul, map_inv]
  rfl

lemma turn_compact (c : GL n ℂ) (hc : IsCompact (U : Set (GL n ℂ))) :
    IsCompact (turn c U : Set (GL n ℂ)) :=
  hc.image (show Continuous (twist c) from
    (continuous_const.mul continuous_id).mul continuous_const)

lemma twist_internal (hc : c ∈ M) {a : GL n ℂ} (ha : a ∈ M) : twist c a ∈ M :=
  M.mul_mem (M.mul_mem hc ha) (M.inv_mem hc)

lemma turn_internal (hc : c ∈ M) : turn c M = M := by
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact twist_internal hc ha
  · exact fun _ hx => (mem_turn c).mpr (twist_internal (M.inv_mem hc) hx)

lemma Good.transport (h : Good M U) (c : GL n ℂ) : Good (turn c M) (turn c U) where
  le := Subgroup.map_mono h.le
  compact := turn_compact c h.compact
  dense := turn_le.mpr (h.dense.trans
    (zcl_minimal (turn_le.mp le_zcl) (turn_zclosed _ zclosed_zcl)))
  absorb {K} hk hc := by
    have hm : turn c⁻¹ K ≤ M := by rwa [turn_le, inv_inv]
    obtain ⟨g,hg,hu⟩ := h.absorb hm (turn_compact _ hc)
    refine ⟨twist c g, twist_mem c hg, fun x hx => ?_⟩
    rw [mem_turn, twist_swap, twist_l]
    exact hu _ (twist_mem c⁻¹ hx)
  mirror {g} hg := by
    obtain ⟨u,hu,he⟩ := h.mirror ((mem_turn c).mp hg)
    refine ⟨_, twist_mem c hu, fun x hx hy => ?_⟩
    apply (twist c⁻¹).injective
    rw [mem_turn, twist_swap] at hy
    rw [twist_swap, twist_swap c⁻¹ (twist c u), twist_l]
    exact he _ ((mem_turn c).mp hx) hy

lemma exists_good (hM : IsReductive M) : ∃ U, Good M U := by
  obtain ⟨c,h⟩ := exists_selfDual hM
  have g := h.good.transport c⁻¹
  rw [turn_inv] at g
  exact ⟨_, g⟩

lemma Good.maximal (h : Good M U) : IsMaxCompact M U := by
  refine ⟨h.le, h.compact, fun _ hK hc hu x hx => ?_⟩
  obtain ⟨g,hg,hk⟩ := h.absorb hK hc
  obtain ⟨u,hu',mirror⟩ := h.mirror hg
  -- The internal conjugation agrees on U; hence any image has a preimage in U.
  have ha := twist_internal (U.inv_mem hu') (hk x hx)
  have e := mirror _ ha (hk _ (hu ha))
  rw [twist_r] at e
  exact (twist g).injective e ▸ ha

lemma exists_maxCompact (hM : IsReductive M) :
    ∃ U, IsMaxCompact M U := by
  obtain ⟨U,h⟩ := exists_good hM
  exact ⟨_, h.maximal⟩

lemma good (hM : IsReductive M) (hU : IsMaxCompact M U) : Good M U := by
  obtain ⟨K,h⟩ := exists_good hM
  obtain ⟨g,hg,he⟩ := h.absorb hU.le hU.isCompact
  have H := h.transport g⁻¹
  rw [turn_internal (M.inv_mem hg)] at H
  have hle : U ≤ turn g⁻¹ K := by
    intro x hx
    rw [mem_turn, inv_inv]
    exact he x hx
  rwa [le_antisymm hle (hU.2.2 _ H.le H.compact hle)]

lemma Good.zdense (h : Good M U) :
    ZDense M (Set.range (Subgroup.inclusion h.le)) :=
  (zdense_inclusion_iff h.le).mpr h.dense

lemma Good.conj_compact (h : Good M U) (hk : K ≤ M)
    (hc : IsCompact (K : Set (GL n ℂ))) :
    ∃ g ∈ M, ∀ x ∈ K, g * x * g⁻¹ ∈ U :=
  h.absorb hk hc

lemma Good.conj_eq (h : Good M U) {x y : GL n ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (he : ∃ g ∈ M, g * x * g⁻¹ = y) :
    ∃ g ∈ U, g * x * g⁻¹ = y := by
  obtain ⟨g,hg,rfl⟩ := he
  obtain ⟨u,hu,eq⟩ := h.mirror hg
  exact ⟨u, hu, (eq _ hx hy).symm⟩

lemma exists_unitary_conjugate (h : IsCompact (K : Set (GL n ℂ))) :
    ∃ g : GL n ℂ, ∀ x ∈ K, (g * x * g⁻¹).val ∈ Matrix.unitaryGroup n ℂ := by
  have ht : SelfDual (⊤ : Subgroup (GL n ℂ)) := ⟨ZClosed.univ, fun _ => trivial⟩
  obtain ⟨g,-,hg⟩ := ht.absorb le_top h
  exact ⟨g, fun x hx => unitary_iff.mpr (hg x hx).2⟩

lemma semisimple_ofGL_of_compact {G : Type} [Group G] (σ : G →* GL n ℂ)
    (h : IsCompact (Set.range σ)) : (Rho.ofGL σ).Semisimple := by
  obtain ⟨c,hc⟩ := exists_unitary_conjugate (K := σ.range) h
  exact semisimple_unitary_conjugate (c := c) (fun g => unitary_iff.mp (hc _ ⟨g,rfl⟩))

/-! ## Unit spectrum -/

open Module Matrix

private lemma eigenframe (X : Mat n)
    (heig : ⨆ z, End.eigenspace (toLin' X) z = ⊤) :
    ∃ (b : Basis n ℂ (n → ℂ)), ∀ i, ∃ z ∈ X.charpoly.roots, X *ᵥ b i = z • b i := by
  let S := {x | ∃ z, x ∈ End.eigenspace (toLin' X) z}
  have hs : ⊤ ≤ Submodule.span ℂ S := heig.ge.trans
    (iSup_le fun z _ hx => Submodule.subset_span ⟨z,hx⟩)
  let b' := Basis.ofSpan hs
  let b := b'.reindex (b'.indexEquiv (Pi.basisFun ℂ n))
  refine ⟨b, fun i => ?_⟩
  have hm : b i ∈ S := by
    rw [show b i = _ from Basis.reindex_apply _ _ _]
    exact Basis.ofSpan_subset hs ⟨_,rfl⟩
  obtain ⟨z,hz⟩ := hm
  refine ⟨z, ?_, End.mem_eigenspace_iff.mp hz⟩
  rw [Polynomial.mem_roots X.charpoly_monic.ne_zero, ← charpoly_toLin',
    ← End.hasEigenvalue_iff_isRoot_charpoly]
  exact End.hasEigenvalue_of_hasEigenvector ⟨hz,b.ne_zero i⟩

private lemma to_unitary (x : GL n ℂ)
    (heig : ⨆ z, End.eigenspace (toLin' x.val) z = ⊤)
    (hs : ∀ z ∈ x.val.charpoly.roots, ‖z‖ = 1) :
    ∃ c, star (twist c x) = (twist c x)⁻¹ := by
  obtain ⟨b,hb⟩ := eigenframe _ heig
  choose z hz he using hb
  let std := Pi.basisFun ℂ n
  let := std.invertibleToMatrix b
  let c := (isUnit_of_invertible (std.toMatrix b)).unit
  have col : c.val = of (fun i j => b j i) := by
    ext i j
    change std.toMatrix b i j = b j i
    exact (std.toMatrix_apply b i j).trans (Pi.basisFun_repr _ _ _ _)
  have mat : x.val * c.val = c.val * diagonal z := by
    ext i j
    rw [mul_diagonal, col, mul_comm _ (z j)]
    exact congrFun (he j) i
  refine ⟨c⁻¹, unitary_iff.mp ?_⟩
  rw [twist, MulAut.conj_apply, inv_inv, Units.val_mul, Units.val_mul, mul_assoc, mat,
    ← mul_assoc, Units.inv_mul, one_mul, mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  rw [mul_diagonal, conjTranspose_apply, Complex.star_def]
  by_cases h : j = i
  · subst j
    simp [Complex.conj_mul', hs _ (hz i)]
  · simp [h, Ne.symm h]

lemma conj_mem (hM : IsReductive M) (hU : IsMaxCompact M U)
    {x : GL n ℂ} (hx : x ∈ M)
    (heig : ⨆ z, End.eigenspace (toLin' x.val) z = ⊤)
    (hs : ∀ z ∈ x.val.charpoly.roots, ‖z‖ = 1) :
    ∃ g ∈ M, g * x * g⁻¹ ∈ U := by
  obtain ⟨c,hc⟩ := to_unitary x heig hs
  have ht : SelfDual (⊤ : Subgroup (GL n ℂ)) := ⟨ZClosed.univ, fun _ => trivial⟩
  let K := M ⊓ turn c⁻¹ (axis ⊤)
  have comp : IsCompact (K : Set (GL n ℂ)) :=
    (turn_compact c⁻¹ ht.compact).inter_left hM.zclosed.isClosed
  obtain ⟨g,hg,hh⟩ := (good hM hU).absorb inf_le_left comp
  refine ⟨g,hg,hh x ⟨hx,?_⟩⟩
  change x ∈ turn c⁻¹ (axis ⊤)
  rw [mem_turn, inv_inv]
  exact ⟨trivial,hc⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit
