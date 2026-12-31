module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Reed.Edges
public import OAI.LieTheory.Langlands.HWAPI
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.UOpsOps

/-! Highest weights: lines, coordinates, equivariance and multiplicities. -/

open scoped RealInnerProductSpace
open Function

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Reed

open LieTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsCompactLie G] [ConnectedSpace G] [HWTheory.{0}]
  {S : SubTor G} (hS : S.IsMax) (P : S.Chamber)

open scoped Classical


theorem exactLines : ExactLines hS P := by
  intro m hz
  have d := (dominant_label hS P m).mpr fun a => by rw [hz]; exact le_rfl
  have dn := (dominant_label hS P (-m)).mpr fun a => by
    rw [map_neg, hz, neg_zero]; exact le_rfl
  obtain ⟨x,e⟩ := P.exists_highest hS m.prop d
  have dim : x.dim = 1 := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_one, P.weyl_dimension hS, e]
    apply Finset.prod_eq_one
    intro a ha
    have t : ⟪a, m.val⟫ = 0 :=
      le_antisymm (by simpa using dn a ha) (d a ha)
    rw [inner_add_right, t, zero_add, div_self]
    exact (P.strict_rho hS a ha).ne'
  have val (t : S.S) : x.val.char t.val = S.char m.val t := by
    obtain ⟨n,hn⟩ := Multiset.card_eq_one.mp ((S.card_weights x.val).trans dim)
    have k := P.highest_mem_weights hS x
    rw [e, hn, Multiset.mem_singleton] at k
    simp [S.char_weights, hn, k]
  have norm (g : G) : ‖x.val.char g‖ = 1 := by
    obtain ⟨t,ht⟩ := hS.exists_isConj g
    obtain ⟨k,rfl⟩ := isConj_iff.mp ht.symm
    rw [x.val.char_conj, val]
    exact S.norm_char m.prop t
  have hd : x.val.urep.rep.dim = 1 := by rw [URep.dim_rep]; exact dim
  have det (g) : x.val.char g = x.val.urep.rep.det g := by
    simpa using congrFun (FRep.iso_line hd).char g
  let u (g : G) : Circle := ⟨x.val.char g, mem_sphere_zero_iff_norm.mpr (norm g)⟩
  let c : G →ₜ* Circle :=
    { toFun := u
      map_one' := Subtype.ext (show x.val.char 1 = 1 by rw [det, map_one])
      map_mul' := fun g h => Subtype.ext (show x.val.char (g*h) = x.val.char g * x.val.char h by
        rw [det, det, det, map_mul])
      continuous_toFun := x.val.continuous_char.subtype_mk _ }
  refine ⟨Additive.ofMul c, S.bijective_char.injective ?_⟩
  ext t : 1
  exact (char_low _ _ t).trans (val t)

def peak (x : UDual G) : S.X := ⟨_, P.highest_mem_X hS x⟩

/-- Second weight in a square where the input has label one at a chosen simple root. -/
theorem second_peak (x : UDual G) (a : P.simple)
    (h : label hS P (peak hS P x) a = 1) :
    ∃ y : UDual G,
      peak hS P y = peak hS P x + peak hS P x - simpleRoot P a ∧
      (x.val * x.val).mult y = 1 := by
  have hm := P.highest_mem_X hS x
  have d := P.dominant_highest hS x
  have ha := root_of_simple P a
  have l : ⟪S.coroot a.val, P.highest x⟫ = 1 := by
    change ⟪_, (peak hS P x).val⟫ = _
    rw [← cast_label hS P (peak hS P x) a, h, Int.cast_one]
  obtain ⟨y,e⟩ := P.exists_highest hS
    (S.X.sub_mem (S.X.add_mem hm hm) (S.root_mem_X ha))
    (next_dominant hS P d a.prop l)
  refine ⟨y, Subtype.ext e, ?_⟩
  let := Fintype.ofFinite S.W
  apply Nat.cast_injective (R := ℤ)
  rw [← abs_of_nonneg (a := ((x.val * x.val).mult y : ℤ)) (by positivity),
    ← P.coeff_highest_add_rho hS, e, S.formalChar_mul,
    ← mul_assoc, P.denominator_mul_formalChar hS,
    SubTor.Chamber.alternant, finsum_eq_sum_of_fintype, Finset.sum_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub, S.coeff_formalChar]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · let s : S.W := ⟨S.refl a.val, hS.refl_mem_W ha⟩
    have k : P.highest x + P.highest x - a.val + P.rho -
        (1 : S.W).val (P.highest x + P.rho) = s.val (P.highest x) := by
      change _ - (P.highest x + P.rho) = S.refl _ _
      rw [S.refl_apply, l, one_smul]
      abel
    rw [k, S.count_weights_w, P.count_highest hS]
    simp [SubTor.Chamber.sign, abs_pow]
  · intro w _ hw
    rw [Multiset.count_eq_zero.mpr, Nat.cast_zero, mul_zero]
    intro hwgt
    exact hw (next_select hS P hm d a.prop l w (P.rootLE_highest hS x hwgt))

theorem cartan_peak {J : Type} [Fintype J] (x : UDual G) (y : J → UDual G)
    (h : peak hS P x = ∑ j, peak hS P (y j)) :
    (∏ j, (y j).val).mult x = 1 := by
  apply (SubTor.Chamber.isTopWeight_prod _ _ (fun j => P.highest (y j))
    (fun j _ => P.isTopWeight_highest hS _)).mult_eq hS
  simpa [peak] using congrArg Subtype.val h

theorem center_peak (c : S.X → Circle) (hc : ∀ m n, c (m+n) = c m * c n)
    (h : ∀ a, c (simpleRoot P a) = 1) :
    ∃ z ∈ Subgroup.center G,
      ∀ x : UDual G, x.char z = (c (peak hS P x) : ℂ) * x.char 1 := by
  obtain ⟨t,ht⟩ := realize c hc
  have k : ∀ a ∈ P.simple, S.char a t = 1 := fun a ha =>
    (ht (simpleRoot P ⟨a,ha⟩)).trans (by rw [h]; rfl)
  refine ⟨t.val, center_of hS P t k, fun x => ?_⟩
  change x.val.char _ = _ * x.val.char (1 : S.S).val
  rw [S.char_weights, S.char_weights, ← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl (fun m hm => ?_)
  rw [map_one, mul_one, ← ht]
  exact below_of P t k (S.mem_X_of_mem_weights _ hm) (P.rootLE_highest hS x hm)

theorem Bridge.pull_peak (B : Bridge S S) (h : B.Based P P)
    (x y : UDual G) (hc : ∀ g, y.char g = x.char (B.f g)) :
    peak hS P y = B.pullX (peak hS P x) := by
  have e : S.weights y.val = (S.weights x.val).map B.pull := by
    apply S.weights_eq_of_char_exp
    intro z
    have k : y.val.char (S.exp z).val = x.val.char (B.tor (S.exp z)).val := hc _
    rw [k, B.tor_exp, S.char_exp_weights, Multiset.map_map]
    simp_rw [comp_def, B.inner_pull]
  apply Subtype.ext
  apply (P.isHighest_iff hS y).mp
  constructor
  · rw [e]
    exact Multiset.mem_map.mpr ⟨_, P.highest_mem_weights hS x, rfl⟩
  · rw [e]
    intro m hm
    obtain ⟨n,hn,rfl⟩ := Multiset.mem_map.mp hm
    exact h.pull_le (P.rootLE_highest hS x hn)

namespace Score
variable {hS P} {D : Type} (X : Score hS P D)

def weight (x : UDual G) := X.coords (peak hS P x)

lemma inj_weight : Injective X.weight := fun _ _ e =>
  P.highest_injective hS (congrArg Subtype.val (X.coords.injective e))

lemma dom_weight (v) :
    v ∈ Set.range X.weight ↔ ∀ a, 0 ≤ v (.inl a) := by
  obtain ⟨m,rfl⟩ := X.coords.surjective v
  simp_rw [X.coords_label, ← dominant_label]
  constructor
  · rintro ⟨x,e⟩
    rw [← X.coords.injective e]
    exact P.dominant_highest hS x
  · intro d
    obtain ⟨x,e⟩ := P.exists_highest hS m.prop d
    exact ⟨x, congrArg X.coords (Subtype.ext e)⟩

def root (a : P.simple) := X.coords (simpleRoot P a)

lemma independent : LinearIndependent ℤ X.root := by
  have h : LinearIndependent ℤ (simpleRoot P) :=
    LinearIndependent.of_comp S.X.subtype ((P.li_simple hS).restrict_scalars' ℤ)
  exact h.map' X.coords.toLinearMap (LinearMap.ker_eq_bot.mpr X.coords.injective)

lemma second (a : P.simple) (x : UDual G) (h : X.weight x (.inl a) = 1) :
    ∃ y : UDual G, X.weight y = X.weight x + X.weight x - X.root a ∧
      (x.val * x.val).mult y = 1 := by
  rw [weight, coords_label] at h
  obtain ⟨y,e,k⟩ := second_peak hS P x a h
  exact ⟨y, by rw [weight, e, map_sub, map_add]; rfl, k⟩

lemma cartan {J : Type} [Fintype J] (x : UDual G) (y : J → UDual G)
    (h : X.weight x = ∑ j, X.weight (y j)) :
    (∏ j, (y j).val).mult x = 1 :=
  cartan_peak hS P x y (X.coords.injective (by rw [map_sum]; exact h))

lemma center (c : (P.simple ⊕ D → ℤ) → Circle)
    (hc : ∀ m n, c (m+n) = c m * c n) (h : ∀ a, c (X.root a) = 1) :
    ∃ z ∈ Subgroup.center G, ∀ x : UDual G,
      x.char z = (c (X.weight x) : ℂ) * x.char 1 :=
  center_peak hS P (fun m => c (X.coords m)) (fun m n => by rw [map_add, hc]) h

lemma perm (p : G →ₜ* G) (hp : Bijective p) (τ : Equiv.Perm D)
    (ht : ∀ c d, X.key (linePull p c) (τ d) = X.key c d) :
    ∃ σ : Equiv.Perm P.simple,
      (∀ a i, X.root (σ a) (Equiv.sumCongr σ τ i) = X.root a i) ∧
      ∀ x y : UDual G, (∀ g, y.char g = x.char (p g)) →
        ∀ i, X.weight y (Equiv.sumCongr σ τ i) = X.weight x i := by
  obtain ⟨B,k,h,hk⟩ := Bridge.exists_based hS hS P P p hp.surjective
    (by
      intro g hg
      have e : g = 1 := hp.injective ((show p g = 1 from hg).trans (map_one p).symm)
      rw [e]; exact one_mem _)
  have t (c) : linePull B.f c = linePull p c := by
    apply Additive.toMul.injective
    ext x : 1
    change c.toMul (B.f x) = _
    rw [hk, spin_val, map_mul p, map_mul p, map_inv p, line_conj]
    rfl
  obtain ⟨σ,hr,hσ⟩ := X.equivariant B h τ (by simp_rw [t]; exact ht)
  refine ⟨σ, ?_, ?_⟩
  · intro a i
    rw [root, ← hr]; exact hσ _ _
  · intro x y hc i
    rw [weight, B.pull_peak hS P h x y]
    · exact hσ _ _
    intro g
    rw [hk, ← hc, spin_val]
    exact (y.val.char_conj _ _).symm

end Score
end OAI.NumberTheory.Langlands.BlochKato.GCC.Reed
