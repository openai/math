module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DCapture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR.FixedMod

/-!
# Adapted bases and weights

First, for any chain of subspaces of a finite-dimensional space,
there is a basis simultaneously compatible with them: minimize
the sum of a cost (a dimension), and use basis exchange.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge
open Module Function

namespace ChainBasis

variable {R M ι : Type*} [Field R] [AddCommGroup M] [Module R M] [Fintype ι]

lemma exchange [DecidableEq ι] (b : Basis ι R M) (i : ι) (x : M)
    (hx : b.repr x i ≠ 0) :
    ∃ a : Basis ι R M, (a : ι → M) = update b i x := by
  have := Module.Finite.of_basis b
  suffices h : LinearIndependent R (update b i x) from
    ⟨basisOfLinearIndependentOfCardEqFinrank' _ h (finrank_eq_card_basis b).symm,
     coe_basisOfLinearIndependentOfCardEqFinrank' ..⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have he := congrArg (b.coord i) hc
  rw [map_sum, map_zero, Finset.sum_eq_single i, update_self, map_smul] at he
  · have hi : c i = 0 := (mul_eq_zero.mp he).resolve_right hx
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    rw [← hc]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases h : j = i
      · simp [h,hi]
      · rw [update_of_ne h]
  · intro j _ h
    rw [map_smul, update_of_ne h, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_eq_of_ne h.symm, smul_zero]
  · simp

lemma simultaneous {C : Set (Submodule R M)} (hC : IsChain (· ≤ ·) C) (b₀ : Basis ι R M) :
    ∃ b : Basis ι R M, ∀ N ∈ C, ∀ x, x ∈ N ↔ ∀ i, b i ∉ N → b.repr x i = 0 := by
  classical
  have := Module.Finite.of_basis b₀
  let S (x : M) := sInf {N ∈ C | x ∈ N}
  have hS (x) : x ∈ S x := Submodule.mem_sInf.mpr (fun _ h => h.2)
  let cost (b : Basis ι R M) := ∑ i, finrank R (S (b i))
  obtain ⟨b,_,hb⟩ := (measure cost).wf.has_min Set.univ ⟨b₀,trivial⟩
  refine ⟨b, fun N hN x => ?_⟩
  constructor
  · intro hx i hi
    by_contra he
    obtain ⟨a,ha⟩ := exchange b i x he
    have hlt : S x < S (b i) := by
      refine lt_of_le_of_lt (b := N) (sInf_le ⟨hN,hx⟩) (lt_of_le_not_ge ?_
        (fun h => hi (h (hS _))))
      refine le_sInf ?_
      rintro P ⟨hP,h⟩
      exact (hC.total hN hP).resolve_right (fun e => hi (e h))
    have hc : finrank R (S (a i)) < finrank R (S (b i)) := by
      rw [ha, update_self]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    apply hb a trivial
    change cost a < cost b
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, hc⟩
    rcases eq_or_ne j i with rfl|h
    · exact hc.le
    · rw [ha, update_of_ne h]
  · intro h
    rw [← b.sum_repr x]
    refine N.sum_mem fun i _ => ?_
    by_cases hi : b i ∈ N
    · exact N.smul_mem _ hi
    · rw [h i hi, zero_smul]
      exact N.zero_mem

end ChainBasis

variable {p : Nat.Primes}

namespace Periods
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

lemma fil_sep {x : Periods p V} (hx : ∀ i, x ∈ fil p V i) : x = 0 :=
  ext fun l => BDR.fil_sep fun i => hx i l

variable [Module.Finite ℚ_[p] V]

lemma exists_fil (x : Periods p V) : ∃ i, x ∈ fil p V i := by
  induction x using induction with
  | add a b ha hb =>
    obtain ⟨i,ha⟩ := ha
    obtain ⟨j,hb⟩ := hb
    exact ⟨min i j, Submodule.add_mem _ (fil_anti p V (min_le_left ..) ha)
      (fil_anti p V (min_le_right ..) hb)⟩
  | term c v =>
    obtain ⟨i,h⟩ := BDR.exists_fil c
    exact ⟨i,smul_pure_mem_fil h v⟩

lemma exists_pole {x : Periods p V} (hx : x ≠ 0) :
    ∃ n, ∀ a, x ∈ fil p V (-a) ↔ n ≤ a := by
  have hn : ¬∀ i, x ∈ fil p V i := fun h => hx (fil_sep h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨j,hj,hj'⟩ := Int.exists_greatest_of_bdd
    ⟨i, fun _ h => le_of_not_ge (fun e => hi (fil_anti p V e h))⟩ (exists_fil x)
  exact ⟨-j, fun a => by rw [neg_le]; exact ⟨hj' _, fun h => fil_anti p V h hj⟩⟩

end Periods

variable {K : Base p} {V : CRep ℚ_[p] (GalAbs K)} {ι : Type*}

attribute [local instance] D.drFinite

namespace DR

lemma adapted_exists [Fintype ι] [Module.Finite ℚ_[p] V]
    (h : finrank K (DR K V) = Fintype.card ι) :
    ∃ (b : Basis ι K (DR K V)) (w : ι → ℤ), Adapted b w := by
  let b₀ := (finBasisOfFinrankEq _ _ h).reindex (Fintype.equivFin ι).symm
  obtain ⟨b,hb⟩ := ChainBasis.simultaneous (fil_anti K V).isChain_range b₀
  have hn (i) : ∃ n, ∀ a, b i ∈ fil K V (-a) ↔ n ≤ a :=
    Periods.exists_pole (x := (b i).val) (fun e => b.ne_zero i (D.ext e))
  choose w hw using hn
  exact ⟨b,w,fun a x => by
    simpa only [hw, not_le] using hb _ (Set.mem_range_self (-a)) x⟩

namespace Adapted

variable {b : Basis ι K (DR K V)} {w : ι → ℤ} (h : Adapted b w)
include h

lemma mem_iff (i : ι) (a : ℤ) : b i ∈ fil K V (-a) ↔ w i ≤ a := by
  classical
  rw [h]
  constructor
  · intro he
    exact le_of_not_gt (fun hl => by simpa using he i hl)
  · intro hi j hj
    rw [Basis.repr_self, Finsupp.single_eq_of_ne (ne_of_apply_ne w (hi.trans_lt hj).ne')]

lemma mem (i : ι) : b i ∈ fil K V (-w i) := (h.mem_iff i _).mpr le_rfl

lemma fil_eq_span (a : ℤ) :
    fil K V (-a) = Submodule.span K (Set.range (b ∘ (Subtype.val : {i // w i ≤ a} → ι))) := by
  apply le_antisymm
  · intro x hx
    refine Submodule.span_mono ?_ (b.mem_span_repr_support x)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨⟨i, le_of_not_gt (fun e => Finsupp.mem_support_iff.mp hi ((h a x).mp hx i e))⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact (h.mem_iff i _).mpr hi

lemma fil_eq_top_iff (a : ℤ) : fil K V (-a) = ⊤ ↔ ∀ i, w i ≤ a := by
  refine ⟨fun e i => (h.mem_iff i _).mp (by rw [e]; trivial), fun e => ?_⟩
  exact top_unique fun x _ => (h a x).mpr fun i hi => ((e i).not_gt hi).elim

lemma fil_eq_bot_iff (a : ℤ) : fil K V (-a) = ⊥ ↔ ∀ i, a < w i := by
  constructor
  · intro e i
    refine lt_of_not_ge fun hi => ?_
    have := (h.mem_iff i _).mpr hi
    rw [e, Submodule.mem_bot] at this
    exact b.ne_zero i this
  · intro e
    refine bot_unique fun x hx => ?_
    rw [Submodule.mem_bot]
    exact b.ext_elem fun i => by rw [(h a x).mp hx i (e i), map_zero]; rfl

lemma weights_iff_bounds (lo hi : ℤ) : Weights K V lo hi ↔ ∀ i, lo ≤ w i ∧ w i ≤ hi := by
  rw [Weights, h.fil_eq_top_iff, ← neg_sub lo, h.fil_eq_bot_iff, and_comm, ← forall_and]
  exact forall_congr' fun i => and_congr_left' (by omega)

variable [Fintype ι]

lemma finrank_fil (a : ℤ) :
    finrank K (fil K V (-a)) = Fintype.card {i // w i ≤ a} := by
  rw [h.fil_eq_span]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

lemma weightMult_eq (a : ℤ) :
    weightMult K V a = Fintype.card {i // w i = a} := by
  rw [weightMult, h.finrank_fil, ← neg_sub a, h.finrank_fil]
  have e : Fintype.card {i // w i ≤ a} =
      Fintype.card {i // w i = a} + Fintype.card {i // w i ≤ a - 1} := by
    simp only [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> omega
  omega

lemma sum_weightMult (f : ℤ → ℤ) :
    (∑ᶠ a : ℤ, f a * weightMult K V a) = ∑ i, f (w i) := by
  have e (a : ℤ) : f a * weightMult K V a = ∑ i, if w i = a then f a else 0 := by
    rw [h.weightMult_eq, Fintype.card_subtype, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image w)]
  · simp only [e]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      simp [Finset.mem_image_of_mem w (Finset.mem_univ i)]
  · intro a ha
    by_contra hn
    apply ha
    refine (e a).trans ?_
    exact Finset.sum_eq_zero fun i hi => _root_.ite_eq_right fun he => hn (Finset.mem_image.mpr ⟨i, hi, he⟩)

lemma totalWeight_sum : totalWeight K V = ∑ i, w i :=
  h.sum_weightMult (fun a => a)

end Adapted
end DR

open CategoryTheory
variable {W : CRep ℚ_[p] (GalAbs K)}

lemma DR.fil_map_iso (e : V ≅ W) (i : ℤ) :
    (fil K V i).map (map K e.hom) = fil K W i := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact map_mem_fil K e.hom hx
  · intro x hx
    exact ⟨map K e.inv x, map_mem_fil _ _ hx, (D.mapIso .dr K e).apply_symm_apply x⟩

lemma Weights.of_iso {lo hi : ℤ} (h : Weights K V lo hi) (e : V ≅ W) :
    Weights K W lo hi := by
  constructor
  · rw [← DR.fil_map_iso e, h.1, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (D.mapIso .dr K e).surjective
  · rw [← DR.fil_map_iso e, h.2, Submodule.map_bot]

lemma weightMult_iso (e : V ≅ W) : weightMult K V = weightMult K W := by
  have he (i) : finrank K (DR.fil K V i) = finrank K (DR.fil K W i) := by
    let g : DR K V ≃ₗ[K] DR K W := D.mapIso .dr K e
    exact (g.ofSubmodules _ _ (DR.fil_map_iso e i)).finrank_eq
  ext
  rw [weightMult, weightMult, he, he]

lemma totalWeight_of_iso (e : V ≅ W) : totalWeight K V = totalWeight K W := by
  rw [totalWeight, totalWeight, weightMult_iso e]

end BSD.Common.Hodge

/-!
# Filtered comparison

For an adapted basis of de Rham periods, the filtration induced
from B_dR remains adapted on extending scalars from K to B_dR
(allowing filtration shifts for the orders of coefficients).

Our proof goes directly by minimal relations modulo a filtration
step. A relation violating the theorem could be scaled so some
coefficient is 1 (where filtration would predict positive order).
Then applying G and subtracting produces shorter relations.
By induction, the coefficients were invariant modulo the
predicted filtration, hence could be replaced by constants:
contradiction with adaptedness over K.

For an admissible representation this also means our linear
retraction (`capture`) preserves the filtration. This gives
strictness on surjections.
-/

namespace BSD.Common.Hodge
open CategoryTheory Module Function

variable {p : Nat.Primes} {K : Base p}
    {V W : CRep ℚ_[p] (GalAbs K)} {ι : Type*}

attribute [local instance] D.drFinite

lemma Periods.gal_fil (g : GalAbs K) {i : ℤ} {x : Periods p V} (hx : x ∈ fil p V i) :
    gal K V g x ∈ fil p V i :=
  fun _ => BDR.stable_fil _ (hx _)

namespace DR.Adapted
variable {b : Basis ι K (DR K V)} {w : ι → ℤ}
  (hb : Adapted b w)
include hb

private lemma forward {s : Finset ι} {a : ℤ} {d : ι → BDR p}
    (h : ∀ i ∈ s, d i ∈ BDR.fil p (a + w i)) :
    ∑ i ∈ s, d i • (b i).val ∈ Periods.fil p V a :=
  Submodule.sum_mem _ fun i hi => by
    simpa using Periods.smul_mem_fil (x := (b i).val) (h i hi)
      ((DR.mem_fil ..).mp (hb.mem i))

private lemma of_invariant {s : Finset ι} {a : ℤ} {d : ι → BDR p}
    (h : ∑ i ∈ s, d i • (b i).val ∈ Periods.fil p V a)
    (hd : ∀ i ∈ s, ∀ g, K.iota g • d i - d i ∈ BDR.fil p (a + w i))
    (j : ι) (hj : j ∈ s) :
    d j ∈ BDR.fil p (a + w j) := by
  classical
  choose! c hc using fun i hi => BDR.fixed_mod_fil K (hd i hi)
  have hs := hb.forward hc
  simp only [sub_smul, IsScalarTower.algebraMap_smul, Finset.sum_sub_distrib] at hs
  have he : ∑ i ∈ s, c i • b i ∈ DR.fil K V (- -a) := by
    rw [neg_neg, DR.mem_fil, D.val_sum]
    simp only [D.val_smul]
    simpa using (Periods.fil _ _ _).sub_mem h hs
  suffices h' : algebraMap _ (BDR p) (c j) ∈ BDR.fil p (a + w j) by
    simpa using (BDR.fil _ _).add_mem (hc j hj) h'
  rw [Embedded.algebraMap_mem_fil_iff]
  refine or_iff_not_imp_left.mpr fun hn => ?_
  simpa [Finsupp.single_apply, hj] using (hb _ _).mp he j (by omega)

lemma sum_mem_fil (s : Finset ι) (a : ℤ) (c : ι → BDR p) :
    (∑ i ∈ s, c i • (b i).val ∈ Periods.fil p V a) ↔
      ∀ i ∈ s, c i ∈ BDR.fil p (a + w i) := by
  classical
  refine ⟨?_, hb.forward⟩
  induction s using Finset.strongInductionOn generalizing a c with | _ s ih =>
  intro h j hj
  by_contra hn
  let d i := (c j)⁻¹ * c i
  have hj' : d j = 1 := inv_mul_cancel₀ (fun e => hn (e ▸ Submodule.zero_mem _))
  have hd : ∑ i ∈ s, d i • (b i).val ∈ Periods.fil p V (1 - w j) := by
    simp only [d, mul_smul, ← Finset.smul_sum]
    convert Periods.smul_mem_fil (BDR.inv_mem_fil_of_not hn) h using 2
    omega
  suffices d j ∈ BDR.fil p (1 - w j + w j) by
    rw [hj', BDR.one_mem_fil_iff] at this
    omega
  refine hb.of_invariant hd ?_ j hj
  intro i hi g
  by_cases hij : i = j
  · rw [hij, hj', smul_one, sub_self]
    exact Submodule.zero_mem _
  refine ih (s.erase j) (Finset.erase_ssubset hj) (1 - w j)
    (fun r => K.iota g • d r - d r) ?_ i (Finset.mem_erase.mpr ⟨hij,hi⟩)
  rw [Finset.sum_erase_eq_sub hj, hj', smul_one, sub_self, zero_smul, sub_zero]
  simp only [sub_smul, Finset.sum_sub_distrib]
  refine Submodule.sub_mem _ ?_ hd
  simpa only [map_sum, Periods.gal_smul, show ∀ r, _ from fun r => (b r).property.1 g] using
    Periods.gal_fil g hd

lemma mem_fil_sum [Fintype ι] (a : ℤ) (c : ι → BDR p) :
    (∑ i, c i • (b i).val ∈ Periods.fil p V a) ↔
      ∀ i, c i ∈ BDR.fil p (a + w i) := by
  simp [hb.sum_mem_fil]

lemma comparison_mem_fil (h : IsDR K V) (a : ℤ) (x : Periods p V) :
    x ∈ Periods.fil p V a ↔ ∀ i, (h.comparison b).repr x i ∈ BDR.fil p (a + w i) := by
  have := h.finite
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  conv_lhs => rw [← (h.comparison b).sum_repr x]
  simp only [h.comparison_apply, hb.mem_fil_sum]

lemma comparison_pure (h : IsDR K V) (v : V) (i : ι) :
    (h.comparison b).repr (Periods.pure p V v) i ∈ BDR.fil p (w i) := by
  simpa only [zero_add] using (hb.comparison_mem_fil h 0 _).mp (Periods.pure_mem_fil p v) i

end DR.Adapted

namespace IsDR

lemma capture_fil (h : IsDR K V) {a : ℤ} {x : Periods p V} (hx : x ∈ Periods.fil p V a) :
    h.capture x ∈ DR.fil K V a := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  rw [← neg_neg a, hb]
  intro i hi
  rw [h.repr_capture]
  exact Embedded.constant_eq_zero _ (BDR.fil_anti p (by omega)
    ((hb.comparison_mem_fil h a x).mp hx i))

lemma lift_fil (h : IsDR K V) {f : V ⟶ W} (hf : Surjective f.hom)
    {a : ℤ} {x : DR K W} (hx : x ∈ DR.fil K W a) :
    ∃ y ∈ DR.fil K V a, DR.map K f y = x := by
  obtain ⟨s,hs⟩ := f.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨h.capture (Periods.map p s x.val), h.capture_fil (Periods.map_mem_fil s hx), ?_⟩
  rw [DR.map, ← h.capture_map (h.surj f hf), ← Periods.map_comp, hs, Periods.map_id,
      IsAdm.capture_val]

end IsDR

lemma DR.Adapted.res {b : Basis ι K (DR K V)} {w : ι → ℤ} (hb : Adapted b w)
    (h : IsDR K V) (L : Base p) (hl : K ≤ L) :
    Adapted (h.resBasis b L hl) w := by
  have := h.finite
  have := b.linearIndependent.finite
  let := Fintype.ofFinite ι
  intro a x
  let c := (h.resBasis b L hl).repr x
  have hx : (∑ i, algebraMap _ (BDR p) (c i) • (b i).val) = x.val := by
    have e := congrArg D.val ((h.resBasis b L hl).sum_repr x)
    simp only [D.val_sum, D.val_smul, h.resBasis_apply] at e
    simp only [IsScalarTower.algebraMap_smul]
    exact e
  rw [DR.mem_fil, ← hx]
  change _ ∈ Periods.fil p V _ ↔ _
  rw [hb.mem_fil_sum]
  exact forall_congr' fun i => by
    rw [Embedded.algebraMap_mem_fil_iff, or_iff_not_imp_left]
    exact imp_congr_left (by omega)

lemma IsDR.weightMult_res (h : IsDR K V) (L : Base p) (hl : K ≤ L) :
    weightMult L (V.res (K.res L hl)) = weightMult K V := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  ext
  rw [hb.weightMult_eq, (hb.res h L hl).weightMult_eq]

lemma IsDR.totalWeight_res (h : IsDR K V) (L : Base p) (hl : K ≤ L) :
    totalWeight L (V.res (K.res L hl)) = totalWeight K V := by
  rw [totalWeight, totalWeight, h.weightMult_res]

variable {lo hi : ℤ}

lemma IsDR.weights_res_iff (h : IsDR K V) (L : Base p) (hl : K ≤ L) :
    Weights L (V.res (K.res L hl)) lo hi ↔ Weights K V lo hi := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  rw [hb.weights_iff_bounds, (hb.res h L hl).weights_iff_bounds]

lemma Weights.res (hw : Weights K V lo hi) (h : IsDR K V) (L : Base p) (hl : K ≤ L) :
    Weights L (V.res (K.res L hl)) lo hi :=
  (h.weights_res_iff L hl).mpr hw

lemma weights_iff_periods :
    Weights K V lo hi ↔ ∀ x ∈ DR.space K V, x ∈ Periods.fil p V (-hi) ∧
      (x ∈ Periods.fil p V (1-lo) → x = 0) := by
  constructor
  · intro h x hx
    let y : DR K V := ⟨x,hx⟩
    refine ⟨show y ∈ DR.fil _ _ _ from h.1.symm ▸ trivial, fun hm => ?_⟩
    have : y ∈ DR.fil K V (1-lo) := hm
    rw [h.2, Submodule.mem_bot] at this
    exact congrArg D.val this
  · intro h
    exact ⟨top_unique fun x _ => (h _ x.property).1, bot_unique fun x hx =>
      by rw [Submodule.mem_bot]; exact D.ext ((h _ x.property).2 hx)⟩

lemma Weights.of_res {L : Base p} {hl : K ≤ L}
    (hw : Weights L (V.res (K.res L hl)) lo hi) : Weights K V lo hi :=
  weights_iff_periods.mpr fun _ hx =>
    weights_iff_periods.mp hw _ (D.mem_space_res .dr K V L hl hx)

lemma Weights.resBase {V : CRep ℚ_[p] (Gp p)}
    (hw : Weights (base p) V lo hi) (h : IsDR (base p) V) (L : Base p) :
    Weights L (V.res L.iota) lo hi := by
  rw [← L.res_base]
  exact hw.res h _ _

lemma Weights.of_injective (hw : Weights K V lo hi) (f : W →ₗ[ℚ_[p]] V)
    (hc : ∀ g x, f (W.ρ g x) = V.ρ g (f x)) (hf : Injective f) :
    Weights K W lo hi := by
  obtain ⟨s,hs⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  rw [weights_iff_periods]
  intro x hx
  have h := weights_iff_periods.mp hw _ (D.map_mem .dr K f hc hx)
  have e : Periods.map p s (Periods.map p f x) = x := by
    rw [← Periods.map_comp, hs, Periods.map_id]
  refine ⟨e ▸ Periods.map_mem_fil s h.1, fun hm => ?_⟩
  rw [← e, h.2 (Periods.map_mem_fil f hm), map_zero]

lemma Weights.inj (hw : Weights K V lo hi) (f : W ⟶ V) (hf : Injective f.hom) :
    Weights K W lo hi := hw.of_injective _ f.comm hf

lemma Weights.surj (hw : Weights K V lo hi) (h : IsDR K V)
    (f : V ⟶ W) (hf : Surjective f.hom) : Weights K W lo hi := by
  constructor
  · refine top_unique fun x _ => ?_
    obtain ⟨y,rfl⟩ := h.surjective_map hf x
    exact DR.map_mem_fil K f (by rw [hw.1]; trivial)
  · refine bot_unique fun x hx => ?_
    obtain ⟨y,hy,rfl⟩ := h.lift_fil hf hx
    rw [hw.2, Submodule.mem_bot] at hy
    rw [Submodule.mem_bot, hy, map_zero]

namespace DR
variable (K V)

/-- Span of periods with bounds: periods in Fil(-hi) with coefficients in Fil(lo).
That these can produce all pure vectors characterizes de Rham representations
with weights in [lo,hi]. -/
@[expose] def block (lo hi : ℤ) : Submodule ℚ_[p] (Periods p V) :=
  D.gen (k := .dr) (K := K) ((BDR.fil p lo).restrictScalars ℚ_[p]) (fil K V (-hi))

variable {K V}

lemma mem_block {c : BDR p} (hc : c ∈ BDR.fil p lo)
    {x : DR K V} (hx : x ∈ fil K V (-hi)) :
    c • x.val ∈ block K V lo hi :=
  D.mem_gen hc hx

@[elab_as_elim] lemma block_induction {P : Periods p V → Prop}
    (y : Periods p V) (hy : y ∈ block K V lo hi)
    (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c ∈ BDR.fil p lo, ∀ x ∈ fil K V (-hi), P (c • x.val)) :
    P y :=
  D.gen_induction y hy add term

end DR

lemma Weights.pure_mem (hw : Weights K V lo hi) (h : IsDR K V) (v : V) :
    Periods.pure p V v ∈ DR.block K V lo hi := by
  have := h.finite
  obtain ⟨b,w,hb⟩ := DR.adapted_exists (K := K) (V := V) (Fintype.card_fin _).symm
  rw [← (h.comparison b).sum_repr (Periods.pure p V v)]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h.comparison_apply]
  exact DR.mem_block
    (BDR.fil_anti p ((hb.weights_iff_bounds ..).mp hw i).1 (hb.comparison_pure h v i))
    (by rw [hw.1]; trivial)

lemma of_block [Module.Finite ℚ_[p] V]
    (hs : ∀ v, Periods.pure p V v ∈ DR.block K V lo hi) :
    IsDR K V ∧ Weights K V lo hi := by
  unfold DR.block at hs
  have h : IsDR K V := D.of_gen (fun _ _ => trivial) hs
  refine ⟨h,h.top_of_gen hs, bot_unique fun x hx => ?_⟩
  rw [Submodule.mem_bot]
  rw [← h.capture_val x]
  refine h.capture_zero_of_gen (C := (BDR.fil p 1).restrictScalars ℚ_[p]) (fun _ he => he)
    (D.gen_of_pure hs ?_)
  intro l c hc
  have h1 : x.val l ∈ BDR.fil p (1-lo) := hx l
  have h2 : c ∈ BDR.fil p lo := hc
  change x.val l * c ∈ BDR.fil p 1
  simpa only [sub_add_cancel] using BDR.mul_mem_fil h1 h2

lemma isDR_weights_iff [Module.Finite ℚ_[p] V] :
    IsDR K V ∧ Weights K V lo hi ↔ ∀ v, Periods.pure p V v ∈ DR.block K V lo hi :=
  ⟨fun h => h.2.pure_mem h.1, of_block⟩

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
