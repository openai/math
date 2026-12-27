module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Dual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reciprocity

/-!
# BK exactness for regular pairs
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Hodge
open Module Function

variable {p : Nat.Primes} {K : Base p} {V : CRep ℚ_[p] (GalAbs K)}
  [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]

lemma bkDual_surjective (hv : IsDR K V) (h : NoCrisFixed K (V.tateDual p)) :
    Surjective (bkDual K V) := by
    apply (V.tateEval p).flip.surj_bkDual K hv.tateDual hv h (V.bijective_tateEval_flip p).2
    exact ((V.tateEval p).flip.bijective_cup_right (V.bijective_tateEval_flip p)).2

private lemma exists_split (hv : IsDR K V) (h : NoCrisFixed K V)
    (h' : NoCrisFixed K (V.tateDual p))
    (q : DR K V →ₗ[ℚ_[p]] DR.fil K V 0)
    (hq : ∀ x ∈ DR.fil K V 0, (q x).val = x) :
    ∃ e : DR K V ≃ₗ[ℚ_[p]] V.H1, (∀ x, bkDual K V (e x) = q x) ∧
      ∀ x, q x = 0 → bkExp K V (Tangent.mk K V x) = e x := by
  obtain ⟨l,hl⟩ := (bkDual K V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (bkDual_surjective hv h'))
  let f := ((bkExp K V).comp ((Tangent.mk K V).restrictScalars ℚ_[p])) + l.comp q
  have he x : bkDual K V (f x) = q x := by
    change bkDual K V (_ + l _) = _
    rw [map_add, LinearMap.comp_apply, bkDual_exp hv, zero_add, ← LinearMap.comp_apply, hl]
    rfl
  have he' x (hx : q x = 0) : bkExp K V (Tangent.mk K V x) = f x := by
    change _ = _ + l (q x)
    rw [hx, map_zero, add_zero]
    rfl
  have hi : Injective f := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have hz : q x = 0 := by rw [← he, hx, map_zero]
    have ht : Tangent.mk K V x = 0 := h.bkExp_injective (by rw [he' x hz, hx, map_zero])
    rw [← hq x ((Tangent.mk_eq_zero ..).mp ht), hz]
    rfl
  obtain ⟨e⟩ := same_size_H1_DR hv h.invariants h'.invariants
  have := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact ⟨LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm.finrank_eq).mp hi⟩, he, he'⟩

lemma bkExact (hv : IsDR K V) (h : NoCrisFixed K V)
    (h' : NoCrisFixed K (V.tateDual p)) :
    Exact (bkExp K V) (bkDual K V) := by
  obtain ⟨q,hq⟩ := ((DR.fil K V 0).subtype.restrictScalars ℚ_[p]).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨e,he,he'⟩ := exists_split hv h h' q fun x hx =>
    congrArg Subtype.val (DFunLike.congr_fun hq ⟨x,hx⟩)
  intro y
  constructor
  · obtain ⟨x,rfl⟩ := e.surjective y
    rw [he]
    exact fun hx => ⟨_,he' x hx⟩
  · rintro ⟨x,rfl⟩; exact bkDual_exp hv x

end BSD.Common.Hodge

namespace BSD.Common.Hodge
open Module

variable {p : Nat.Primes} {V : CRep ℚ_[p] (Gp p)}
  [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
  {ι : Type*} {d : Basis ι ℚ_[p] (DR (base p) V)} {w : ι → ℤ}

lemma DR.Adapted.exists_isBK (hd : Adapted (K := base p) d w)
    (hv : IsDR (base p) V) (h : NoCrisFixed (base p) V)
    (h' : NoCrisFixed (base p) (V.tateDual p)) :
    ∃ u, IsBK d w u := by
  classical
  have := d.linearIndependent.finite
  let := Fintype.ofFinite ι
  have ha x : x ∈ DR.fil (base p) V 0 ↔ ∀ i, 0 < w i → d.repr x i = 0 := hd 0 x
  have hb i (hi : w i ≤ 0) : d i ∈ DR.fil (base p) V 0 := (ha _).mpr fun j hj => by
    have ne : i ≠ j := by rintro rfl; exact hj.not_ge hi
    simp [ne]
  let v (i) : (DR.fil (base p) V 0 : Type) := if hi : w i ≤ 0 then ⟨_,hb i hi⟩ else 0
  let q := d.constr ℚ_[p] v
  have hq i : q (d i) = v i := d.constr_basis ..
  have hn i (hi : w i ≤ 0) : (q (d i)).val = d i := by simp [hq, v, hi]
  have hp i (hi : 0 < w i) : q (d i) = 0 := by simp [hq, v, hi.not_ge]
  have he x (hx : x ∈ DR.fil (base p) V 0) : (q x).val = x := by
    rw [← d.sum_repr x, map_sum, Submodule.coe_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_or_gt (w i) 0 with hi | hi
    · rw [map_smul]
      exact congrArg (_ • ·) (hn i hi)
    · simp [(ha _).mp hx i hi]
  obtain ⟨e,hd',hp'⟩ := exists_split hv h h' q he
  exact ⟨d.map e, hd, fun i hi => by rw [Basis.map_apply]; exact hp' _ (hp i hi),
    fun i hi => by rw [Basis.map_apply, hd', hn i hi]⟩

end BSD.Common.Hodge

end OAI.NumberTheory.BirchSwinnertonDyer
