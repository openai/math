module

public import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
public import OAI.NumberTheory.Langlands.GaloisMap
public import OAI.GroupTheory.Langlands.TopAb
public import OAI.NumberTheory.Langlands.ArchGalois
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Abelian Galois images distinguish minus arch places
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open GroupTheory.Langlands Langlands

open _root_.NumberField InfinitePlace Langlands.NumberField.InfinitePlace

variable {F : Type} [Field F] [NumberField F] {v w : InfinitePlace F}

omit [NumberField F] in
lemma action_sqrt {σ τ : AbsGal F} (h : TopAb.mk _ σ = TopAb.mk _ τ)
    {a : F} {x : AlgClosure F} (hx : x ^ 2 = algebraMap F _ a) :
    σ x = τ x := by
  let H := MulAction.stabilizer (AbsGal F) x
  have pm (g : AbsGal F) : g x = x ∨ g x = -x :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hx,g.commutes])
  have c : commutator (AbsGal F) ≤ H := by
    rw [commutator_def,Subgroup.commutator_le]
    intro g _ f _
    have he : g⁻¹ (f⁻¹ x) = f⁻¹ (g⁻¹ x) := by
      rcases pm (g⁻¹) with h1|h1 <;> rcases pm (f⁻¹) with h2|h2 <;>
        simp only [h1,h2,map_neg]
    change g (f (g⁻¹ (f⁻¹ x))) = x
    rw [he]
    simp
  have c' := Subgroup.topologicalClosure_minimal _ c
    (H.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral x))
  rw [← (TopAb.isTopAb_mk _).ker] at c'
  have hf : τ⁻¹ * σ ∈ H :=
    c' (show TopAb.mk _ (τ⁻¹ * σ) = 1 from by rw [map_mul,map_inv,h,inv_mul_cancel])
  simpa using congrArg τ (show τ⁻¹ (σ x) = x from hf)

variable {i : ClosureHom F v.Comp} {j : ClosureHom F w.Comp}
  {s : AbsGal v.Comp} {t : AbsGal w.Comp}

lemma real_of_ne (hs : s ≠ 1) : v.IsReal :=
  v.isReal_or_isComplex.resolve_right fun hv =>
    hs (AbsGal.eq_one_of_complex (v.absDegree_comp.trans (mult_isComplex ⟨v,hv⟩)) s)

private lemma sign (hi : i.base = algebraMap F v.Comp) (hs : s ≠ 1)
    {a : F} {x : AlgClosure F} (hx : x ^ 2 = algebraMap F _ a) :
    i.galMap s x = x ↔ 0 ≤ embedding_of_isReal (real_of_ne hs) a := by
  let e := v.realCompEquiv (real_of_ne hs)
  rw [← i.bar.injective.eq_iff,i.bar_galMap, ← realCompEquiv_algebraMap]
  let k := algebraMap v.Comp (AlgClosure v.Comp)
  have he : i.bar x ^ 2 = k (algebraMap F v.Comp a) := by
    rw [← map_pow,hx,i.commutes,hi]
  constructor
  · intro h
    have hf (σ : AbsGal v.Comp) : σ (i.bar x) = i.bar x := by
      by_cases hh : σ = 1
      · rw [hh]; rfl
      rwa [AbsGal.eq_archConj_of_ne hh,← AbsGal.eq_archConj_of_ne hs]
    obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hf
    have : y ^ 2 = algebraMap F v.Comp a := k.injective (by rw [map_pow,hy,he])
    rw [← this, map_pow]
    exact sq_nonneg _
  · intro h
    obtain ⟨y,hy⟩ := e.surjective (Real.sqrt (e (algebraMap F v.Comp a)))
    have : y ^ 2 = algebraMap F v.Comp a := by
      apply (show Function.Injective e from e.injective)
      rw [map_pow,hy]
      exact Real.sq_sqrt h
    have : i.bar x ^ 2 = k y ^ 2 := by rw [he,← map_pow,this]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with hy|hy
    · rw [hy]; exact s.commutes y
    · rw [hy,map_neg]; exact congrArg _ (s.commutes y)

lemma ab_nontrivial (hi : i.base = algebraMap F v.Comp) (hs : s ≠ 1) :
    TopAb.mk _ (i.galMap s) ≠ 1 := by
  intro h
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap F (AlgClosure F) (-1)) (show 0 < 2 by decide)
  rw [← map_one (TopAb.mk _)] at h
  have := (sign hi hs hx).mp (action_sqrt h hx)
  norm_num at this

lemma ab_separates (hi : i.base = algebraMap F v.Comp) (hj : j.base = algebraMap F w.Comp)
    (hs : s ≠ 1) (h : TopAb.mk _ (i.galMap s) = TopAb.mk _ (j.galMap t)) :
    v = w := by
  have ht : t ≠ 1 := fun hh => ab_nontrivial hi hs (by rw [h,hh,map_one,map_one])
  refine DFunLike.ext _ _ fun a => ?_
  rw [← norm_embedding_of_isReal (real_of_ne hs), ← norm_embedding_of_isReal (real_of_ne ht)]
  congr 1
  have hh (q : ℚ) : q ≤ embedding_of_isReal (real_of_ne hs) a ↔
      q ≤ embedding_of_isReal (real_of_ne ht) a := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq
      (algebraMap F (AlgClosure F) (a - q)) (show 0 < 2 by decide)
    have h1 := sign hi hs hx
    rw [action_sqrt h hx, sign hj ht hx] at h1
    simpa [sub_nonneg] using h1.symm
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    exact hq.not_ge ((hh q).mpr hq'.le)
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
    exact hq.not_ge ((hh q).mp hq'.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
