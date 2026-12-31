module

public import OAI.ArithmeticGeometry.Langlands.Adic.Motion
public import OAI.ArithmeticGeometry.Langlands.Adic.Nearest
import OAI.ArithmeticGeometry.Langlands.Adic.SharpRide
import OAI.NumberTheory.Langlands.DerivativeDifferent
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.LocalFieldFinite

/-!
# Motion closure

Here is the monogenicity and different bound input.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands


open Polynomial

variable {p : ℕ} [Fact p.Prime]

private lemma norm_dim {d n : ℕ} (hd : 0 < d) (hn : d ≤ p ^ n) :
    pRad p n ≤ ‖(d : ℚ_[p])‖ := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [pRad, Real.rpow_neg hp.le, Real.rpow_natCast, Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hd.ne'),
    Padic.valuation_natCast, zpow_neg, zpow_natCast]
  apply inv_anti₀ (by positivity)
  exact_mod_cast (Nat.le_of_dvd hd pow_padicValNat_dvd).trans hn

private lemma shallow_derivative {L : Type} [NontriviallyNormedField L]
    [LocalFld L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] {x : integers L} (hx : IntegralGen ℚ_[p] x)
    (n : ℕ) (hn : Module.finrank ℚ_[p] L ≤ p ^ n) :
    Shallow p (aeval (x : L) (derivative (minpoly ℚ_[p] (x : L)))) (1 + n) := by
  have hd : 0 < Module.finrank ℚ_[p] L := Module.finrank_pos
  refine le_trans (b := ‖(Module.finrank ℚ_[p] L : L) * p‖) ?_ ?_
  · rw [pRad_add, pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_one, mul_comm,
      ← map_natCast (algebraMap ℚ_[p] L), ← map_natCast (algebraMap ℚ_[p] L),
      ← map_mul, norm_algebraMap', norm_mul, Padic.norm_p]
    gcongr
    exact norm_dim hd hn
  · rw [← ord_le_ord, hx.ord_derivative, AddValuation.map_mul, ord_p p,
      ← coe_ordInt (show (Module.finrank ℚ_[p] L : L) ≠ 0 by exact_mod_cast hd.ne')]
    have := diffExp_add_one ℚ_[p] L
    have := traceLoss_le_finrank ℚ_[p] L
    exact_mod_cast (show (diffExp ℚ_[p] L : ℤ) ≤ ordInt (Module.finrank ℚ_[p] L : L) + ramIndex ℚ_[p] L from by omega)


private lemma cp_conjugate {f : Polynomial ℚ_[p]} (hi : Irreducible f) (hm : f.Monic)
    {x y : Cp p} (hx : aeval x f = 0) (hy : aeval y f = 0) :
    ∃ g : Gp p, g • x = y := by
  have lift (t : Cp p) (ht : aeval t f = 0) :
      ∃ z : QpBar p, aeval z f = 0 ∧ algebraMap _ (Cp p) z = t := by
    have hx : t ∈ (f.map (algebraMap _ (Cp p))).roots :=
      (mem_roots (hm.map _).ne_zero).mpr (by rwa [IsRoot, eval_map])
    rw [IsScalarTower.algebraMap_eq ℚ_[p] (QpBar p) (Cp p), ← map_map,
      (IsAlgClosed.splits _).roots_map] at hx
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp hx
    refine ⟨z, ?_, he⟩
    have := (mem_roots (hm.map _).ne_zero).mp hz
    rwa [IsRoot, eval_map] at this
  obtain ⟨a, ha, rfl⟩ := lift x hx
  obtain ⟨b, hb, rfl⟩ := lift y hy
  rw [minpoly.eq_of_irreducible_of_monic hi hb hm] at ha
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic b) ha
  exact ⟨g, by rw [Cp.smul_algebraMap, ← hg]; rfl⟩


set_option backward.isDefEq.respectTransparency.types false in
private lemma split_ball {f : Polynomial ℚ_[p]} (hi : Irreducible f) (hm : f.Monic)
    {a : unitBall (Cp p)} (ha : aeval a.val f = 0)
    (F : Polynomial (unitBall (Cp p)))
    (hf : F.map (unitBall _).subtype = f.map (algebraMap _ _)) :
    ∃ s : Multiset (unitBall (Cp p)), s.Nodup ∧
      (∀ b ∈ s, ∃ g, ballGalois g a = b) ∧
      F = (s.map (fun b => X - C b)).prod := by
  classical
  let f' := f.map (algebraMap _ (Cp p))
  have h' : f'.Monic := hm.map _
  have root (b) (hb : b ∈ f'.roots) : ∃ g : Gp p, g • a.val = b := by
    apply cp_conjugate hi hm ha
    have := (mem_roots h'.ne_zero).mp hb
    rwa [IsRoot, show f' = f.map _ from rfl, eval_map] at this
  let lift := Function.invFun (unitBall (Cp p)).subtype
  let s := f'.roots.map lift
  have hs : s.map (unitBall _).subtype = f'.roots := by
    rw [show s = f'.roots.map lift from rfl, Multiset.map_map]
    refine Eq.trans (Multiset.map_congr rfl (g := id) ?_) (Multiset.map_id _)
    intro b hb
    obtain ⟨g, rfl⟩ := root b hb
    exact Function.invFun_eq ⟨ballGalois g a, rfl⟩
  refine ⟨s, Multiset.Nodup.of_map (unitBall _).subtype ?_, ?_, ?_⟩
  · rw [hs]
    exact nodup_roots hi.separable.map
  · intro b hb
    obtain ⟨g, hg⟩ := root b (hs ▸ Multiset.mem_map.mpr ⟨b, hb, rfl⟩)
    exact ⟨g, Subtype.ext hg⟩
  · apply map_injective (unitBall _).subtype Subtype.val_injective
    rw [hf, Polynomial.map_multiset_prod]
    refine ((IsAlgClosed.splits f').eq_prod_roots_of_monic h').trans ?_
    rw [← hs]
    simp

public theorem monogenic : Monogenic where
  exists_basis {p} _ L _ := by
    obtain ⟨x, hx⟩ := exists_integralGen ℚ_[p] L
    let up : integers L →ₐ[integers ℚ_[p]] (integers (Cp p)) :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let a : unitBall (Cp p) := up x
    let f : Polynomial (unitBall ℚ_[p]) := minpoly (integers ℚ_[p]) x
    let f' := minpoly ℚ_[p] x.val
    let inc := (unitBall (Cp p)).subtype
    have hf : (over f).map inc = f'.map (algebraMap _ _) := by
      unfold f f' over
      erw [← integers.map_minpoly, map_map, map_map]
      rfl
    have hv (h : Polynomial (integers ℚ_[p])) :
        (over h).eval a = up (aeval x h) := by
      erw [over, eval_map, ← aeval_algHom_apply]
      rfl
    refine ⟨a, x.val.property, f, ?_, ?_, ?_, ?_⟩
    · exact (hv _).trans (by rw [minpoly.aeval, map_zero]; rfl)
    · intro y hy
      let t : integers L := ⟨⟨_, hy⟩, y.property⟩
      obtain ⟨h, hh⟩ := hx.exists_polynomial t
      exact ⟨h, (hv _).trans (by rw [hh]; rfl)⟩
    · intro n hn
      have he : inc ((derivative (over f)).eval a) = L.val (aeval x.val (derivative f')) := by
        rw [← eval₂_at_apply, ← eval_map, ← derivative_map, hf,
          derivative_map, eval_map, ← aeval_algHom_apply]
        rfl
      change Shallow p (inc _) _
      rw [he]
      exact shallow_derivative hx n hn
    · have hx' := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x.val
      refine split_ball (minpoly.irreducible hx') (minpoly.monic hx') ?_ _ hf
      rw [show a.val = L.val x.val by rfl, aeval_algHom_apply, minpoly.aeval, map_zero]

public theorem motionFinal : Motion := by
  have := monogenic
  exact motion

end OAI.ArithmeticGeometry.Langlands.Adic
