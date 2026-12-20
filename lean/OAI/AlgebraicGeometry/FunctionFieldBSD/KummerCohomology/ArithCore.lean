module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.SemiTrace
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Purity
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.EtAbsolute
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.TracePD
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Frobenius
import OAI.NumberTheory.Transcendence.PeriodRelations.FrobFixed.Points

/-!
# Arithmetic trace and weight over an algebraic closure
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass


variable {E : Type} [Field E]

lemma inv_weight [CharZero E] {q : ℕ} {i : ℤ}
    {V : Type*} [AddCommGroup V] [Module E V] [Module.Finite E V]
    {f g : Module.End E V} (hf : PurePoly q i f.charpoly)
    (h : f ∘ₗ g = LinearMap.id)
    (j : E →+* ℂ) {x : ℂ} (hx : (g.charpoly.map j).IsRoot x) :
    ‖x‖ ^ 2 = (q : ℝ) ^ (-i) := by
  let := j.toAlgebra
  change (g.charpoly.map (algebraMap E ℂ)).IsRoot x at hx
  rw [← LinearMap.charpoly_baseChange, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hx
  obtain ⟨v,e⟩ := hx.exists_hasEigenvector
  have hv : x • f.baseChange ℂ v = v := by
    rw [← map_smul, ← e.apply_eq_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      h, LinearMap.baseChange_id, LinearMap.id_apply]
  have ne : x ≠ 0 := by
    rintro rfl
    exact e.2 (hv.symm.trans (zero_smul ..))
  have hp := hf.map (algebraMap E ℂ)
  rw [← LinearMap.charpoly_baseChange] at hp
  have z : Weighs q i x⁻¹ := by
    apply hp.eigen
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, e.2⟩
    exact (eq_inv_smul_iff₀ ne).mpr hv
  simpa using z.inv.norm_sq (RingHom.id _)

lemma alt_swap (d : ℕ) (f g : ℤ → E) (q c : E) (hq : q ≠ 0)
    (hc : ∑ i ∈ Finset.range (2*d+1), (-1)^i * f i = c)
    (h : ∀ i j : ℤ, i+j=2*d → f i = q * g j) :
    ∑ i ∈ Finset.range (2*d+1), (-1)^i * g i = c / q := by
  rw [eq_div_iff hq, Finset.sum_mul, ← hc, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  simp only [Nat.add_sub_cancel]
  rw [h (i : ℤ) ↑(2*d-i) (by omega), neg_one_pow_eq_pow_mod_two,
    neg_one_pow_eq_pow_mod_two i, show (2*d-i)%2 = i%2 by omega]
  ring

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

public lemma arith_core [EtaleOrientation] [CycleThm.{1}] [FixedPointThm.{1}] [Purity]
    {k : Type} [Field k] [Finite k] (X : SchFT k) [IsProjective X.π]
    {d : ℕ} (hd : SmoothOfRelativeDimension d X.π)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [FFAlg Ω] {u : k →+* Ω}
    {Y : SchFT Ω} (c : SFT.Cart (Sp.map u) Y X)
    (σ : Ω →+* Ω) (hσ : ∀ x, σ x = x ^ Nat.card k)
    (f : Y.X ⟶ Y.X)
    (h₁ : f ≫ c.hom = c.hom) (h₂ : f ≫ Y.π = Y.π ≫ Sp.map σ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ArithResults X d Y f ℓ := by
  let := Fintype.ofFinite k
  obtain ⟨p,hp,n,hn,hc⟩ : ∃ p, CharP k p ∧ ∃ n : ℕ+, p.Prime ∧ Nat.card k = p^n.val := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.card' k
  have : Fact p.Prime := ⟨hn⟩
  have : CharP Ω p := charP_of_injective_ringHom u.injective _
  have hpow : PowId k p n := fun x => by rw [← hc, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  have e : σ = iterateFrobenius Ω p n := RingHom.ext fun x => by
    rw [iterateFrobenius_def, hσ, hc]
  subst σ

  let F := c.liftMap c (ffFrob X hpow)
  have comm : c.Comm c F (ffFrob X hpow) := c.comm_liftMap ..
  have hfrob : IsFrob p n F := ⟨k,_,inferInstance,hp,hpow,_,X,c,comm⟩
  have eq1 : absPower p Y n ≫ c.hom = F.hom ≫ c.hom := by
    rw [comm.eq]
    exact (Scheme.iterateFrobenius_naturality ..).symm
  have eq2 : absPower p Y n ≫ Y.π = f ≫ Y.π := by
    rw [h₂, ← Scheme.iterateFrobenius_Sp]
    exact (Scheme.iterateFrobenius_naturality ..).symm
  have sur : Function.Surjective F.hom := by
    have eq : f ≫ F.hom = absPower p Y n := c.pb.hom_ext
      (by rw [eq1, Category.assoc, comm.eq, ← Category.assoc, h₁])
      (by rw [eq2, Category.assoc, F.over])
    exact fun y => ⟨f y, by rw [← Scheme.Hom.comp_apply, eq, absPower,
      Scheme.iterateFrobenius_apply]⟩
  have inv i : Et.pullQ ℓ i F.hom ∘ₗ Et.pullQ ℓ i f = LinearMap.id := by
    have eq : F.hom ≫ f = absPower p Y n := c.pb.hom_ext
      (by rw [eq1, Category.assoc, h₁])
      (by rw [eq2, Category.assoc, h₂, ← Category.assoc, F.over])
    rw [← etQ_comp, eq, absPower, etQ_absolute]

  have dim : SmoothOfRelativeDimension d Y.π := MorphismProperty.of_isPullback c.pb hd
  have hy : SP Y := ⟨SmoothOfRelativeDimension.smooth d _,
    MorphismProperty.of_isPullback c.pb (show IsProjective X.π from inferInstance)⟩
  have hl : (ℓ : Ω) ≠ 0 := by simpa using u.injective.ne hℓ
  obtain ⟨z⟩ := EtBasis.nonempty hl
  have s := etaleQ.strong z
  constructor
  · refine alt_swap d (fun i => LinearMap.trace ℚ_[ℓ] _ ((etaleQ Ω ℓ).pull F i))
      (fun i => LinearMap.trace ℚ_[ℓ] _ (Et.pullQ ℓ i f)) _ _
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
      ((FrobFixed.trace s hy dim hfrob n.prop).trans (congrArg Nat.cast (FrobFixed.count hc comm))) ?_
    obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
    intro i j h
    refine TracePD.trace s dim hy F sur (hL.baseChange c.pb) _ ?_ h _
      (fun y => LinearMap.congr_fun (inv j) y)
    rw [s.pull hy hy, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, comm.eq,
      Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
    have : (ffFrob X hpow).hom.lineMap L = L ^ Nat.card k := by
      rw [hc]; exact Scheme.iterateFrobenius_lineMap _ _ _
    rw [this, map_pow, s.c_pow hy]
  · intro i _ j x hx
    have := s.toTheory.toDuality.finite_g hy i
    rw [hc]
    exact inv_weight ((Purity.pure Ω p hl).pure hy n.prop hfrob i) (inv i) j hx

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
