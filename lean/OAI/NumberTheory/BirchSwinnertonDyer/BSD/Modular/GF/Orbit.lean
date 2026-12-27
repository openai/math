module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.One
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Finite orbits. The Galois extension at level N. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF

open Polynomial
open scoped MatrixGroups LaurentSeries

/-! Orbit polynomial -/

namespace Orbit
variable {R L : Type*} [Field L] {S : Set L} (fin : S.Finite)

public section

def poly : L[X] := ∏ y ∈ fin.toFinset, (X - C y)

lemma monic : (poly fin).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

lemma root {x} (h : x ∈ S) : (poly fin).eval x = 0 := by
  rw [poly,eval_prod]
  exact Finset.prod_eq_zero (fin.mem_toFinset.mpr h) (by simp)



lemma fixed {G : Type*} [FunLike G L L] [RingHomClass G L L] (σ : G)
    (m : Set.MapsTo σ S S) (n) : σ ((poly fin).coeff n) = (poly fin).coeff n := by
  let g : L →+* L := σ
  change g _ = _
  rw [← coeff_map]
  refine congrArg (fun p : L[X] => p.coeff n) ?_
  let := fin.fintype
  let r (x : S) : S := ⟨g x,m x.property⟩
  have j : Function.Injective r := fun _ _ e ↦ Subtype.ext (g.injective (congrArg Subtype.val e))
  rw [poly,Polynomial.map_prod]
  refine Finset.prod_bij (fun x _ ↦ g x) ?_ (fun _ _ _ _ e ↦ g.injective e) ?_ (fun _ _ ↦ by simp)
  · intro x h
    exact fin.mem_toFinset.mpr (m (fin.mem_toFinset.mp h))
  · intro y h
    obtain ⟨x,e⟩ := Finite.surjective_of_injective j ⟨y,fin.mem_toFinset.mp h⟩
    exact ⟨x,fin.mem_toFinset.mpr x.property,congrArg Subtype.val e⟩

lemma coeff_mem (T : Subring L) (h : ∀ x ∈ S, x ∈ T) (n) :
    (poly fin).coeff n ∈ T := by
  have k : poly fin ∈ lifts T.subtype := prod_mem fun y hy ↦ (mem_lifts _).mpr
    ⟨X - C ⟨y,h y (fin.mem_toFinset.mp hy)⟩,by simp⟩
  obtain ⟨x,e⟩ := (lifts_iff_coeff_lifts _).mp k n
  exact e ▸ x.property


lemma integral {x} (hx : x ∈ S)
    [CommRing R] [Algebra R L]
    (i : Function.Injective (algebraMap R L))
    (h : ∀ n, ∃ y, algebraMap R L y = (poly fin).coeff n) :
    IsIntegral R x := by
  obtain ⟨p,e⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr h)
  exact ⟨p,monic_of_injective i (by rw [e]; exact monic _),by
    rw [← eval_map,e]; exact root fin hx⟩

end
end Orbit

namespace F
open Auto
variable {f : F}

public section

abbrev orbit (f : F) := Set.range fun γ ↦ slash (GQ.int γ) f

lemma mem_orbit (f : F) : f ∈ orbit f := ⟨1,by simp [slash_one]⟩

lemma orbit_slash (f : F) (γ) : Set.MapsTo (slash (GQ.int γ)) (orbit f) (orbit f) := by
  rintro _ ⟨δ,rfl⟩
  exact ⟨δ*γ,by simp [slash_mul]⟩

lemma level_orbit_poly (f : F) (n) : Level ((Orbit.poly f.orbit_finite).coeff n) 1 :=
  fun γ _ ↦ Orbit.fixed _ _ (f.orbit_slash γ) n

instance : Algebra.IsAlgebraic (RatFunc ℂ) F :=
  ⟨fun f ↦ (Orbit.integral f.orbit_finite f.mem_orbit (algebraMap (RatFunc ℂ) _).injective
    (fun n ↦ level_baseC.mp (f.level_orbit_poly n))).isAlgebraic⟩


lemma Hol.integral (h : f.Hol) : IsIntegral jRing f := by
  refine Orbit.integral f.orbit_finite f.mem_orbit Subtype.val_injective fun n ↦ ⟨⟨_,?_⟩,rfl⟩
  apply mem_jRing (f.level_orbit_poly n)
  exact Orbit.coeff_mem _ holRing.toSubring (by rintro _ ⟨γ,rfl⟩; exact h.slash _) n

end


open UpperHalfPlane

private lemma dichotomy (s : ℂ⸨X⸩) : 0 ≤ s.orderTop ∨ 0 ≤ (s⁻¹).orderTop := by
  simp only [HahnSeries.zero_le_orderTop_iff]
  rcases eq_or_ne s 0 with rfl|n
  · simp
  · have h := HahnSeries.order_mul n (inv_ne_zero n)
    rw [mul_inv_cancel₀ n,HahnSeries.order_one] at h
    omega

private def place (z : ℍ) : ValuationSubring F where
  toSubring := ((Mer.regRing z).comap mer).toSubring
  mem_or_inv_mem' x := by
    change (mer x).Reg z ∨ (mer (x⁻¹)).Reg z
    rw [Mer.reg_iff,Mer.reg_iff,map_inv₀,map_inv₀]
    exact dichotomy _

public section

lemma hol_of_root {p : F[X]} (m : p.Monic) (h : ∀ n, (p.coeff n).Hol) (e : p.eval f = 0) :
    f.Hol := by
  intro z
  let V := place z
  obtain ⟨q,d⟩ := (mem_lifts _).mp ((lifts_iff_coeff_lifts p (f := algebraMap V F)).mpr
    (fun n ↦ ⟨⟨_,h n z⟩,rfl⟩))
  have k : IsIntegral V f := ⟨q,monic_of_injective (f := algebraMap V F)
    Subtype.val_injective (d.symm ▸ m),by rw [← eval_map,d,e]⟩
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp k
  exact x.property


lemma hol_of_integral_map {L R : Type*} [Field L] [CommRing R] [Algebra R L] {x : L}
    (i : IsIntegral R x) (u : L →+* F) (h : ∀ a : R, (u (algebraMap R L a)).Hol) :
    (u x).Hol := by
  obtain ⟨p,m,e⟩ := i
  apply hol_of_root ((m.map (algebraMap R L)).map u)
  · intro n; rw [coeff_map,coeff_map]; exact h _
  · rw [eval_map_apply,eval_map,e,map_zero]

lemma hol_of_integral {R : Type*} [CommRing R] [Algebra R F]
    (i : IsIntegral R f) (h : ∀ a : R, (algebraMap R F a).Hol) : f.Hol :=
  hol_of_integral_map i (.id F) h

lemma hol_iff : f.Hol ↔ IsIntegral jRing f :=
  ⟨Hol.integral,fun h ↦ hol_of_integral h (fun x ↦ jRing_le x.property)⟩

end


end F

open IntermediateField in
/-- Artin theory in terms of a group acting through a finite quotient. -/
public lemma finite_action
    {G K L : Type*} [Group G] [Field K] [Field L] [Algebra K L]
    (u : G →* (L ≃ₐ[K] L)) (fin : (Set.range u).Finite)
    (h : ∀ x, (∀ g, u g x = x) → ∃ a, algebraMap K L a = x) :
    FiniteDimensional K L ∧ IsGalois K L ∧ Function.Surjective u := by
  have : Finite u.range := fin
  have : IsGaloisGroup u.range K L := ⟨inferInstance,inferInstance,⟨fun x e ↦
    h x (fun g ↦ e ⟨u g,g,rfl⟩)⟩⟩
  have := IsGaloisGroup.finiteDimensional u.range K L
  have low : fixedField u.range = ⊥ := bot_unique fun x hx ↦
    h x (fun g ↦ (mem_fixedField_iff ..).mp hx _ ⟨g,rfl⟩)
  exact ⟨this,IsGaloisGroup.isGalois u.range K L,MonoidHom.range_eq_top.mp
    (by rw [← fixingSubgroup_fixedField u.range,low,fixingSubgroup_bot])⟩

namespace F
open Auto
variable (N : ℕ)

private def down (γ : SL(2,ℤ)) (x : over N) : over N :=
  ⟨slash (GQ.int γ) x.val,Level.slash x.property _⟩

private lemma down_mul (γ δ) (x : over N) :
    down N (γ*δ) x = down N δ (down N γ x) :=
  Subtype.ext (by simp [down,slash_mul])

private lemma down_one (x : over N) : down N 1 x = x :=
  Subtype.ext (by simp [down,slash_one])


public def deck : SL(2,ℤ)ᵐᵒᵖ →* (over N ≃ₐ[RatFunc ℂ] over N) where
  toFun γ := {
    toFun := down N γ.unop
    invFun := down N γ.unop⁻¹
    left_inv x := by rw [← down_mul,mul_inv_cancel,down_one]
    right_inv x := by rw [← down_mul,inv_mul_cancel,down_one]
    map_add' x y := Subtype.ext (map_add (slash _) x.val y.val)
    map_mul' x y := Subtype.ext (map_mul (slash _) x.val y.val)
    commutes' x := Subtype.ext (slash_baseC _ _)
  }
  map_mul' γ δ := AlgEquiv.ext fun x ↦ down_mul N δ.unop γ.unop x
  map_one' := AlgEquiv.ext fun x ↦ down_one N x

public lemma val_deck (γ) (x : over N) :
    (deck N γ x).val = slash (GQ.int γ.unop) x.val := by rfl

public lemma deck_same {γ δ} (h : red N γ = red N δ) : deck N (.op γ) = deck N (.op δ) :=
  AlgEquiv.ext fun x ↦ Subtype.ext (Level.same x.property h)

variable [NeZero N]

private lemma fin : (Set.range (deck N)).Finite := by
  refine (Set.finite_range fun A ↦ deck N (.op (Function.invFun (red N) A))).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨red N γ.unop,deck_same N (Function.invFun_eq ⟨_,rfl⟩)⟩


private lemma artin :
    FiniteDimensional (RatFunc ℂ) (over N) ∧ IsGalois (RatFunc ℂ) (over N) ∧
    Function.Surjective (deck N) :=
  finite_action _ (fin N) <| fun _ h ↦ by
    obtain ⟨a,e⟩ := level_baseC.mp (level_one.mpr (fun γ ↦ congrArg Subtype.val (h (.op γ))))
    exact ⟨a,Subtype.ext e⟩

public section

instance : FiniteDimensional (RatFunc ℂ) (over N) := (artin _).1
instance : IsGalois (RatFunc ℂ) (over N) := (artin _).2.1
lemma deck_surjective : Function.Surjective (deck N) := (artin _).2.2

lemma descent {f : F} (l : f.Level N) {K : IntermediateField ℂ F} (k : j ∈ K)
    (h : ∀ γ : SL(2,ℤ),
      (∀ g ∈ K, Level g N → slash (GQ.int γ) g = g) → slash (GQ.int γ) f = f) :
    f ∈ K := by
  let L : IntermediateField (RatFunc ℂ) (over N) := {
    carrier := {x | x.val ∈ K}
    add_mem' := K.add_mem
    mul_mem' := K.mul_mem
    inv_mem' _ := K.inv_mem
    algebraMap_mem' _ := IntermediateField.adjoin_simple_le_iff.mpr k (baseC_range.mp ⟨_,rfl⟩)
  }
  change (⟨f,l⟩ : over N) ∈ L
  rw [← IsGalois.fixedField_fixingSubgroup L,IntermediateField.mem_fixedField_iff]
  intro σ hs
  obtain ⟨γ,rfl⟩ := deck_surjective N σ
  exact Subtype.ext (h γ.unop (fun g e p ↦ congrArg Subtype.val
    ((IntermediateField.mem_fixingSubgroup_iff ..).mp hs ⟨g,p⟩ e)))


omit [NeZero N] in
lemma Level.sign {f : F} (l : f.Level N) {γ}
    (e : red N γ = 1 ∨ red N γ = red N (-1)) :
    F.slash (GQ.int γ) f = f := by
  rcases e with h|h
  · exact l γ ((mem_gamma _).mpr h)
  · have k : GQ.int (-1) = GQ.scalar (-1) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [l.same h,k,slash_scalar]

lemma generate (S : Set F) (l : ∀ f ∈ S, Level f N)
    (sep : ∀ γ : SL(2,ℤ), (∀ f ∈ S, slash (GQ.int γ) f = f) →
      red N γ = 1 ∨ red N γ = red N (-1)) :
    IntermediateField.adjoin ℂ (insert j S) = levelField N := by
  apply le_antisymm
  · exact IntermediateField.adjoin_le_iff.mpr (Set.insert_subset
      (level_j.mono (one_dvd _)) (fun f h ↦ l f h))
  · intro f hf
    change Level f N at hf
    exact descent N hf (IntermediateField.subset_adjoin _ _ (Set.mem_insert ..))
      (fun γ h ↦ hf.sign N (sep γ fun g hg ↦ h g
        (IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hg)) (l g hg)))

end
end F
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF
