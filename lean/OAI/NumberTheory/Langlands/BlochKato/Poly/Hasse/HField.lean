module

public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Place.Approximation

/-! # Hasse: a test field of the desired degree -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open Langlands

open _root_.NumberField Filter Topology

variable {B : Type} [Field B] [NumberField B]

lemma simultaneous {S : Set (FinPlace B)} (hS : S.Finite) :
    ∃ a : B, (∀ v ∈ S, ordInt (algebraMap B v.Comp a) = 1) ∧
      ∀ i : B →+* ℝ, i a < 0 := by
  have := hS.fintype
  let v : (S ⊕ InfinitePlace B) → Place B := Sum.elim (fun u => u.val.toPlace) Place.infinite
  have hv : Injective v := by
    rintro (⟨u,_⟩|u) (⟨w,_⟩|w) h <;> cases h <;> rfl
  let P : (t : S ⊕ InfinitePlace B) → (v t).Comp → Prop
    | .inl u => fun x => ordInt (K := u.val.Comp) x = 1
    | .inr _ => fun x => ‖x+1‖ < 1
  have hp (t) : ∃ x, ∀ᶠ y in 𝓝 x, P t y := by
    cases t with
    | inl u =>
      let p := uniformizer u.val.Comp
      refine ⟨p.val, (eventually_ord_eq p.ne_zero).mono fun y hy => ?_⟩
      change ordInt (y : u.val.Comp) = _
      unfold ordInt
      rw [hy]
      exact ordInt_uniformizer _
    | inr w =>
      exact ⟨-1,(isOpen_lt (continuous_id'.add continuous_const).norm
        continuous_const).mem_nhds (by simp)⟩
  choose x hx using hp
  have n : ∀ᶠ y in 𝓝 x, ∀ t, P t (y t) :=
    eventually_all.mpr fun t => ((continuous_apply t).tendsto x).eventually (hx t)
  obtain ⟨_, ha, a, rfl⟩ := mem_closure_iff_nhds.mp (Place.denseRange_pi v hv x) _ n
  change ∀ t, P t (algebraMap B (v t).Comp a) at ha
  refine ⟨a,fun u h => ha (.inl ⟨u,h⟩),fun i => ?_⟩
  let w := InfinitePlace.mk ((algebraMap ℝ ℂ).comp i)
  have e : ‖algebraMap B w.toPlace.Comp a + 1‖ < 1 := ha (.inr w)
  rw [← map_one (algebraMap B w.toPlace.Comp), ← map_add, Place.norm_algebraMap] at e
  change ‖(i (a+1) : ℂ)‖ < 1 at e
  rw [Complex.norm_real,map_add,map_one,Real.norm_eq_abs,abs_lt] at e
  linarith

lemma divides {K L k : Type} [Field K] [Field L]
    [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]
    (f : K →+* L) (i : K →+* k) {m : ℕ} {a : K} (ha : ordInt (i a) = 1)
    (b : L) (e : b^m = f a) : m ∣ f.degree := by
  let := f.toAlgebra
  have h : i (Algebra.norm K b) ^ m = i a ^ f.degree := by
    rw [← map_pow,← map_pow,← map_pow,e]
    exact congrArg i (Algebra.norm_algebraMap a)
  have := congrArg ordInt h
  rw [← zpow_natCast,ordInt_zpow,← zpow_natCast,ordInt_zpow,ha,mul_one] at this
  exact_mod_cast (show (m:ℤ) ∣ f.degree from ⟨_,this.symm⟩)

open IntermediateField Polynomial in
lemma test_field {S : Set (FinPlace B)} (hS : S.Finite) {m : ℕ} (hm : 0 < m) :
    ∃ (P : Type) (_ : Field P) (_ : NumberField P) (i : B →+* P), i.degree = m ∧
      (∀ w : FinPlace P, w.restrict i ∈ S →
        m ∣ (Place.map (v := (w.restrict i).toPlace) (w := w.toPlace) i rfl).degree) ∧
      (∀ _ : P →+* ℝ, ¬ Even m) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (FinPlace B))
  obtain ⟨a,ha,neg⟩ := simultaneous (hS.insert v)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap B (AlgebraicClosure B) a) hm
  let P := B⟮x⟯
  have int : IsIntegral B x := Algebra.IsIntegral.isIntegral _
  have : FiniteDimensional B P := adjoin.finiteDimensional int
  have : NumberField P := NumberField.of_module_finite B _
  let i := algebraMap B P
  let b : P := ⟨x, mem_adjoin_simple_self B x⟩
  have e : b^m = i a := Subtype.ext hx
  refine ⟨P,inferInstance,inferInstance,i,le_antisymm ?_ ?_, ?_, ?_⟩
  · unfold i
    rw [RingHom.degree_algebraMap]
    unfold P
    rw [adjoin.finrank int]
    have d := minpoly.min B x (monic_X_pow_sub_C a hm.ne')
      (by simp [hx])
    exact (natDegree_le_natDegree d).trans (by compute_degree!)
  · apply Nat.le_of_dvd
    · unfold i; rw [RingHom.degree_algebraMap]
      exact Module.finrank_pos
    · exact divides i _ (ha v (Set.mem_insert _ _)) b e
  · intro w hw
    let u := w.restrict i
    have h : w.toPlace.restrict i = u.toPlace := rfl
    refine divides (Place.map i h) (RingHom.id u.Comp) (a := algebraMap B u.Comp a)
      (ha _ (Set.mem_insert_of_mem _ hw)) (algebraMap P w.Comp b) ?_
    exact ((map_pow _ _ _).symm.trans (congrArg _ e)).trans (Place.map_algebraMap i h a).symm
  · intro j even
    apply (neg (j.comp i)).not_ge
    rw [RingHom.comp_apply,← e,map_pow]
    exact even.pow_nonneg _

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
