module

public import OAI.NumberTheory.Langlands.SU2Basic
import OAI.NumberTheory.Langlands.SU2.CentralLift
import OAI.NumberTheory.Langlands.SU2.Torus
import OAI.NumberTheory.Langlands.SU2.Lie
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Abstract compact-factor presentation

Supplement: the short lifting argument (`Lift`) also at the abstract
generality of the proposition statement.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.CompactFactor

open Function Topology
open scoped commutatorElement

variable {D T C : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
    [CommGroup C]

/-- Abstract splitting form of Proposition fc:local:lift.
Use for a largest target occurring, with `q` the composite quotient.
The closed normal subgroup is the kernel of `q`. -/
theorem present (t : D →* C) [CompactSpace t.ker] (ht : Surjective t)
    (σ : SU2 →ₜ* T) (hs : Surjective σ) (q : D →ₜ* T) (hq : Surjective q) :
    IsClosed {d | q d = 1} ∧ (∀ c, ∃ d, q d = 1 ∧ t d = c) ∧ IsQuotientMap q ∧
      ∃ l : q.toMonoidHom.ker × SU2 →ₜ* D, Surjective l ∧
        (∀ w, l (w,1) = w.1) ∧ (∀ u, t (l (1,u)) = 1) ∧ ∀ u, q (l (1,u)) = σ u := by
  let i : t.ker →ₜ* D := ⟨t.ker.subtype,continuous_subtype_val⟩
  have sur : Surjective (q.comp i) := by
    intro z
    obtain ⟨u,rfl⟩ := hs z
    obtain ⟨v,w,rfl⟩ := u.exists_commutator
    obtain ⟨x,hx⟩ := hq (σ v)
    obtain ⟨y,hy⟩ := hq (σ w)
    refine ⟨⟨⁅x,y⁆, show t _ = 1 by
      rw [map_commutatorElement,commutatorElement_def,mul_comm (t x) (t y)]
      simp⟩, ?_⟩
    change q ⁅x,y⁆ = _
    rw [map_commutatorElement,map_commutatorElement,hx,hy]
  refine ⟨isClosed_eq (map_continuous q) continuous_const, ?_, ?_, ?_⟩
  · intro c
    obtain ⟨x,rfl⟩ := ht c
    obtain ⟨y,h : q (i _) = _⟩ := sur (q x)
    exact ⟨x / i y, by rw [map_div,h,div_self'], by rw [map_div,show t (i y) = 1 from y.2,div_one]⟩
  · have h := map_continuous (q.comp i)
    exact .of_comp (map_continuous i) (map_continuous q) (h.isClosedMap.isQuotientMap h sur)
  have := IsCompactLie.of_surjective σ hs
  obtain ⟨f,h⟩ := SU2.exists_isCentralLift (q.comp i) sur σ
  let g := i.comp f
  have cen u d (hd : q d = 1) : Commute (g u) d := by
    -- Extend centrality outside the time kernel by uniqueness applied
    -- after conjugation by d (as in Factor.Lift).
    let twist (x : D) : t.ker →ₜ* t.ker := by
      let r : t.ker →ₜ* D :=
        { toFun := fun y => x * y * x⁻¹
          map_one' := by simp
          map_mul' := by simp [mul_assoc]
          continuous_toFun :=
            (continuous_const.mul continuous_subtype_val).mul continuous_const }
      have hr y : r y ∈ t.ker := by
        change t (x * _ * _) = 1
        rw [map_mul,map_mul,map_inv,show t _ = 1 from y.2,mul_one,mul_inv_cancel]
      exact ⟨r.codRestrict _ hr,(map_continuous r).subtype_mk hr⟩
    have proj x (hx : q x = 1) y : q (twist x y) = q y := by
      change q (x * _ * _) = _
      simp [hx]
    have e : f = (twist d).comp f := by
      refine h.unique ⟨fun v => (proj _ hd _).trans (h.proj v), fun v y hy => ?_⟩
      have hh := (h.comm v (twist d⁻¹ y) ((proj _ (by simp [hd]) _).trans hy)).map (twist d)
      have he : twist d (twist d⁻¹ y) = y := by
        ext
        change d * (d⁻¹ * (y:D) * d⁻¹⁻¹) * d⁻¹ = _
        simp [mul_assoc]
      rwa [he] at hh
    rw [Commute,SemiconjBy, ← eq_mul_inv_iff_mul_eq]
    exact congrArg (fun r : SU2 →ₜ* t.ker => i (r u)) e
  let l : q.toMonoidHom.ker × SU2 →ₜ* D :=
    { toFun := fun p => p.1 * g p.2
      map_one' := by simp
      map_mul' := by
        intro a b
        change (a.1:D) * b.1 * g (a.2 * b.2) = _
        simp [mul_assoc, (cen _ _ b.1.2).left_comm]
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
        ((map_continuous g).comp continuous_snd) }
  have rt u : l (1,u) = g u := one_mul _
  refine ⟨l, ?_, fun w => ?_, fun u => rt u ▸ (f u).2, fun u => rt u ▸ h.proj u⟩
  · intro d
    obtain ⟨u,hu⟩ := hs (q d)
    have hqg : q (g u) = q d := (h.proj u).trans hu
    exact ⟨(⟨d / g u, show q _ = 1 by rw [map_div,hqg,div_self']⟩,u), div_mul_cancel _ _⟩
  · exact (congrArg _ (map_one g)).trans (mul_one _)

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor
