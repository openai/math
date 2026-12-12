module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.DomainSlices

/-!
# Exponential on the negative space
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology DirectSum QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped RealApproximation Matrix.Norms.Operator
namespace Hodge
variable {G : QGrp} {h : Hodge G}

lemma scale_night (p : h.Types) (t : ℂˣ) {X} (hx : X ∈ h.night) :
    G.ad (h (t,1)) X = t.val • X := by
  refine part_induction hx ?_ (by simp) ?_
  · intro i hi Y hy
    change i.1 < 0 at hi
    by_cases n : Y = 0
    · rw [n,map_zero,smul_zero]
    have b := (h.types_iff.mp p i _ hy n).1
    rw [h.adj_mem_piece.mp hy,show i.1 = -1 by omega]
    simp [char]
  · intro _ _ a b
    rw [map_add,a,b,smul_add]

lemma conj_night (p : h.Types) (t : ℂˣ) {X} (hx : X ∈ h.night) :
    h (t,1) * G.ex X * (h (t,1))⁻¹ = G.ex (t.val • X) := by
  rw [← G.ex_ad,scale_night p t hx]

lemma ex_inj (p : h.Types) : InjOn G.ex h.night := by
  intro X hx Y hy e
  have v (Z : G.lie) : ∀ᶠ t : ℂ in 𝓝 0, G.ln (G.ex (t • Z)) = t • Z := by
    have t := (show Continuous (fun t : ℂ => t • Z) by fun_prop).tendsto 0
    rw [zero_smul] at t
    exact t.eventually G.ln_ex
  obtain ⟨t,hn,x,y⟩ := ((show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).and
    (((v X).and (v Y)).filter_mono nhdsWithin_le_nhds)).exists
  apply (smul_right_inj hn).mp
  rw [← x, ← y]
  refine congrArg G.ln (((conj_night p (Units.mk0 t hn) hx).symm.trans ?_).trans
    (conj_night p (Units.mk0 t hn) hy))
  rw [e]
