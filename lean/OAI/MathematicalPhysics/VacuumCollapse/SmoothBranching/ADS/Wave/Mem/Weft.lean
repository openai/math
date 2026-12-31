module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFRibbon

/-!
# Ribbon consequences for the frequency test

In particular a conditional inversion lemma for ribbons of exact price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack

variable {p q s : ℝ}

section
variable [Zoom]

theorem Ribbon.inv_of_exact [ArcTheory] {f : K → K} (h : Ribbon p f)
    (he : ∀ ψ, ExactPrice q (f ψ)) : Ribbon p (fun ψ => (f ψ)⁻¹) where
  lifts := h.lifts.inv fun _ _ => (he _).ne_zero
  periodic := by intro ψ k hk; simp only [h.periodic ψ hk]
  hol ψ _ a ha := (h.hol ψ a ha).inv (fun _ _ => (he _).price) (he _).low

theorem Web.kip2 [RibbonTheory] {u v : Pattern KC}
    (hu : Web p q s u) (hv : Web p q s v) :
    Ribbon p (fun ψ => kip2 (u ψ) (v ψ)) :=
  (hu.bilinear hv kipLinear).integral_y

theorem Web.dilation [ArcTheory] [RibbonTheory] {u : Pattern KC} (h : Web p q s u) :
    Web p q s (fun ψ y => difZ (u ψ) y y) := by
  let b := Pi.basisFun K (Fin 2)
  have e ψ y : difZ (u ψ) y y =
      ∑ i : Fin 2, y i • difZ (u ψ) y (b i) := by
    let L := (((h.band ψ).hol y).atZ (.disc ..)).difZLinear
    have g : ∑ i : Fin 2, y i • b i = y := b.sum_repr y
    calc difZ (u ψ) y y = L (∑ i : Fin 2, y i • b i) := by rw [g]; rfl
         _ = _ := by rw [map_sum]; simp only [map_smul]; rfl
  simp only [e]
  exact Web.sum (w := fun i ψ y => y i • difZ (u ψ) y (b i))
    (fun i _ => (h.deriv_y _).smul_coord i)

end

variable [Request] [Design] [Block] [ArcTheory] [RibbonTheory]

theorem Web.freqTest {a : Pattern KC} {f : K → K} {u v : ℝ}
    (ha : Web p q s a) (hf : Ribbon p f)
    (he : ∀ ψ, ExactPrice u (f ψ))
    (hn : ∀ ψ, ExactPrice v (Pack.kip2 (a ψ) (a ψ)).re) :
    Web p q s (fun ψ => freqTest (f ψ) (a ψ)) := by
  have hg : Ribbon p (fun ψ => (2*f ψ)⁻¹) := by
    simp only [mul_inv_rev]
    exact (hf.inv_of_exact he).mul (.const _)
  let b ψ y := (2*f ψ)⁻¹ • difZ (a ψ) y y
  have hb : Web p q s b := hg.smul_web ha.dilation
  have ht := (ha.kip2 hb).im.mul ((ha.kip2 ha).re.inv_of_exact hn)
  simp only [Mem.freqTest, div_eq_mul_inv]
  exact hb.sub (((Ribbon.const KC.I).mul ht.ofK).smul_web ha)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
