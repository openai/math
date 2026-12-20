module

public import OAI.NumberTheory.BSD.C03.Slope.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Fewer
import OAI.NumberTheory.BSD.C03.DetIneq
import OAI.NumberTheory.BSD.Prob.Degree.Opt

/-!
# HN cuts, interval variant

For BSD. Strict and weak prefix cuts, on intervals with regular lower endpoints, are functorial.
Thus comparison `Degree.Fewer` for counts and hence calls under generic injection
on intervals. Also a kernel/image bound for calls on cuts.
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B C : A.Bundle}

namespace Integral

section
variable {X Y : B.Cut} {U V : C.Cut} {f : B.fiber ⟶ₒ C.fiber}
  (hf : B.Integral C f)

include hf

lemma uncross_optBetween (h₁ : f.map X ≤ U) (h₂ : f.map Y ≤ V)
    {s : ℝ} {P : B.Cut} {Q : C.Cut}
    (hp : B.D.OptBetween X Y s P) (hq : C.D.OptBetween U V s Q) :
    B.D.OptBetween X Y s (P ⊓ f.comap Q) ∧
    C.D.OptBetween U V s (f.map P ⊔ Q) := by
  have hpg : B.Good P := hp.reg
  have hqg : C.Good Q := hq.reg
  have pg : B.D.reg (P ⊓ f.comap Q) := hpg.inf (hqg.comap hf.lift)
  have qg : C.D.reg (f.map P ⊔ Q) := (hpg.map hf.lift).sup hqg
  have pp : X ≤ P ⊓ f.comap Q := le_inf hp.lo (Obj.Hom.map_le.mp (h₁.trans hq.lo))
  have pp' : P ⊓ f.comap Q ≤ Y := inf_le_left.trans hp.hi
  have qq : U ≤ f.map P ⊔ Q := hq.lo.trans le_sup_right
  have qq' : f.map P ⊔ Q ≤ V := sup_le ((f.map_mono hp.hi).trans h₂) hq.hi
  have p := B.D.le_callBetween pg pp pp' s
  have q := C.D.le_callBetween qg qq qq' s
  have g := f.gap_map P Q
  rw [gap_eq_sup, gap_eq] at g
  have det := hf.det_ineq hpg hqg
  rw [← d_D, ← d_D] at det
  refine ⟨⟨pg, pp, pp', ?_⟩, ⟨qg, qq, qq', ?_⟩⟩ <;>
    linarith only [hp.eqBetween, hq.eqBetween, p, q, det, congrArg (s * ·) g]

variable (hx : B.Good X) (hxy : X ≤ Y) (hu : C.Good U) (huv : U ≤ V)
include hx hxy hu huv

lemma map_strictBetween_le (h₁ : f.map X ≤ U) (h₂ : f.map Y ≤ V) (s : ℝ) :
    f.map (B.D.strictBetween X Y s) ≤ C.D.strictBetween U V s := by
  have h := hf.uncross_optBetween h₁ h₂
    (B.closed_D.opt_strictBetween hx hxy s)
    (C.closed_D.opt_strictBetween hu huv s)
  exact Obj.Hom.map_le.mpr (h.1.strictBetween_le.trans inf_le_right)

lemma map_weakBetween_le (h₁ : f.map X ≤ U) (h₂ : f.map Y ≤ V) (s : ℝ) :
    f.map (B.D.weakBetween X Y s) ≤ C.D.weakBetween U V s := by
  have h := hf.uncross_optBetween h₁ h₂
    (B.closed_D.opt_weakBetween hx hxy s)
    (C.closed_D.opt_weakBetween hu huv s)
  exact le_sup_left.trans h.2.le_weakBetween

lemma fewerBetween (hker : Y ⊓ f.comap U = X) (h₂ : f.map Y ≤ V) :
    B.D.Fewer X Y C.D U V := by
  refine ⟨B.closed_D, hx, hxy, C.closed_D, hu, huv, fun s => ?_⟩
  have h₁ : f.map X ≤ U := Obj.Hom.map_le.mpr (hker.symm.le.trans inf_le_right)
  have h := hf.map_strictBetween_le hx hxy hu huv h₁ h₂ s
  have p := B.closed_D.opt_strictBetween hx hxy s
  have q := C.closed_D.opt_strictBetween hu huv s
  have ke : B.D.strictBetween X Y s ⊓ f.comap U = X :=
    ((inf_le_inf p.hi le_rfl).trans hker.le).antisymm
      (le_inf p.lo (Obj.Hom.map_le.mp h₁))
  have g := gap_mono_left h U
  rw [Obj.Hom.gap_map, gap_eq, ke, gap_of_ge q.lo] at g
  exact g

end
end Integral

namespace Hom

variable {X Y : B.Cut} {U V : C.Cut} (f : B ⟶ᵦ C)

variable (hx : B.Good X) (hxy : X ≤ Y) (hu : C.Good U) (huv : U ≤ V)
include hx hxy hu huv

lemma map_strictBetween_le (h₁ : f.fiber.map X ≤ U) (h₂ : f.fiber.map Y ≤ V) (s : ℝ) :
    f.fiber.map (B.D.strictBetween X Y s) ≤ C.D.strictBetween U V s :=
  f.integral.map_strictBetween_le hx hxy hu huv h₁ h₂ s

lemma map_weakBetween_le (h₁ : f.fiber.map X ≤ U) (h₂ : f.fiber.map Y ≤ V) (s : ℝ) :
    f.fiber.map (B.D.weakBetween X Y s) ≤ C.D.weakBetween U V s :=
  f.integral.map_weakBetween_le hx hxy hu huv h₁ h₂ s

lemma fewerBetween (hker : Y ⊓ f.fiber.comap U = X) (h₂ : f.fiber.map Y ≤ V) :
    B.D.Fewer X Y C.D U V :=
  f.integral.fewerBetween hx hxy hu huv hker h₂

end Hom

lemma dlen_le_callOn (B : A.Bundle) {Y : B.Cut} {V : B.obj.Cut} (h : B.generic V ≤ Y) (s : ℝ) :
    A.dlen V - s * len V ≤ B.D.callOn Y s := by
  rw [← B.len_generic]
  exact (sub_le_sub_right (B.dlen_le_price _) _).trans (B.D.le_callOn (B.good_generic _) h s)

lemma callOn_le_of_dlen (B : A.Bundle) {Y : B.Cut} {s t : ℝ}
    (h : ∀ V, B.generic V ≤ Y → A.dlen V - s * len V ≤ t) :
    B.D.callOn Y s ≤ t := by
  refine B.D.callOn_le fun X hx hxy => ?_
  rw [← B.len_sat hx]
  exact h (B.sat X) ((B.generic_sat hx).le.trans hxy)

/-- Call bound on a left exact sequence, using any cuts containing the preimage
and image for the two outer terms. -/
lemma callOn_le_add {D : A.Bundle} (f : B ⟶ᵦ C) (g : C ⟶ᵦ D)
    (h : f.obj.LExact g.obj)
    {X : B.Cut} {Y : C.Cut} {Z : D.Cut}
    (hx : f.fiber.comap Y ≤ X) (hz : g.fiber.map Y ≤ Z) (s : ℝ) :
    C.D.callOn Y s ≤ B.D.callOn X s + D.D.callOn Z s := by
  refine C.callOn_le_of_dlen fun V hV => ?_
  have hbx := B.dlen_le_callOn
    ((f.generic_comap V).le.trans ((f.fiber.comap_mono hV).trans hx)) s
  have hdz := D.dlen_le_callOn
    ((g.generic_map V).le.trans ((g.fiber.map_mono hV).trans hz)) s
  have hker : f.obj.map (f.obj.comap V) = V ⊓ g.obj.ker := by
    rw [Obj.Hom.map_comap, show f.obj.range = g.obj.ker from h.2, inf_comm]
  rw [← A.dlen_rank g.obj V, ← g.obj.rank V, ← hker, A.dlen_map_of_injective h.1,
    Obj.Hom.len_map_of_injective h.1]
  linarith only [hbx, hdz]

end OAI.NumberTheory.BSD.AC.Bundle

/-!
# Comparing by a pencil column (for BSD)

Turns a length comparison principle (such as provided by the ladder lemma)
into stochastic monotonicity of slope counts.
-/


namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B C : A.Bundle}

/-- Suppose two arrows together transport subobjects with no loss in length
(relative to a lower cut X and its target X'). Then they transport intervals above X
with no decrease in any slope count. At the target, the lower cut may even be taken
smaller than X' as long as both arrows map X into it. -/
lemma fewer_of_gap_le (s t : B ⟶ᵦ C) {X Y : B.Cut} {X' U V : C.Cut}
    (h : ∀ (P : B.Cut) (Q : C.Cut),
      (∀ x, x ∈ P → s.fiber x ∈ Q ∧ t.fiber x ∈ Q) → gap P X ≤ gap Q X')
    (hx : B.Good X) (hxy : X ≤ Y) (hu : C.Good U) (huv : U ≤ V) (hle : U ≤ X')
    (hx' : ∀ x, x ∈ X → s.fiber x ∈ U ∧ t.fiber x ∈ U)
    (hy' : ∀ x, x ∈ Y → s.fiber x ∈ V ∧ t.fiber x ∈ V) :
    B.D.Fewer X Y C.D U V := by
  refine ⟨B.closed_D, hx, hxy, C.closed_D, hu, huv, fun z => ?_⟩
  rw [← gap_of_ge (B.closed_D.opt_strictBetween hx hxy z).lo,
    ← gap_of_ge (C.closed_D.opt_strictBetween hu huv z).lo]
  refine le_trans (h _ _ ?_) (gap_anti_right _ hle)
  have hs := s.map_strictBetween_le hx hxy hu huv
    (Obj.Hom.map_le.mpr fun _ h => (hx' _ h).1) (Obj.Hom.map_le.mpr fun _ h => (hy' _ h).1) z
  have ht := t.map_strictBetween_le hx hxy hu huv
    (Obj.Hom.map_le.mpr fun _ h => (hx' _ h).2) (Obj.Hom.map_le.mpr fun _ h => (hy' _ h).2) z
  exact fun _ hm => ⟨Obj.Hom.map_le.mp hs hm, Obj.Hom.map_le.mp ht hm⟩

end OAI.NumberTheory.BSD.AC.Bundle
