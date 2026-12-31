module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.Price.Complete

/-! Transfer of tightness if each period power is respected up to display. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory
open Limits

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D} {X Y X' Y' : C}

/-- A small arrow invariant for tightness transfer. Equality across displays
allows chaining comparisons and using different displays at the two ends. -/
def echo (P : Price C) (f : X ⟶ Y) : ℝ × (ℝ → Prop) :=
  (P.cost f, fun a => P.High a X ∧ P.Low (a + 1) Y ∧ f = 0)

lemma echo_display (h : P.Display Q F) (f : X ⟶ Y) :
    echo Q (F.map f) = echo P f := by
  unfold echo
  refine Prod.ext (h.cost f) ?_
  dsimp
  funext a
  rw [h.high_iff, h.low_iff]
  refine propext ⟨fun ⟨x, y, z⟩ => ⟨x, y, h.short_zero x y z⟩, ?_⟩
  rintro ⟨x, y, rfl⟩
  exact ⟨x, y, h.exact.map_zero⟩

lemma echo_square (P : Price C) {f : X ⟶ Y} {g : X' ⟶ Y'} (i : X ≅ X') (j : Y ≅ Y')
    (h : f ≫ j.hom = i.hom ≫ g) : echo P f = echo P g := by
  have q : P.cost f = P.cost g := by
    rw [← P.cost_comp_iso f j.hom, h, P.cost_iso_comp]
  unfold echo
  refine Prod.ext q ?_
  dsimp
  funext a
  apply propext
  constructor
  · rintro ⟨x, y, z⟩
    exact ⟨P.high_iso x i, P.low_iso y j,
      by rw [← cancel_epi i.hom, comp_zero, ← h, z, zero_comp]⟩
  · rintro ⟨x, y, z⟩
    exact ⟨P.high_iso x i.symm, P.low_iso y j.symm,
      by rw [← cancel_mono j.hom, zero_comp, h, z, comp_zero]⟩

lemma zero_of_echo {U V : D} {f : X ⟶ Y} {g : U ⟶ V} (h : echo P f = echo Q g)
    {a : ℝ} (x : P.High a X) (y : P.Low (a + 1) Y) (z : f = 0) : g = 0 := by
  have t : (echo P f).2 a := ⟨x, y, z⟩
  rw [h] at t
  exact t.2.2

def echoes (P : Price C) (f : X ⟶ X) (n : ℕ) := echo P (power f n)

lemma echoes_display (h : P.Display Q F) (f : X ⟶ X) :
    echoes Q (F.map f) = echoes P f := by
  funext n
  rw [echoes, echoes, ← map_power, echo_display h]

lemma echoes_conj (P : Price C) {f : X ⟶ X} {g : Y ⟶ Y} (i : X ≅ Y)
    (h : f ≫ i.hom = i.hom ≫ g) : echoes P f = echoes P g :=
  funext fun n => echo_square P i i (power_sq h n)

namespace Loom

def Propels (t : Loom P) (u : Loom Q) (F : C ⥤ D) : Prop :=
  ∀ d X, echoes Q (F.map ((t.g d).app X)) = echoes Q ((u.g d).app (F.obj X))

variable {t : Loom P} {u : Loom Q} {e c : ℝ}

lemma Propels.cost (h : t.Propels u F) (ex : TriCat.Exact F)
    (bd : ∀ X, Q.mass (F.obj X) ≤ c * P.mass X) (d : Depth) (X : C) :
    u.K d (F.obj X) ≤ c * t.K d X := by
  have e := congrFun (h d X) 1
  rw [echoes, echoes, power_one, power_one] at e
  have b : u.K d (F.obj X) = Q.cost (F.map ((t.g d).app X)) := congrArg Prod.fst e.symm
  obtain ⟨Y, _, g⟩ := C.cone ((t.g d).app X)
  rw [b, Q.cost_eq (ex g), K, P.cost_eq g]
  exact bd Y

lemma Propels.passes (h : t.Propels u F) (ex : TriCat.Exact F)
    (s : P.Sends Q F e) (he : e < 1 / 2)
    (c₀ : 0 ≤ c) (bd : ∀ X, Q.mass (F.obj X) ≤ c * P.mass X) :
    t.Passes u F := by
  refine passes_of_nil (sub_pos.mpr he) ex s c₀ (h.cost ex bd) ?_
  intro d k p X x z
  have w := congrFun (h d X) k
  rw [echoes, echoes, ← map_power] at w
  refine zero_of_echo (a := p - 1 / 2) w ?_ ?_ (by rw [z, ex.map_zero])
  · exact s.ge ((t.display d).ge_iff.mpr x.1) (by linarith)
  · exact Q.low_mono (s.low ((t.display d).low x.2)) (by linarith)

lemma Propels.passes_display (h : t.Propels u F) (d : P.Display Q F) :
    t.Passes u F :=
  h.passes d.exact d.sends (by norm_num) zero_le_one (fun X => by rw [d.mass, one_mul])

end Loom
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
