module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Wind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Fire

/-!
# Weaving raw drawer clips

Independently take one clip per drawer and weave using a Plot for the sensor.
In particular, a vector of nonnegative temperatures specifies a heat clip
naturally in every sensor.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]


open Measurements Shelf Filter
open scoped SG

namespace Epoch

open Cuts

variable {p : ℕ} [Fact p.Prime] {N : Type} (r : Epoch p N)
variable {D : Type} [Finite D]
variable {X Y : Tiles D} [∀ s d, Finite (X s d)] [∀ s d, Finite (Y s d)]
variable {S T : Shelf D}

def weave (p : Plot S X) (x : ∀ d, r.Clip (fun s => X s d)) : r.Clip S.flat :=
  pull p.see (family x)

variable {r}

lemma pull_weave (p : Plot S X) (x : ∀ d, r.Clip (fun s => X s d)) (s)
    {L : Type} [Finite L] (f : L → S.flat s) :
    (r.weave p x s).pull f = ⨆ d, (x d s).pull (fun w => p.see s (f w) d) := by
  simp only [weave, pull, family, crowd, State.pull_iSup, ← State.pull_comp]; rfl

lemma weave_eq (p : Plot S X) (x : ∀ d, r.Clip (fun s => X s d)) (s) :
    r.weave p x s = ⨆ d, (x d s).pull (fun w => p.see s w d) :=
  (State.pull_id _).symm.trans (pull_weave _ _ _ id)


lemma weave_pull (p : Plot S X) (q : Plot T Y)
    (y : ∀ d, r.Clip (fun s => Y s d)) (g : ∀ s, S.flat s ≃ T.flat s)
    (e : ∀ s d, X s d ≃ Y s d)
    (he : ∀ s w d, q.see s (g s w) d = e s d (p.see s w d)) :
    pull g (r.weave q y) = r.weave p (fun d => pull (fun s => e s d) (y d)) := by
  funext s
  rw [pull, pull_weave, weave_eq]
  simp only [pull, ← State.pull_comp, he]; rfl

lemma weave_gate (p : Plot S X) (q : Plot T Y)
    (y : ∀ d, r.Clip (fun s => Y s d)) (e : ∀ s d, X s d ≃ Y s d) :
    pull (p.wire q e) (r.weave q y) = r.weave p (fun d => pull (fun s => e s d) (y d)) :=
  weave_pull _ _ _ _ _ (p.see_wire q e)

lemma weave_prod (p : Plot S X) (q : Plot T Y)
    (x : ∀ d, r.Clip (fun s => X s d)) (y : ∀ d, r.Clip (fun s => Y s d)) :
    r.weave (X := fun s d => X s d × Y s d)
      (p.prod q) (fun d => bothClip (x d) (y d)) =
      bothClip (r.weave p x) (r.weave q y) := by
  funext s
  erw [weave_eq]
  simp only [bothClip, twin, State.pull_sup, ← State.pull_comp, iSup_sup_eq, pull_weave]; rfl


lemma weave_blank (r : Epoch p N) (p : Plot S X) :
    r.weave p (fun _ => r.blank) = r.blank := by
  rw [weave, ← blank_family, pull_blank]

variable {m : ℕ → ℝ}

lemma Tame.weave (p : Plot S X) {x : ∀ d, r.Clip (fun s => X s d)}
    (h : ∀ d, r.Tame m (x d)) :
    r.Tame m (r.weave p x) := by
  have hn (d s) : Nonempty (X s d) := (p.iso s d).symm.nonempty
  exact .pull (.pi h) _

lemma Curve.weave (p : Plot S X) {x y : ∀ d, r.Clip (fun s => X s d)}
    {v : D → ℝ} (h : ∀ d, r.Curve m (x d) (y d) (v d)) :
    r.Curve m (r.weave p x) (r.weave p y) (∑ᶠ d, v d) := by
  let := Fintype.ofFinite D
  have hn (d s) : Nonempty (X s d) := (p.iso s d).symm.nonempty
  rw [finsum_eq_sum_of_fintype]
  exact .pull (.pi h) _

variable (r)

/-- Heat anchor at a sensor. -/
def oven (S : Shelf D) (t : D → ℝ) : r.Clip S.flat :=
  r.weave (Plot.std S) (fun d => r.heat (t d))

lemma weave_heat (p : Plot S X) (t : D → ℝ) :
    r.weave p (fun d => r.heat (t d)) = r.oven S t := by
  have e := weave_pull (Plot.std S) p (fun d => r.heat (t d)) (fun _ => .refl _) p.iso
    (fun _ _ _ => rfl)
  simp only [heat_pull] at e
  rw [oven, ← e]; funext s; exact (State.pull_id _).symm


lemma oven_gate (g : GA S T) (t : D → ℝ) :
    ∀ᶠ s in haze.f, (r.oven T t s).pull (g.rep s) = r.oven S t s := by
  filter_upwards [g.allows] with s ⟨e,ha,eq⟩
  rw [eq, oven, oven, pull_weave, weave_eq]
  refine iSup_congr fun d => ?_
  obtain ⟨a,h⟩ := ha d
  have he (w w') :
      (Plot.std T).see s (e w) d = (Plot.std T).see s (e w') d ↔
        (Plot.std S).see s w d = (Plot.std S).see s w' d := by
    change T.dec.openAt s (e w) d = T.dec.openAt s (e w') d ↔ _
    rw [h,h,a.injective.eq_iff]
    rfl
  simp only [heat, fire, State.pull_sup, Scene.pull_record, id_eq]
  exact congrArg₂ _ ((r.c s).D.record_eq _ he) ((r.c s).D.record_eq _ he)

lemma oven_prod (S T : Shelf D) (t : D → ℝ) :
    r.oven (S ⋄₉ T) t = bothClip (r.oven S t) (r.oven T t) := by
  let p : Plot (S ⋄₉ T) (fun s d => S.dec.drawer d s × T.dec.drawer d s) :=
    (Plot.std S).prod (Plot.std T)
  rw [← weave_heat _ p, oven, oven, ← weave_prod]
  simp only [heat_prod]; rfl

lemma oven_zero (S : Shelf D) : r.oven S 0 = r.blank := by
  simp only [oven, Pi.zero_apply, ← blank_eq, weave_blank]

lemma oven_curve (S : Shelf D) {t u : D → ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    r.Curve norming (r.oven S t) (r.oven S u)
      (∑ᶠ d, S.dec.size d * (t d - u d)^2) :=
  .weave _ (fun d => r.heat_curve (S.dec.ok d) (ht d) (hu d))

lemma oven_tame [VerticalSystem] [TestAPI] [Nontrivial N]
    (S : Shelf D) {t : D → ℝ} (ht : 0 ≤ t) :
    r.Tame norming (r.oven S t) :=
  .weave _ (fun d => r.heat_tame (S.dec.ok d) (ht d))


lemma wind_heat (P : Spool) (X : ℕ → Type) [∀ s, Finite (X s)] (t : ℝ) :
    wind P (r.heat t : r.Clip X) = r.heat t := by
  funext s
  simp only [wind, crowd, heat, fire, State.pull_sup, Scene.pull_record, iSup_sup_eq, id_eq]
  rw [← Scene.record_pi_id, ← Scene.record_pi_id]

lemma belt_heat (B : Belt D) (X : Lab finiteKit) (t : D → ℝ) :
    belt B X (fun d => r.heat (t d)) = r.oven (B.register X) t := by
  change r.weave (B.plot X) _ = _
  simp only [wind_heat]
  exact r.weave_heat _ _

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

