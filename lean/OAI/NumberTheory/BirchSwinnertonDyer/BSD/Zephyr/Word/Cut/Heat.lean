module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Word.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Base

/-!
# Heat of a generator
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {Q : QuietSource}
variable {X : Glow (probe Q)} {U V : (probe Q).C} {x : X U}

namespace Word.Cut
open Base

variable (c : Cut X x)
include c

/-- Restrictions of the generator: killing it costs precisely
what silencing the arrow costs. Vanishing is *locally* silence. -/
lemma heat_eq (f : V ⟶ U) :
    X.heat (X.res f x) = cost (P := probe Q) (U := V) (fun a => (kit Q).silent (a ≫ f)) := by
  apply le_antisymm
  · exact cost_mono fun a h => by rw [← X.res_comp]; exact X.res_silent h x
  · conv_rhs => rw [← add_zero (X.heat _)]
    apply cost_bind
    intro W a ha
    rw [← X.res_comp] at ha
    have loc := c.detect _ _ (ha.trans (X.res_silent (silent_hush ..) x).symm)
    rw [← loc.cost_zero]
    apply cost_mono
    rintro T b (e|⟨h, _⟩)
    · rw [Category.assoc, e]
      exact (probe Q).k.silent_pre b (silent_hush ..)
    · rwa [Category.assoc]

lemma heat_loss (f : V ⟶ U) :
    X.heat (X.res f x) + (probe Q).loss f = ENNReal.ofReal (Q.δ U) := by
  rw [c.heat_eq, (dim Q).cost_silent_comp, (dim Q).probe_loss,
    ← ENNReal.ofReal_add (sub_nonneg.mpr ((dim Q).δ_fiber_le _)) ((dim Q).loss_nonneg _)]
  change ENNReal.ofReal (_ + (Q.δ _ - Q.δ _ + Q.δ _)) = _
  congr 1
  abel

lemma heat : X.heat x = ENNReal.ofReal (Q.δ U) := by
  simpa using c.heat_loss (𝟙 U)

lemma entropy : X.entropy = ENNReal.ofReal (Q.δ U) := by
  refine le_antisymm (X.entropy_le ?_) (c.heat ▸ X.heat_le x)
  intro V y
  refine X.cool_loc y ((c.localize y).mono ?_)
  rintro W g ⟨f, e⟩
  rw [← e, ← c.heat_loss f]
  exact le_self_add

/-- For an arrow out of the reduced representable,
the fiber inequality on the generating section is exact. -/
lemma ker {Y K : Glow (probe Q)} (p : X.Hom Y) (k : K.Hom X)
    (inj : ∀ V, Function.Injective (k.app (U := V)))
    (zero : ∀ V (y : K V), p (k y) = Y.base V)
    (lift : ∀ V (y : X V), p y = Y.base V → ∃ z, k z = y) :
    X.entropy = K.entropy + Y.heat (p x) := by
  apply le_antisymm
  · rw [c.entropy, ← c.heat, add_comm]
    exact Glow.fiber p k lift x
  · -- On the kernel, locally the generator restricted along some f killing p x.
    -- Thus heat ≤ δ(U) minus the cost of killing p x.
    refine K.entropy_add_le fun V y => ?_
    let loc := c.localize (k y)
    rw [← zero_add X.entropy, ← loc.cost_zero, ← tsub_le_iff_right]
    refine le_cost ?_
    rintro W g ⟨f, e⟩
    rw [tsub_le_iff_right]
    have h : K.heat y ≤ (probe Q).loss g + X.heat (X.res f x) := by
      rw [Glow.heat_sub k inj, e]
      simpa [Glow.heat] using cost_le_restrict (fun a => X.res a (k y) = X.base _) g
    rw [c.entropy, ← c.heat_loss f, ← add_assoc]
    refine add_le_add h (cost_le f ?_)
    rw [p.natural, e, k.natural, zero]

end Word.Cut

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
