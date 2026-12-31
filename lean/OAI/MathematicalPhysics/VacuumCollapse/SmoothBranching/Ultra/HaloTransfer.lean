module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Transfer of halo bounds

Work with ordinary parameters and prove an estimate near some
object, using the absolute halo of a countably generated filter.
Suppose now the parameters are internal and standard at some level.
One can use the estimate at that level's halo. In particular an
absolute big-O estimate becomes a big-O estimate with the level budget.

Typical example: fixing ordinary parameters, show `NearBound l p f g`
where `l` is countably generated. When `l p f g` depend on parameters
standard at level `k`, apply this to get `Ev (NearBound l p f g)`, then
use `InHalo.bound_of_near`.

`p` is a side condition restricting test points. Auxiliary test
parameters can be part of the point: use `InHalo.prod` and possibly
`InHalo.top`.

*Binder precaution*: **don't** expand the ordinary predicate as

```
Ev (∀ x : Hy α, Near l x → Ev (p x) → f x ≲ g x)
```

as `p f g` here may now inadvertently use the inner `UIdx`. In general
it's often safest to keep index binders separate via ordinary wrappers
like `NearBound`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

open Filter
open Budget (level)

variable {α : Type*}

def NearEv (l : Filter α) (p : α → Prop) : Prop :=
  ∀ x : Hy α, Near l x → Ev (p x)

def NearBound (l : Filter α) (p : α → Prop) (f g : α → ℝ) : Prop :=
  ∀ x : Hy α, Near l x → Ev (p x) → f x ≲ g x

def NearStrict (l : Filter α) (p : α → Prop) (f g : α → ℝ) : Prop :=
  ∀ x : Hy α, Near l x → Ev (p x) → f x ≺ g x

def NearLittle (l : Filter α) (p : α → Prop) (f g : α → ℝ) : Prop :=
  ∀ x : Hy α, Near l x → Ev (p x) → f x ≺₀ g x

lemma NearBound.eventually {l : Filter α} [l.IsCountablyGenerated]
    {p : α → Prop} {f g : α → ℝ} (h : NearBound l p f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in l, p y → |f y| ≤ C * |g y| := by
  obtain ⟨C, hC, s, hs, he⟩ := uniformizeBound_near p f g h
  exact ⟨C, hC, mem_of_superset hs (fun y hy => ev_const.mp he y hy)⟩

namespace InHalo

lemma top (k : ℕ) (x : Hy α) : InHalo k ⊤ x :=
  ⟨.const _, fun _ _ hs => hs.mono fun h => by rw [mem_top.mp h]; trivial⟩

variable {k : ℕ} {l : Hy (Filter α)} {p : Hy (α → Prop)}
  {x : Hy α} (hx : InHalo k l x)
  (hl : Ev l.IsCountablyGenerated)
  (hp : Std k p)

include hx hl hp

lemma ev_of_near (h : Ev (NearEv l p)) : Ev (p x) := by
  apply hx.ev hp
  filter_upwards [hl, h] with i hl h
  exact eventually_iff_near.mpr h

variable {f g : Hy (α → ℝ)} (hf : Std k f) (hg : Std k g)
include hf hg

lemma bound_of_near (h : Ev (NearBound l p f g)) (e : Ev (p x)) :
    f x ≲[level k] g x := by
  have : Ev (∃ C : ℝ, 0 < C ∧ ∀ᶠ y in l, p y → |f y| ≤ C * |g y|) := by
    filter_upwards [hl, h] with i hl h using h.eventually
  rw [Std.ev_exists (k := k)] at this
  · obtain ⟨C, hC, he⟩ := this
    refine Budget.bound_level_iff.mpr ⟨C, hC, he.left, ev_imp.mp ?_ e⟩
    exact hx.ev (p := fun y => p y → |f y| ≤ C * |g y|) (by ustd [hp, hf, hC, hg]) he.right
  · ustd [hx.std, hp, hf, hg]

lemma strict_of_near (h : Ev (NearStrict l p f g)) (e : Ev (p x)) :
    f x ≺[level k] g x := by
  rw [Budget.strict_level_iff]
  intro ε hε pos
  refine ev_imp.mp (hx.ev_of_near (p := fun y => p y → |f y| < ε * |g y|)
    hl (by ustd [hp, hf, hε, hg]) ?_) e
  filter_upwards [h, pos] with i h pos y hy
  exact ev_imp.mpr fun e => (h y hy e).lt_mul pos

lemma little_of_near (h : Ev (NearLittle l p f g)) (e : Ev (p x)) :
    f x ≺₀[level k] g x := by
  by_cases hz : Ev (f x = 0)
  · exact .inl hz
  · refine .inr (hx.strict_of_near (p := fun y => p y ∧ f y ≠ 0)
      hl (by ustd [hp, hf]) hf hg ?_ (e.and (ev_not.mpr hz)))
    filter_upwards [h] with i h y hy he
    have ht := h y hy he.left
    exact ht.strict (ht.bound.nz he.right)

end InHalo

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
