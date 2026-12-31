module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.EN.Scene
public import OAI.NumberTheory.Langlands.EN.GoodWorld

/-!
# Emitter arithmetic

A good entropy world yields an atlas on the same rows: emitter scenes,
height and specialization maps literally as given on states.
Thus one obtains arithmetic systems `(W.atlas P hr hp).ar`.

Requires `[EmAtlasTheorem]` (and for `.ar` also `[Arrows.AtlasTheorem]`).
See P7 wave-entropy EN5.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.EN

open Arrows ALab

variable {K : LabelKit} {G H : Geo K}

private theorem sun_anchor (R : Solar G H) (A : Lab K) (t : ℝ) :
    R (anchor G A t) = anchor H A t := by
  have e : R (0 : State G A) = 0 := dist_eq_zero.mp ((R.norm _).trans (dist_self _))
  rw [anchor, anchor, R.map_warm, e]

theorem sun_emit (R : Solar G H) {A B} {x : State G A} {y} {f}
    (h : Emit B f x y) : Emit B f (R x) (R y) := by
  rw [Emit, ← R.map_tens, ← R.map_push, h]

theorem RatesOK.solar {N : Nulls K} (hr : RatesOK G N) (R : Solar G H) : RatesOK H N := by
  intro A h
  rw [rate_eq, ← sun_anchor R, R.norm, ← rate_eq]
  exact hr A h

namespace Solar

variable (R : Solar G H) {A : ALab K}

/-- Action on emitters. -/
def em (x : Em G A) : Em H A where
  state := R x.state
  capped := by
    obtain ⟨a, b, h, hl, hu⟩ := x.capped
    refine ⟨a, b, h, ?_, ?_⟩
    · rw [Low, ← sun_anchor R]
      exact sun_emit R hl
    · change Emits A (anchor H _ b) _
      rw [← sun_anchor R]
      exact sun_emit R hu
  emits := sun_emit R x.emits

@[simp] theorem state_em (x : Em G A) : (R.em x).state = R x.state := rfl

variable [EmSceneTheorem] [Control G] [Split G] [Control H] [Split H]
variable (P : Plan K) (hr : RatesOK G P.N)

/-- Scene solar map. -/
@[instance_reducible] def emSolar :
    (emScene G P hr).Solar (emScene H P (hr.solar R)) where
  app x := R.em x
  map_arr {X Y x y f} := by
    obtain ⟨g, rfl⟩ := P.dual_surjective _ _ f
    rw [emScene.arr_dual, emScene.arr_dual]
    exact sun_emit R
  map_shift _ _ := Em.ext (R.map_warm ..)
  norm _ := R.norm _

end Solar

variable {V : Type}

/-- Emitter arithmetic theorem: indicator-level axioms (expressed
here on all emitters). -/
class EmAtlasTheorem : Prop extends EmSceneTheorem where
  em_j {K : LabelKit} {G H : Geo K} [Control G] [Split G] [Control H] [Split H]
    [IsCone G] (R : Solar G H) (P : Plan K) (hr : RatesOK G P.N) {X}
    (x : Em G (P.label X)) (y : Em H (P.label X)) :
    (R.emSolar P hr).J x y = R.J x.state y.state
  height_tr {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (P : Plan K) (hr : RatesOK W.gen P.N) {X Y} (e : IsoA X Y)
    (x : Em W.gen (P.label X)) :
    W.height (Em.state ((emScene W.gen P hr).arrow.tr e x)) = W.height x.state
  augmented {K : LabelKit} {V : Type} (W : World K V) [GoodWorld W]
    (A : ALab K) (x y : Em W.gen A) (s : Finset V)
    (z : ∀ v, Em (W.loc v) A) :
    let p := fun t : Em W.gen A => -W.height t.state +
      ↑(∑ v ∈ s, W.wt v * (W.sun v).J t.state (z v).state)
    p x + p y ≤ p (x ⊔ y) + p (x ⊓ y)

namespace World
variable [EmAtlasTheorem]
variable (W : World K V) [GoodWorld W]
  (P : Plan K) (hr : RatesOK W.gen P.N) (hp : ∀ v, 0 < W.wt v)

/-- Emitter atlas. -/
@[instance_reducible]
def atlas (W : World K V) [GoodWorld W]
    (P : Plan K) (hr : RatesOK W.gen P.N) (hp : ∀ v, 0 < W.wt v) :
    Atlas W.wt P.rows where
  n_pos := hp
  gen := emScene W.gen P hr
  loc v := emScene (W.loc v) P (hr.solar (W.sun v))
  sun v := (W.sun v).emSolar P hr
  d _ x := -W.height (Em.state x)
  d_bdd X := by
    refine ⟨0, fun x _ => ?_⟩
    rw [EReal.coe_zero, EReal.neg_le_zero]
    exact WorldLaw.height_nonneg (W := W) _
  d_usc X x _ r h := by
    obtain ⟨ε, he, k⟩ := Metric.eventually_nhds_iff.mp
      (WorldLaw.height_lsc (W := W) _ _ _ (EReal.neg_lt_comm.mp h))
    exact ⟨ε, he, fun y _ hxy => EReal.neg_lt_comm.mp (k (show dist (Em.state y) _ < ε from
      (dist_comm y x).trans_lt hxy))⟩
  d_zero X := by
    change -W.height (0 : State _ _) = _
    rw [WorldLaw.height_zero, neg_zero]
  d_one_ne_bot X := by
    change -W.height (warm (0 : State _ _) 1) ≠ _
    rw [WorldLaw.height_warm, WorldLaw.height_zero, neg_zero]
    simp
  d_pair := by
    intro X Y x y _ _
    rw [emScene.pair, Em.state_pair, WorldLaw.height_tens]
    exact EReal.neg_add
      (.inl (ne_bot_of_le_ne_bot (by simp) (WorldLaw.height_nonneg (W := W) _)))
      (.inr (ne_bot_of_le_ne_bot (by simp) (WorldLaw.height_nonneg (W := W) _)))
  d_tr {_ _} e {_} _ := congrArg Neg.neg (EmAtlasTheorem.height_tr W P hr e _)
  augmented := by
    intro X x y _ _ s z _
    dsimp only
    simp only [EmAtlasTheorem.em_j]
    exact EmAtlasTheorem.augmented W _ x y s z

theorem flat_atlas : (W.atlas P hr hp).Flat where
  d_nonpos _ x _ := EReal.neg_le_zero.mpr (WorldLaw.height_nonneg (W := W) (Em.state x))
  d_one X := by
    change -W.height (warm (0 : State _ _) 1) = _
    rw [WorldLaw.height_warm, WorldLaw.height_zero, neg_zero]

theorem atlas_sun (v : V) {X} (x : Em W.gen (P.label X)) :
    (W.atlas P hr hp).sun v x = (W.sun v).em x := rfl

theorem atlas_j (v : V) {X} (x : Em W.gen (P.label X))
    (y : Em (W.loc v) (P.label X)) :
    ((W.atlas P hr hp).sun v).J x y = (W.sun v).J x.state y.state :=
  EmAtlasTheorem.em_j ..

theorem atlas_d (X) (x : Em W.gen (P.label X)) :
    (W.atlas P hr hp).d X x = -W.height x.state := rfl

end World
end OAI.NumberTheory.Langlands.EN
