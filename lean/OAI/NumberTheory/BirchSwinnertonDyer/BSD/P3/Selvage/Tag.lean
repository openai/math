module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotPre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Lift

/-!
# A twist and its run of approximations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter
namespace BSD.P3.Selvage
open P2 SharedCat Track
open scoped Cut

variable {I : Type} {p : Nat.Primes} {b : ℝ}

lemma cofinal (d : Fine p I) : ∃ U, d ≤ zoom p U :=
  ⟨⟨fun i => (d.pole i).ceil, d.seam⟩, fun i => (d.pole i).le_ceil, le_rfl⟩

variable [Finite I]

/-- Offset; this allows recovering data even at a twisted degree
with nonzero seams to the reserved axis. -/
abbrev Hanger (I : Type) [Finite I] := {D : Root I // shapeZ D = 0}

def hoy (ρ : Hanger I) : TMap (Plain I) (Root I) :=
  TMap.withOffset ρ.1 (Twist.extendHom free)

lemma ext_shape (U : Plain I) :
    shapeZ (U.extend free) = shape U := by
  rw [← Twist.inflate_zero_base]
  exact shapeZ_hang _ U

@[simp] lemma hoy_shape (ρ : Hanger I) (U) : shapeZ (hoy ρ U) = shape U := by
  simp [hoy, ext_shape, ρ.2]

lemma plain_shape (x : Shape I) : ∃ U : Plain I, shape U = x := by
  refine ⟨⟨fun i => (ordinaryAtlas Pole).ray false (x.1 i - x.2.offset i), x.2⟩, ?_⟩
  refine Prod.ext (funext fun i => ?_) rfl
  change mass ((ordinaryAtlas Pole).ray false (x.1 i - x.2.offset i)) + x.2.offset i = _
  rw [Atlas.mass_ray, sub_add_cancel]

lemma hoy_through (D : Root I) : ∃ ρ U, hoy ρ U = D := by
  obtain ⟨U, h⟩ := plain_shape (shapeZ D)
  exact ⟨⟨D - U.extend free, by simp [ext_shape, h]⟩, U, sub_add_cancel ..⟩

/-- A twist and a run of approximants (the latter relative to a
fixed unrecorded offset). We work with a particular cone on these:
an increase of twist together with a successful lift of that increase.
-/
def Tag (p : Nat.Primes) (I : Type) (_b : ℝ) := Fine p I × Run p (Root I)
  deriving AddCommGroup

namespace Tag

def pair (q : Cut (Fine p I)) (X : Branch p I) : Tag p I b :=
  (q.val, fun k B => (X k B).val)

instance : Preorder (Tag p I b) where
  le x y := ∃ q X, Lifts b q X ∧ y - x = pair q X
  le_refl x := by
    refine ⟨_, _, lift_zoom p b 0, ?_⟩
    simp only [map_zero, sub_self]
    rfl
  le_trans x y z := by
    rintro ⟨q, X, h, e⟩ ⟨r, Y, k, f⟩
    exact ⟨_, _, k.add h, by rw [← sub_add_sub_cancel z y x, f, e]; rfl⟩

instance : IsOrderedAddMonoid (Tag p I b) where
  add_le_add_left x y h z := by
    obtain ⟨q, X, h, e⟩ := h
    exact ⟨q, X, h, by simpa⟩

def drop : TMap (Tag p I b) (Fine p I) :=
  .ofHom {
    toFun := Prod.fst
    map_zero' := rfl
    map_add' _ _ := rfl
    monotone' := by
      rintro x y ⟨q, X, _, e⟩
      refine sub_nonneg.mp ?_
      change 0 ≤ (y - x).1
      rw [e]
      exact q.2 }

def read (ρ : Hanger I) (k : ℝ × ℕ) (B : PhaseBlock p k.2) : TMap (Tag p I b) (Root I) :=
  .withOffset ρ.1 {
    toFun := fun x => x.2 k B
    map_zero' := rfl
    map_add' _ _ := rfl
    monotone' := by
      rintro x y ⟨q, X, _, e⟩
      refine sub_nonneg.mp ?_
      change 0 ≤ (y - x).2 k B
      rw [e]
      exact (X k B).2 }

variable (ρ : Hanger I)

lemma lifts (c : Cut (Tag p I b)) :
    Lifts b (drop.cut c) (fun k B => (read ρ k B).cut c) := by
  obtain ⟨_, _, h, e⟩ := c.2
  cases c
  simp only [sub_zero] at e
  subst_vars
  exact h

lemma liftCut {q : Cut (Fine p I)} {X} (h : Lifts b q X) :
    ∃ c : Cut (Tag p I b), drop.cut c = q ∧ ∀ k B, (read ρ k B).cut c = X k B :=
  ⟨⟨pair q X, _, _, h, sub_zero _⟩, rfl, fun _ _ => rfl⟩

lemma liftList {ps : List (Cut (Fine p I))} {ps'} (h : List.Forall₂ (Lifts b) ps ps') :
    ∃ cs : List (Cut (Tag p I b)), cs.map drop.cut = ps ∧
      ∀ k B, cs.map (read ρ k B).cut = ps'.map (· k B) := by
  induction h with
  | nil => exact ⟨[], rfl, fun _ _ => rfl⟩
  | cons h _ ih =>
    obtain ⟨c, rfl, hc⟩ := liftCut ρ h
    obtain ⟨cs, rfl, hs⟩ := ih
    exact ⟨c :: cs, rfl, by simp [hc, hs]⟩

def plain : Plain I →+o Tag p I b where
  toFun U := (zoom p U, fun _ _ => U.extend free)
  map_zero' := Prod.ext (map_zero _) (funext fun _ => funext fun _ => Twist.extend_zero ..)
  map_add' _ _ := Prod.ext (map_add ..) (funext fun _ => funext fun _ => Twist.extend_add ..)
  monotone' := fun _ _ h =>
    ⟨_, _, lift_zoom p b (Cut.ofLE h), Prod.ext (map_sub ..).symm
      (funext fun _ => funext fun _ => (Twist.extend_sub ..).symm)⟩

def Below (x : Tag p I b) : Prop := ∃ U, x ≤ plain U

lemma down {x y : Tag p I b} (h : x ≤ y) : Below y → Below x :=
  fun ⟨U, f⟩ => ⟨U, h.trans f⟩

lemma onto (d : Fine p I) : ∃ x : Tag p I b, Below x ∧ drop x = d := by
  obtain ⟨U, h⟩ := cofinal d
  obtain ⟨X, hX⟩ := exists_lifts b (Cut.ofLE h)
  let c : Tag p I b := pair (Cut.ofLE h) X
  exact ⟨plain U - c, ⟨U, _, _, hX, sub_sub_cancel ..⟩, sub_sub_cancel _ _⟩

lemma shape_eq {x : Tag p I b} (hx : Below x) :
    ∀ᶠ k in mesh, ∀ B, shapeZ (read ρ k B x) = shape (drop x) := by
  obtain ⟨U, h⟩ := hx
  filter_upwards [(lifts ρ (Cut.ofLE h)).shape] with k hk B
  have e := hk B
  rw [TMap.cut_ofLE, TMap.cut_ofLE] at e
  change shapeZ (hoy ρ U - read ρ k B x) = shape (zoom p U - drop x) at e
  simpa using e

def rays : RayData I ℝ (Tag p I b) := ((ordinaryAtlas Pole).rays I Seam).image plain

lemma bumps {x : Tag p I b} (hx : Below x) (c) (w : Cut ℝ) :
    Below (x + rays.bump c w.val) := by
  obtain ⟨U, h⟩ := hx
  refine ⟨U + ((ordinaryAtlas Pole).rays I Seam).bump c w.val, ?_⟩
  rw [rays, RayData.image_bump, map_add]
  exact add_le_add_left h _

lemma step (x : Tag p I b) (c) (w : Cut ℝ) :
    drop (x + rays.bump c w.val) =
      drop x + ((ordinaryAtlas (RefinedPole p)).rays I Seam).bump c w.val := by
  have e : ((ordinaryAtlas Pole).rays I Seam).image (zoom p) =
      (ordinaryAtlas (RefinedPole p)).rays I Seam := by
    ext i s w : 4
    exact ordTw_unary (RefinedPole p) i ((ordinaryAtlas Pole).ray s w)
  rw [rays, RayData.image_bump, ← e, RayData.image_bump]
  rfl

lemma read_rayCut (k : ℝ × ℕ) (B : PhaseBlock p k.2) (i : I) (s) (w : Cut ℝ) :
    (read (b := b) ρ k B).cut (rays.rayCut i s w) =
      ((ordinaryAtlas Pole).rays _ Seam).rayCut (some i) s w :=
  sprout_unary i ((ordinaryAtlas Pole).cut s w)

end Tag
end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
