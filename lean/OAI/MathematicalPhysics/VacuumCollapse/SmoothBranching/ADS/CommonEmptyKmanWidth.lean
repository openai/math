module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShape

/-!
# Uniform analytic fields in the zoom calculus

Common width and regularity vocabulary, also for spaces (like spheres)
that cannot subtract. `kBall` specializes to `disc` (the price-open ball,
with price increasing as the ball shrinks).

`RegularZ r f s` means a representative on, and analyticity through,
the open-width thickening of `s` at cost `r`. In particular, our disk
fields will come defined and regular *across* the wall. Where the
construction is performed on just a closed half, one can use analytic
continuation (see later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

class KClose (A : Type) where
  kClose : ℝ → A → A → Prop
  refl (r x) : kClose r x x
  symm {r x y} : kClose r x y → kClose r y x
  trans {r x y z} : kClose r x y → kClose r y z → kClose r x z
  mono {r s x y} : kClose r x y → s ≤ r → kClose s x y

export KClose (kClose)

variable {A B : Type}

section
variable [KClose A] [KClose B]

def kBall (r : ℝ) (x : A) : Set A := {y | ∃ q : ℝ, r < q ∧ kClose q y x}

def kThick (r : ℝ) (s : Set A) : Set A := {y | ∃ x ∈ s, y ∈ kBall r x}

variable {r q : ℝ} {x y z : A} {s t : Set A}

theorem mem_kBall : x ∈ kBall r x :=
  (exists_gt r).imp fun _ h => ⟨h, KClose.refl ..⟩

theorem kBall_symm (h : x ∈ kBall r y) : y ∈ kBall r x :=
  let ⟨_, h, k⟩ := h
  ⟨_, h, KClose.symm k⟩

theorem kBall_trans (h : x ∈ kBall r y) (g : y ∈ kBall r z) : x ∈ kBall r z :=
  let ⟨_, h, h'⟩ := h
  let ⟨_, g, g'⟩ := g
  ⟨_, lt_min h g, KClose.trans (KClose.mono h' (min_le_left ..)) (KClose.mono g' (min_le_right ..))⟩

theorem kBall_eq (h : x ∈ kBall r y) : kBall r x = kBall r y :=
  Set.Subset.antisymm (fun _ m => kBall_trans m h) (fun _ m => kBall_trans m (kBall_symm h))

theorem kBall_anti (h : q ≤ r) : kBall r x ⊆ kBall q x :=
  fun _ ⟨_, k, h'⟩ => ⟨_, lt_of_le_of_lt h k, h'⟩

theorem subset_kThick : s ⊆ kThick r s := fun _ h => ⟨_, h, mem_kBall⟩

theorem kBall_subset_kThick (h : x ∈ s) : kBall r x ⊆ kThick r s :=
  fun _ k => ⟨_, h, k⟩

theorem kThick_mono (h : s ⊆ t) : kThick r s ⊆ kThick r t :=
  fun _ ⟨_, m, k⟩ => ⟨_, h m, k⟩

theorem kThick_anti (h : q ≤ r) : kThick r s ⊆ kThick q s :=
  fun _ ⟨_, m, k⟩ => ⟨_, m, kBall_anti h k⟩

@[simp] theorem kThick_idem : kThick r (kThick r s) = kThick r s :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨_, m, h⟩, k⟩ => ⟨_, m, kBall_trans k h⟩) subset_kThick

@[simp] theorem kThick_univ : kThick r (Set.univ : Set A) = Set.univ :=
  Set.Subset.antisymm (Set.subset_univ _) subset_kThick

instance : KClose (A × B) where
  kClose p x y := kClose p x.1 y.1 ∧ kClose p x.2 y.2
  refl _ _ := ⟨KClose.refl .., KClose.refl ..⟩
  symm h := ⟨KClose.symm h.1, KClose.symm h.2⟩
  trans h g := ⟨KClose.trans h.1 g.1, KClose.trans h.2 g.2⟩
  mono h g := ⟨KClose.mono h.1 g, KClose.mono h.2 g⟩

theorem mem_kBall_prod {x y : A × B} :
    x ∈ kBall r y ↔ x.1 ∈ kBall r y.1 ∧ x.2 ∈ kBall r y.2 :=
  ⟨fun ⟨_, k, h⟩ => ⟨⟨_, k, h.1⟩, ⟨_, k, h.2⟩⟩, fun ⟨⟨_, h, h'⟩, ⟨_, g, g'⟩⟩ =>
    ⟨_, lt_min h g, KClose.mono h' (min_le_left ..), KClose.mono g' (min_le_right ..)⟩⟩

theorem kBall_prod (x : A × B) :
    kBall r x = kBall r x.1 ×ˢ kBall r x.2 :=
  Set.ext fun _ => mem_kBall_prod

theorem kThick_prod {u : Set B} :
    kThick r (s ×ˢ u) = kThick r s ×ˢ kThick r u := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨h, g⟩, m⟩
    obtain ⟨m, n⟩ := mem_kBall_prod.mp m
    exact ⟨⟨_, h, m⟩, ⟨_, g, n⟩⟩
  · rintro ⟨⟨y, h, m⟩, ⟨z, g, n⟩⟩
    exact ⟨(y, z), ⟨h, g⟩, mem_kBall_prod.mpr ⟨m, n⟩⟩

/-- Induce on subtypes, opt-in by instance declaration. -/
abbrev KClose.subtype (s : A → Prop) : KClose (Subtype s) where
  kClose q x y := kClose q x.val y.val
  refl _ _ := KClose.refl ..
  symm := KClose.symm
  trans := KClose.trans
  mono := KClose.mono

end

section
variable [AddCommGroup A] [Prices A] [PriceGroup A]

instance (priority := 20) : KClose A where
  kClose r x y := Price r (x - y)
  refl _ _ := by rw [sub_self]; exact .zero
  symm := Price.sub_symm
  trans {r x y z} h g := sub_add_sub_cancel x y z ▸ h.add g
  mono := Price.mono

theorem kBall_eq_disc (r : ℝ) (x : A) : kBall r x = disc r x := rfl

end

variable [Zoom] {R T : Type} [Reps A R] [Reps B T] [Arcs A] [Arcs B] [KClose A]

/-- Uniform width-$r$ regularity over (and through) $s$. -/
structure RegularZ (r : ℝ) (f : A → B) (s : Set A) : Prop where
  lifts : LiftsOn f (kThick r s)
  hol : ∀ x ∈ s, Hol f (kBall r x)

/-- Regular at some uniform width. -/
def SmoothZ (f : A → B) (s : Set A) : Prop :=
  ∃ r : ℝ, RegularZ r f s

variable {r q : ℝ} {f f' : A → B} {s t : Set A}

namespace RegularZ

theorem liftsOn (h : RegularZ r f s) : LiftsOn f s :=
  let ⟨_, hw⟩ := h.lifts
  ⟨_, fun _ hx => hw (subset_kThick hx)⟩

theorem mono (h : RegularZ r f s) (hs : t ⊆ s) : RegularZ r f t :=
  let ⟨_, hw⟩ := h.lifts
  ⟨⟨_, fun _ hx => hw (kThick_mono hs hx)⟩, fun _ hx => h.hol _ (hs hx)⟩

theorem weaken (h : RegularZ r f s) (hr : r ≤ q) : RegularZ q f s :=
  let ⟨_, hw⟩ := h.lifts
  ⟨⟨_, fun _ hx => hw (kThick_anti hr hx)⟩, fun _ hx _ ga gm =>
    h.hol _ hx ga fun _ hm => kBall_anti hr (gm hm)⟩

theorem thick (h : RegularZ r f s) : RegularZ r f (kThick r s) :=
  ⟨by rw [kThick_idem]; exact h.lifts,
   fun _ ⟨_, hx, m⟩ => (kBall_eq m).symm ▸ h.hol _ hx⟩

theorem congr (h : RegularZ r f s) (e : Set.EqOn f f' (kThick r s)) : RegularZ r f' s :=
  let ⟨_, hw⟩ := h.lifts
  ⟨⟨_, fun _ hx => e hx ▸ hw hx⟩, fun _ hx _ ga gm =>
    (h.hol _ hx ga gm).congr fun _ hm => e (kBall_subset_kThick hx (gm hm))⟩

theorem smoothZ (h : RegularZ r f s) : SmoothZ f s := ⟨_, h⟩

theorem const (b : B) : RegularZ r (fun _ => b) s :=
  ⟨⟨fun _ => rep b, fun _ _ _ _ => .rep b⟩, fun _ _ _ _ _ => .const _⟩

theorem id' : RegularZ r (fun x => x) s :=
  ⟨⟨fun a => a, fun _ _ _ h => h⟩, fun _ _ _ h _ => h⟩

variable {C P : Type} [Reps C P] [Arcs C]

theorem pair {g : A → C} (h : RegularZ r f s) (k : RegularZ r g s) :
    RegularZ r (fun x => (f x, g x)) s :=
  let ⟨u, hu⟩ := h.lifts
  let ⟨v, hv⟩ := k.lifts
  ⟨⟨fun x => (u x, v x), fun _ hx _ hr => ⟨hu hx hr, hv hx hr⟩⟩, fun _ hx _ a m =>
    ⟨h.hol _ hx a m, k.hol _ hx a m⟩⟩

theorem fst {g : A → B × C} (h : RegularZ r g s) : RegularZ r (fun x => (g x).1) s :=
  let ⟨u, hu⟩ := h.lifts
  ⟨⟨fun x => (u x).1, fun _ hx _ hr => (hu hx hr).1⟩, fun _ hx _ a m => (h.hol _ hx a m).1⟩

theorem snd {g : A → B × C} (h : RegularZ r g s) : RegularZ r (fun x => (g x).2) s :=
  let ⟨u, hu⟩ := h.lifts
  ⟨⟨fun x => (u x).2, fun _ hx _ hr => (hu hx hr).2⟩, fun _ hx _ a m => (h.hol _ hx a m).2⟩

theorem comp [KClose B] {g : B → C} {u : Set B} (k : RegularZ q g u)
    (h : RegularZ r f s) (m : Set.MapsTo f s u)
    (w : ∀ x ∈ s, Set.MapsTo f (kBall r x) (kBall q (f x))) :
    RegularZ r (fun x => g (f x)) s := by
  obtain ⟨v, hv⟩ := k.lifts
  obtain ⟨l, hl⟩ := h.lifts
  have e : Set.MapsTo f (kThick r s) (kThick q u) :=
    fun _ ⟨_, hx, hb⟩ => ⟨_, m hx, w _ hx hb⟩
  exact ⟨⟨fun x => v (l x), fun _ hx _ hr => hv (e hx) (hl hx hr)⟩,
    fun _ hx _ a b => k.hol _ (m hx) (h.hol _ hx a b) fun _ hm => w _ hx (b hm)⟩

end RegularZ

theorem SmoothZ.mono (h : SmoothZ f s) (hs : t ⊆ s) : SmoothZ f t :=
  let ⟨_, h⟩ := h
  ⟨_, h.mono hs⟩

theorem SmoothZ.liftsOn (h : SmoothZ f s) : LiftsOn f s :=
  let ⟨_, h⟩ := h
  h.liftsOn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
