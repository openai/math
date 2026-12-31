module

public import OAI.Geometry.Langlands.EF.Shrink.ShapeAPI

/-!
# Radius comparisons with metadata and finite pin slots
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

variable {d k d' s : ℕ} {G H : Base d k}

namespace Base

/-- Radius comparison with an arbitrary test on corresponding vertices.
The test may incorporate extra data *not* part of `Base` or `Basket`. -/
structure Near (r : ℕ) (P : G.V → H.V → Prop) (u : G.V) (v : H.V) : Prop where
  view : G.view r u = H.view r v
  test (w : Trail d r) (i : G.V) (j : H.V) :
    G.follow w.word u = some i → H.follow w.word v = some j → P i j

variable {r r' : ℕ} {P : G.V → H.V → Prop} {u : G.V} {v : H.V}

theorem Near.mono (h : Near r P u v) (le : r' ≤ r) : Near r' P u v :=
  ⟨view_mono le h.view, fun w => h.test ⟨w.word, w.bound.trans le⟩⟩

theorem Near.here (h : Near r P u v) : P u v :=
  h.test ⟨[], Nat.zero_le _⟩ u v rfl rfl

theorem Near.imp {Q : G.V → H.V → Prop} (h : Near r P u v)
    (hp : ∀ i j, P i j → Q i j) : Near r Q u v :=
  ⟨h.view, fun w i j a b => hp i j (h.test w i j a b)⟩

theorem Near.follow {u' : G.V} {v' : H.V} (h : Near r P u v) {w : Walk d}
    (le : w.length + r' ≤ r)
    (hu : G.follow w u = some u') (hv : H.follow w v = some v') :
    Near r' P u' v' := by
  refine ⟨view_follow' h.view le hu hv, ?_⟩
  intro t i j hi hj
  have len : (w ++ t.word).length ≤ r := by
    rw [List.length_append]
    exact (Nat.add_le_add_left t.bound _).trans le
  exact h.test ⟨w ++ t.word, len⟩ i j (by simp [follow_append, hu, hi])
    (by simp [follow_append, hv, hj])

end Base

namespace Basket
variable (A B : Basket d k)

structure Near (r : ℕ) (P : G.V → H.V → Prop) (x : A.Obj G) (y : A.Obj H) : Prop where
  key : A.key x = A.key y
  root : Base.Near r P (A.root x) (A.root y)

/-- Inverse routes. Together with the source key, each such route addresses
one object in a fiber, by a partial walk from the image. -/
structure Returns (f : ∀ G, A.Obj G → B.Obj G) (r : ℕ) where
  trail : ∀ G, A.Obj G → Base.Trail d r
  here : A.Here trail
  follows (G : Base d k) (x) : G.follow (trail G x).word (B.root (f G x)) = some (A.root x)

variable {A B} {r r' : ℕ} {P : G.V → H.V → Prop} {x : A.Obj G} {y : A.Obj H}
variable {f : ∀ G, A.Obj G → B.Obj G}

theorem Near.asMatch (h : A.Near r P x y) : A.Match r x y := ⟨h.key, h.root.view⟩
theorem Near.mono (h : A.Near r P x y) (le : r' ≤ r) : A.Near r' P x y :=
  ⟨h.key, h.root.mono le⟩

theorem Reach.near (hf : A.Reach B f) (r : ℕ) :
    ∃ R, ∀ {G H P x y}, A.Near R P x y → B.Near r P (f G x) (f H y) := by
  obtain ⟨⟨a, hk⟩, n, p, ⟨b, hp⟩, hw⟩ := hf
  refine ⟨a + b + n + r, ?_⟩
  intro G H P x y h
  refine ⟨hk (h.asMatch.mono (by omega)), h.root.follow ?_ (hw G x) ?_⟩
  · have := (p G x).bound; omega
  · rw [hp (h.asMatch.mono (by omega))]
    exact hw H y

theorem Reach.returns (hf : A.Reach B f) :
    ∃ n, ∀ r, n ≤ r → Nonempty (A.Returns B f r) := by
  obtain ⟨n, p, hp, hw⟩ := hf.route
  refine ⟨n, fun r le => ?_⟩
  let rev (w : Base.Trail d n) : Base.Trail d r :=
    ⟨Base.rev w.word, by rw [Base.length_rev]; exact w.bound.trans le⟩
  exact ⟨⟨_, hp.map rev, fun G x => (G.follow_rev _ _ _).mpr (hw G x)⟩⟩

namespace Returns
variable (R : A.Returns B f r)

def slot (G) (x : A.Obj G) := (R.trail G x, A.key x)

theorem unique {x z : A.Obj G} (h : f G x = f G z)
    (e : R.slot G x = R.slot G z) : x = z := by
  have := R.follows G x
  rw [(Prod.mk.inj e).1, h, R.follows] at this
  exact A.ext (Option.some.inj this.symm) (Prod.mk.inj e).2

end Returns

/-- A good comparison at targets matches entire fibers. No ambiguity from
aliasing by cycles, because a local route chooses a definite inverse slot. -/
theorem Reach.near_fibers (hf : A.Reach B f) (r : ℕ) :
    ∃ radius, ∀ {G H P} {x : B.Obj G} {y : B.Obj H}, B.Near radius P x y →
      ∃ e : {a // f G a = x} ≃ {b // f H b = y}, ∀ a, A.Near r P a.val (e a).val := by
  obtain ⟨n, hn⟩ := hf.returns
  obtain ⟨R⟩ := hn n le_rfl
  have hslot : A.Here R.slot := R.here.pair A.here_key
  obtain ⟨m, hm⟩ := hf.fiber_image hslot
  refine ⟨m + n + r, ?_⟩
  intro G H P x y h
  have himg := hm (h.asMatch.mono (by omega))
  have (a : {a // f G a = x}) :
      ∃ b : {b // f H b = y}, R.slot G a.val = R.slot H b.val := by
    have : ∃ b, f H b = y ∧ R.slot H b = R.slot G a.val :=
      (Set.ext_iff.mp himg _).mp ⟨a.val, a.property, rfl⟩
    obtain ⟨b, hb, e⟩ := this
    exact ⟨⟨b, hb⟩, e.symm⟩
  let F a := (this a).choose
  have hF a : R.slot G a.val = R.slot H (F a).val := (this a).choose_spec
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    exact Subtype.ext <| R.unique (a.property.trans b.property.symm) (by rw [hF, hF, hab])
  · intro b
    have : ∃ a, f G a = x ∧ R.slot G a = R.slot H b.val :=
      (Set.ext_iff.mp himg _).mpr ⟨b.val, b.property, rfl⟩
    obtain ⟨a, ha, e⟩ := this
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    exact R.unique ((F _).property.trans b.property.symm) ((hF _).symm.trans e)
  · intro a
    change A.Near _ P _ (F a).val
    obtain ⟨ht, hk⟩ := Prod.mk.inj (hF a)
    have hu := R.follows G a.val
    rw [a.property] at hu
    have hv := R.follows H (F a).val
    rw [(F a).property, ← ht] at hv
    exact ⟨hk, h.root.follow (by have := (R.trail G a.val).bound; omega) hu hv⟩

end Basket

/-! ## Assigning slots for pins

A deterministic choice for each shape of finite slots and local inverse walks
for the fibers of `send`. A pin index at an old site inherits a new address:
its site moves via `send`, its index is prefixed by the corresponding slot.
Some slots may be absent. -/

namespace Shape
variable (S : Shape d k d' s)

def pinRadius : ℕ :=
  max (S.reach_send false).returns.choose (S.reach_send true).returns.choose

def pinReturns (b : Bool) :
    (Basket.old d k).Returns S.out (S.send b) S.pinRadius :=
  Classical.choice <| (S.reach_send b).returns.choose_spec S.pinRadius (by
    cases b
    · exact le_max_left ..
    · exact le_max_right ..)

/-- Slot = walk to source vertex and copy there. -/
abbrev PinSlot := Base.Trail d S.pinRadius × Copies k

def pinSlot (b : Bool) (G : Base d k) (v : G.Old) : S.PinSlot :=
  (S.pinReturns b).slot G v

theorem pinSlot_here (b : Bool) : (Basket.old d k).Here (S.pinSlot b) :=
  (S.pinReturns b).here.pair (Basket.old d k).here_key

theorem pinSlot_unique (b : Bool) {v u : G.Old}
    (h : S.send b G v = S.send b G u) (e : S.pinSlot b G v = S.pinSlot b G u) :
    v = u :=
  (S.pinReturns b).unique h e

theorem pinSlot_follows (b : Bool) (v : G.Old) :
    G.follow (S.pinSlot b G v).1.word (S.out.root (S.send b G v)) = some v.1 :=
  (S.pinReturns b).follows G v

@[simp] theorem pinSlot_snd (b : Bool) (v : G.Old) : (S.pinSlot b G v).2 = v.2 := rfl

/-- Slots assigned at an output site. -/
def used (b : Bool) (G : Base d k) (o : S.New G) : Set S.PinSlot :=
  {i | ∃ v, S.send b G v = o ∧ S.pinSlot b G v = i}

theorem used_here (b : Bool) : S.out.Here (S.used b) :=
  (S.reach_send b).fiber_image (S.pinSlot_here b)

open scoped Classical in
def pinOwner (b : Bool) (o : S.New G) (i : S.PinSlot) : Option G.Old :=
  if i ∈ S.used b G o then
    (G.follow i.1.word (S.out.root o)).map fun v => (v, i.2)
  else none

@[simp] theorem pinOwner_slot (b : Bool) (v : G.Old) :
    S.pinOwner b (S.send b G v) (S.pinSlot b G v) = some v := by
  rw [pinOwner, ite_eq_left ⟨v, rfl, rfl⟩, pinSlot_follows]
  rfl

theorem pinOwner_eq_some (b : Bool) (o : S.New G) (i : S.PinSlot) (v : G.Old) :
    S.pinOwner b o i = some v ↔ S.send b G v = o ∧ S.pinSlot b G v = i := by
  constructor
  · by_cases h : i ∈ S.used b G o
    · obtain ⟨u, rfl, rfl⟩ := h
      rw [pinOwner_slot]
      rintro ⟨⟩
      exact ⟨rfl, rfl⟩
    · simp [pinOwner, h]
  · rintro ⟨rfl, rfl⟩; exact S.pinOwner_slot b v

end Shape

end OAI.Geometry.Langlands.EF.Shrink
