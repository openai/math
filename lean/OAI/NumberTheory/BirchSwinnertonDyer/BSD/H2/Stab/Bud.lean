module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Device.Gem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CoreRaw

/-!
# Independent spectator states

`Agree` is a symmetric and transitive relation on pairs of a spectator
and a joint state, comparing by padding across fresh spectator slots.
Only self-related (independent) states represent classes.

`Bud` is the type of classes admitting a representative with an allowed spectator.
We prove joint-chart lemmas and provide recipes for lifting operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device

variable {G : Rig} {X : Raw G} {A B C Z W T Z' W' : G}

/-- Act on the final two spectator slots. -/
def slots (A : G) (e : Z ⊗ W ≅ Z' ⊗ W') :
    (A ⊗ Z) ⊗ W ≅ (A ⊗ Z') ⊗ W' :=
  α_ A Z W ≪≫ (A ◁ᵢ e) ≪≫ (α_ _ _ _).symm

@[simp] theorem slots_cyl (e : Z ⊗ W ≅ Z' ⊗ W') (x : X.pt A) :
    slots A e ◃ ((x ⊗ₛ 0) ⊗ₛ 0) = (x ⊗ₛ 0) ⊗ₛ 0 := by
  rw [slots, act_trans, act_trans, act_assoc, act_whiskerLeft, act_eq_iff]
  simp

def Agree (x : X.pt (A ⊗ Z)) (y : X.pt (A ⊗ W)) : Prop :=
  slots A (β_ Z W) ◃ (x ⊗ₛ 0) = y ⊗ₛ 0

/-- Enlarge the spectator slot. -/
def pad (W : G) (x : X.pt (A ⊗ Z)) : X.pt (A ⊗ Z ⊗ W) :=
  α_ A Z W ◃ (x ⊗ₛ 0)

@[simp] lemma gem_zero_tensor (a : Token A) (b : Token B) :
    gem (a.tensor b) (0 : X.pt _) = gem a 0 * gem b 0 := by
  rw [← gem_tensor]
  simp

@[simp] lemma gem_zero_ap (e : A ≅ B) (a : Token A) :
    gem (Token.ap e.hom a) (0 : X.pt _) = gem a 0 :=
  ((gem_eq_iff ..).mpr ⟨e, rfl, by simp⟩).symm

@[simp] lemma gem_zero_ap_inv (e : A ≅ B) (b : Token B) :
    gem (Token.ap e.inv b) (0 : X.pt _) = gem b 0 :=
  gem_zero_ap e.symm b


namespace Agree
variable {x : X.pt (A ⊗ Z)} {y : X.pt (A ⊗ W)} {z : X.pt (A ⊗ T)}

lemma beads (h : Agree x y) (a : Token A) (i : Token Z) (j : Token W) :
    gem (a.tensor i) x * gem j 0 = gem (a.tensor j) y * gem i 0 := by
  simpa [slots] using congrArg (gem ((a.tensor j).tensor i)) h

lemma of_beads (h : ∀ (a : Token A) (i : Token Z) (j : Token W),
    gem (a.tensor i) x * gem j 0 = gem (a.tensor j) y * gem i 0) :
    Agree x y := by
  unfold Agree
  gem_ext; intros
  simp [slots, h]

/-- Checking on pure tokens with a dummy pad also suffices. -/
lemma of_padded (T : G) (h : ∀ (a : Token A) (i : Token Z) (j : Token W) (k : Token T),
    gem (a.tensor i) x * gem j 0 * gem k 0 = gem (a.tensor j) y * gem i 0 * gem k 0) :
    Agree x y := by
  unfold Agree
  apply (ten_right_inj _ _ (0 : X.pt T)).mp
  gem_ext; intros
  simp [slots, h]

@[symm] lemma symm (h : Agree x y) : Agree y x :=
  of_beads fun _ _ _ => (h.beads ..).symm

lemma trans (h : Agree x y) (e : Agree y z) : Agree x z := by
  apply of_padded W
  intro a i k j
  rw [mul_right_comm, h.beads, mul_right_comm, e.beads, mul_right_comm]


lemma self (h : Agree x y) : Agree x x := h.trans h.symm

lemma eq {x' : X.pt (A ⊗ Z)} (h : Agree x x') : x = x' := by
  have k := h.self
  unfold Agree at k h
  exact (ten_right_inj ..).mp (k.symm.trans h)

lemma change (h : Agree x y) (e : W ≅ T) :
    Agree x ((A ◁ᵢ e) ◃ y) := by
  apply of_beads
  intro a i k
  simpa using h.beads a i (Token.ap e.inv k)

lemma enlarge (h : Agree x y) (T : G) : Agree x (pad T y) := by
  unfold Agree
  gem_ext
  intro a j k i
  simp [slots, pad]
  rw [← mul_assoc, h.beads, mul_right_comm]

lemma shrink (h : Agree x (pad T y)) : Agree x y := by
  apply of_padded T
  intro a i j k
  have e := h.beads a i (j.tensor k)
  simp [pad] at e
  rw [mul_assoc, e, mul_right_comm]

lemma cyl (x : X.pt A) (Z W : G) :
    Agree (x ⊗ₛ (0 : X.pt Z)) (x ⊗ₛ (0 : X.pt W)) :=
  slots_cyl ..

end Agree

structure Allows (G : Rig) where
  ok : G → Prop
  unit : ok (𝟙_ G)
  ten {Z W : G} : ok Z → ok W → ok (Z ⊗ W)

/-- An occupied class of Agree. -/
@[ext]
structure Bud (S : Allows G) (X : Raw G) (A : G) where
  Rep {Z : G} : X.pt (A ⊗ Z) → Prop
  occupied : ∃ Z, S.ok Z ∧ ∃ x : X.pt (A ⊗ Z), Rep x
  iff_agree {Z W : G} {x : X.pt (A ⊗ Z)} {y : X.pt (A ⊗ W)} :
    Rep x → (Rep y ↔ Agree x y)


structure Seen (S : Allows G) (p : G → Prop) : Prop where
  here : ∃ Z, S.ok Z ∧ p Z
  left {Z : G} : p Z → ∀ W, p (W ⊗ Z)
  right {Z : G} : p Z → ∀ W, p (Z ⊗ W)

variable {S : Allows G}

lemma Seen.and {p q : G → Prop} (h : Seen S p) (k : Seen S q) : Seen S (fun z => p z ∧ q z) where
  here := by
    obtain ⟨_,a,b⟩ := h.here
    obtain ⟨_,c,d⟩ := k.here
    exact ⟨_, S.ten a c, h.right b _, k.left d _⟩
  left m _ := ⟨h.left m.1 _, k.left m.2 _⟩
  right m _ := ⟨h.right m.1 _, k.right m.2 _⟩

namespace Bud

def of (ok : S.ok Z) (x : X.pt (A ⊗ Z)) (h : Agree x x) : Bud S X A where
  Rep y := Agree x y
  occupied := ⟨_,ok,x,h⟩
  iff_agree e := ⟨e.symm.trans, e.trans⟩

lemma of_rep (ok : S.ok Z) (x : X.pt (A ⊗ Z)) (h : Agree x x) :
    (of ok x h).Rep x := h

def plant (S : Allows G) (x : X.pt A) : Bud S X A :=
  of S.unit (x ⊗ₛ 0) (Agree.cyl ..)

lemma plant_rep (S : Allows G) (x : X.pt A) (Z : G) :
    (plant S x).Rep (x ⊗ₛ (0 : X.pt Z)) := Agree.cyl ..

namespace Rep

variable {u v : Bud S X A} {x x' : X.pt (A ⊗ Z)} {y : X.pt (A ⊗ W)}

lemma agree (h : u.Rep x) (k : u.Rep y) : Agree x y :=
  (u.iff_agree h).mp k

lemma self (h : u.Rep x) : Agree x x := h.agree h

lemma more (h : u.Rep x) (a : Agree x y) : u.Rep y :=
  (u.iff_agree h).mpr a


lemma unique (h : u.Rep x) (k : u.Rep x') : x = x' := (h.agree k).eq

lemma ext (h : u.Rep x) (k : v.Rep x) : u = v := by
  ext
  rw [u.iff_agree h, v.iff_agree k]

lemma eq (h : u.Rep x) (k : v.Rep x') (e : x = x') : u = v := h.ext (e ▸ k)

lemma eq_iff (h : u.Rep x) (k : v.Rep x') : u = v ↔ x = x' :=
  ⟨by rintro rfl; exact h.unique k, h.eq k⟩

lemma change (h : u.Rep x) (e : Z ≅ W) : u.Rep ((A ◁ᵢ e) ◃ x) :=
  h.more (h.self.change e)

lemma enlarge (h : u.Rep x) (W : G) : u.Rep (pad W x) :=
  h.more (h.self.enlarge W)

lemma shrink (h : u.Rep (pad W x)) : u.Rep x :=
  h.more h.self.shrink

end Rep

lemma seen (u : Bud S X A) : Seen S (fun Z => ∃ x : X.pt (A ⊗ Z), u.Rep x) where
  here := u.occupied
  left := by
    rintro Z ⟨_,h⟩ W
    exact ⟨_, (h.enlarge W).change (β_ _ _)⟩
  right := by
    rintro _ ⟨_,h⟩ W
    exact ⟨_, h.enlarge W⟩

lemma one (u : Bud S X A) : ∃ (Z : G) (x : X.pt (A ⊗ Z)), u.Rep x := by
  obtain ⟨_,_,h⟩ := u.occupied
  exact ⟨_,h⟩

lemma two (u : Bud S X A) (v : Bud S X B) :
    ∃ (Z : G) (x : X.pt (A ⊗ Z)) (y : X.pt (B ⊗ Z)), u.Rep x ∧ v.Rep y := by
  obtain ⟨_,_,⟨_,a⟩,_,b⟩ := (u.seen.and v.seen).here
  exact ⟨_,_,_,a,b⟩

lemma three (u : Bud S X A) (v : Bud S X B) (w : Bud S X C) :
    ∃ (Z : G) (x : X.pt (A ⊗ Z)) (y : X.pt (B ⊗ Z)) (z : X.pt (C ⊗ Z)),
      u.Rep x ∧ v.Rep y ∧ w.Rep z := by
  obtain ⟨_,_,⟨⟨_,a⟩,_,b⟩,_,c⟩ := ((u.seen.and v.seen).and w.seen).here
  exact ⟨_,_,_,_,a,b,c⟩

lemma four {D : G} (u : Bud S X A) (v : Bud S X B) (w : Bud S X C) (r : Bud S X D) :
    ∃ (Z : G) (x : X.pt (A ⊗ Z)) (y : X.pt (B ⊗ Z)) (z : X.pt (C ⊗ Z)) (t : X.pt (D ⊗ Z)),
      u.Rep x ∧ v.Rep y ∧ w.Rep z ∧ r.Rep t := by
  obtain ⟨_,_,⟨⟨_,a⟩,_,b⟩,⟨_,c⟩,_,d⟩ := ((u.seen.and v.seen).and (w.seen.and r.seen)).here
  exact ⟨_,_,_,_,_,a,b,c,d⟩

/-! ## Recipes -/

variable {Y : Raw G} {α : Type*}

def unary (f : ∀ Z : G, X.pt (A ⊗ Z) → Y.pt (C ⊗ Z))
    (hf : ∀ {Z W : G} {x y}, Agree x y → Agree (f Z x) (f W y))
    (u : Bud S X A) :
    {w : Bud S Y C // ∀ {Z : G} {x}, u.Rep x → w.Rep (f Z x)} :=
  Classical.choice (by
    obtain ⟨Z,ok,x,h⟩ := u.occupied
    exact ⟨⟨of ok _ (hf h.self), fun k => hf (h.agree k)⟩⟩)

def binary (f : ∀ Z : G, X.pt (A ⊗ Z) → X.pt (B ⊗ Z) → Y.pt (C ⊗ Z))
    (hf : ∀ {Z W : G} {x y x' y'}, Agree x x' → Agree y y' → Agree (f Z x y) (f W x' y'))
    (u : Bud S X A) (v : Bud S X B) :
    {w : Bud S Y C // ∀ {Z : G} {x y}, u.Rep x → v.Rep y → w.Rep (f Z x y)} :=
  Classical.choice (by
    obtain ⟨Z,ok,⟨x,h⟩,y,k⟩ := (u.seen.and v.seen).here
    exact ⟨⟨of ok _ (hf h.self k.self), fun a b => hf (h.agree a) (k.agree b)⟩⟩)


def test (f : ∀ Z : G, X.pt (A ⊗ Z) → X.pt (B ⊗ Z) → α)
    (hf : ∀ {Z W : G} {x y x' y'}, Agree x x' → Agree y y' → f Z x y = f W x' y')
    (u : Bud S X A) (v : Bud S X B) :
    {r : α // ∀ {Z : G} {x y}, u.Rep x → v.Rep y → r = f Z x y} :=
  Classical.choice (by
    obtain ⟨_,_,_,h,k⟩ := u.two v
    exact ⟨⟨_, fun a b => hf (h.agree a) (k.agree b)⟩⟩)

end Bud

/-! ## Parking

An order-like condition on spectators through states. In a large
ultrapower we'll obtain countable upper bounds. -/

def Parks (X : Raw G) (Z W : G) : Prop :=
  ∃ e : Z ⊗ W ≅ W ⊗ Z, ∀ (A : G) (x : X.pt (A ⊗ Z)),
    ∃ y : X.pt (A ⊗ W), slots A e ◃ (x ⊗ₛ 0) = y ⊗ₛ 0

def Ample (S : Allows G) (X : Raw G) : Prop :=
  ∀ Z : ℕ → G, (∀ n, S.ok (Z n)) → ∃ W, S.ok W ∧ ∀ n, Parks X (Z n) W

lemma Parks.can_rep (p : Parks X Z W) {u : Bud S X A} {x : X.pt (A ⊗ Z)}
    (h : u.Rep x) : ∃ y : X.pt (A ⊗ W), u.Rep y := by
  obtain ⟨e,r⟩ := p
  obtain ⟨y,k⟩ := r A x
  rw [slots, act_trans, act_trans, act_eq_iff] at k
  change _ ◃ pad W x = pad Z y at k
  refine ⟨y, Bud.Rep.shrink (W := Z) ?_⟩
  rw [← k]
  exact (h.enlarge W).change e


lemma Ample.joint (ample : Ample S X) (u : ℕ → Bud S X A) :
    ∃ (Z : G) (x : ℕ → X.pt (A ⊗ Z)), S.ok Z ∧ ∀ n, (u n).Rep (x n) := by
  choose Z ok r using fun n => (u n).occupied
  choose y hy using r
  obtain ⟨W,w,p⟩ := ample Z ok
  choose x hx using fun n => (p n).can_rep (hy n)
  exact ⟨_,x,w,hx⟩

end Stab
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
