module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.SeedBasic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder.Preadd

open Sheet

-- Working in Type 1 as for Sheet.
variable {O : Type 1} {Hom : O → O → Type 1}
  [∀ A B, AddCommGroup (Hom A B)] (P : Preadd O Hom)

/-- Categorical mono via cancellation at zero. -/
def LeftCancel {A B} (f : Hom A B) : Prop :=
  ∀ ⦃C⦄ (g : Hom C A), P.comp f g = 0 → g = 0

/-- The coverage hypotheses for representation. We do not need to assume
covers closed under composition or containing identities. -/
structure Pretopology where
  Cover {A B} : Hom A B → Prop
  has_zero : ∃ z, P.id z = 0
  cancel {A B X} (e : Hom A B) (f : Hom B X) :
    Cover e → P.comp f e = 0 → f = 0
  descend {A B X} (e : Hom A B) (h : Hom A X) :
    Cover e →
    (∀ ⦃C⦄ (g : Hom C A), P.comp e g = 0 → P.comp h g = 0) →
    ∃ k, P.comp k e = h
  base_change {A B C} (e : Hom A B) (f : Hom C B) :
    Cover e → ∃ (D : O) (p : Hom D C) (q : Hom D A),
      Cover p ∧ P.comp f p = P.comp e q
  factor {A B} (f : Hom A B) :
    ∃ (C : O) (e : Hom A C) (m : Hom C B),
      Cover e ∧ P.LeftCancel m ∧ P.comp m e = f
  weak_pullback {A B X} (f : Hom A X) (g : Hom B X) :
    ∃ (C : O) (p : Hom C A) (q : Hom C B), P.comp f p = P.comp g q ∧
      ∀ ⦃D⦄ (u : Hom D A) (v : Hom D B),
        P.comp f u = P.comp g v →
        ∃ w, P.comp p w = u ∧ P.comp q w = v

namespace Pretopology
variable {P}
variable (T : P.Pretopology)

/-- A realization where the category itself is the full Sheet, covers
become concrete epis. -/
structure Rep (S : Sheet) where
  obj : O → S.Ob
  arr {A B} : Hom A B → S.Arr
  obj_bij : Function.Bijective obj
  arr_on {A B} (f : Hom A B) : arr f :ₒ obj A ⟶ obj B
  faithful {A B} : Function.Injective (@arr A B)
  full {A B} (g : S.Arr) :
    g :ₒ obj A ⟶ obj B → ∃ f : Hom A B, arr f = g
  arr_id (A) : arr (P.id A) = (obj A).id
  arr_comp {A B C} (g : Hom B C) (f : Hom A B) :
    arr (P.comp g f) = arr g ⊚ arr f
  arr_add {A B} (f g : Hom A B) : arr (f + g) = arr f + arr g
  obj_plus (A B) : obj (P.plus A B) = obj A ⊞ obj B
  arr_inl (A B) : arr (P.inl A B) = (obj A).inl (obj B)
  arr_inr (A B) : arr (P.inr A B) = (obj A).inr (obj B)
  arr_fst (A B) : arr (P.fst A B) = (obj A).fst (obj B)
  arr_snd (A B) : arr (P.snd A B) = (obj A).snd (obj B)
  epi {A B} (e : Hom A B) : T.Cover e → (arr e).Epi

/-! ## Subobject lattice -/

variable {A B C D X : O}

variable (P) in
/-- Mono divisors of an arrow. -/
def divisors (f : Hom A X) : ∀ B, Hom B X → Prop :=
  fun _ m => P.LeftCancel m ∧ ∃ k, P.comp m k = f

/-- A cut, coded by the mono divisors of its representatives. -/
structure Sieve (T : P.Pretopology) (X : O) where
  test : ∀ B, Hom B X → Prop
  principal : ∃ (A : O) (f : Hom A X), divisors P f = test

instance : PartialOrder (T.Sieve X) :=
  PartialOrder.lift (fun U => OrderDual.toDual U.test) (by
    rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl)

def image (f : Hom A X) : T.Sieve X :=
  ⟨divisors P f, _, f, rfl⟩

theorem represent (U : T.Sieve X) : ∃ (A : O) (f : Hom A X), T.image f = U := by
  rcases U with ⟨_, A, f, rfl⟩
  exact ⟨_, f, rfl⟩

/-- Cancel a cover from an equality. -/
theorem cancel_eq (e : Hom A B) (he : T.Cover e)
    {f g : Hom B X} (h : P.comp f e = P.comp g e) : f = g := by
  apply sub_eq_zero.mp
  exact T.cancel e _ he (by rw [P.sub_comp, h, sub_self])

theorem image_le (f : Hom A X) (g : Hom B X) :
    T.image f ≤ T.image g ↔
      ∃ (C : O) (e : Hom C A) (h : Hom C B), T.Cover e ∧ P.comp f e = P.comp g h := by
  constructor
  · intro H
    obtain ⟨D, p, m, hp, hm, mp⟩ := T.factor g
    obtain ⟨_, y, my⟩ := H D m ⟨hm, p, mp⟩
    obtain ⟨C, e, h, he, fe⟩ := T.base_change p y hp
    refine ⟨_, e, h, he, ?_⟩
    rw [← mp, ← my, P.comp_assoc, fe, P.comp_assoc]
  · rintro ⟨C, e, h, he, fe⟩ D m ⟨hm, k, mk⟩
    refine ⟨hm, ?_⟩
    have kills : ∀ ⦃Y⦄ (w : Hom Y C), P.comp e w = 0 → P.comp (P.comp k h) w = 0 := by
      intro Y w ew
      apply hm
      rw [← P.comp_assoc, ← P.comp_assoc m, mk, ← fe, P.comp_assoc, ew, P.comp_zero]
    obtain ⟨y, ye⟩ := T.descend e _ he kills
    refine ⟨y, T.cancel_eq e he ?_⟩
    rw [P.comp_assoc, ye, ← P.comp_assoc, mk, fe]

theorem image_comp_le (f : Hom A X) (g : Hom B A) :
    T.image (P.comp f g) ≤ T.image f := by
  rintro D m ⟨hm, k, mk⟩
  exact ⟨hm, P.comp k g, by rw [← P.comp_assoc, mk]⟩

theorem image_comp_cover (f : Hom A X) (e : Hom B A) (he : T.Cover e) :
    T.image (P.comp f e) = T.image f :=
  le_antisymm (T.image_comp_le f e)
    ((T.image_le ..).mpr ⟨_, e, P.id B, he, by rw [P.comp_id]⟩)

theorem image_comp_mono (f : Hom A X) {u : Hom B A} {v : Hom C A}
    (H : T.image u ≤ T.image v) :
    T.image (P.comp f u) ≤ T.image (P.comp f v) := by
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  exact (T.image_le ..).mpr ⟨_, e, h, he, by rw [P.comp_assoc, eq, P.comp_assoc]⟩

instance : BoundedOrder (T.Sieve X) where
  bot := T.image (0 : Hom X X)
  top := T.image (P.id X)
  bot_le U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.comp_zero] using T.image_comp_le f (0 : Hom X A)
  le_top U := by
    obtain ⟨A, f, rfl⟩ := T.represent U
    simpa only [P.id_comp] using T.image_comp_le (P.id X) f

theorem image_id : T.image (P.id X) = ⊤ := rfl

theorem image_zero : T.image (0 : Hom A X) = ⊥ :=
  le_antisymm
    (by
      change _ ≤ T.image (0 : Hom X X)
      simpa only [P.comp_zero] using T.image_comp_le (0 : Hom X X) (0 : Hom A X))
    bot_le

theorem image_bot {f : Hom A X} (hf : T.image f = ⊥) : f = 0 := by
  obtain ⟨_, e, _, he, h⟩ := (T.image_le f (0 : Hom X X)).mp hf.le
  exact T.cancel e f he (h.trans (P.zero_comp ..))

theorem image_top {f : Hom A X} (hf : T.Cover f) : T.image f = ⊤ := by
  rw [← T.image_id]
  simpa only [P.id_comp] using T.image_comp_cover (P.id X) f hf

/-! ### Galois connected image/preimage -/

theorem pushed (f : Hom A B) (U : T.Sieve A) :
    ∃ V, ∀ ⦃D⦄ (u : Hom D A), U = T.image u → V = T.image (P.comp f u) := by
  obtain ⟨X, x, rfl⟩ := T.represent U
  exact ⟨_, fun _ u e =>
    le_antisymm (T.image_comp_mono f e.le) (T.image_comp_mono f e.ge)⟩

def push (f : Hom A B) (U : T.Sieve A) : T.Sieve B :=
  (T.pushed f U).choose

theorem push_image (f : Hom A B) (u : Hom D A) :
    T.push f (T.image u) = T.image (P.comp f u) :=
  (T.pushed ..).choose_spec u rfl

theorem push_top (f : Hom A B) :
    T.push f ⊤ = T.image f := by
  rw [← T.image_id, T.push_image, P.comp_id]

theorem pulled (f : Hom A X) (V : T.Sieve X) :
    ∃ W, ∀ U, T.push f U ≤ V ↔ U ≤ W := by
  obtain ⟨B, g, rfl⟩ := T.represent V
  obtain ⟨C, p, q, fp, lift⟩ := T.weak_pullback f g
  refine ⟨T.image p, fun U => ?_⟩
  obtain ⟨D, u, rfl⟩ := T.represent U
  rw [T.push_image]
  constructor
  · intro H
    obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp H
    rw [P.comp_assoc] at eq
    obtain ⟨w, pw, _⟩ := lift _ _ eq
    rw [← T.image_comp_cover u e he, ← pw]
    exact T.image_comp_le p w
  · intro H
    apply (T.image_comp_mono f H).trans
    rw [fp]
    exact T.image_comp_le g q

def pull (f : Hom A X) (V : T.Sieve X) : T.Sieve A :=
  (T.pulled f V).choose

theorem adj (f : Hom A X) : GaloisConnection (T.push f) (T.pull f) :=
  fun _ V => (T.pulled f V).choose_spec _

/-! ### Lattice operations -/

theorem meet (U V : T.Sieve X) :
    ∃ W, W ≤ U ∧ W ≤ V ∧ ∀ R, R ≤ U → R ≤ V → R ≤ W := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  refine ⟨T.push f (T.pull f V), ?_, (T.adj f).l_u_le _, fun R hr hrs => ?_⟩
  · rw [← T.push_top]
    exact (T.adj f).monotone_l le_top
  obtain ⟨D, r, rfl⟩ := T.represent R
  obtain ⟨E, e, h, he, eq⟩ := (T.image_le ..).mp hr
  rw [← T.image_comp_cover r e he, eq, ← T.push_image] at hrs ⊢
  exact (T.adj f).monotone_l ((T.adj f _ _).mp hrs)

theorem join (U V : T.Sieve X) :
    ∃ W, U ≤ W ∧ V ≤ W ∧ ∀ R, U ≤ R → V ≤ R → W ≤ R := by
  obtain ⟨A, f, rfl⟩ := T.represent U
  obtain ⟨B, g, rfl⟩ := T.represent V
  let h := P.comp f (P.fst A B) + P.comp g (P.snd A B)
  refine ⟨T.image h, ?_, ?_, ?_⟩
  · have : P.comp h (P.inl A B) = f := by
      simp [h, P.add_comp, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · have : P.comp h (P.inr A B) = g := by
      simp [h, P.add_comp, P.comp_assoc]
    rw [← this]
    exact T.image_comp_le _ _
  · intro R hf hg D m hm
    obtain ⟨mm, k, mk⟩ := hf D m hm
    obtain ⟨_, l, ml⟩ := hg D m hm
    refine ⟨mm, P.comp k (P.fst ..) + P.comp l (P.snd ..), ?_⟩
    rw [P.comp_add, ← P.comp_assoc, mk, ← P.comp_assoc m, ml]

instance : Lattice (T.Sieve X) where
  inf U V := (T.meet U V).choose
  sup U V := (T.join U V).choose
  inf_le_left U V := (T.meet U V).choose_spec.1
  inf_le_right U V := (T.meet U V).choose_spec.2.1
  le_inf R U V := (T.meet U V).choose_spec.2.2 R
  le_sup_left U V := (T.join U V).choose_spec.1
  le_sup_right U V := (T.join U V).choose_spec.2.1
  sup_le U V R := (T.join U V).choose_spec.2.2 R

theorem image_sub (f g : Hom A X) :
    T.image (f - g) ≤ T.image f ⊔ T.image g := by
  have hf : T.image f ≤ T.image f ⊔ T.image g := le_sup_left
  have hg : T.image g ≤ T.image f ⊔ T.image g := le_sup_right
  intro D m hm
  obtain ⟨mm, k, mk⟩ := hf D m hm
  obtain ⟨_, l, ml⟩ := hg D m hm
  exact ⟨mm, k - l, by rw [P.comp_sub, mk, ml]⟩

/-! ### Seed -/

def seed : Seed P T.Sieve where
  map := T.push
  comap := T.pull
  gc := T.adj
  map_id U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.id_comp]
  map_comp f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, T.push_image, T.push_image, P.comp_assoc]
  map_zero _ _ U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.zero_comp, T.image_zero]
  map_sub f g U := by
    obtain ⟨_, _, rfl⟩ := T.represent U
    rw [T.push_image, P.sub_comp, T.push_image, T.push_image]
    exact T.image_sub _ _

theorem map_top (f : Hom A X) : T.seed.map f ⊤ = T.image f := T.push_top _

theorem seed_weakPB : T.seed.WeakPB := by
  intro A B C f g U V H
  obtain ⟨_, u, rfl⟩ := T.represent U
  obtain ⟨_, v, rfl⟩ := T.represent V
  change T.push f _ ≤ T.push g _ at H
  rw [T.push_image, T.push_image] at H
  obtain ⟨D, e, h, he, eq⟩ := (T.image_le ..).mp H
  refine ⟨D, P.comp u e, P.comp v h, ⊤, ?_⟩
  rw [T.map_top, T.map_top, T.map_top, T.image_comp_cover u e he]
  refine ⟨rfl, T.image_comp_le v h, ?_⟩
  rw [← P.comp_assoc, eq, P.comp_assoc, sub_self, T.image_zero]

end Pretopology

end OAI.NumberTheory.BSD.RADCOM.Builder.Preadd
