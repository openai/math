module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalEcho
public import Mathlib.Data.Prod.Lex
public import Mathlib.Topology.UnitInterval

/-!
# Relay indexing

For the auxiliary construction from PRS IV. We design independent cycles, visiting
each tick (log-two slot) of an echo interval. There are two half-tags per cycle
and tick since we turn via an intermediate ray. We also duplicate each tag, for
switching laser duties on and off along the parameter path. The two chambers have
separate relays.

We run over a sequence of segments, each parametrized by the unit interval.
The echo length in ticks can increase by multiples at joins. In segment `n`, cycles
through `n` are active; the new cycle at a join need not continue from the preceding
segment. The time convention is outward (increasing physical scale) in both chambers.
Indices include all copies across echoes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

/-- Echo length schedule. -/
structure Schedule where
  ticks : ℕ → ℕ
  two (n : ℕ) : 2 ≤ ticks n
  dvd_succ (n : ℕ) : ticks n ∣ ticks (n+1)

/-- A tag in the relay graph. Half-tags: false hits true in-slot;
true hits false of the next slot. -/
@[ext]
structure Tag where
  cycle : ℕ
  slot : ℤ
  half : Bool
  deriving Inhabited

/-- Index of a packet. Chamber of origin (true = future); the two siblings share
a tag but are launched at slightly different times. -/
@[ext]
structure UnitID extends Tag where
  origin : Bool
  sib : Bool
  deriving Inhabited

theorem Schedule.pos (S : Schedule) (n : ℕ) : 0 < S.ticks n :=
  lt_of_lt_of_le (by decide) (S.two n)

namespace Tag

def key (a : Tag) : ℤ ×ₗ ℕᵒᵈ ×ₗ Bool :=
  toLex (a.slot, toLex (OrderDual.toDual a.cycle, a.half))

instance : LinearOrder Tag := LinearOrder.lift' key (by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rintro ⟨rfl, rfl, rfl⟩; rfl)

theorem lt_iff {a b : Tag} : a < b ↔
    a.slot < b.slot ∨ (a.slot = b.slot ∧
      (b.cycle < a.cycle ∨ (a.cycle = b.cycle ∧ a.half < b.half))) := by
  change a.key < b.key ↔ _
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]; rfl

def shift (a : Tag) (k : ℤ) : Tag := { a with slot := a.slot + k }

def succ (a : Tag) : Tag :=
  { a with half := !a.half, slot := a.slot + if a.half then 1 else 0 }

def prev (a : Tag) : Tag :=
  { a with half := !a.half, slot := a.slot - if a.half then 0 else 1 }

def reduce (a : Tag) (p : ℕ) : Tag := { a with slot := a.slot % p }

def epoch (a : Tag) (p : ℕ) : ℤ := a.slot / p

def Active (a : Tag) (n : ℕ) : Prop := a.cycle ≤ n

def Home (a : Tag) (p : ℕ) : Prop := a.slot ∈ Set.Ico (0 : ℤ) p

noncomputable def roster (n p : ℕ) : Finset Tag :=
  ((Finset.Iic n) ×ˢ ((Finset.Ico (0:ℤ) p) ×ˢ Finset.univ)).image
    (fun x => ⟨x.1, x.2.1, x.2.2⟩)

instance (a : Tag) (n : ℕ) : Decidable (a.Active n) := inferInstanceAs (Decidable (_ ≤ _))

instance (a : Tag) (p : ℕ) : Decidable (a.Home p) :=
  inferInstanceAs (Decidable (0 ≤ a.slot ∧ a.slot < p))

theorem Active.mono {a : Tag} {n m : ℕ} (ha : a.Active n) (h : n ≤ m) :
    a.Active m := Nat.le_trans ha h

@[simp] theorem mem_roster {n p : ℕ} {a : Tag} :
    a ∈ roster n p ↔ a.Active n ∧ a.Home p := by
  cases a; simp [roster, Active, Home]

variable (a : Tag) (k l : ℤ) (p : ℕ)

@[simp] theorem shift_slot : (a.shift k).slot = a.slot + k := rfl
@[simp] theorem shift_cycle : (a.shift k).cycle = a.cycle := rfl
@[simp] theorem shift_half : (a.shift k).half = a.half := rfl

@[simp] theorem reduce_slot : (a.reduce p).slot = a.slot % p := rfl
@[simp] theorem reduce_cycle : (a.reduce p).cycle = a.cycle := rfl
@[simp] theorem reduce_half : (a.reduce p).half = a.half := rfl

@[simp] theorem succ_slot : a.succ.slot = a.slot + if a.half then 1 else 0 := rfl
@[simp] theorem succ_cycle : a.succ.cycle = a.cycle := rfl
@[simp] theorem succ_half : a.succ.half = !a.half := rfl

@[simp] theorem prev_slot : a.prev.slot = a.slot - if a.half then 0 else 1 := rfl
@[simp] theorem prev_cycle : a.prev.cycle = a.cycle := rfl
@[simp] theorem prev_half : a.prev.half = !a.half := rfl

@[simp] theorem active_shift {n : ℕ} : (a.shift k).Active n ↔ a.Active n := Iff.rfl
@[simp] theorem active_reduce {n : ℕ} : (a.reduce p).Active n ↔ a.Active n := Iff.rfl
@[simp] theorem active_succ {n : ℕ} : a.succ.Active n ↔ a.Active n := Iff.rfl
@[simp] theorem active_prev {n : ℕ} : a.prev.Active n ↔ a.Active n := Iff.rfl

@[simp] theorem shift_zero : a.shift 0 = a := by ext <;> simp
theorem shift_add : a.shift (k+l) = (a.shift k).shift l := by ext <;> simp [add_assoc]
theorem succ_shift : (a.shift k).succ = a.succ.shift k := by ext <;> simp; exact add_right_comm ..
theorem prev_shift : (a.shift k).prev = a.prev.shift k := by
  ext <;> simp
  exact add_sub_right_comm ..

@[simp] theorem shift_lt_shift {a b : Tag} : a.shift k < b.shift k ↔ a < b := by
  simp [lt_iff]

@[simp] theorem shift_inj {a b : Tag} : a.shift k = b.shift k ↔ a = b := by simp [Tag.ext_iff]

@[simp] theorem succ_prev : a.prev.succ = a := by
  cases h : a.half <;> ext <;> simp [h]

@[simp] theorem prev_succ : a.succ.prev = a := by
  cases h : a.half <;> ext <;> simp [h]

theorem succ_succ : a.succ.succ = a.shift 1 := by
  cases h : a.half <;> ext <;> simp [h]

theorem lt_succ : a < a.succ := by cases h : a.half <;> simp [lt_iff, h]

theorem shift_reduce : (a.reduce p).shift (a.epoch p * p) = a := by
  ext
  · rfl
  · rw [shift_slot, reduce_slot, epoch, mul_comm, Int.emod_add_mul_ediv]
  · rfl

theorem reduce_shift_mul : (a.shift (k*p)).reduce p = a.reduce p := by
  ext
  · rfl
  · exact Int.add_mul_emod_self_right ..
  · rfl

theorem epoch_shift_mul {p : ℕ} (hp : 0 < p) :
    (a.shift (k*p)).epoch p = a.epoch p + k :=
  Int.add_mul_ediv_right _ _ (Int.ofNat_ne_zero.mpr hp.ne')

theorem reduce_home {p : ℕ} (hp : 0 < p) : (a.reduce p).Home p := by
  have hp' := Int.natCast_pos.mpr hp
  exact ⟨Int.emod_nonneg _ hp'.ne', Int.emod_lt_of_pos _ hp'⟩

theorem reduce_eq {a : Tag} {p : ℕ} (h : a.Home p) : a.reduce p = a := by
  ext
  · rfl
  · exact Int.emod_eq_of_lt h.1 h.2
  · rfl

theorem epoch_eq_zero {a : Tag} {p : ℕ} (h : a.Home p) : a.epoch p = 0 :=
  Int.ediv_eq_zero_of_lt h.1 h.2

end Tag

namespace UnitID

def key (a : UnitID) : Bool ×ₗ Tag ×ₗ Bool :=
  toLex (a.origin, toLex (a.toTag, a.sib))

instance : LinearOrder UnitID := LinearOrder.lift' key (by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rintro ⟨rfl, rfl, rfl⟩; rfl)

theorem lt_iff {a b : UnitID} : a < b ↔
    a.origin < b.origin ∨ (a.origin = b.origin ∧
      (a.toTag < b.toTag ∨ (a.toTag = b.toTag ∧ a.sib < b.sib))) := by
  change a.key < b.key ↔ _
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]; rfl

def shift (a : UnitID) (k : ℤ) : UnitID := { a with toTag := a.toTag.shift k }
def succ (a : UnitID) : UnitID := { a with toTag := a.toTag.succ }
def prev (a : UnitID) : UnitID := { a with toTag := a.toTag.prev }
def reduce (a : UnitID) (p : ℕ) : UnitID := { a with toTag := a.toTag.reduce p }

noncomputable def roster (n p : ℕ) : Finset UnitID :=
  (Tag.roster n p ×ˢ (Finset.univ ×ˢ Finset.univ)).image
    (fun x => ⟨x.1, x.2.1, x.2.2⟩)

@[simp] theorem mem_roster {n p : ℕ} {a : UnitID} :
    a ∈ roster n p ↔ a.Active n ∧ a.Home p := by
  cases a
  simp [roster]

theorem eq_of {a b : UnitID} (ht : a.toTag = b.toTag) (ho : a.origin = b.origin)
    (hs : a.sib = b.sib) : a = b := by cases a; cases b; congr

variable (a : UnitID) (k l : ℤ) (p : ℕ)

@[simp] theorem shift_toTag : (a.shift k).toTag = a.toTag.shift k := rfl
@[simp] theorem shift_origin : (a.shift k).origin = a.origin := rfl
@[simp] theorem shift_sib : (a.shift k).sib = a.sib := rfl

@[simp] theorem reduce_toTag : (a.reduce p).toTag = a.toTag.reduce p := rfl
@[simp] theorem reduce_origin : (a.reduce p).origin = a.origin := rfl
@[simp] theorem reduce_sib : (a.reduce p).sib = a.sib := rfl

@[simp] theorem succ_toTag : a.succ.toTag = a.toTag.succ := rfl
@[simp] theorem succ_origin : a.succ.origin = a.origin := rfl
@[simp] theorem succ_sib : a.succ.sib = a.sib := rfl

@[simp] theorem prev_toTag : a.prev.toTag = a.toTag.prev := rfl
@[simp] theorem prev_origin : a.prev.origin = a.origin := rfl
@[simp] theorem prev_sib : a.prev.sib = a.sib := rfl

@[simp] theorem shift_zero : a.shift 0 = a := eq_of (Tag.shift_zero _) rfl rfl
theorem shift_add : a.shift (k+l) = (a.shift k).shift l := eq_of (Tag.shift_add ..) rfl rfl
theorem succ_shift : (a.shift k).succ = a.succ.shift k := eq_of (Tag.succ_shift ..) rfl rfl
theorem prev_shift : (a.shift k).prev = a.prev.shift k := eq_of (Tag.prev_shift ..) rfl rfl

@[simp] theorem shift_lt_shift {a b : UnitID} : a.shift k < b.shift k ↔ a < b := by simp [lt_iff]

@[simp] theorem shift_inj {a b : UnitID} : a.shift k = b.shift k ↔ a = b := by
  simp [UnitID.ext_iff]

@[simp] theorem succ_prev : a.prev.succ = a := eq_of (Tag.succ_prev _) rfl rfl
@[simp] theorem prev_succ : a.succ.prev = a := eq_of (Tag.prev_succ _) rfl rfl
theorem succ_succ : a.succ.succ = a.shift 1 := eq_of (Tag.succ_succ _) rfl rfl

theorem lt_succ : a < a.succ := lt_iff.mpr (.inr ⟨rfl, .inl a.toTag.lt_succ⟩)

theorem shift_reduce : (a.reduce p).shift (a.epoch p * p) = a :=
  eq_of (Tag.shift_reduce ..) rfl rfl

theorem reduce_shift_mul : (a.shift (k*p)).reduce p = a.reduce p :=
  eq_of (Tag.reduce_shift_mul ..) rfl rfl

theorem epoch_shift_mul {p : ℕ} (hp : 0 < p) :
    (a.shift (k*p)).epoch p = a.epoch p + k :=
  Tag.epoch_shift_mul _ _ hp

theorem reduce_home {p : ℕ} (hp : 0 < p) : (a.reduce p).Home p := Tag.reduce_home _ hp

theorem reduce_eq {a : UnitID} {p : ℕ} (h : a.Home p) : a.reduce p = a :=
  eq_of (Tag.reduce_eq h) rfl rfl

def asSib (a : UnitID) (s : Bool) : UnitID := { a with sib := s }

/-- Same origin and tag. -/
def Twin (a b : UnitID) : Prop := a.origin = b.origin ∧ a.toTag = b.toTag

variable (s : Bool)

@[simp] theorem asSib_toTag : (a.asSib s).toTag = a.toTag := rfl
@[simp] theorem asSib_origin : (a.asSib s).origin = a.origin := rfl
@[simp] theorem asSib_sib : (a.asSib s).sib = s := rfl
@[simp] theorem asSib_self : a.asSib a.sib = a := rfl

theorem asSib_twin : (a.asSib s).Twin a := ⟨rfl, rfl⟩

end UnitID

/-- Leg data indexed by active vertices; use with `Cards.Match`. -/
abbrev Cards (α : Type*) := ℕ → unitInterval → UnitID → α

namespace Cards

variable {α : Type*}

/-- Path data with agreement to multiples of one period. -/
structure Match [TopologicalSpace α] (f : Cards α) (S : Schedule)
    (shift : ℝ → α → α) : Prop where
  cont (n) {i : UnitID} : i.Active n → Continuous fun t => f n t i
  join (n) {i : UnitID} : i.Active n → f n 1 i = f (n+1) 0 i
  echo (n t) {i : UnitID} : i.Active n → ∀ k : ℤ,
    f n t (i.shift (k*S.ticks n)) = shift (Cyl.shift (k*S.ticks n)) (f n t i)

/-- Ignores sibling index (on active tags). -/
def Single (f : Cards α) : Prop :=
  ∀ (n t) {i j : UnitID}, i.Active n → i.Twin j → f n t i = f n t j

end Cards

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
