module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Bass
public import OAI.NumberTheory.Langlands.Operate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Space

/-!
# Lists modulo small range

Lists at each arity are internal raw lists modulo small-range.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool} {X Y : ℕ → Type}

abbrev dialScale (g : ℕ) := (frame g).labScale

lemma tiny_prod [∀ n, Finite (X n)] [∀ n, Finite (Y n)]
    [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)]
    (h : (dialScale g).Tiny X) (h' : (dialScale g).Tiny Y) :
    (dialScale g).Tiny (fun n => X n × Y n) := by
  unfold LabScale.Tiny at *
  simpa only [logCard_prod, add_div, add_zero] using h.add h'

abbrev Run (i : Pool) (X : ℕ → Type) := ∀ n, i n → X n

def follow (r : Reach i j) (x : Run j X) : Run i X := fun n a => x n (r n a)

def alter (f : ∀ n, X n → Y n) (x : Run i X) : Run i Y := fun n a => f n (x n a)

def Low (g : ℕ) (x : Run i X) : Prop := (dialScale g).Small x

namespace Low

variable {x x' : Run i X} {y : Run i Y}

lemma congr (h : Low g x) (e : ∀ᶠ n in U.f, ∀ a, x n a = x' n a) : Low g x' :=
  LabScale.Small.congr h e
lemma detect (h : Low g x) (e : ∀ᶠ n in U.f, ∀ a b, x n a = x n b → y n a = y n b) :
    Low g y :=
  LabScale.small_of_detected (fun n => Set.rangeFactorization (x n)) h
    (e.mono fun _ hn _ _ he => hn _ _ (congrArg Subtype.val he))

lemma post (h : Low g x) (f : ∀ n, X n → Y n) : Low g (alter f x) :=
  LabScale.Small.post h f

lemma pre (h : Low g x) (r : Reach j i) : Low g (follow r x) :=
  LabScale.small_of_detected
    (fun n a => Set.rangeFactorization (x n) (r n a)) h
    (.of_forall fun _ _ _ he => congrArg Subtype.val he)

lemma detect₂ (h : Low g x) (k : Low g y) {Z} {z : Run i Z}
    (e : ∀ᶠ n in U.f, ∀ a b, x n a = x n b → y n a = y n b → z n a = z n b) :
    Low g z :=
  LabScale.small_of_detected
    (fun n a => (Set.rangeFactorization (x n) a, Set.rangeFactorization (y n) a)) (tiny_prod h k)
    (e.mono fun _ hn _ _ he => hn _ _
      (congrArg Subtype.val (congrArg Prod.fst he)) (congrArg Subtype.val (congrArg Prod.snd he)))

lemma const (g : ℕ) (i : Pool) (a : ∀ n, X n) : Low g (i := i) (fun n _ => a n) :=
  LabScale.small_of_detected (fun _ _ => ()) ((dialScale g).tiny_subsingleton _)
    (.of_forall fun _ _ _ _ => rfl)

end Low

variable [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]

lemma Low.add {x y : Run i X} (h : Low g x) (k : Low g y) : Low g (x + y) :=
  h.detect₂ k (.of_forall fun _ _ _ => congrArg₂ (· + ·))

def lows (g : ℕ) (i : Pool) (X : ℕ → Type) [∀ n, AddCommGroup (X n)] :
    AddSubgroup (Run i X) where
  carrier := {x | Low g x}
  zero_mem' := Low.const _ _ _
  add_mem' := Low.add
  neg_mem' h := Low.post h (fun _ => (-·))

/-- Quotient list system. -/
def chorus (g : ℕ) (X : ℕ → Type) [∀ n, AddCommGroup (X n)] : Bass where
  seq i := Run i X ⧸ lows g i X
  play r := QuotientAddGroup.map _ _ (AddMonoidHom.mk' (follow r) (fun _ _ => rfl))
    fun _ h => Low.pre h r

/-- List class. -/
def sing (g : ℕ) : Run i X →+ chorus g X i := QuotientAddGroup.mk' _

lemma sing_eq {x y : Run i X} : sing g x = sing g y ↔ Low g (x - y) :=
  QuotientAddGroup.eq_iff_sub_mem

lemma sing_null {x : Run i X} : sing g x = 0 ↔ Low g x := by
  rw [← map_zero (sing g), sing_eq, sub_zero]

lemma play_sing (g : ℕ) (r : Reach i j) (x : Run j X) :
    (chorus g X).play r (sing g x) = sing g (follow r x) := rfl

lemma sing_onto (a : chorus g X i) : ∃ x, sing g x = a :=
  QuotientAddGroup.mk'_surjective _ a


lemma sing_congr {x y : Run i X} (e : ∀ᶠ n in U.f, ∀ a, x n a = y n a) :
    sing g x = sing g y :=
  sing_eq.mpr ((Low.const g i 0).congr (e.mono fun _ h _ => (sub_eq_zero.mpr (h _)).symm))

def VoiceOK (g : ℕ) (f : ∀ n, X n → Y n) : Prop :=
  ∀ (i) (x y : Run i X),
    sing g (alter f (x + y)) = sing g (alter f x) + sing g (alter f y)

variable {f : ∀ n, X n → Y n}

lemma voice_hom (h : ∀ᶠ n in U.f, ∀ a b, f n (a + b) = f n a + f n b) : VoiceOK g f := by
  intro i x y
  rw [← map_add]
  exact sing_congr (h.mono fun _ h' _ => h' _ _)

def lyre (h : VoiceOK g f) (i) : chorus g X i →+ chorus g Y i :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' _ (h i))
    (fun _ k => sing_null.mpr (Low.post k f))

def VoiceOK.tune (h : VoiceOK g f) : Tune (chorus g X) (chorus g Y) where
  atI := lyre h _
  play r x := by
    obtain ⟨x, rfl⟩ := sing_onto x
    rfl

lemma VoiceOK.sing (h : VoiceOK g f) (x : Run i X) :
    h.tune.atI (sing g x) = sing g (alter f x) := rfl

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
