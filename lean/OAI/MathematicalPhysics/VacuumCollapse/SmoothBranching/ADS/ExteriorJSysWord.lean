module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysCombinatorics

/-!
# Signed words

We use multisets `Ink A` of signed letters, to keep track of products
in expansions in the junction argument of ADS and its spectral labels.
The letters account for occurrences of primary waves. A multiset
records actual occurrences; the associated element of the free abelian
group (`Word A`) forgets cancellation pairs.

This file gives the algebra of this pair of types. The types are abbreviations;
operations like `Ink.word` and `Word.len` can be used in field notation
when the type is written with the abbreviation.

We also equip them with discrete representations and lifting lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Ext.J

abbrev Ink (A : Type) := Multiset (ℤˣ × A)
abbrev Word (A : Type) := A →₀ ℤ

variable {A B : Type}

namespace Ink

/-- Pass from signed multiset to word, forgetting cancellation pairs. -/
def word (m : Ink A) : Word A :=
  (m.map fun p => Finsupp.single p.2 (p.1 : ℤ)).sum

def flip (m : Ink A) : Ink A :=
  m.map (fun p => (-p.1, p.2))

def push (f : A → B) (m : Ink A) : Ink B :=
  m.map (fun p => (p.1, f p.2))

@[simp] theorem word_zero : word (0 : Ink A) = 0 := rfl

@[simp] theorem word_add (m n : Ink A) : word (m + n) = m.word + n.word := by
  simp [word]

@[simp] theorem word_cons (p : ℤˣ × A) (m : Ink A) :
    word (p ::ₘ m) = Finsupp.single p.2 (p.1 : ℤ) + m.word := by
  simp [word]

@[simp] theorem word_singleton (p : ℤˣ × A) :
    word {p} = Finsupp.single p.2 (p.1 : ℤ) := by
  simp [word]

theorem word_apply [DecidableEq A] (m : Ink A) (a : A) :
    m.word a = (m.count (1,a) : ℤ) - m.count (-1,a) := by
  induction m using Multiset.induction with
  | empty => simp
  | cons p m ih =>
    obtain ⟨u,b⟩ := p
    rw [word_cons, Finsupp.add_apply, Finsupp.single_apply, ih]
    rcases Int.units_eq_one_or u with rfl | rfl <;> by_cases h : a = b
    · subst b; simp; ring
    · simp [h, Ne.symm h]
    · subst b; simp; ring
    · simp [h, Ne.symm h]

@[simp] theorem card_flip (m : Ink A) : m.flip.card = m.card := by simp [flip]

@[simp] theorem count_flip [DecidableEq A] (m : Ink A) (u : ℤˣ) (a : A) :
    m.flip.count (u,a) = m.count (-u,a) := by
  let f := fun p : ℤˣ × A => (-p.1,p.2)
  have hf : Function.Involutive f := fun _ => by simp only [f,neg_neg,Prod.mk.eta]
  simpa only [flip,f,neg_neg] using Multiset.count_map_eq_count' f m hf.injective (-u,a)

@[simp] theorem mem_flip {m : Ink A} {u : ℤˣ} {a : A} :
    (u,a) ∈ m.flip ↔ (-u,a) ∈ m := by
  classical
  simp only [← Multiset.count_pos, count_flip]

@[simp] theorem flip_zero : flip (0 : Ink A) = 0 := rfl

@[simp] theorem flip_flip (m : Ink A) : m.flip.flip = m := by
  simp [flip]

@[simp] theorem flip_add (m n : Ink A) : flip (m+n) = m.flip + n.flip := by simp [flip]

@[simp] theorem flip_cons (p : ℤˣ × A) (m : Ink A) :
    flip (p ::ₘ m) = (-p.1,p.2) ::ₘ m.flip := by simp [flip]

@[simp] theorem flip_singleton (p : ℤˣ × A) : flip {p} = {(-p.1,p.2)} := by simp [flip]

@[simp] theorem flip_le_flip {m n : Ink A} : m.flip ≤ n.flip ↔ m ≤ n :=
  ⟨fun h => by simpa only [flip_flip] using
      (show m.flip.flip ≤ n.flip.flip from Multiset.map_le_map h),
    Multiset.map_le_map⟩

@[simp] theorem word_flip (m : Ink A) : m.flip.word = -m.word := by
  classical
  ext
  simp [word_apply]

variable (f : A → B)

@[simp] theorem push_zero : push f 0 = 0 := rfl

@[simp] theorem push_add (m n : Ink A) : push f (m+n) = m.push f + n.push f := by simp [push]

@[simp] theorem push_cons (p : ℤˣ × A) (m : Ink A) :
    push f (p ::ₘ m) = (p.1,f p.2) ::ₘ m.push f := by simp [push]

@[simp] theorem push_singleton (p : ℤˣ × A) : push f {p} = {(p.1,f p.2)} := by simp [push]

@[simp] theorem card_push (m : Ink A) : (m.push f).card = m.card := by simp [push]

theorem push_flip (m : Ink A) : m.flip.push f = (m.push f).flip := by simp [push,flip]

@[simp] theorem mem_push {m : Ink A} {u : ℤˣ} {b : B} :
    (u,b) ∈ m.push f ↔ ∃ a, (u,a) ∈ m ∧ f a = b := by simp [push]

end Ink

namespace Word

/-- Cancellation-free multiset for a given word. -/
def ink (w : Word A) : Ink A :=
  w.support.val.bind fun a =>
    Multiset.replicate (w a).toNat (1,a) +
      Multiset.replicate (-w a).toNat (-1,a)

def len (w : Word A) := w.ink.card

theorem len_eq (w : Word A) : w.len = ∑ a ∈ w.support, (w a).natAbs := by
  unfold len ink
  simp only [Multiset.card_bind,Function.comp_def,Multiset.card_add,Multiset.card_replicate]
  exact Finset.sum_congr rfl fun _ _ => by omega

@[simp] theorem count_ink [DecidableEq A] (w : Word A) (u : ℤˣ) (a : A) :
    w.ink.count (u,a) = ((u : ℤ) * w a).toNat := by
  simp only [ink, Multiset.count_bind, Multiset.count_add]
  rw [show ∀ f : A → ℕ, (w.support.val.map f).sum = ∑ i ∈ w.support, f i from fun _ => rfl]
  rw [Finset.sum_eq_single a]
  · rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Multiset.count_replicate]
  · intro b _ h
    simp [Multiset.count_replicate, h]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h]
    simp

@[simp] theorem mem_ink {w : Word A} {u : ℤˣ} {a : A} :
    (u,a) ∈ w.ink ↔ 0 < (u : ℤ) * w a := by
  classical
  rw [←Multiset.count_pos, count_ink]
  omega

theorem mem_support_iff {w : Word A} {a : A} :
    a ∈ w.support ↔ ∃ u, (u,a) ∈ w.ink := by
  simp only [Finsupp.mem_support_iff, mem_ink]
  refine ⟨fun h => ?_,fun ⟨_,h⟩ => right_ne_zero_of_mul h.ne'⟩
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨-1,by simpa using h⟩
  · exact ⟨1,by simpa using h⟩

@[simp] theorem word_ink (w : Word A) : w.ink.word = w := by
  classical
  ext
  simp [Ink.word_apply]

@[simp] theorem ink_zero : ink (0 : Word A) = 0 := by simp [ink]

@[simp] theorem len_zero : len (0 : Word A) = 0 := by simp [len]

theorem ink_injective : Function.Injective (ink (A := A)) :=
  Function.LeftInverse.injective word_ink

@[simp] theorem ink_eq_zero {w : Word A} : w.ink = 0 ↔ w = 0 := by
  rw [← ink_zero, ink_injective.eq_iff]

@[simp] theorem len_eq_zero {w : Word A} : w.len = 0 ↔ w = 0 := by simp [len]

@[simp] theorem ink_neg (w : Word A) : ink (-w) = w.ink.flip := by
  classical
  ext ⟨_,_⟩
  simp

@[simp] theorem len_neg (w : Word A) : len (-w) = w.len := by simp [len]

end Word

namespace Ink

theorem ink_word_le (m : Ink A) : m.word.ink ≤ m := by
  classical
  apply Multiset.le_iff_count.mpr
  rintro ⟨u,a⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp [word_apply]

theorem len_word_le (m : Ink A) : m.word.len ≤ m.card :=
  Multiset.card_le_card m.ink_word_le

theorem ink_word_eq_iff {m : Ink A} : m.word.ink = m ↔ m.word.len = m.card :=
  ⟨fun e => congrArg _ e,fun e => Multiset.eq_of_le_of_card_le m.ink_word_le e.ge⟩

end Ink

namespace Word

theorem ink_add_le (v w : Word A) : ink (v+w) ≤ v.ink + w.ink := by
  simpa only [Ink.word_add, word_ink] using Ink.ink_word_le (v.ink + w.ink)

theorem len_add_le (v w : Word A) : len (v+w) ≤ v.len + w.len := by
  simpa only [len, Multiset.card_add] using Multiset.card_le_card (ink_add_le v w)

theorem len_sub_le (v w : Word A) : len (v-w) ≤ v.len + w.len := by
  simpa only [sub_eq_add_neg, len_neg] using len_add_le v (-w)

@[simp] theorem len_single (a : A) (k : ℤ) : len (Finsupp.single a k) = k.natAbs :=
  (len_eq _).trans (Finsupp.sum_single_index (a := a) (b := k) (h := fun _ => Int.natAbs) rfl)

theorem ink_single_unit (a : A) (u : ℤˣ) :
    ink (Finsupp.single a (u : ℤ)) = {(u,a)} := by
  rw [← Ink.word_singleton (u,a), Ink.ink_word_eq_iff, Ink.word_singleton, len_single]
  rcases Int.units_eq_one_or u with rfl|rfl <;> rfl

/-- Standard generator. -/
def one (a : A) : Word A := Finsupp.single a 1

@[simp] theorem len_one (a : A) : (one a).len = 1 := by simp [one]

@[simp] theorem ink_one (a : A) : (one a).ink = {(1,a)} := ink_single_unit a 1

theorem one_apply [DecidableEq A] (a b : A) :
    one a b = if a = b then 1 else 0 := Finsupp.single_apply

/-- Send letters of A to letters of B. -/
def push (f : A → B) (w : Word A) : Word B := w.mapDomain f

section
variable (f : A → B)

@[simp] theorem push_zero : push f 0 = 0 := by simp [push]

@[simp] theorem push_add (v w : Word A) : push f (v+w) = v.push f + w.push f :=
  Finsupp.mapDomain_add

@[simp] theorem push_neg (w : Word A) : push f (-w) = -w.push f := by
  rw [eq_neg_iff_add_eq_zero, ← push_add, neg_add_cancel, push_zero]

@[simp] theorem push_sub (v w : Word A) : push f (v-w) = v.push f - w.push f := by
  simp [sub_eq_add_neg]

@[simp] theorem push_single (a : A) (k : ℤ) :
    push f (Finsupp.single a k) = Finsupp.single (f a) k :=
  Finsupp.mapDomain_single

@[simp] theorem push_one (a : A) : (one a).push f = one (f a) := push_single ..

@[simp] theorem push_id (w : Word A) : w.push id = w := Finsupp.mapDomain_id

theorem push_comp {C : Type} (g : B → C) (w : Word A) :
    w.push (g ∘ f) = (w.push f).push g := Finsupp.mapDomain_comp

@[simp] theorem word_push (m : Ink A) : (m.push f).word = m.word.push f := by
  induction m using Multiset.induction with
  | empty => simp
  | cons _ _ ih => simp [ih]

theorem ink_push_le (w : Word A) : (w.push f).ink ≤ w.ink.push f := by
  simpa only [word_push,word_ink] using (w.ink.push f).ink_word_le

theorem len_push_le (w : Word A) : (w.push f).len ≤ w.len :=
  (Multiset.card_le_card (w.ink_push_le f)).trans_eq (Ink.card_push _ _)

end

section
variable {f : A → B}

theorem push_out (w : Word A) {b : B} (hb : b ∉ Set.range f) :
    w.push f b = 0 := Finsupp.mapDomain_of_notMem_range w b hb

variable (hf : Function.Injective f)
include hf

theorem push_apply (w : Word A) (a : A) : w.push f (f a) = w a :=
  Finsupp.mapDomain_apply_of_injective hf _ _

theorem push_injective : Function.Injective (push f) := Finsupp.mapDomain_injective hf

theorem len_push (w : Word A) : (w.push f).len = w.len := by
  rw [len_eq,len_eq]
  exact Finsupp.sum_mapDomain_index_inj (s := w) (h := fun _ => Int.natAbs) hf

theorem ink_push (w : Word A) : (w.push f).ink = w.ink.push f :=
  Multiset.eq_of_le_of_card_le (w.ink_push_le f)
    ((Ink.card_push ..).le.trans (w.len_push hf).ge)

end

/-! ## Evaluation -/

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def dot (w : Word A) (f : A → M) : M := w.sum (fun a k => k • f a)

theorem dot_def (w : Word A) (f : A → M) :
    w.dot f = ∑ a ∈ w.support, w a • f a := rfl

@[simp] theorem single_dot (a : A) (k : ℤ) (f : A → M) :
    dot (Finsupp.single a k) f = k • f a :=
  Finsupp.sum_single_index (zero_smul ..)

@[simp] theorem one_dot (a : A) (f : A → M) : (one a).dot f = f a := by simp [one]

@[simp] theorem zero_dot (f : A → M) : dot 0 f = 0 := by simp [dot_def]

@[simp] theorem add_dot (v w : Word A) (f : A → M) :
    dot (v+w) f = v.dot f + w.dot f :=
  Finsupp.sum_add_index' (fun _ => zero_smul ..) (fun _ _ _ => add_smul ..)

def eval (f : A → M) : Word A →+ M where
  toFun w := w.dot f
  map_zero' := zero_dot f
  map_add' v w := add_dot v w f

@[simp] theorem eval_apply (f : A → M) (w : Word A) : eval f w = w.dot f := rfl

@[simp] theorem neg_dot (w : Word A) (f : A → M) : dot (-w) f = -w.dot f :=
  map_neg (eval f) w

@[simp] theorem sub_dot (v w : Word A) (f : A → M) :
    dot (v-w) f = v.dot f - w.dot f :=
  map_sub (eval f) v w

theorem push_dot (w : Word A) (f : A → B) (g : B → M) :
    (w.push f).dot g = w.dot (fun a => g (f a)) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_smul ..) (fun _ _ _ => add_smul ..)

theorem dot_word (m : Ink A) (f : A → M) :
    m.word.dot f = (m.map fun p => (p.1 : ℤ) • f p.2).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons _ _ ih => simp [ih]

variable (w : Word A)

theorem dot_congr {f g : A → M} (h : ∀ a ∈ w.support, f a = g a) :
    w.dot f = w.dot g := Finset.sum_congr rfl fun a ha => by simp only [h a ha]

theorem map_dot (h : M →+ N) (f : A → M) :
    h (w.dot f) = w.dot (fun a => h (f a)) := by
  simp only [dot_def,map_sum,map_zsmul]

theorem dot_dot (f : A → Word B) (g : B → M) :
    (w.dot f).dot g = w.dot (fun a => (f a).dot g) :=
  w.map_dot (eval g) f

theorem dot_apply (f : A → Word B) (b : B) :
    w.dot f b = w.dot (fun a => f a b) :=
  w.map_dot (Finsupp.applyAddHom b) f

@[simp] theorem dot_zero : w.dot (0 : A → M) = 0 := by simp [dot_def]

@[simp] theorem dot_add (f g : A → M) :
    w.dot (f + g) = w.dot f + w.dot g := by simp [dot_def,Finset.sum_add_distrib]

def functional : (A → M) →+ M where
  toFun := w.dot
  map_zero' := w.dot_zero
  map_add' := w.dot_add

@[simp] theorem dot_neg (f : A → M) : w.dot (-f) = -w.dot f :=
  map_neg w.functional f

@[simp] theorem dot_sub (f g : A → M) : w.dot (f - g) = w.dot f - w.dot g :=
  map_sub w.functional f g

@[simp] theorem dot_one : w.dot one = w := by
  rw [dot]
  simp only [one, Finsupp.smul_single, zsmul_eq_mul, mul_one]
  exact w.sum_single

theorem dot_one_map (f : A → B) : w.dot (fun a => one (f a)) = w.push f := by
  rw [← w.push_dot f, dot_one]

theorem dot_single [DecidableEq A] (a : A) (x : M) :
    w.dot (fun b => if b = a then x else 0) = w a • x := by
  rw [dot_def, Finset.sum_eq_single a]
  · simp
  · intro b _ h; simp [h]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

open ZoomCalc

def vec [Zoom] : A → K := fun a => w a

@[simp] theorem vec_apply [Zoom] (a : A) : w.vec a = w a := rfl

end Word
end Ext.J

/-! ## Representations -/

namespace ZoomCalc

open Ext.J Ultra

variable {A R B S : Type} [Reps A R] [Reps B S]
variable {a : A} {x : Hy R}

section
variable [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
variable {b : B} {y : Hy S}

theorem Reads.std_nsmul {k : ℕ} {l : Hy ℕ} (h : Reads k l) (j : Reads b y) :
    Reads (k • b) (l • y) := by
  suffices ∀ n : ℕ, Reads (n • b) (n • y) from
    (this k).congr (h.ev_standard.mono fun e => by rw [e])
  intro n
  induction n with
  | zero => simp only [zero_smul]; exact .zero
  | succ _ ih =>
    simp only [succ_nsmul]
    exact ih.add j

theorem Reads.std_zsmul {k : ℤ} {l : Hy ℤ} (h : Reads k l) (j : Reads b y) :
    Reads (k • b) (l • y) := by
  suffices ∀ n : ℤ, Reads (n • b) (n • y) from
    (this k).congr (h.ev_standard.mono fun e => by rw [e])
  intro n
  cases n with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact .std_nsmul (.standard m) j
  | negSucc m =>
    simp only [show Int.negSucc m = -(m.succ:ℤ) from rfl, neg_smul, natCast_zsmul]
    exact .neg (.std_nsmul (.standard m.succ) j)

end

section
variable [DiscreteZ A]

theorem Records.word_unit (h : Reads a x) (k : ℤ) :
    Records 0 (Finsupp.single a k) (Finsupp.single x k) := by
  classical
  have aux {C : Type} [DecidableEq C] (c : C) :
      (Finsupp.single c k : C → ℤ) = (fun d => if d = c then k else 0) :=
    funext fun d => (Finsupp.single_apply).trans (if_congr eq_comm rfl rfl)
  simp only [aux]
  exact Records.atPoint 0 k h

theorem Records.word : Encodes 0
    (fun w : Word A => (w : A → ℤ)) (fun w : Word R => (w : R → ℤ)) where
  sep := DFunLike.coe_injective
  raw := DFunLike.coe_injective
  ex w := by
    induction w using Finsupp.induction with
    | zero => exact ⟨0, .base _⟩
    | single_add a k v _ _ ih =>
      obtain ⟨u, h⟩ := ih
      exact ⟨Finsupp.single (rep a) k + u, (Records.word_unit (.rep a) k).map₂ h (· + ·)⟩

instance : Reps (Word A) (Word R) := Records.word.reps
instance : DiscreteZ (Word A) := Records.word.discrete

variable {m : Ink A} {mx : Hy (Ink R)} {w : Word A} {u : Hy (Word R)}

theorem reads_word_iff : Reads w u ↔ Records 0 (w : A → ℤ) (fun x => u x) := .rfl

theorem Reads.word (h : Reads w u) : Records 0 (w : A → ℤ) (fun x => u x) := h

instance : RepsGroup (Word A) (Word R) where
  zero := Records.base _
  add h g := h.word.map₂ g.word (· + ·)
  neg h := h.word.map (- ·)

namespace Reads

theorem word_apply (h : Reads w u) (j : Reads a x) : Reads (w a) (u x) :=
  StandardZ.reads_iff.mpr (h.word.read j)

theorem word_support (h : Reads w u) : Reads w.support u.support := by
  simpa only [reads_fs_iff, Finsupp.mem_support_iff, ne_eq, not_true_eq_false] using
    h.word.map (· ≠ 0)

theorem word_single (h : Reads a x) {k : ℤ} {l : Hy ℤ} (j : Reads k l) :
    Reads (Finsupp.single a k) (Finsupp.single x l) :=
  (reads_word_iff.mpr (Records.word_unit h k)).congr
    (j.ev_standard.mono fun e => by rw [e])

theorem word_one (h : Reads a x) : Reads (Word.one a) (Word.one x) :=
  h.word_single (.standard _)

theorem ink_word (h : Reads m mx) : Reads m.word mx.word :=
  h.ms_sum fun _ _ _ g => g.snd.word_single
    (StandardZ.reads_iff.mpr (g.fst.ev_standard.mono fun e => congrArg Units.val e))

theorem ink_flip (h : Reads m mx) : Reads m.flip mx.flip :=
  h.ms_map fun _ _ _ g =>
    pair (StandardZ.reads_iff.mpr (g.fst.ev_standard.mono (congrArg (- ·)))) g.snd

theorem word_ink (h : Reads w u) : Reads w.ink u.ink := by
  refine h.word_support.fs_val.ms_bind (fun _ _ _ g => ?_)
  have e := h.word.read g
  exact .ms_add
    (.ms_replicate (StandardZ.reads_iff.mpr (e.mono (congrArg Int.toNat)))
      (.pair (.standard _) g))
    (.ms_replicate (StandardZ.reads_iff.mpr (e.mono fun r => by rw [r]))
      (.pair (.standard _) g))

theorem word_len (h : Reads w u) : Reads w.len u.len :=
  h.word_ink.ms_card

variable {f : A → B} {g : Hy (R → S)}

theorem word_dot [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    (h : Reads w u) (j : ModelsOn f g w.support) :
    Reads (w.dot f) (u.dot g) :=
  h.word_support.fs_sum (fun _ ha _ d => (h.word_apply d).std_zsmul (j ha d))

theorem word_push [DiscreteZ B] (h : Reads w u) (j : ModelsOn f g w.support) :
    Reads (w.push f) (u.push g) :=
  h.word_support.fs_sum (fun _ ha _ d => (j ha d).word_single (h.word_apply d))

theorem ink_push [DiscreteZ B] (h : Reads m mx)
    (j : ModelsOn f g {a | ∃ i, (i,a) ∈ m}) :
    Reads (m.push f) (mx.push g) :=
  h.ms_map (fun _ hp _ d => d.fst.pair (j ⟨_,hp⟩ d.snd))

end Reads

namespace LiftsOn
variable {C T : Type} [Reps C T] {U : Set C}
variable {M : C → Word A} {I : C → Ink A} {b : C → A} {k : C → ℤ}

theorem word_apply (h : LiftsOn M U) (j : LiftsOn b U) :
    LiftsOn (fun c => M c (b c)) U :=
  ⟨fun x => h.model x (j.model x), fun _ hs _ hx => .word_apply (h.models hs hx) (j.models hs hx)⟩

theorem word_single (h : LiftsOn b U) (j : LiftsOn k U) :
    LiftsOn (fun c => Finsupp.single (b c) (k c)) U :=
  ⟨fun x => Finsupp.single (h.model x) (j.model x),
    fun _ hs _ hx => .word_single (h.models hs hx) (j.models hs hx)⟩

theorem word_one (h : LiftsOn b U) :
    LiftsOn (fun c => Word.one (b c)) U :=
  ⟨fun x => Word.one (h.model x), fun _ hs _ hx => .word_one (h.models hs hx)⟩

theorem word_support (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).support) U :=
  ⟨fun x => (h.model x).support, fun _ hs _ hx => .word_support (h.models hs hx)⟩

theorem word_len (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).len) U :=
  ⟨fun x => (h.model x).len, fun _ hs _ hx => .word_len (h.models hs hx)⟩

theorem word_ink (h : LiftsOn M U) :
    LiftsOn (fun c => (M c).ink) U :=
  ⟨fun x => (h.model x).ink, fun _ hs _ hx => .word_ink (h.models hs hx)⟩

theorem ink_word (h : LiftsOn I U) :
    LiftsOn (fun c => (I c).word) U :=
  ⟨fun x => Ink.word (h.model x), fun _ hs _ hx => .ink_word (h.models hs hx)⟩

theorem ink_flip (h : LiftsOn I U) :
    LiftsOn (fun c => (I c).flip) U :=
  ⟨fun x => Ink.flip (h.model x), fun _ hs _ hx => .ink_flip (h.models hs hx)⟩

theorem word_dot [AddCommGroup B] [AddCommGroup S] [RepsGroup B S] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ (M p.1).support}) :
    LiftsOn (fun c => (M c).dot (f c)) U :=
  ⟨fun x => (h.model x).dot (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).word_dot (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem word_push [DiscreteZ B] {f : C → A → B} (h : LiftsOn M U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ p.2 ∈ (M p.1).support}) :
    LiftsOn (fun c => (M c).push (f c)) U :=
  ⟨fun x => (h.model x).push (fun y => j.model (x,y)), fun c hs _ hx =>
    (h.models hs hx).word_push (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

theorem ink_push [DiscreteZ B] {f : C → A → B} (h : LiftsOn I U)
    (j : LiftsOn (fun p => f p.1 p.2) {p : C × A | p.1 ∈ U ∧ ∃ i, (i,p.2) ∈ I p.1}) :
    LiftsOn (fun c => (I c).push (f c)) U :=
  ⟨fun x => Ink.push (fun y => j.model (x,y)) (h.model x), fun c hs _ hx =>
    (h.models hs hx).ink_push (fun a ha _ hy => j.models (a := (c,a)) ⟨hs,ha⟩ (hx.pair hy))⟩

end LiftsOn

variable [Zoom]
open scoped Tablet

theorem TabBound.word {r : K} (h : TabBound A r) (n : ℕ) :
    TabBound {w : Word A // w.len ≤ n} ((2 * r + 1)^n) := by
  let f : {m : Ink A // m.card ≤ n} → {w : Word A // w.len ≤ n} :=
    fun z => ⟨z.val.word,z.val.len_word_le.trans z.property⟩
  have hf : Lifts f := .subtype_mk (.ink_word (.val .id)) _
  have hsign : TabBound ℤˣ 2 :=
    .mono (.exact _) (by rw [tabCard_fintype, show Fintype.card ℤˣ = 2 from rfl]; norm_num)
  exact ((hsign.prod h).ms n).of_surj hf fun ⟨w,hw⟩ =>
    ⟨⟨w.ink,hw⟩,Subtype.ext w.word_ink⟩

end

open scoped Tablet
instance [Zoom] [Tabular A] (n : ℕ) : Tabular {w : Word A // w.len ≤ n} :=
  ((TabBound.exact A).word n).tabular

end ZoomCalc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
