module
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Line
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.Partition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Lookup
open Equiv
open scoped Classical

/-! Addressed permutation families, respecting arbitrary partitions.
Program uses controlled moves, and scratch bits with no initialization. -/

variable {A S X Y : Type}

/-- Scratch permutation. -/
def dirty : Perm S →* Perm (S × X) where
  toFun g := prodCongr g (Equiv.refl _)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Controlled by scratch. -/
def ask : (S → Perm X) →* Perm (S × X) where
  toFun g := prodCongrRight g
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

def payload : Perm X →* Perm (S × X) where
  toFun g := ask (fun _ => g)
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

/-- Either a single scratch permutation chosen at a subset of addresses,
or a fixed payload permutation controlled by scratch. -/
def Gate (ok : Perm X → Prop) (f : A → Perm (S × X)) : Prop :=
  (∃ g : Perm S, ∀ a, f a = 1 ∨ f a = dirty g) ∨
  (∃ q : S → Perm X, (∀ s, ok (q s)) ∧ ∀ a, f a = ask q)

def length (m n : ℕ) := (4*n) * ((m+1) * (m+1+m))

/-- Compile with admissible gates, restoring scratch. -/
def Compiles (S : Type) (ok : Perm X → Prop) (l : ℕ) (p : A → Perm X) :=
  Steps (Gate (S := S) ok) l (fun a => payload (p a))

variable {ok : Perm X → Prop} {m n l : ℕ}

lemma dirt {p : A → Perm S} (h : Steps Click m p) :
    Steps (Gate ok) m (fun a => dirty (p a)) :=
  h.map dirty (by
    rintro f ⟨g,hg⟩
    left
    refine ⟨g, fun a => ?_⟩
    dsimp
    rcases hg a with e|e
    · left; rw [e,map_one]
    · right; rw [e])

lemma query {p : A → Perm S} (go : Steps Click m p)
    (back : Steps Click m (fun a => (p a)⁻¹))
    (q : S → Perm X) (h : ∀ s, ok (q s)) :
    Steps (Gate ok) (m+1+m) (fun a => ask (fun s => q (p a s))) := by
  have r : Steps (Gate ok) 1 (fun _ : A => ask q) :=
    .one (.inr ⟨q,h,fun _ => rfl⟩)
  convert ((dirt back).mul r).mul (dirt go) using 1
  exact funext fun a => Equiv.ext fun _ =>
    Prod.ext ((p a).symm_apply_apply _).symm rfl

/-- Mask lets us implement additive layer. -/
lemma layer (mask : Mask A S m n)
    (t : (A → B) → Perm X) (h : ∀ v, ok (t v))
    (add : ∀ v w, t (v+w) = t v * t w) :
    Compiles S ok (n*(m+1+m)) (fun a => t (single a)) := by
  obtain ⟨r,p,go,back,sum⟩ := mask
  have z : t 0 = 1 := mul_left_cancel (a := t 0) (by rw [← add,zero_add,mul_one])

  unfold Compiles
  convert Steps.series (fun i =>
    query (go i) (back i) (fun s => t (r i s)) (fun s => h _)) using 1
  funext a
  rw [← map_word]
  change ask (fun _ => t (single a)) = _
  apply congrArg
  funext s
  rw [word_apply, word_of_add t add z, sum]

lemma compile (mask : Mask A S m n) {p : A → Perm X} (f : Factors l p ok) :
    Compiles S ok (l*(n*(m+1+m))) p := by
  obtain ⟨t,h,add,w⟩ := f
  unfold Compiles
  convert Steps.series (fun i => layer mask (t i) (h i) (add i)) using 1
  funext a
  rw [← map_word, w]

/-- Unified condition, optional stronger preservation of literal value. -/
def Pres (k : X → Y) (strong : Bool) (p : Perm X) :=
  Respects k p ∧ (strong → Keeps k p)

/-- Compile permutation table with scratch and partition constraint. -/
theorem lookup [Finite A] [Finite S] [Finite X] (k : X → Y)
    (a : Nat.card A ≤ 2^m) (s : 2^(m*(m+1)) ∣ Nat.card S)
    (x : Nat.card X ≤ 2^n)
    (strong : Bool)
    (p : A → Perm X) (h : ∀ i, Pres k strong (p i)) :
    Compiles S (Pres k strong) (length m n) p := by
  apply compile (mask a s)
  by_cases b : strong
  · have f := factors_keeps k x p (fun i => (h i).2 b)
    exact (f.pad (by omega) (fun _ => rfl)).mono fun _ e =>
      ⟨Keeps.respects k e, fun _ => e⟩
  · exact (factors_respects k x p (fun i => (h i).1)).mono
      fun _ e => ⟨e, fun eq => absurd eq b⟩
