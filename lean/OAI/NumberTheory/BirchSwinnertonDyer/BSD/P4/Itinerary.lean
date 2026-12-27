module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Word
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chain
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Indexing a word as a finite chain; asking about its edges

`ofChain`: word of an edge family, following BSD/Chain conventions.

`family_chain` allows reducing questions about a family of words to the
case where they are given by chains. In particular the endpoints become
*definitionally* given by the chain endpoints, avoiding transport.

`w.Uses e`: the edge e occurs in w. Likewise for expressions.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory

variable {α : Type*} {E : α → α → Type*} {a b c x y : α}

namespace Word

/-- There is a factorization through this edge. -/
def Uses (w : Word E a b) (e : E x y) : Prop :=
  ∃ p : Word E a x, ∃ q : Word E y b, (p.snoc e).comp q = w

variable {w : Word E a b} {e : E x y}

lemma Uses.left (h : w.Uses e) (r : Word E b c) : (w.comp r).Uses e := by
  obtain ⟨p,q,rfl⟩ := h
  exact ⟨p,q.comp r,(assoc ..).symm⟩

lemma Uses.right (h : w.Uses e) (r : Word E c a) : (r.comp w).Uses e := by
  obtain ⟨p,q,rfl⟩ := h
  exact ⟨r.comp p,q,assoc r (p.snoc e) q⟩

lemma uses_snoc (w : Word E a b) (e : E b c) : (w.snoc e).Uses e :=
  ⟨w,nil,rfl⟩

lemma uses_single (e : E a b) : (single e).Uses e := uses_snoc nil e

lemma All.edge {P : ∀ {i j}, E i j → Prop} (h : w.All P) (he : w.Uses e) : P e := by
  obtain ⟨p,q,rfl⟩ := he
  exact ((all_comp ..).mp h).1.2

lemma On.edge {P : α → Prop} (h : w.On P) (he : w.Uses e) : P x ∧ P y := by
  obtain ⟨p,q,rfl⟩ := he
  have h' := ((on_comp ..).mp h).1
  exact ⟨h'.1.dst,h'.2⟩

lemma all_iff_uses {P : ∀ {i j}, E i j → Prop} :
    w.All P ↔ ∀ {i j} (e : E i j), w.Uses e → P e := by
  refine ⟨fun h _ _ _ => h.edge, ?_⟩
  induction w with
  | nil => exact fun _ => trivial
  | snoc p e ih =>
    exact fun h => ⟨ih (fun _ he => h _ (he.left (single e))), h _ (uses_snoc p e)⟩

lemma all_uses (w : Word E a b) : w.All w.Uses := all_iff_uses.mpr fun _ => id

@[simp]
lemma uses_comp {q : Word E b c} : (w.comp q).Uses e ↔ w.Uses e ∨ q.Uses e := by
  constructor
  · have h : (w.comp q).All (fun e => w.Uses e ∨ q.Uses e) :=
      (all_comp ..).mpr ⟨all_iff_uses.mpr fun _ => .inl, all_iff_uses.mpr fun _ => .inr⟩
    exact h.edge
  · exact fun h => h.elim (·.left _) (·.right _)

section Chain

variable {n : ℕ} {x : Fin (n+1) → α}

/-- Turn a sequence of composable edges into a word. -/
def ofChain : {n : ℕ} → {x : Fin (n+1) → α} →
    (∀ k, E (x (src k)) (x (tgt k))) → Word E (x fstV) (x lastV)
  | 0, _, _ => nil
  | _+1, x, f => (single (f fstV)).comp
      (ofChain (x := fun i => x (tgt i)) (fun k => f (tgt k)))

variable (f : ∀ k, E (x (src k)) (x (tgt k)))

@[simp] lemma length_ofChain : (ofChain f).length = n := by
  induction n with
  | zero => rw [ofChain]; rfl
  | succ n ih => rw [ofChain, length_comp, length_single, ih, Nat.add_comm]

@[simp] lemma weight_ofChain {M : Type*} [AddCommMonoid M]
    (r : ∀ {i j}, E i j → M) : (ofChain f).weight r = ∑ k, r (f k) := by
  induction n with
  | zero => simp [ofChain]
  | succ n ih =>
    rw [ofChain, weight_comp, weight_single, ih]
    exact (sum_tgt (fun k => r (f k))).symm

lemma ofChain_uses (k : Fin n) : (ofChain f).Uses (f k) := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [ofChain]
    cases k using casesV with
    | first => exact (uses_single _).left _
    | next k => exact (ih (x := fun i => x (tgt i)) (fun i => f (tgt i)) k).right _

lemma eval_ofChain {C : Type*} [Category* C] (F : Val E C) :
    (ofChain f).eval F =
      F.unit (x fstV) ≫ chain (X := fun i => F.X (x i)) (fun k => F.step (f k)) := by
  induction n with
  | zero => simp [ofChain]
  | succ n ih =>
    rw [ofChain, eval_comp, eval_single, ih, ← Category.assoc, F.step_unit,
      chain_cons, ← Category.assoc, F.unit_step]

end Chain

/-- Nonempty words have a first edge. -/
lemma exists_first (w : Word E a b) (h : 0 < w.length) :
    ∃ c, ∃ e : E a c, ∃ r, (single e).comp r = w := by
  induction w with
  | nil => simp at h
  | snoc p e ih =>
    cases p with
    | nil => exact ⟨_,e,nil,rfl⟩
    | snoc =>
      obtain ⟨c,f,r,he⟩ := ih (by simp)
      exact ⟨c,f,r.snoc e,congrArg (fun p => p.snoc e) he⟩

lemma exists_chain (w : Word E a b) :
    ∃ (n : ℕ) (x : Fin (n+1) → α) (f : ∀ k, E (x (src k)) (x (tgt k))),
      a = x fstV ∧ b = x lastV ∧ w ≍ ofChain f := by
  induction h : w.length generalizing a b with
  | zero =>
    cases w with
    | nil =>
      refine ⟨0,fun _ => a,fun k => Fin.elim0 k,rfl,rfl,?_⟩
      rw [ofChain]
    | snoc => simp at h
  | succ l ih =>
    obtain ⟨c,e,r,rfl⟩ := w.exists_first (by omega)
    rw [length_comp,length_single] at h
    obtain ⟨n,x,f,rfl,rfl,he⟩ := ih r (by omega)
    obtain rfl := eq_of_heq he
    refine ⟨n+1,consV a x,consV e f,rfl,rfl,?_⟩
    rw [ofChain]
    rfl

/-- Family reduction to explicit chains. Use as
```
induction a,b,w using Word.family_chain with
| chains n x f => ...
```
-/
@[elab_as_elim]
lemma family_chain {I : Type*} {α : I → Type*} {E : ∀ i, α i → α i → Type*}
    {motive : ∀ a b : ∀ i, α i, (∀ i, Word (E i) (a i) (b i)) → Prop}
    (chains : ∀ (n : I → ℕ) (x : ∀ i, Fin (n i+1) → α i)
      (f : ∀ i k, E i (x i (src k)) (x i (tgt k))),
      motive (fun i => x i fstV) (fun i => x i lastV) (fun i => ofChain (f i)))
    (a b : ∀ i, α i) (w : ∀ i, Word (E i) (a i) (b i)) :
    motive a b w := by
  choose n x f ha hb he using fun i => (w i).exists_chain
  obtain rfl := funext ha
  obtain rfl := funext hb
  rw [funext fun i => eq_of_heq (he i)]
  exact chains n x f

end Word

namespace Expr

/-- Some word of this expression uses e. -/
def Uses (p : Expr E a b) (e : E x y) : Prop := ∃ s ∈ p, s.2.Uses e

lemma all_edges {P : ∀ {i j}, E i j → Prop} {p : Expr E a b} :
    p.All (fun w => w.All P) ↔ ∀ {i j} (e : E i j), p.Uses e → P e := by
  constructor
  · rintro h _ _ _ ⟨s,hs,h'⟩
    exact (h s hs).edge h'
  · exact fun h s hs => Word.all_iff_uses.mpr fun e he => h e ⟨s,hs,he⟩

lemma uses_comp {p : Expr E a b} {q : Expr E b c} {e : E x y}
    (h : (p.comp q).Uses e) : p.Uses e ∨ q.Uses e := by
  obtain ⟨z,hz,hu⟩ := h
  obtain ⟨s,hs,hm⟩ := Multiset.mem_bind.mp hz
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hm
  exact (Word.uses_comp.mp hu).imp (fun h => ⟨s,hs,h⟩) (fun h => ⟨t,ht,h⟩)

@[simp] lemma uses_add {p q : Expr E a b} {e : E x y} :
    Uses (p+q) e ↔ p.Uses e ∨ q.Uses e := by simp [Uses, or_and_right, exists_or]

@[simp] lemma uses_neg {p : Expr E a b} {e : E x y} :
    p.neg.Uses e ↔ p.Uses e := by simp [neg, Uses, or_comm]

end Expr

section Bounds

variable {low high : ∀ {i j}, E i j → ℝ}
  {l l' : ℕ} {cost cost' d d' D D' : ℝ}

namespace Word

/-- Bounds on a single word used in propagation estimates: length,
total negative part, and delay interval. -/
structure Bounds (low high : ∀ {i j}, E i j → ℝ)
    (l : ℕ) (cost d D : ℝ) (w : Word E a b) : Prop where
  length : w.length ≤ l
  neg : w.weight (fun e => max (-low e) 0) ≤ cost
  lo : d ≤ w.weight low
  hi : w.weight high ≤ D

variable {w : Word E a b}

lemma Bounds.weaken (h : Bounds low high l cost d D w)
    (hl : l ≤ l') (hc : cost ≤ cost') (hd : d' ≤ d) (hD : D ≤ D') :
    Bounds low high l' cost' d' D' w :=
  ⟨h.length.trans hl, h.neg.trans hc, hd.trans h.lo, h.hi.trans hD⟩

lemma Bounds.comp (h : Bounds low high l cost d D w) {t : Word E b c}
    (h' : Bounds low high l' cost' d' D' t) :
    Bounds low high (l+l') (cost+cost') (d+d') (D+D') (w.comp t) where
  length := by rw [length_comp]; exact Nat.add_le_add h.length h'.length
  neg := by rw [weight_comp]; exact add_le_add h.neg h'.neg
  lo := by rw [weight_comp]; exact add_le_add h.lo h'.lo
  hi := by rw [weight_comp]; exact add_le_add h.hi h'.hi

lemma Bounds.nil : Bounds (E := E) low high 0 0 0 0 (.nil (a := a)) :=
  by constructor <;> simp

lemma Bounds.single (e : E a b) :
    Bounds (E := E) low high 1 (max (-low e) 0) (low e) (high e) (.single e) := by
  constructor <;> simp

lemma fixed_bounds (h : w.All fun e => low e = 0 ∧ high e = 0) :
    Bounds low high w.length 0 0 0 w := by
  induction w with
  | nil => exact .nil
  | snoc p e ih =>
    have h' := (ih h.1).comp (.single e)
    simpa [h.2.1,h.2.2,comp_single] using h'

end Word

namespace Expr

/-- Expression bound (with complexity l controlling both log size
and maximal length). -/
structure Bounds (low high : ∀ {i j}, E i j → ℝ)
    (l : ℕ) (cost d D : ℝ) (p : Expr E a b) : Prop where
  card : p.card ≤ 2^l
  all : p.All (Word.Bounds low high l cost d D)

variable {p : Expr E a b}

lemma Bounds.weaken (h : Bounds low high l cost d D p)
    (hl : l ≤ l') (hc : cost ≤ cost') (hd : d' ≤ d) (hD : D ≤ D') :
    Bounds low high l' cost' d' D' p where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hl)
  all := h.all.imp fun _ hw => hw.weaken hl hc hd hD

lemma Bounds.comp (h : Bounds low high l cost d D p)
    {q : Expr E b c} (h' : Bounds low high l' cost' d' D' q) :
    Bounds low high (l+l') (cost+cost') (d+d') (D+D') (p.comp q) where
  card := by rw [card_comp,pow_add]; exact Nat.mul_le_mul h.card h'.card
  all := h.all.comp h'.all fun _ _ hw ht => hw.comp ht

lemma Bounds.zero : Bounds low high l cost d D (0 : Expr E a b) := by
  constructor <;> simp

lemma Bounds.one {w : Word E a b} (h : w.Bounds low high l cost d D) :
    Bounds low high l cost d D (one w) where
  card := by rw [card_one]; exact Nat.one_le_pow _ _ (by decide)
  all := (all_one ..).mpr h

lemma Bounds.single (e : E a b) :
    Bounds (E := E) low high 1 (max (-low e) 0) (low e) (high e) (single e) :=
  .one (.single e)

lemma Bounds.neg (h : Bounds low high l cost d D p) :
    Bounds low high l cost d D p.neg where
  card := by rw [card_neg]; exact h.card
  all := (all_neg ..).mpr h.all

lemma Bounds.add {q : Expr E a b}
    (h : Bounds low high l cost d D p) (h' : Bounds low high l cost d D q) :
    Bounds low high (l+1) cost d D (p+q) where
  card := by rw [Multiset.card_add,pow_succ,mul_two]; exact Nat.add_le_add h.card h'.card
  all := ((all_add ..).mpr ⟨h.all,h'.all⟩).imp fun _ hw =>
    hw.weaken (Nat.le_succ _) le_rfl le_rfl le_rfl

lemma Bounds.sum {ι : Type*} (s : Finset ι) {p : ι → Expr E a b}
    (hs : s.card ≤ 2^l')
    (h : ∀ i ∈ s, Bounds low high l cost d D (p i)) :
    Bounds low high (l'+l) cost d D (∑ i ∈ s, p i) where
  card := by
    rw [Multiset.card_sum,pow_add]
    refine (Finset.sum_le_sum fun i hi => (h i hi).card).trans ?_
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  all := (all_sum ..).mpr fun i hi =>
    ((h i hi).weaken (Nat.le_add_left ..) le_rfl le_rfl le_rfl).all

lemma fixed_bounds (hc : p.card ≤ 2^l) (hl : p.All fun w => w.length ≤ l)
    (h : ∀ {i j} (e : E i j), p.Uses e → low e = 0 ∧ high e = 0) :
    Bounds low high l 0 0 0 p where
  card := hc
  all z hz :=
    (Word.fixed_bounds (all_edges.mpr h z hz)).weaken (hl z hz) le_rfl le_rfl le_rfl

end Expr

end Bounds
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
