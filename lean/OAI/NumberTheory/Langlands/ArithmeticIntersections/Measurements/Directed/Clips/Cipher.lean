module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Clips: the port/label dictionary

A scored conversion, implemented by gates with tags and their mirrors; the
same dictionary powers convexity in additional summand scores, the product
formula with such scores, direct sums with ports, and label/port interchange.
Paper 1 `measurements:D:prices`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

variable {I J L : Type} [Finite I] [Finite J] [Finite L]

/-- For passage *from* wire `X` *to* wire `A` and tag. On an input, decode by
precomposition with `x`; on an output by postcomposition with `y`. -/
structure Cipher (p : Price C H) (good : C → Prop) (A X : Ports C)
    (U : Format (H × ℝ) I) (t : I → ℝ) (x : I → Mor A.obj X.obj)
    (y : I → Mor X.obj A.obj) : Prop where
  read : Allowed good A X U t x
  write : Allowed good X A U (-t) y
  read_le : p.val A X U t x ≤ 0
  write_le : p.val X A U (-t) y ≤ 0
  total : ∑ᶠ i, y i ≫ₐ x i = aid X.obj

variable {p : Price C H} {A B X Y : Ports C} {U : Format (H × ℝ) I} {t : I → ℝ}

/-- Match two occurrences of labels readable sitewise in a tensor, and
sum. `e (i,k)` is the slice with both readings `i`. -/
theorem contract {F : Format (H × ℝ) L} {s : L → ℝ} {f}
    {G : Format (H × ℝ) J} {v : J → ℝ}
    (hp : p.Law good) (hf : Allowed good A B F s f)
    (U : Format (H × ℝ) I) (a b : L → I) (g : L → J) (e : I → J → L)
    (slice : ∀ i j, a (e i j) = i ∧ b (e i j) = i ∧ g (e i j) = j)
    (cover : ∀ l, a l = b l → e (a l) (g l) = l)
    (project : ∀ z i j, F.eqAt z i j →
      U.eqAt z (a i) (a j) ∧ U.eqAt z (b i) (b j) ∧ G.eqAt z (g i) (g j))
    (hv : G.LocalSum v) (score : ∀ i j, s (e i j) = v j) :
    p.val A B G v (fun j => ∑ᶠ i, f (e i j)) ≤ p.val A B F s f := by
  classical
  let r (l) := if a l = b l then some (g l) else none
  have iff (l k) : r l = some k ↔ a l = b l ∧ g l = k := by simp [r]
  have cut : Erasure F G (fun i => f i ≠ 0) r := by
    constructor
    · intro i _ h
      have ne : a i ≠ b i := by simpa [r] using h
      obtain ⟨z, hz⟩ := not_forall.mp (mt U.sep ne)
      refine ⟨z, fun j _ he => ite_eq_right fun hh => hz ?_⟩
      obtain ⟨u, v, _⟩ := project z i j he
      rw [hh] at u
      exact (U.equiv z).trans u ((U.equiv z).symm v)
    · intro i j _ _ k l hk hl z he
      rw [← ((iff ..).mp hk).2, ← ((iff ..).mp hl).2]
      exact (project z i j he).2.2
  have eq : eraseSum r f = fun j => ∑ᶠ i, f (e i j) := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite L
    funext j
    unfold eraseSum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun l _ => a l) (fun i _ => e i j) (by simp) ?_ ?_ ?_ ?_
    · intro i _
      obtain ⟨s,h,t⟩ := slice i j
      simp [iff,s,h,t]
    · intro l hl
      obtain ⟨h,rfl⟩ := (iff ..).mp (Finset.mem_filter.mp hl).2
      exact cover l h
    · exact fun i _ => (slice i j).1
    · intro l hl
      obtain ⟨h,rfl⟩ := (iff ..).mp (Finset.mem_filter.mp hl).2
      rw [cover l h]
  rw [← eq]
  refine hp.erase_le hf r cut hv ?_
  intro i _ k hk
  obtain ⟨h,rfl⟩ := (iff ..).mp hk
  rw [← score (a i), cover i h]

namespace Cipher

open CategoryTheory.Langlands

variable (hp : p.Law good) {F : Format (H × ℝ) L} {s : L → ℝ}

include hp

theorem input {x y} (h : Cipher p good A X U t x y) {f} (hf : Allowed good X B F s f) :
    p.val A B (U.prod F) (fun i => t i.1 + s i.2) (fun i => x i.1 ≫ₐ f i.2)
      = p.val X B F s f := by
  refine le_antisymm ((hp.seq h.read hf).trans (add_le_of_nonpos_left h.read_le)) ?_
  have htag := h.read.seq hf
  refine le_trans ?_ ((hp.seq h.write htag).trans (add_le_of_nonpos_left h.write_le))
  have m := contract hp (h.write.seq htag) U (·.1) (·.2.1) (·.2.2)
    (fun i j => (i,i,j)) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ h => Prod.ext rfl (Prod.ext h rfl)) (fun _ _ _ => id) hf.scores (by simp)
  have key : (fun j => ∑ᶠ i, y i ≫ₐ x i ≫ₐ f j) = f := by
    funext j
    let := Fintype.ofFinite I
    simp_rw [← Mor.seq_assoc]
    rw [finsum_eq_sum_of_fintype, ← Mor.sum_seq, ← finsum_eq_sum_of_fintype, h.total, Mor.aid_seq]
  exact (congrArg (p.val X B F s) key).symm.le.trans m

theorem output {x y} (h : Cipher p good A X U t x y) {f} (hf : Allowed good B X F s f) :
    p.val B A (F.prod U) (fun i => s i.1 + -t i.2) (fun i => f i.1 ≫ₐ y i.2)
      = p.val B X F s f := by
  refine le_antisymm ((hp.seq hf h.write).trans (add_le_of_nonpos_right h.write_le)) ?_
  have htag := hf.seq h.write
  refine le_trans ?_ ((hp.seq htag h.read).trans (add_le_of_nonpos_right h.read_le))
  have m := contract hp (htag.seq h.read) U (·.1.2) (·.2) (·.1.1)
    (fun i j => ((j,i),i)) (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ h => Prod.ext rfl h) (fun _ _ _ a => ⟨a.1.2,a.2,a.1.1⟩) hf.scores (by simp)
  have key : (fun j => ∑ᶠ i, (f j ≫ₐ y i) ≫ₐ x i) = f := by
    funext j
    let := Fintype.ofFinite I
    simp_rw [Mor.seq_assoc]
    rw [finsum_eq_sum_of_fintype, ← Mor.seq_sum, ← finsum_eq_sum_of_fintype, h.total, Mor.seq_aid]
  exact (congrArg (p.val B X F s) key).symm.le.trans m

theorem dictionary {V : Format (H × ℝ) J} {u x y z w}
    (h : Cipher p good A X U t x y) (k : Cipher p good B Y V u z w)
    {f} (hf : Allowed good X Y F s f) :
    p.val A B (U.prod (F.prod V)) (fun i => t i.1 + (s i.2.1 + -u i.2.2))
      (fun i => x i.1 ≫ₐ f i.2.1 ≫ₐ w i.2.2) = p.val X Y F s f :=
  (input hp h (hf.seq k.write)).trans (output hp k hf)

theorem tensor {V : Format (H × ℝ) J} {u x y z w}
    (h : Cipher p good A X U t x y) (k : Cipher p good B Y V u z w) :
    Cipher p good (A ⊗ₚ B) (X ⊗ₚ Y) (U.prod V) (fun i => t i.1 + u i.2)
      (fun i => x i.1 ⊗ₐ z i.2) (fun i => y i.1 ⊗ₐ w i.2) := by
  have neg : -(fun i : I × J => t i.1 + u i.2) = fun i => (-t) i.1 + (-u) i.2 :=
    funext fun _ => neg_add ..
  refine ⟨h.read.tensor k.read, ?_, ?_, ?_, ?_⟩
  · rw [neg]; exact h.write.tensor k.write
  · rw [hp.tensor h.read k.read]; exact add_nonpos h.read_le k.read_le
  · rw [neg, hp.tensor h.write k.write]; exact add_nonpos h.write_le k.write_le
  · change _ = aid (X.obj ⊗ₒ Y.obj)
    rw [← tMap_aid, ← h.total, ← k.total, finsum_tMap]
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, tMap_seq_tMap, tMap_sum]

theorem reindex {x y} (h : Cipher p good A X U t x y)
    (e : L ≃ I) (fmt : ∀ z i j, F.eqAt z i j ↔ U.eqAt z (e i) (e j))
    (score : ∀ l, s l = t (e l)) :
    Cipher p good A X F s (fun i => x (e i)) (fun i => y (e i)) := by
  have hs : F.LocalSum s :=
    (h.read.scores.comp e (B := F) fun z => ⟨z, fun i j => (fmt z i j).mp⟩).congr
      fun i => (score i).symm
  have eq z i j : F.eqAt z (e.symm i) (e.symm j) ↔ U.eqAt z i j := by simp [fmt]
  have sc i : s (e.symm i) = t i := by simp [score]
  exact
    { read := ⟨h.read.source,h.read.target,hs, fun i => h.read.runs (e i)⟩
      write := ⟨h.write.source,h.write.target,hs.neg, fun i => h.write.runs (e i)⟩
      read_le := (hp.reindex h.read e.symm eq sc (by simp)).le.trans h.read_le
      write_le := (hp.reindex h.write e.symm eq (fun i => congrArg Neg.neg (sc i)) (by simp)).le.trans
        h.write_le
      total := (finsum_comp_equiv e (f := fun i => y i ≫ₐ x i)).trans h.total }

end Cipher

/-- Wirewise conditions, checked by the instantaneous notion of log-size. -/
structure Signal (p : Price C H) (good : C → Prop) {a b : C} (c d : ℝ≥0)
    (t : I → ℝ) (x : I → Mor a b) (y : I → Mor b a) : Prop where
  source : good a
  target : good b
  read : ∀ i, p.size c d (x i) ≤ ↑(-t i)
  write : ∀ i, p.size d c (y i) ≤ ↑(t i)
  total : ∑ᶠ i, y i ≫ₐ x i = aid b

-- Arbitrary instant *ports* (e.g., `.one` for interchange)
theorem instant (hp : p.Law good)
    {r c d x y} (ga : A.Good good) (gb : B.Good good)
    (ha : A.At r c) (hb : B.At r d) (h : Signal p good c d t x y) :
    Cipher p good A B (.single (0,r)) t x y := by
  refine
    { read := ⟨ga,gb,.single .., fun _ => Runs.instant ha hb _⟩
      write := ⟨gb,ga,.single .., fun _ => Runs.instant hb ha _⟩
      read_le := ?_
      write_le := ?_
      total := h.total }
  · rw [hp.instant _ _ ga gb ha hb]
    refine ciSup_le' fun i => (add_le_add (h.read i) le_rfl).trans ?_
    rw [← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero]
  · rw [hp.instant _ _ gb ga hb ha]
    refine ciSup_le' fun i => (add_le_add (h.write i) le_rfl).trans ?_
    rw [← WithBot.coe_add, Pi.neg_apply, add_neg_cancel, WithBot.coe_zero]

/-- Place one tag per wire. -/
def pins {S P : Type} [Finite P] (K : P → Type) (r : P → S) : Format S (∀ i, K i) :=
  .pi fun i => .single (r i)

theorem pins_eq {S P : Type} [Finite P] (K : P → Type) (r : P → S) (z i j) :
    (pins K r).eqAt z i j ↔ ∀ l, z = r l → i l = j l := by simp [pins]

theorem signals {s : Shape} {K : s.pos → Type} [∀ i, Finite (K i)]
    (hp : p.Law good) (r : s.pos → ℝ) {a b : s.pos → C} {c d : s.pos → ℝ≥0}
    {t : ∀ i, K i → ℝ} {x : ∀ i, K i → Mor (a i) (b i)} {y : ∀ i, K i → Mor (b i) (a i)}
    (h : ∀ i, Signal p good (c i) (d i) (t i) (x i) (y i)) :
    Cipher p good ⟨s,a,r,c⟩ ⟨s,b,r,d⟩ (pins K fun i => (0, r i))
      (fun j => ∑ i, t i (j i))
      (fun j => s.map fun i => x i (j i))
      (fun j => s.map fun i => y i (j i)) := by
  induction s with
  | one =>
    rw [show pins K (fun i => ((0 : H), r i)) = .single (0,0) from Subsingleton.elim ..]
    refine instant hp (c := 0) (d := 0) (fun i => nomatch i) (fun i => nomatch i)
      (fun i => nomatch i) (fun i => nomatch i) ?_
    change Signal _ _ _ _ _ (fun _ => aid (tUnit C)) (fun _ => aid (tUnit C))
    refine ⟨hp.good_unit, hp.good_unit, fun i => ?_, fun i => ?_, ?_⟩
    · simpa using hp.size_id hp.good_unit 0
    · simpa using hp.size_id hp.good_unit 0
    · let := Fintype.ofFinite (∀ i, K i)
      rw [finsum_eq_sum_of_fintype, Fintype.sum_unique, Mor.aid_seq]
  | leaf =>
    let e : (∀ i, K i) ≃ K () := ⟨(· ()), fun l _ => l, fun _ => rfl, fun _ => rfl⟩
    have h' := instant hp (Ports.Good.leaf (t := r ()) (h ()).source)
      (Ports.Good.leaf (h ()).target) .leaf .leaf (h ())
    refine Cipher.reindex hp h' e ?_ ?_
    · intro z i j
      rw [pins_eq, Format.single_eqAt]
      exact ⟨fun h => h (), fun h _ => h⟩
    · intro j; rw [Fintype.sum_unique]; rfl
  | pair l o hl ho =>
    induction a using Runs.sumFun
    induction b using Runs.sumFun
    induction c using Runs.sumFun
    induction d using Runs.sumFun
    induction r using Runs.sumFun
    rename_i a a' b b' c c' d d' r r'
    have H₁ := hl (K := fun i => K (.inl i)) (a := a) (b := b) (c := c) (d := d) r
      (t := fun i => t (.inl i)) (x := fun i => x (.inl i)) (y := fun i => y (.inl i))
      (fun i => h (.inl i))
    have H₂ := ho (K := fun i => K (.inr i)) (a := a') (b := b') (c := c') (d := d') r'
      (t := fun i => t (.inr i)) (x := fun i => x (.inr i)) (y := fun i => y (.inr i))
      (fun i => h (.inr i))
    let e := Equiv.sumPiEquivProdPi K
    refine Cipher.reindex hp (Cipher.tensor hp H₁ H₂) e ?_ ?_
    · intro z i j; rw [pins_eq, Format.prod_eqAt, pins_eq, pins_eq]
      exact Sum.forall
    · intro j; exact Fintype.sum_sum_type (fun i => t i (j i))

abbrev Plain (p : Price C H) (good : C → Prop) (A X : Ports C)
    (x : Mor A.obj X.obj) (y : Mor X.obj A.obj) : Prop :=
  Cipher p good A X .triv 0 (fun _ : Unit => x) (fun _ => y)

namespace Plain

theorem shape {s : Shape} (hp : p.Law good) (r : s.pos → ℝ)
    {a b : s.pos → C} {c d : s.pos → ℝ≥0}
    {x : ∀ i, Mor (a i) (b i)} {y : ∀ i, Mor (b i) (a i)}
    (ga : ∀ i, good (a i)) (gb : ∀ i, good (b i))
    (hx : ∀ i, p.size (c i) (d i) (x i) ≤ 0)
    (hy : ∀ i, p.size (d i) (c i) (y i) ≤ 0)
    (h : ∀ i, y i ≫ₐ x i = aid _) :
    Plain p good ⟨s,a,r,c⟩ ⟨s,b,r,d⟩ (s.map x) (s.map y) := by
  have key i : Signal p good (c i) (d i) 0 (fun _ : Unit => x i) (fun _ => y i) :=
    ⟨ga i, gb i, fun _ => by simpa using hx i,
      fun _ => by simpa using hy i, by simp [finsum_eq_sum_of_fintype, h]⟩
  refine Cipher.reindex hp (signals hp r key) (Equiv.ofUnique ..) ?_ ?_
  · intro z i j
    cases Subsingleton.elim i j
    simp
  · simp

theorem refl (hp : p.Law good) (ga : A.Good good) :
    Plain p good A A (aid _) (aid _) := by
  rw [← show A.shape.map (fun i => aid (A.wire i)) = aid A.obj from Shape.map_aid ..]
  exact shape hp A.time ga ga (fun i => hp.size_id (ga i) _)
    (fun i => hp.size_id (ga i) _) (fun i => Mor.aid_seq _)

variable {F : Format (H × ℝ) L} {s : L → ℝ}

omit [Zero H] [Finite L] in
theorem insert {x y z w}
    (h : Plain p good A X x y) (k : Plain p good B Y z w)
    {f} (hf : Allowed good X Y F s f) :
    Allowed good A B F s (fun i => x ≫ₐ f i ≫ₐ w) :=
  ⟨h.read.source, k.write.target, hf.scores,
    fun i => (h.read.runs ()).seq ((hf.runs i).seq (k.write.runs ()))⟩

theorem price (hp : p.Law good) {x y z w}
    (h : Plain p good A X x y) (k : Plain p good B Y z w)
    {f} (hf : Allowed good X Y F s f) :
    p.val A B F s (fun i => x ≫ₐ f i ≫ₐ w) = p.val X Y F s f := by
  rw [← Cipher.dictionary hp h k hf]
  let e : Unit × L × Unit ≃ L :=
    ⟨(·.2.1), fun i => ((),i,()), fun _ => rfl, fun _ => rfl⟩
  exact hp.reindex (h.read.seq (hf.seq k.write)) e (by simp [e]) (by simp [e]) (fun _ => rfl)

end Plain

theorem Cipher.spectator (hp : p.Law good) (gb : B.Good good)
    {x y} (h : Cipher p good A X U t x y) :
    Cipher p good (B ⊗ₚ A) (B ⊗ₚ X) U t
      (fun i => B.obj ◁ₐ x i) (fun i => B.obj ◁ₐ y i) :=
  Cipher.reindex hp (Cipher.tensor hp (Plain.refl hp gb) h) (Equiv.punitProd I).symm
    (by simp) (by simp)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
