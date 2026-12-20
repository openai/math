module
public import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Power

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting

open OAI.NumberTheory.HeckeWeil.G

structure Grading (F : Frame) where
  G : Type 1
  [comm : CommMonoid G]
  weight : G → ℝ
  weight_pos (a) : 0 < weight a
  weight_one : weight 1 = 1
  weight_mul (a b) : weight (a * b) = weight a * weight b
  R : G → F
  start : F.unit ⟶ᵍ R 1
  zip {a b c} : a * b = c → (R a ▣ R b ⟶ᵍ R c)
  zip_one (a) : F.id (R a) ⊠ᵍ start ≫ᵍ zip (mul_one a) = F.unitor (R a)
  one_zip (a) :
    start ⊠ᵍ F.id (R a) ≫ᵍ zip (one_mul a) =
      F.swap F.unit (R a) ≫ᵍ F.unitor _
  zip_assoc {a b c d e f} (p : a * b = d) (q : d * c = f) (r : b * c = e) (s : a * e = f) :
    zip p ⊠ᵍ F.id (R c) ≫ᵍ zip q =
      F.assoc (R a) (R b) (R c) ≫ᵍ F.id (R a) ⊠ᵍ zip r ≫ᵍ zip s
  letter (A : F) : ∃ a, weight a = 1 ∧ Nonempty (A ⟶ᵍ R a)
  scale (t : ℝ) : 0 < t → ∃ a b, a * b = 1 ∧ weight a = t

attribute [instance] Grading.comm

namespace Grading

variable {F : Frame} (g : Grading F)

/-- Grades for all powers of a given letter, with their gates. -/
structure Powers (A : F) where
  a : ℕ → g.G
  one : a 0 = 1
  mul (n m k) : n + m = k → a n * a m = a k
  weight (n) : g.weight (a n) = 1
  gate (n) : powReg A n ⟶ᵍ g.R (a n)
  glue (n m k) (e : n + m = k) :
    gate n ⊠ᵍ gate m ≫ᵍ g.zip (mul n m k e) = powGlue A n m k e ≫ᵍ gate k

variable {a b c : g.G}

/-- Zip labels. -/
def join (p : a * b = c) {ω} (x : F.L (g.R a) ω) (y : F.L (g.R b) ω) :=
  F.eval (g.zip p) ω (F.pack (x,y))

lemma forall_join (p : a * b = c) {ω} (P : F.L (g.R c) ω → Prop) :
    (∀ z, P z) ↔ ∀ x y, P (g.join p x y) := by
  erw [(F.eval (g.zip p) ω).surjective.forall, Frame.forall_pack]
  rfl

lemma eval_zip (p : a * b = c) (ω x y) :
    F.eval (g.zip p) ω (F.pack (x,y)) = g.join p x y := rfl

lemma eval_zip_inv (p : a * b = c) (ω x y) :
    F.eval (g.zip p)⁻¹ᵍ ω (g.join p x y) = F.pack (x,y) :=
  Frame.eval_inv_of _ rfl

lemma join_assoc {d e f} (p : a * b = d) (q : d * c = f) (r : b * c = e) (s : a * e = f)
    {ω} (x : F.L (g.R a) ω) (y z) :
    g.join q (g.join p x y) z = g.join s x (g.join r y z) := by
  simpa [g.eval_zip] using
    congrArg (fun h => F.eval h ω (F.pack (F.pack (x,y),z))) (g.zip_assoc p q r s)

lemma join_one {ω} (x : F.L (g.R a) ω) (u) : g.join (mul_one a) x u = x := by
  obtain ⟨y, rfl⟩ := (F.eval g.start ω).surjective u
  simpa [g.eval_zip] using congrArg (fun h => F.eval h ω (F.pack (x,y))) (g.zip_one a)

lemma one_join {ω} (x : F.L (g.R a) ω) (u) : g.join (one_mul a) u x = x := by
  obtain ⟨y, rfl⟩ := (F.eval g.start ω).surjective u
  simpa [g.eval_zip] using congrArg (fun h => F.eval h ω (F.pack (y,x))) (g.one_zip a)

private def iter (a : g.G) : ℕ → g.G
  | 0 => 1
  | n+1 => a * iter a n

private lemma iter_mul (a : g.G) (n m k) (e : n + m = k) :
    g.iter a n * g.iter a m = g.iter a k := by
  subst k
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter, mul_assoc, ih, Nat.succ_add, iter]

private def path {A} (h : A ⟶ᵍ g.R a) : (n : ℕ) → (powReg A n ⟶ᵍ g.R (g.iter a n))
  | 0 => g.start
  | n+1 => h ⊠ᵍ path h n ≫ᵍ g.zip (show a * g.iter a n = g.iter a (n+1) from rfl)

private lemma path_succ {A} (h : A ⟶ᵍ g.R a) (n ω x y) :
    F.eval (g.path h (n+1)) ω (F.pack (x,y)) =
      g.join (c := g.iter a (n+1)) (a := a) (b := g.iter a n) rfl
        (F.eval h ω x) (F.eval (g.path h n) ω y) := by
  erw [path, F.eval_seq, F.eval_par, g.eval_zip]

private lemma path_glue {A} (h : A ⟶ᵍ g.R a) (n m k) (e : n + m = k) (ω x y) :
    F.eval (g.path h k) ω (F.eval (powGlue A n m k e) ω (F.pack (x,y))) =
      g.join (g.iter_mul a n m k e)
        (F.eval (g.path h n) ω x) (F.eval (g.path h m) ω y) := by
  induction n generalizing k with
  | zero =>
    cases show k = m by omega
    erw [powGlue_zero, F.eval_seq]
    simp only [powReg, Frame.eval_swap, Frame.eval_unitor]
    exact (g.one_join ..).symm
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have e' : n + m = k := by omega
      change F.L (A ▣ powReg A n) ω at x
      obtain ⟨⟨u,v⟩, rfl⟩ := F.pack.surjective x
      rw [powGlue_succ, F.eval_seq]
      erw [ F.eval_assoc, F.eval_par, F.eval_id, path_succ,
        ih k e', path_succ]
      exact (g.join_assoc ..).symm

theorem powers (A : F) : Nonempty (g.Powers A) := by
  obtain ⟨d, wd, h⟩ := g.letter A
  obtain ⟨h⟩ := h
  refine ⟨g.iter d, rfl, g.iter_mul d, ?_, g.path h, ?_⟩
  · intro n
    induction n with
    | zero => exact g.weight_one
    | succ n ih => rw [iter, g.weight_mul, wd, ih, mul_one]
  · intro n m k e
    refine F.faithful fun ω => ?_
    erw [Frame.forall_pack]
    intro x y
    erw [F.eval_seq, F.eval_par, F.eval_seq, g.path_glue]
    rfl

end Grading

end OAI.NumberTheory.BSD.RADCOM.C03.Casting
end
end

/-! ## Construction -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
open OAI.NumberTheory.HeckeWeil.G
open scoped Classical

variable {F : Frame} {ω : F.Ω}

def reg : List F → F
  | [] => F.unit
  | a :: l => a ▣ reg l

/-- Singleton signal at a letter. -/
def atLetter {a : F} (x : F.L a ω) (b : F) : List (F.L b ω) :=
  if h : a = b then [h ▸ x] else []

/-- For each letter, read the list of its labels in given order. -/
def read : ∀ (l : List F), F.L (reg l) ω → ∀ b : F, List (F.L b ω)
  | [], _, _ => []
  | a :: l, z, b =>
    let p : F.L a ω × F.L (reg l) ω := F.pack.symm z
    atLetter p.1 b ++ read l p.2 b

lemma read_nil (z : F.L (reg []) ω) (b) : read [] z b = [] := rfl

lemma read_cons (a : F) (l) (x : F.L a ω) (y : F.L (reg l) ω) (b) :
    read (a :: l) (F.pack (x,y)) b = atLetter x b ++ read l y b := by
  erw [read, Equiv.symm_apply_apply]

lemma read_inj (l : List F) (u v : F.L (reg l) ω)
    (h : ∀ b, read l u b = read l v b) : u = v := by
  induction l with
  | nil =>
    exact @Subsingleton.elim (F.L F.unit ω) _ u v
  | cons a l ih =>
    change F.L (a ▣ reg l) ω at u v
    obtain ⟨⟨x,y⟩, rfl⟩ := F.pack.surjective u
    obtain ⟨⟨z,w⟩, rfl⟩ := F.pack.surjective v
    simp only [read_cons] at h
    have e := h a
    simp only [atLetter, ↓reduceDIte, List.singleton_append, List.cons.injEq] at e
    cases e.1
    have yw : y = w := ih y w fun b => List.append_cancel_left (h b)
    erw [yw]

def Clean (l m : List F) :=
  ∃ g : reg l ⟶ᵍ reg m, ∀ (i : F.Ω) (x : F.L (reg l) i) b,
    read m (F.eval g i x) b = read l x b

lemma clean_refl (l : List F) : Clean l l := ⟨F.id _, by simp⟩

lemma clean_swap (a c : F) (l : List F) : Clean (a :: c :: l) (c :: a :: l) := by
  by_cases e : a = c
  · subst c; apply clean_refl
  refine ⟨(F.assoc a c (reg l))⁻¹ᵍ ≫ᵍ
    F.swap a c ⊠ᵍ F.id (reg l) ≫ᵍ F.assoc c a (reg l), ?_⟩
  intro i z b
  change F.L (a ▣ c ▣ reg l) i at z
  obtain ⟨⟨x,v⟩, rfl⟩ := F.pack.surjective z
  obtain ⟨⟨y,w⟩, rfl⟩ := F.pack.surjective v
  erw [F.eval_seq, Frame.eval_inv_assoc, F.eval_seq, F.eval_par, F.eval_swap, F.eval_id,
    F.eval_assoc, read_cons, read_cons, read_cons, read_cons]
  by_cases ha : a = b
  · have : c ≠ b := ha ▸ Ne.symm e
    erw [show atLetter y b = [] by simp [atLetter, this], List.nil_append, List.nil_append]
  · rw [show atLetter x b = [] by simp [atLetter, ha], List.nil_append, List.nil_append]

lemma clean_perm {l m : List F} (e : l.Perm m) : Clean l m := by
  induction e with
  | nil => apply clean_refl
  | @cons a l m _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨F.id a ⊠ᵍ g, ?_⟩
    intro i z b
    change F.L (a ▣ reg l) i at z
    obtain ⟨⟨x,y⟩, rfl⟩ := F.pack.surjective z
    erw [F.eval_par, F.eval_id, read_cons, read_cons, hg]
  | swap => apply clean_swap
  | trans _ _ ih ik =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨h, hh⟩ := ik
    exact ⟨g ≫ᵍ h, by intros; rw [F.eval_seq, hh, hg]⟩

def Merge (l m n : List F) (g : reg l ▣ reg m ⟶ᵍ reg n) :=
  ∀ (i : F.Ω) (x : F.L (reg l) i) (y : F.L (reg m) i) b,
    read n (F.eval g i (F.pack (x,y))) b = read l x b ++ read m y b

lemma merge_append (l m : List F) : ∃ g, Merge l m (l ++ m) g := by
  induction l with
  | nil =>
    erw [List.nil_append]
    refine ⟨F.swap _ _ ≫ᵍ F.unitor _, ?_⟩
    intro i x y b
    erw [F.eval_seq, F.eval_swap, F.eval_unitor, read_nil, List.nil_append]
  | cons a l ih =>
    obtain ⟨g, hg⟩ := ih
    erw [List.cons_append]
    refine ⟨F.assoc a (reg l) (reg m) ≫ᵍ F.id a ⊠ᵍ g, ?_⟩
    intro i x y b
    change F.L (a ▣ reg l) i at x
    obtain ⟨⟨u,v⟩, rfl⟩ := F.pack.surjective x
    erw [F.eval_seq, F.eval_assoc, F.eval_par, F.eval_id, read_cons, read_cons, hg,
      List.append_assoc]

lemma merge_perm {l m n : List F} (e : (l ++ m).Perm n) : ∃ g, Merge l m n g := by
  obtain ⟨g, hg⟩ := merge_append l m
  obtain ⟨h, hh⟩ := clean_perm e
  exact ⟨g ≫ᵍ h, by intro i x y b; rw [F.eval_seq, hh, hg]⟩

/-- Grading with all positive scales and all raw registers covered. -/
public theorem exists_grading (F : Frame) : Nonempty (Grading F) := by
  let G := Multiplicative (Multiset F) × ℝˣ
  let word (a : G) := a.1.toAdd.toList
  have dec (a : G) : (word a : Multiset F) = a.1.toAdd := Multiset.coe_toList _
  have start : Clean [] (word 1) :=
    clean_perm (Multiset.coe_eq_coe.mp ((dec 1).symm))
  have pair (a b c : G) (h : a * b = c) :
      ∃ g, Merge (word a) (word b) (word c) g := by
    apply merge_perm
    apply Multiset.coe_eq_coe.mp
    erw [← Multiset.coe_add, dec, dec, dec, ← h]
    rfl
  obtain ⟨u, hu⟩ := start
  choose z hz using pair
  refine ⟨{
    G := G
    weight := fun a => |(a.2 : ℝ)|
    weight_pos := fun a => abs_pos.mpr a.2.ne_zero
    weight_one := abs_one
    weight_mul := fun _ _ => abs_mul ..
    R := fun a => reg (word a)
    start := u
    zip := fun h => z _ _ _ h
    zip_one := ?_
    one_zip := ?_
    zip_assoc := ?_
    letter := ?_
    scale := ?_
  }⟩
  · intro a
    apply F.faithful
    intro i
    erw [Frame.forall_pack]
    intro x y
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, hz, F.eval_id, hu, read_nil, List.append_nil, F.eval_unitor]
  · intro a
    apply F.faithful
    intro i
    erw [Frame.forall_pack]
    intro x y
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, hz, F.eval_id, hu, read_nil, List.nil_append,
      F.eval_seq, F.eval_swap, F.eval_unitor]
  · intro a b c d e f p q r s
    apply F.faithful
    intro i
    erw [Frame.forall_pack, Frame.forall_pack]
    intro x y z
    apply read_inj
    intro k
    erw [F.eval_seq, F.eval_par, F.eval_id, hz, hz,
      F.eval_seq, F.eval_assoc, F.eval_seq, F.eval_par, F.eval_id, hz, hz, List.append_assoc]
  · intro A
    let a : G := (Multiplicative.ofAdd (↑[A]), 1)
    obtain ⟨h, -⟩ : Clean [A] (word a) :=
      clean_perm (Multiset.coe_eq_coe.mp (dec a).symm)
    exact ⟨a, abs_one, ⟨(F.unitor A)⁻¹ᵍ ≫ᵍ h⟩⟩
  · intro t ht
    let v := Units.mk0 t ht.ne'
    exact ⟨(1,v), (1,v⁻¹), Prod.ext (one_mul _) (mul_inv_cancel v), abs_of_pos ht⟩

end OAI.NumberTheory.BSD.RADCOM.C03.Casting.Grading
