module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Laurent.Laurent

/-!
# Truncated polynomial expansion on path slots

From iterated Laurent coordinates to truncated polynomials.
The Laurent variables are 1 + z; we impose z^(d+1) = 0 for
each variable, and prove the basis property with monomials in
the z up to those degrees.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Truncation

section Words

variable {A : Type*}

/-- Indexing monomials for a list of (variable, max degree). -/
def Word : List (A × ℕ) → Type
| [] => Unit
| (_, d) :: L => Fin (d+1) × Word L

instance finWords : (L : List (A × ℕ)) → Fintype (Word L)
| [] => inferInstanceAs (Fintype Unit)
| (_, d) :: L => letI := finWords L; inferInstanceAs (Fintype (Fin (d+1) × Word L))

def largest : (L : List (A × ℕ)) → Word L
| [] => ()
| (_, d) :: L => (Fin.last d, largest L)

variable [Monoid A]

def mono : (L : List (A × ℕ)) → Word L → A
| [], _ => 1
| (z, _) :: L, (i, w) => z^i.val * mono L w

end Words

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}
variable {I : Type}

/-- Evaluation with given series coefficients. -/
def eval (L : List (LM I (End X) × ℕ)) (g : Word L → Series I X) : Series I X :=
  ∑ w, (mono L w).act (g w)

open Laurent

variable {L : List (LM I (End X) × ℕ)} {z : LM I (End X)} {d : ℕ}

lemma eval_nil (g : Word ([] : List (LM I (End X) × ℕ)) → Series I X) :
    eval [] g = g () := by
  change (∑ i : Unit, (1 : LM I (End X)).act (g i)) = _
  simp

lemma eval_cons (g : Word ((z,d) :: L) → Series I X) :
    eval ((z,d) :: L) g =
    orbitSum z (fun i : Fin (d+1) => eval L fun w => g (i,w)) := by
  change (∑ i : Fin (d+1) × Word L, (z^i.1.val * mono L i.2).act (g i)) = _
  simp only [Fintype.sum_prod_type, orbitSum, eval, LM.act_mul, map_sum]

lemma eval_single (w : Word L) (x : Series I X) :
    eval L (fun v => if v = w then x else 0) = (mono L w).act x := by
  rw [eval, Finset.sum_eq_single w] <;> simp +contextual

/-! ## Quotient imposing powers -/

variable {A B : Space I X}

/-- Image on a subgroup. -/
def send (z : LM I (End X)) (A : Space I X) : Space I X :=
  A.map z.act.toAddMonoidHom

lemma send_one (A : Space I X) : send 1 A = A :=
  le_antisymm
    (by rintro _ ⟨x, hx, rfl⟩; exact show (1 : LM I (End X)).act x ∈ A by simpa)
    (fun x hx => ⟨x, hx, LM.act_one _⟩)

lemma send_mul (z y : LM I (End X)) (A : Space I X) : send (z*y) A = send z (send y A) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (LM.act_mul z y x).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, LM.act_mul z y x⟩

lemma send_sup (z : LM I (End X)) (A B : Space I X) :
    send z (A ⊔ B) = send z A ⊔ send z B := AddSubgroup.map_sup ..

lemma send_mono (h : A ≤ B) : send z A ≤ send z B := AddSubgroup.map_mono h

lemma stable_iff : Stable A z ↔ send z A ≤ A := by
  constructor
  · rintro h _ ⟨_, hx, rfl⟩; exact h hx
  · intro h x hx; exact h ⟨x, hx, rfl⟩

/-- Subgroup of relations. -/
def rel (A : Space I X) : List (LM I (End X) × ℕ) → Space I X
| [] => ⊥
| (z,d) :: L => send (z^(d+1)) A ⊔ rel A L

lemma rel_mono (h : A ≤ B) : rel A L ≤ rel B L := by
  induction L with
  | nil => simp [rel]
  | cons _ _ ih => rw [rel, rel]; exact sup_le_sup (send_mono h) ih

lemma rel_sup (A B : Space I X) (L) : rel (A ⊔ B) L = rel A L ⊔ rel B L := by
  induction L with
  | nil => simp [rel]
  | cons _ _ ih =>
    simp only [rel, send_sup, ih]
    exact sup_sup_sup_comm ..

lemma rel_le (hs : ∀ w ∈ L, Stable A w.1) : rel A L ≤ A := by
  induction L with
  | nil => simp [rel]
  | cons w L ih =>
    rw [rel]
    exact sup_le (stable_iff.mp ((hs w (by simp)).pow _))
      (ih fun x hx => hs x (List.mem_cons_of_mem _ hx))

lemma rel_send (hc : ∀ w ∈ L, Commute z w.1) (A) :
    rel (send z A) L = send z (rel A L) := by
  induction L with
  | nil => simp [rel, send]
  | cons w L ih =>
    rw [rel, rel, ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)), send_sup, ← send_mul,
      ← ((hc w (by simp)).pow_right _).eq, send_mul]

lemma stable_rel (hc : ∀ w ∈ L, Commute z w.1) (hz : Stable A z) :
    Stable (rel A L) z := by
  rw [stable_iff, ← rel_send hc]; exact rel_mono (stable_iff.mp hz)

/-! ## Adjoining one variable -/

/--
Prepended z, dividing in A with remainders in B.
The tail relations split along this division too.
-/
lemma rel_divide (hc : ∀ w ∈ L, Commute z w.1) (h : Division A B z) :
    rel A L = rel B L ⊔ send z (rel A L) := by
  rw [← rel_send hc, ← rel_sup]
  congr 1
  refine le_antisymm ?_ (sup_le h.le (stable_iff.mp h.stable))
  intro x hx
  obtain ⟨b, hb, y, hy, rfl⟩ := h.split hx
  exact AddSubgroup.mem_sup.mpr ⟨b, hb, _, ⟨y, hy, rfl⟩, rfl⟩

lemma rel_step (hc : ∀ w ∈ L, Commute z w.1) (h : Division A B z) (d : ℕ) :
    send (z^(d+1)) A ⊔ rel A L = rel B L ⊔ send z (send (z^d) A ⊔ rel A L) := by
  rw [send_sup, ← send_mul, ← pow_succ', sup_left_comm (rel B L), ← rel_divide hc h]

/-- Polynomials of degree less than d over B, modulo tail relations on B,
survive imposing tail relations and z^d on A. -/
lemma detect (hc : ∀ w ∈ L, Commute z w.1) (h : Division A B z)
    (ha : rel A L ≤ A) (hb : rel B L ≤ B)
    {g : Fin d → Series I X} (hg : ∀ i, g i ∈ B)
    (k : orbitSum z g ∈ send (z^d) A ⊔ rel A L) :
    ∀ i, g i ∈ rel B L := by
  induction d with
  | zero => exact fun i => Fin.elim0 i
  | succ d ih =>
    let x := orbitSum z (fun i : Fin d => g i.succ)
    rw [orbitSum_succ, rel_step hc h] at k
    obtain ⟨b, bk, _, ⟨y, yk, rfl⟩, eq⟩ := AddSubgroup.mem_sup.mp k
    change b + z.act y = g 0 + z.act x at eq
    have kA : send (z^d) A ⊔ rel A L ≤ A := sup_le (stable_iff.mp (h.stable.pow d)) ha
    have yx : y = x := by
      apply sub_eq_zero.mp
      apply h.direct (A.sub_mem (kA yk) (h.stable.orbitSum (fun i => h.le (hg i.succ))))
      rw [map_sub, show z.act y - z.act x = g 0 - b by
        rw [sub_eq_sub_iff_add_eq_add, add_comm]; exact eq]
      exact B.sub_mem (hg 0) (hb bk)
    subst y
    have e := add_right_cancel eq
    exact Fin.cases (e ▸ bk) (ih (fun i => hg i.succ) yk)

/-! ## Laurent presentation ⇒ truncated polynomial presentation -/

/--
Iterated Laurent coordinates, ending in coefficient space P.
At each step the current space has Laurent coordinates in one variable,
the next space being the space of constants for these coordinates.
Further variables act on these constants; by commutation the action
is coefficient-wise.
-/
def Presentation (A P : Space I X) : List (LM I (End X) × ℕ) → Prop
| [] => A = P
| (z,_) :: L => (∀ w ∈ L, Commute z w.1) ∧ (∀ w ∈ L, Stable A w.1) ∧
    ∃ B, Nonempty (Coordinates A B z) ∧ Presentation B P L

/-- Classes modulo the relations have unique expression as polynomials
to the given degrees with coefficients in P (by `span`, `independent`
and linearity). -/
structure Basis (A P : Space I X) (L : List (LM I (End X) × ℕ)) : Prop where
  stable : ∀ w ∈ L, Stable A w.1
  le : P ≤ A
  eval_mem {g} : (∀ w, g w ∈ P) → eval L g ∈ A
  span {x} : x ∈ A → ∃ g, (∀ w, g w ∈ P) ∧ x - eval L g ∈ rel A L
  independent {g} : (∀ w, g w ∈ P) → eval L g ∈ rel A L → ∀ w, g w = 0

variable {P : Space I X}

lemma Basis.nil : Basis A A [] where
  stable := by simp
  le := le_rfl
  eval_mem hg := by rw [eval_nil]; exact hg _
  span {x} hx := ⟨fun _ => x, fun _ => hx, by simp [eval_nil]⟩
  independent _ h w := by cases w; simpa [eval_nil, rel] using h

lemma Basis.cons (tail : Basis B P L)
    (hc : ∀ w ∈ L, Commute z w.1) (ha : ∀ w ∈ L, Stable A w.1) (h : Division A B z) :
    Basis A P ((z,d)::L) where
  stable _ hw := by
    rcases List.mem_cons.mp hw with rfl|hw
    · exact h.stable
    · exact ha _ hw
  le := tail.le.trans h.le
  eval_mem hg := by
    rw [eval_cons]
    exact h.stable.orbitSum (fun _ => h.le (tail.eval_mem fun _ => hg _))
  span hx := by
    obtain ⟨g, hg, y, hy, rfl⟩ := h.expand hx (d+1)
    choose g' hg' eq using fun i => tail.span (hg i)
    refine ⟨fun (i,w) => g' i w, fun (i,w) => hg' i w, ?_⟩
    rw [eval_cons, rel, add_comm (orbitSum z g), add_sub_assoc]
    apply AddSubgroup.mem_sup.mpr
    refine ⟨_, ⟨y, hy, rfl⟩, _, ?_, rfl⟩
    rw [orbitSum, orbitSum, ← Finset.sum_sub_distrib]
    apply AddSubgroup.sum_mem
    intro i _
    rw [← map_sub]
    exact (stable_rel hc h.stable).pow _ (rel_mono h.le (eq i))
  independent hg k := by
    rw [eval_cons, rel] at k
    have t := detect hc h (rel_le ha) (rel_le tail.stable)
      (fun _ => tail.eval_mem fun _ => hg _) k
    rintro ⟨i,w⟩
    exact tail.independent (fun _ => hg _) (t i) w

/-- The truncated monomial basis. -/
theorem Presentation.basis (h : Presentation A P L) : Basis A P L := by
  induction L generalizing A with
  | nil =>
    rw [Presentation] at h
    rw [h]
    exact .nil
  | cons w L ih =>
    obtain ⟨z,d⟩ := w
    rw [Presentation] at h
    obtain ⟨hc, ha, _, ⟨c⟩, t⟩ := h
    exact (ih t).cons hc ha c.division

/-- On A, the slot imposes exactly the monomial relations. -/
def Kernel (A : Space I X) (R : LM I (End X)) (L : List (LM I (End X) × ℕ)) : Prop :=
  ∀ x, (x ∈ A ∧ R.act x = 0) ↔ x ∈ rel A L

lemma Basis.test (h : Basis A P L) {R} (k : Kernel A R L)
    {x} (hx : x ∈ P) (w : Word L)
    (he : (R * mono L w).act x = 0) : x = 0 := by
  let g : Word L → Series I X := fun v => if v = w then x else 0
  have hg v : g v ∈ P := by by_cases e : v = w <;> simp [g, e, hx]
  have e : eval L g ∈ rel A L := (k _).mp
    ⟨h.eval_mem hg, by rwa [eval_single, ← LM.act_mul]⟩
  simpa [g] using h.independent hg e w

lemma Kernel.nil : Kernel A 1 [] := by
  intro x
  simp +contextual [rel]

/-- Prepending an edge. -/
lemma Kernel.cons {T W} (h : Kernel A T L)
    (s : ∀ x, (x ∈ A ∧ W.act x = 0) ↔ x ∈ send (z^(d+1)) A)
    (stable : Stable A W) (idem : W * W = W)
    (absorb : T*W*T = T*W) :
    Kernel A (T*W) ((z,d)::L) := by
  intro x
  rw [rel, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨hx, eq⟩
    refine ⟨_, (s _).mp ⟨A.sub_mem hx (stable hx), ?_⟩, _, (h _).mp ⟨stable hx, ?_⟩,
      sub_add_cancel ..⟩
    · rw [map_sub, ← LM.act_mul, idem, sub_self]
    · rwa [← LM.act_mul]
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨mx, kx⟩ := (s _).mpr hx
    obtain ⟨my, ky⟩ := (h _).mpr hy
    refine ⟨A.add_mem mx my, ?_⟩
    rw [map_add, LM.act_mul, kx, map_zero, zero_add, ← absorb, LM.act_mul, ky, map_zero]

end Truncation
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
