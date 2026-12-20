module

public import OAI.NumberTheory.EllipticRank.ANG.Path
public import OAI.NumberTheory.EllipticRank.ANG.Splice

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open LEX.Env
variable {k l : Sector ι} {m n : ℕ} [NeZero m] [NeZero n]
variable {x y : E.Ω → ZMod m}

lemma trim_path (t : List (Face ι)) (h : Typed k x) :
    Path t x (trim t k x) := by
  induction t generalizing k x with
  | nil => rw [trim]; exact Agree.refl x
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low => exact ⟨_,.low (.inr ⟨_,h,low⟩), ih h⟩
    | none ne high =>
      exact ⟨_,.high (.inr ⟨_,h,high⟩) ne,.low (fun _ _ => .inl rfl)⟩
    | split s =>
      exact ⟨_, ⟨.inr ⟨_,s.left_typed h,s.low⟩,_,.inr ⟨_,s.right_typed h,s.high⟩,
        fun e => (s.ne e).elim,s.agree h⟩, ih (s.left_typed h)⟩

lemma trim_on {r : Set E.lex.Root} (t : List (Face ι)) (h : Typed k x) (g : On r x) :
    On r (trim t k x) := by
  induction t generalizing k x with
  | nil => simpa [trim]
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low => exact ih h g
    | none => exact On.const _
    | split s => exact ih (s.left_typed h) ((s.pad_on h g).map Prod.fst)

lemma trim_support (t : List (Face ι)) (h : Typed k x) :
    trim t k x = 0 ∨ ∃ l ≤ k, (∀ f ∈ t, l.carrier ⊆ side f) ∧ Typed l (trim t k x) := by
  induction t generalizing k x with
  | nil => rw [trim]; exact .inr ⟨_,le_rfl,by simp,h⟩
  | cons f t ih =>
    rw [trim]
    cases slice k f with
    | all low =>
      rcases ih h with e|⟨l,m,j,u⟩
      · exact .inl e
      exact .inr ⟨_,m, List.forall_mem_cons.mpr ⟨fun _ p => low (m p),j⟩,u⟩
    | none => exact .inl rfl
    | split s =>
      rcases ih (s.left_typed h) with e|⟨l,m,j,u⟩
      · exact .inl e
      exact .inr ⟨_,m.trans s.l_le, List.forall_mem_cons.mpr ⟨fun _ p => s.low (m p),j⟩,u⟩

private lemma trim_sector (l : Sector ι) (h : Typed k x) :
    trim l.faces.toList k x = 0 ∨
      ∃ j ≤ k, j ≤ l ∧ Typed j (trim l.faces.toList k x) := by
  rcases trim_support l.faces.toList h with e|⟨j,m,n,t⟩
  · exact .inl e
  exact .inr ⟨_,m,fun _ p =>
    Sector.mem_iff_faces.mpr (fun _ q => n _ (by simpa) p),t⟩

section Colorful
variable {x : E.Ω → A} {y : E.Ω → B}

lemma Typed.color (h : Typed k x) : Colorful x := ⟨_,h⟩

namespace Colorful

lemma start (h : Colorful x) : Typed (origin x) x :=
  Classical.epsilon_spec h

lemma supp (h : Colorful x) : On Set.univ x := h.start.on_

lemma map (h : Colorful x) (f : A → B) : Colorful (fun u => f (x u)) :=
  (h.start.map f).color

lemma constant (a : A) : Colorful (fun _ : E.Ω => a) :=
  ⟨Classical.ofNonempty,.constant _⟩

lemma by_pair {z : E.Ω → D} (h : Colorful x) (j : Colorful y)
    (e : ∀ u v, x u = x v → y u = y v → z u = z v) : Colorful z :=
  ((h.start.mono (hull_left ..)).by_pair (j.start.mono (hull_right ..)) e).color

lemma zero [Zero A] : Colorful (0 : E.Ω → A) := constant 0

lemma neg [Neg A] (h : Colorful x) : Colorful (-x) := h.map _

lemma add [Add A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x + y) :=
  h.by_pair j fun _ _ => congrArg₂ (·+·)

lemma sub [Sub A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x - y) :=
  h.by_pair j fun _ _ => congrArg₂ (·-·)

lemma mul [Mul A] {y : E.Ω → A} (h : Colorful x) (j : Colorful y) : Colorful (x * y) :=
  h.by_pair j fun _ _ => congrArg₂ (·*·)

lemma sum {I : Type} [AddCommMonoid A] {s : Finset I} {x : I → E.Ω → A}
    (h : ∀ i ∈ s, Colorful (x i)) : Colorful (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end Colorful
end Colorful

lemma proj_path (k : Sector ι) (h : Colorful x) : Path k.faces.toList x (proj k x) :=
  trim_path _ h.start

lemma proj_on (k : Sector ι) (h : Colorful x) {r : Set E.lex.Root} (g : On r x) :
    On r (proj k x) :=
  trim_on _ h.start g

lemma proj_typed (k : Sector ι) (h : Colorful x) : Typed k (proj k x) := by
  unfold proj
  rcases trim_sector k h.start with e|⟨_,_,j,t⟩
  · rw [e]
    exact .zero
  exact t.mono j

lemma proj_holds {b : Realm E} {p : Temp ι} (k : Sector ι) (h : Colorful x)
    (m : b.Holds x p) : b.Holds (proj k x) p :=
  (proj_path k h).holds m

lemma proj_agree (k : Sector ι) (h : Colorful x) (j : Colorful y) (m : Agree x y) :
    Agree (proj k x) (proj k y) :=
  (proj_path k h).agree (proj_path k j) m

lemma proj_black (k : Sector ι) (h : Colorful x) (m : Black x) :
    Black (proj k x) :=
  fun _ _ => proj_holds k h (m ..)

lemma proj_zero (k : Sector ι) : Black (proj k (0 : E.Ω → ZMod m)) :=
  proj_black k .zero .zero

lemma proj_add (k : Sector ι) (h : Colorful x) (j : Colorful y) :
    Agree (proj k (x + y)) (proj k x + proj k y) :=
  (proj_path k (h.add j)).agree ((proj_path k h).add (proj_path k j)) (.refl _)

lemma proj_map (k : Sector ι) (h : Colorful x) (f : ZMod m →+ ZMod n) :
    Agree (proj k (fun u => f (x u))) (fun u => f (proj k x u)) :=
  (proj_path k (h.map f)).agree ((proj_path k h).map f) (.refl _)

lemma proj_neg (k : Sector ι) (h : Colorful x) :
    Agree (proj k (-x)) (-proj k x) :=
  (proj_path k h.neg).agree ((proj_path k h).neg) (.refl _)

lemma proj_sub (k : Sector ι) (h : Colorful x) (j : Colorful y) :
    Agree (proj k (x-y)) (proj k x - proj k y) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (proj_add k h j.neg).trans ((Agree.refl _).add (proj_neg k j))

lemma proj_sum (k : Sector ι) {I : Type} {s : Finset I} {x : I → E.Ω → ZMod m}
    (h : ∀ i ∈ s, Colorful (x i)) :
    Agree (proj k (∑ i ∈ s, x i)) (∑ i ∈ s, proj k (x i)) := by
  classical induction s using Finset.induction with
  | empty => simp [proj_zero]
  | insert i s is ih =>
    rw [Finset.sum_insert is,Finset.sum_insert is]
    rw [Finset.forall_mem_insert] at h
    obtain ⟨a,b⟩ := h
    exact (proj_add k a (.sum b)).trans ((Agree.refl _).add (ih b))

lemma proj_of_typed (h : Typed k x) : Agree (proj k x) x :=
  (proj_path k h.color).agree (.low fun f m =>
    .inr ⟨_, h, fun _ s => Sector.mem_iff_faces.mp s f (by simpa using m)⟩)
    (.refl _)

/-- Either transparent or agreeing with a representative typed within both sectors. -/
lemma proj_support (l : Sector ι) (h : Typed k x) :
    Black (proj l x) ∨ ∃ y j, Agree (proj l x) y ∧ j ≤ k ∧ j ≤ l ∧ Typed j y := by
  have a := (proj_path l h.color).agree (trim_path _ h) (.refl _)
  rcases trim_sector l h with e|⟨_,m,j,t⟩
  · left
    simpa [e] using a
  exact .inr ⟨_,_,a,m,j,t⟩

lemma proj_orthogonal (h : Typed k x)
    (d : Disjoint (interior (k : Set (Slope ι))) (interior (l : Set (Slope ι)))) :
    Black (proj l x) := by
  rcases proj_support l h with m|⟨_,j,_,p,q,_⟩
  · exact m
  obtain ⟨s,g⟩ := j.solid
  exact (Set.disjoint_left.mp d (interior_mono p g) (interior_mono q g)).elim

end OAI.NumberTheory.EllipticRank.ANG
