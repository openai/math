module
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

variable {X Y : Type*}

/-- Adjacent words, deleting one letter. -/
def Face (u w : List X) : Prop :=
  ∃ (l : List X) (x : X) (r : List X), w = l ++ x :: r ∧ u = l ++ r

/-- Delete coboundary (degree = word length; empty word is degree zero). -/
def δ (f : List X → ℚ) : List X → ℚ
  | [] => 0
  | x :: w => f w - δ (fun u ↦ f (x :: u)) w

/-- Changes sign under swapping adjacent letters. -/
def Altern (f : List X → ℚ) : Prop :=
  ∀ (l : List X) (x y : X) (r : List X), f (l ++ x :: y :: r) = -f (l ++ y :: x :: r)

namespace Face
variable {u w : List X} (h : Face u w)
include h

lemma sublist : u.Sublist w := by
  obtain ⟨l,x,r,rfl,rfl⟩ := h
  exact (List.Sublist.refl _).append ((List.Sublist.refl _).cons x)

lemma subset : u ⊆ w := h.sublist.subset

lemma length : u.length + 1 = w.length := by
  obtain ⟨l,x,r,rfl,rfl⟩ := h
  simp [Nat.add_assoc]

lemma append_left (l : List X) : Face (l ++ u) (l ++ w) := by
  obtain ⟨s,x,r,rfl,rfl⟩ := h
  exact ⟨l ++ s,x,r, by simp, by simp⟩

lemma append_right (r : List X) : Face (u ++ r) (w ++ r) := by
  obtain ⟨l,x,s,rfl,rfl⟩ := h
  exact ⟨l,x,s ++ r, by simp, by simp⟩

lemma cons (x : X) : Face (x :: u) (x :: w) := h.append_left [x]

lemma map (a : X → Y) : Face (u.map a) (w.map a) := by
  obtain ⟨l,x,r,rfl,rfl⟩ := h
  exact ⟨l.map a,a x,r.map a, by simp, by simp⟩

lemma apart : ∃ x, w.Perm (x :: u) := by
  obtain ⟨l,x,r,rfl,rfl⟩ := h
  exact ⟨x,List.perm_middle⟩

lemma perm {w' : List X} (e : w.Perm w') : ∃ u', Face u' w' ∧ u.Perm u' := by
  obtain ⟨x,hx⟩ := h.apart
  have g := e.symm.trans hx
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (g.mem_iff.mpr List.mem_cons_self)
  exact ⟨_, ⟨l,x,r,rfl,rfl⟩, (g.symm.trans List.perm_middle).cons_inv⟩

omit h

lemma head (x : X) (w : List X) : Face w (x :: w) := ⟨[],x,w,rfl,rfl⟩

lemma middle (l : List X) (x : X) (r : List X) : Face (l ++ r) (l ++ x :: r) :=
  ⟨l,x,r,rfl,rfl⟩
end Face

section δ
variable (f g : List X → ℚ)

@[simp]
lemma δ_nil : δ f [] = 0 := by rw [δ]

lemma δ_cons (x : X) (w : List X) :
    δ f (x :: w) = f w - δ (fun u ↦ f (x :: u)) w := by rw [δ]

lemma δ_append (w u : List X) :
    δ f (w ++ u) =
      δ (fun v ↦ f (v ++ u)) w + (-1)^w.length * δ (fun v ↦ f (w ++ v)) u := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    simp only [List.cons_append, List.length_cons, δ_cons]
    rw [ih, pow_succ]; ring

lemma δ_map (a : Y → X) (w : List Y) : δ f (w.map a) = δ (fun u ↦ f (u.map a)) w := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih => rw [List.map_cons, δ_cons, δ_cons, ih]; rfl

lemma δ_congr {f g : List X → ℚ} {w : List X} (h : ∀ u, Face u w → f u = g u) :
    δ f w = δ g w := by
  induction w generalizing f g with
  | nil => simp
  | cons x w ih =>
    rw [δ_cons, δ_cons, h _ (.head ..)]
    exact congrArg _ (ih fun _ t ↦ h _ (t.cons x))

@[simp]
lemma δ_zero (w : List X) : δ (fun _ ↦ 0) w = 0 := by
  induction w <;> simp_all [δ_cons]

lemma δ_eq_zero {f : List X → ℚ} {w : List X} (h : ∀ u, Face u w → f u = 0) :
    δ f w = 0 := (δ_congr (g := fun _ ↦ 0) h).trans (δ_zero w)

lemma δ_add (w : List X) : δ (fun u ↦ f u + g u) w = δ f w + δ g w := by
  induction w generalizing f g with
  | nil => simp
  | cons x w ih =>
    rw [δ_cons, δ_cons, δ_cons, ih]; ring

lemma δ_sub (w : List X) : δ (fun u ↦ f u - g u) w = δ f w - δ g w := by
  induction w generalizing f g with
  | nil => simp
  | cons x w ih => rw [δ_cons, δ_cons, δ_cons, ih]; ring

lemma δ_mul (c : ℚ) (w : List X) : δ (fun u ↦ c * f u) w = c * δ f w := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih => rw [δ_cons, δ_cons, ih]; ring

lemma δ_smul (c : ℚ) : δ (c • f) = c • δ f := funext (δ_mul f c)

lemma δ_neg (w : List X) : δ (fun u ↦ -f u) w = -δ f w := by simpa using δ_mul f (-1) w

lemma δ_sum {ι : Type*} (s : Finset ι) (a : ι → List X → ℚ) (w : List X) :
    δ (fun u ↦ ∑ i ∈ s, a i u) w = ∑ i ∈ s, δ (a i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; rw [δ_add, ih]

@[simp]
lemma δ_square (w : List X) : δ (δ f) w = 0 := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    simp only [δ_cons]
    rw [δ_sub, ih]
    ring

lemma δ_commute (a : List X → List Y → ℚ) (w : List X) (u : List Y) :
    δ (fun v ↦ δ (a v) u) w = δ (fun v ↦ δ (fun s ↦ a s v) w) u := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih => simp only [δ_cons]; rw [ih, δ_sub]
end δ

namespace Altern
variable {f g : List X → ℚ} (h : Altern f)
include h

lemma swap (x y : X) (r : List X) : f (x :: y :: r) = -f (y :: x :: r) := h [] x y r

lemma append_left (l : List X) : Altern (fun w ↦ f (l ++ w)) := by
  intro s x y r
  simpa using h (l ++ s) x y r

lemma append_right (r : List X) : Altern (fun w ↦ f (w ++ r)) := by
  intro l x y s
  simpa using h l x y (s ++ r)

lemma cons (x : X) : Altern (fun w ↦ f (x :: w)) := h.append_left [x]

lemma map (a : Y → X) : Altern (fun w ↦ f (w.map a)) := by
  intro l x y r
  simpa using h (l.map a) (a x) (a y) (r.map a)

lemma add (hg : Altern g) : Altern (fun w ↦ f w + g w) := by
  intro l x y r
  dsimp only
  rw [h l x y, hg l x y]; ring

lemma sub (hg : Altern g) : Altern (fun w ↦ f w - g w) := by
  intro l x y r
  dsimp only
  rw [h l x y, hg l x y]; ring

lemma mul (c : ℚ) : Altern (fun w ↦ c * f w) := by
  intro l x y r
  dsimp only
  rw [h l x y]; ring

lemma rotate (l : List X) (x : X) (r : List X) :
    f (l ++ x :: r) = (-1)^l.length * f (x :: (l ++ r)) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.length_cons, pow_succ]
    rw [ih (h.cons a), h.swap a x]
    ring

lemma perm {w u : List X} (p : u.Perm w) (hw : f w = 0) : f u = 0 := by
  induction p generalizing f with
  | nil => exact hw
  | cons x _ ih => exact ih (h.cons x) hw
  | swap x y r => rw [h.swap, hw, neg_zero]
  | trans _ _ ih₁ ih₂ => exact ih₁ h (ih₂ h hw)

lemma agree (hg : Altern g) {w u : List X} (p : u.Perm w) (hw : f w = g w) : f u = g u :=
  sub_eq_zero.mp ((h.sub hg).perm p (sub_eq_zero.mpr hw))

/-- Alternating cochains form a subcomplex. -/
lemma cob : Altern (δ f) := by
  intro l x y r
  induction l generalizing f with
  | nil =>
    simp only [List.nil_append, δ_cons]
    have e : (fun u ↦ f (x :: y :: u)) = fun u ↦ -f (y :: x :: u) := funext (h.swap x y)
    rw [e, δ_neg]; ring
  | cons a l ih =>
    simp only [List.cons_append, δ_cons]
    rw [h l x y, ih (h.cons a)]; ring

omit h in
lemma zero : Altern (fun _ : List X ↦ 0) := fun _ _ _ _ ↦ (neg_zero (G := ℚ)).symm

omit h in
lemma mk (hs : ∀ x y w, f (x :: y :: w) = -f (y :: x :: w))
    (hc : ∀ x, Altern (fun w ↦ f (x :: w))) : Altern f := by
  rintro (_|⟨a,l⟩) x y r
  · exact hs x y r
  · exact hc a l x y r

end Altern

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
