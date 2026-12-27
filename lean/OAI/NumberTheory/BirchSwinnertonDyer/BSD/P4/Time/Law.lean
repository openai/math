module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Dial
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Step laws on rectangular systems

In a commuting pair of coordinate dial systems, a law for an
operation means that it acts by the expected scalar on a detecting
family of rectangles, on each of which the expected scalar is
constant (on the set covered).

The laws form an algebra because one can always test on common
refinements of detecting rectangles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Time

open Classical in
def lamp (P : Prop) : ℝ := if P then 1 else 0

theorem lamp_pos {P : Prop} (h : P) : lamp P = 1 := _root_.ite_eq_left h
theorem lamp_neg {P : Prop} (h : ¬ P) : lamp P = 0 := _root_.ite_eq_right h
theorem lamp_idem (P) : lamp P * lamp P = lamp P := by
  unfold lamp; split <;> simp

namespace Pane

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

def Detects (p : Pane X) (good : Zone → Zone → Prop) : Prop :=
  ∀ ⦃Y : C⦄ (a b : X ⟶ Y), (∀ U V, good U V → p.rect U V ≫ a = p.rect U V ≫ b) → a = b

lemma Detects.ends {p : Pane X} {good}
    (h : p.Detects good) (a b : End X)
    (e : ∀ U V, good U V → a * p.rect U V = b * p.rect U V) : a = b :=
  h a b e

lemma Detects.mono {p : Pane X} {good good' : Zone → Zone → Prop}
    (h : p.Detects good) (le : ∀ U V, good U V → good' U V) :
    p.Detects good' :=
  fun _ _ _ e => h _ _ fun _ _ i => e _ _ (le _ _ i)

lemma detects_of_sum {p : Pane X} {good : Zone → Zone → Prop}
    {α : Type*} (s : Finset α) (U V : α → Zone)
    (e : ∑ i ∈ s, p.rect (U i) (V i) = 1) (h : ∀ i ∈ s, good (U i) (V i)) :
    p.Detects good := by
  intro _ a b w
  rw [←Category.id_comp a, ←Category.id_comp b, ←End.one_def,
    ← e]
  erw [Preadditive.sum_comp,Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i hi => w _ _ (h i hi)

variable [Linear ℝ C]

/-- On one rectangle. -/
def Match (p : Pane X) (Ω : ℝ → ℝ → Prop) (z : End X)
    (f : ℝ → ℝ → ℝ) (U V : Zone) : Prop :=
  ∃ c : ℝ,
    z * p.rect U V = c • p.rect U V ∧
    ∀ x y, Ω x y → x ∈ U → y ∈ V → f x y = c

/-- Law for a step operation on this system of rectangles. -/
structure Law (p : Pane X) (Ω : ℝ → ℝ → Prop) (z : End X) (f : ℝ → ℝ → ℝ) :
    Prop where
  covers : p.Covers Ω
  detects : p.Detects (p.Match Ω z f)

variable {p : Pane X} {Ω Ω' : ℝ → ℝ → Prop} {z z' : End X} {f f' : ℝ → ℝ → ℝ}

lemma Match.inter {U V} (h : p.Match Ω z f U V) (S T : Zone) :
    p.Match Ω z f (U ∩ S) (V ∩ T) := by
  obtain ⟨c,e,w⟩ := h
  refine ⟨c,?_,fun x y k m n => w x y k m.1 n.1⟩
  rw [←rect_mul,←mul_assoc,e,smul_mul_assoc]

namespace Law

theorem restrict (h : p.Law Ω z f) (cover : p.Covers Ω')
    (le : ∀ x y, Ω' x y → Ω x y) :
    p.Law Ω' z f :=
  ⟨cover,h.detects.mono fun _ _ ⟨c,e,w⟩ => ⟨c,e,fun x y k => w x y (le x y k)⟩⟩

theorem restricts (h : p.Law (fun _ _ => True) z f) (cover : p.Covers Ω) :
    p.Law Ω z f :=
  h.restrict cover (by intros; trivial)

theorem congr (h : p.Law Ω z f) (i : ∀ x y, Ω x y → f x y = f' x y) :
    p.Law Ω z f' :=
  ⟨h.covers,h.detects.mono fun _ _ ⟨c,e,w⟩ =>
    ⟨c,e,fun x y k m n => (i x y k).symm.trans (w x y k m n)⟩⟩

theorem pair (h : p.Law Ω z f) (h' : p.Law Ω z' f') :
    p.Detects fun U V => p.Match Ω z f U V ∧ p.Match Ω z' f' U V := by
  intro _ a b e
  refine h.detects a b fun U V m => h'.detects _ _ fun S T m' => ?_
  rw [←Category.assoc,←Category.assoc, ←End.mul_def,rect_mul]
  exact e _ _ ⟨m.inter .., by rw [Zone.inter_comm,Zone.inter_comm V]; exact m'.inter ..⟩

theorem scalar (h : p.Law Ω z f) {U V : Zone} {c : ℝ}
    (i : ∀ x y, Ω x y → x ∈ U → y ∈ V → f x y = c) :
    z * p.rect U V = c • p.rect U V := by
  apply h.detects.ends
  rintro S T ⟨d,e,w⟩
  rw [mul_assoc,smul_mul_assoc,(p.rect_commute ..).eq,
    ←mul_assoc,e,smul_mul_assoc]
  by_cases same : d = c
  · rw [same]
  rw [rect_mul,h.covers (S ∩ U) (T ∩ V) (fun x y k m n =>
    same ((w x y k m.1 n.1).symm.trans (i x y k m.2 n.2))),smul_zero,smul_zero]

theorem eq_const (h : p.Law Ω z f) {c : ℝ}
    (i : ∀ x y, Ω x y → f x y = c) :
    z = c • (1 : End X) := by
  rw [←p.rect_top,← h.scalar (fun x y k _ _ => i x y k),p.rect_top,mul_one]

theorem eq (h : p.Law Ω z f) (h' : p.Law Ω z' f')
    (i : ∀ x y, Ω x y → f x y = f' x y) : z = z' := by
  refine h.detects.ends _ _ ?_
  rintro U V ⟨c,e,w⟩
  exact e.trans (h'.scalar (fun x y k m n => (i x y k).symm.trans (w x y k m n))).symm

theorem unique (h : p.Law Ω z f) (h' : p.Law Ω z' f) : z = z' :=
  h.eq h' (by intros; rfl)

theorem natural {q : Pane Y} {w : End Y}
    (h : p.Law Ω z f) (k : q.Law Ω w f)
    {a : X ⟶ Y} (sq : p.Through q a) :
    z ≫ a = a ≫ w := by
  apply h.detects
  rintro U V ⟨c,e,i⟩
  rw [←Category.assoc,←End.mul_def,e]
  erw [Linear.smul_comp]
  rw [←Category.assoc,sq,Category.assoc,←End.mul_def,k.scalar i]
  erw [Linear.comp_smul]

theorem rect_commute (h : p.Law Ω z f) (U V) :
    Commute z (p.rect U V) :=
  (h.natural h (a := p.rect U V) (fun _ _ => (p.rect_commute ..).eq)).symm

theorem commute (h : p.Law Ω z f) (h' : p.Law Ω z' f') :
    Commute z z' :=
  h'.natural h' (fun _ _ => h.rect_commute ..)

theorem const (cv : p.Covers Ω) (c : ℝ) :
    p.Law Ω (c • 1) (fun _ _ => c) := by
  refine ⟨cv, ?_⟩
  intro _ _ _ e
  specialize e ⊤ ⊤ ⟨c, by rw [smul_mul_assoc,one_mul], by intros;rfl⟩
  simpa [rect_top] using e

theorem zero (cv : p.Covers Ω) :
    p.Law Ω 0 (fun _ _ => 0) := by simpa only [zero_smul] using const cv 0

theorem one (cv : p.Covers Ω) :
    p.Law Ω 1 (fun _ _ => 1) := by simpa only [one_smul] using const cv 1

theorem add (h : p.Law Ω z f) (h' : p.Law Ω z' f') :
    p.Law Ω (z + z') (fun x y => f x y + f' x y) := by
  refine ⟨h.covers, (h.pair h').mono ?_⟩
  rintro U V ⟨⟨c,e,w⟩,⟨d,e',w'⟩⟩
  refine ⟨c + d, by rw [add_mul,e,e',add_smul],fun x y k m n => ?_⟩
  simp only [w x y k m n,w' x y k m n]

theorem sub (h : p.Law Ω z f) (h' : p.Law Ω z' f') :
    p.Law Ω (z - z') (fun x y => f x y - f' x y) := by
  refine ⟨h.covers, (h.pair h').mono ?_⟩
  rintro U V ⟨⟨c,e,w⟩,⟨d,e',w'⟩⟩
  refine ⟨c - d, by rw [sub_mul,e,e',sub_smul],fun x y k m n => ?_⟩
  simp only [w x y k m n,w' x y k m n]

theorem mul (h : p.Law Ω z f) (h' : p.Law Ω z' f') :
    p.Law Ω (z * z') (fun x y => f x y * f' x y) := by
  refine ⟨h.covers, (h.pair h').mono ?_⟩
  rintro U V ⟨⟨c,e,w⟩,⟨d,e',w'⟩⟩
  refine ⟨c * d, by rw [mul_assoc,e',mul_smul_comm,e,smul_smul,mul_comm d],fun x y k m n => ?_⟩
  simp only [w x y k m n,w' x y k m n]

theorem smul (h : p.Law Ω z f) (c : ℝ) :
    p.Law Ω (c • z) (fun x y => c * f x y) := by
  simpa only [smul_mul_assoc,one_mul] using (const h.covers c).mul h

theorem neg (h : p.Law Ω z f) :
    p.Law Ω (-z) (fun x y => -f x y) := by
  simpa only [zero_sub] using (zero h.covers).sub h

theorem pow (h : p.Law Ω z f) (n : ℕ) :
    p.Law Ω (z ^ n) (fun x y => f x y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one h.covers
  | succ _ ih => simpa only [pow_succ] using ih.mul h

open Polynomial

theorem poly (h : p.Law Ω z f) (q : Polynomial ℝ) :
    p.Law Ω (aeval z q) (fun x y => q.eval (f x y)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    simpa only [aeval_C,eval_C,Algebra.algebraMap_eq_smul_one] using const h.covers a
  | add a b ha hb =>
    simpa only [map_add,eval_add] using ha.add hb
  | monomial k a ih =>
    rw [pow_succ, ←mul_assoc,map_mul,aeval_X]
    simpa only [eval_mul,eval_X] using ih.mul h

theorem sum {α : Type*} (cv : p.Covers Ω) (s : Finset α)
    {z : α → End X} {f : α → ℝ → ℝ → ℝ}
    (h : ∀ i ∈ s, p.Law Ω (z i) (f i)) :
    p.Law Ω (∑ i ∈ s, z i) (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero cv
  | @insert _ _ hx ih =>
    simpa only [Finset.sum_insert hx] using (h _ (Finset.mem_insert_self ..)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem idem {P : ℝ → ℝ → Prop} (h : p.Law Ω z (fun x y => lamp (P x y))) :
    z * z = z :=
  (h.mul h).eq h (fun _ _ _ => lamp_idem _)

theorem x (cv : p.Covers Ω) (U : Zone) :
    p.Law Ω (p.x.p U) (fun t _ => lamp (t ∈ U)) := by
  let f (x : ℝ) (_ : ℝ) := lamp (x ∈ U)
  have l : p.Match Ω (p.x.p U) f U ⊤ :=
    ⟨1,by rw [one_smul,rect_x,p.x.idem],fun _ _ _ m _ => lamp_pos m⟩
  have r : p.Match Ω (p.x.p U) f Uᶜ ⊤ :=
    ⟨0,by rw [zero_smul,rect_x,p.x.compl,mul_sub,mul_one,p.x.idem,sub_self],
      fun _ _ _ m _ => lamp_neg m⟩
  refine ⟨cv,?_⟩; intro _ a b e
  have t := e _ _ l
  have s := e _ _ r
  rw [rect_x] at t s
  rw [p.x.compl] at s
  erw [Preadditive.sub_comp, Preadditive.sub_comp,t] at s
  simpa using s

theorem y (cv : p.Covers Ω) (U : Zone) :
    p.Law Ω (p.y.p U) (fun _ t => lamp (t ∈ U)) := by
  let f (_ : ℝ) (y : ℝ) := lamp (y ∈ U)
  have l : p.Match Ω (p.y.p U) f ⊤ U :=
    ⟨1,by rw [one_smul,rect_y,p.y.idem],fun _ _ _ _ m => lamp_pos m⟩
  have r : p.Match Ω (p.y.p U) f ⊤ Uᶜ :=
    ⟨0,by rw [zero_smul,rect_y,p.y.compl,mul_sub,mul_one,p.y.idem,sub_self],
      fun _ _ _ _ m => lamp_neg m⟩
  refine ⟨cv,?_⟩; intro _ a b e
  have t := e _ _ l
  have s := e _ _ r
  rw [rect_y] at t s
  rw [p.y.compl] at s
  erw [Preadditive.sub_comp, Preadditive.sub_comp,t] at s
  simpa using s

theorem cells (cv : p.Covers Ω) (a : Tile) (s : Set a.Cell) :
    p.Law Ω (p.cells a s) (fun x y => lamp (a.cell x y ∈ s)) := by
  classical
  refine ⟨cv, detects_of_sum Finset.univ
    (fun c : a.Cell => a.zone c.1) (fun c => a.zone c.2) (p.sum_cell a) ?_⟩
  intro c _
  refine ⟨lamp (c ∈ s),?_,fun u v _ m n => ?_⟩
  · change _ * p.cell a c = _ • p.cell a c
    rw [cells_cell]
    split
    · rw [lamp_pos ‹_›,one_smul]
    · rw [lamp_neg ‹_›,zero_smul]
  · simp only [show a.cell u v = c from (a.cell_iff ..).mpr ⟨m,n⟩]

theorem light (cv : p.Covers Ω) (g : Ticks) (r : ℝ) :
    p.Law Ω (p.light g r)
      (fun x y => lamp ((g.two r).cell x y ∈ (g.two r).lit)) :=
  cells cv ..

theorem dark (cv : p.Covers Ω) (g : Ticks) (r : ℝ) :
    p.Law Ω (p.dark g r)
      (fun x y => lamp ((g.two r).cell x y ∉ (g.two r).bright)) :=
  cells cv _ (g.two r).brightᶜ

end Law

variable (p) (g : Ticks)

def HasStripe : Prop :=
  ∃ z, p.Law (fun _ _ => True) z (fun x y => lamp (x-y ∈ g.stripe))

open Classical in
/-- Stripe projection. Zero convention if unavailable. -/
def stripe : End X :=
  if h : p.HasStripe g then Exists.choose h else 0

variable {p g}

theorem HasStripe.law (h : p.HasStripe g) :
    p.Law (fun _ _ => True) (p.stripe g) (fun x y => lamp (x-y ∈ g.stripe)) := by
  rw [stripe,_root_.dite_eq_left h]
  exact Exists.choose_spec h

theorem stripe_idem (p : Pane X) (g) : p.stripe g * p.stripe g = p.stripe g := by
  by_cases h : p.HasStripe g
  · exact h.law.idem
  · rw [stripe,_root_.dite_eq_right h,zero_mul]

theorem stripe_commute (p : Pane X) (g g') : Commute (p.stripe g) (p.stripe g') := by
  by_cases h : p.HasStripe g
  · by_cases k : p.HasStripe g'
    · exact h.law.commute k.law
    rw [show p.stripe g' = 0 by rw [stripe,_root_.dite_eq_right k]]
    exact Commute.zero_right _
  rw [stripe,_root_.dite_eq_right h]
  exact Commute.zero_left _

theorem HasStripe.error (h : p.HasStripe g) (r : ℝ) :
    p.stripe g - p.light g r = p.stripe g * p.dark g r := by
  refine (h.law.sub (.light p.covers g r)).eq (h.law.mul (.dark p.covers g r))
    (fun x y _ => ?_)
  by_cases m : (g.two r).cell x y ∈ (g.two r).bright
  · rw [propext (g.two_lit r m),lamp_neg (not_not.mpr m),mul_zero,sub_self]
  have n : (g.two r).cell x y ∉ (g.two r).lit := fun l => m ((g.two r).lit_subset l)
  rw [lamp_neg n,lamp_pos m,mul_one,sub_zero]

end Pane
end BSD.P4.Time

end OAI.NumberTheory.BirchSwinnertonDyer
