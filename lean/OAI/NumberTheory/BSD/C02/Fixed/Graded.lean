module

public import OAI.NumberTheory.BSD.C02.Fixed.Base
public import OAI.NumberTheory.BSD.C02.MatMore
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

/-!
# Algebra of the graded profiles

Base profiles (fixed comparison tensors) are tensor closed, and stable under
sums, shifts and rational GL actions. Thus the same holds for their grades.
For graded profiles this implies lattice closure as well: shear a block sum,
then take grades.
-/

@[expose] public noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02.Shoe

open HeckeWeil.AR
open scoped Classical RankCircuits

variable {b : Bench} {run : Run b} {cat : Catalog Arena2} (s : Shoe run cat)
variable {R T : Rack cat} {A B C D : Slot}

/-! ## Operations on profiles -/

def sum (x : s.Profile R A) (y : s.Profile R B) : s.Profile R (A+B) :=
  fun ω => (s.coda ω).W.sum (.const A B) (x ω) (y ω)

def perm (B : Slot) (e : A ≃ B) (x : s.Profile R A) : s.Profile R B :=
  fun ω => (s.coda ω).W.perm (fun _ => e) (x ω)

def via (f : R.Iso T) (x : s.Profile R A) : s.Profile T A :=
  fun ω => (s.coda ω).W.via f (x ω)

def ten (x : s.Profile R A) (y : s.Profile T B) : s.Profile (R*T) (A*B) :=
  fun ω => (s.coda ω).W.ten (x ω) (y ω)

lemma pr_sum (x : s.Profile R A) (y : s.Profile R B) :
    s.pr A B (s.sum x y) = x :=
  funext fun ω => (s.coda ω).W.pr_sum _ (x ω) (y ω)

lemma res_sum (x : s.Profile R A) (y : s.Profile R B) :
    s.res A B (s.sum x y) = y :=
  funext fun ω => (s.coda ω).W.res_sum _ (x ω) (y ω)

lemma perm_symm (e : A ≃ B) (x : s.Profile R B) :
    s.perm B e (s.perm A e.symm x) = x :=
  funext fun ω => (s.coda ω).W.perm_symm (fun _ => e) (x ω)

lemma pr_perm (e : A ≃ C) (f : B ≃ D) (x : s.Profile R (A+B)) :
    s.pr C D (s.perm (C+D) (Equiv.sumCongr e f) x) =
      s.perm C e (s.pr A B x) :=
  funext fun ω => (s.coda ω).W.pr_perm (fun _ => e) (fun _ => f)
    (.const A B) (.const C D) (x ω)

lemma res_perm (e : A ≃ C) (f : B ≃ D) (x : s.Profile R (A+B)) :
    s.res C D (s.perm (C+D) (Equiv.sumCongr e f) x) =
      s.perm D f (s.res A B x) :=
  funext fun ω => (s.coda ω).W.res_perm (fun _ => e) (fun _ => f)
    (.const A B) (.const C D) (x ω)

lemma via_pr (f : R.Iso T) (x : s.Profile R (A+B)) :
    s.via f (s.pr A B x) = s.pr A B (s.via f x) :=
  funext fun ω => WAlgebra.via_pr f (.const A B) (x ω)

lemma via_res (f : R.Iso T) (x : s.Profile R (A+B)) :
    s.via f (s.res A B x) = s.res A B (s.via f x) :=
  funext fun ω => WAlgebra.via_res f (.const A B) (x ω)

lemma pr_pr (z : s.Profile R (A+B+C)) :
    s.pr A B (s.pr (A+B) C z) =
      s.pr A (B+C) (s.perm (A+(B+C)) (Equiv.sumAssoc ..) z) :=
  funext fun ω => (s.coda ω).W.pr_pr (.const A B) (.const B C) (z ω)

lemma res_pr (z : s.Profile R (A+B+C)) :
    s.res A B (s.pr (A+B) C z) =
      s.pr B C (s.res A (B+C) (s.perm (A+(B+C)) (Equiv.sumAssoc ..) z)) :=
  funext fun ω => (s.coda ω).W.res_pr (.const A B) (.const B C) (z ω)

lemma res_res (z : s.Profile R (A+B+C)) :
    s.res (A+B) C z =
      s.res B C (s.res A (B+C) (s.perm (A+(B+C)) (Equiv.sumAssoc ..) z)) :=
  funext fun ω => (s.coda ω).W.res_res (.const A B) (.const B C) (z ω)

lemma pr_sumSum (x : s.Profile R (A+B)) (y : s.Profile R (C+D)) :
    s.pr (A+C) (B+D)
        (s.perm (A+C+(B+D)) (Equiv.sumSumSumComm ..) (s.sum x y)) =
      s.sum (s.pr A B x) (s.pr C D y) :=
  funext fun ω => (s.coda ω).W.pr_sumSum
    (.const A B) (.const C D) (.const A C) (x ω) (y ω)

lemma res_sumSum (x : s.Profile R (A+B)) (y : s.Profile R (C+D)) :
    s.res (A+C) (B+D)
        (s.perm (A+C+(B+D)) (Equiv.sumSumSumComm ..) (s.sum x y)) =
      s.sum (s.res A B x) (s.res C D y) :=
  funext fun ω => (s.coda ω).W.res_sumSum
    (.const A B) (.const C D) (.const A C) (x ω) (y ω)

lemma ten_pr (x : s.Profile R A) (y : s.Profile T (B+C)) :
    s.ten x (s.pr B C y) =
      s.pr (A*B) (A*C) (s.perm (A*B+A*C) (Equiv.prodSumDistrib ..) (s.ten x y)) :=
  funext fun ω => WAlgebra.ten_pr (.const B C) (x ω) (y ω)

lemma ten_res (x : s.Profile R A) (y : s.Profile T (B+C)) :
    s.ten x (s.res B C y) =
      s.res (A*B) (A*C) (s.perm (A*B+A*C) (Equiv.prodSumDistrib ..) (s.ten x y)) :=
  funext fun ω => WAlgebra.ten_res (.const B C) (x ω) (y ω)

lemma swap_ten (x : s.Profile R A) (y : s.Profile T B) :
    s.via (.swap R T) (s.perm (B*A) (Equiv.prodComm ..) (s.ten x y)) =
      s.ten y x :=
  funext fun ω => WCore.swap_ten (x ω) (y ω)

/-! ## Rational action -/

/-- A change of rows from a common rational matrix. -/
structure Switch (A B : Slot) where
  M : Matrix B A ℚ
  wide : Card.Wide M
  g (ω : s.mesh.Ω) : Change (s.trial ω).cv.toAtmos A.row B.row
  entry (ω i j k) : (g ω).hom i j k = M j k

def act (g : s.Switch A B) (x : s.Profile R A) : s.Profile R B :=
  fun ω => (s.coda ω).W.act (g.g ω) (x ω)

def Switch.id (A : Slot) : s.Switch A A where
  M := 1
  wide := Card.Wide.one
  g _ := .refl _ _
  entry := by
    intro ω i j k
    change (1 : Matrix _ _ _) j k = _
    simp only [Matrix.one_apply]
    split <;> simp

def Switch.shear (A : Slot) : s.Switch (A+A) (A+A) where
  M := Matrix.fromBlocks 1 1 0 1
  wide := by
    apply Card.Wide.iff.mpr
    refine ⟨Matrix.fromBlocks 1 (-1) 0 1, ?_⟩
    rw [Matrix.fromBlocks_multiply]
    simp
    ext
    simp [Matrix.one_apply]
  g _ := .shear 1
  entry := by
    rintro ω i (j|j) (k|k) <;>
      simp [Change.shear_hom, Mat.snd, Mat.pair_apply, Mat.copair_apply, Matrix.one_apply] <;>
      split <;> simp

def Switch.sum {s : Shoe run cat} (g : s.Switch A C) (h : s.Switch B D) :
    s.Switch (A+B) (C+D) where
  M := Matrix.fromBlocks g.M 0 0 h.M
  wide := g.wide.block h.wide
  g ω := (g.g ω).sum (h.g ω)
  entry := by
    rintro ω i (j|j) (k|k)
    · exact g.entry ..
    · exact (Rat.cast_zero).symm
    · exact (Rat.cast_zero).symm
    · exact h.entry ..

lemma pr_act (g : s.Switch A C) (h : s.Switch B D) (x : s.Profile R (A+B)) :
    s.pr C D (s.act (g.sum h) x) = s.act g (s.pr A B x) :=
  funext fun ω => (s.coda ω).W.pr_act (g.g ω) (h.g ω)
    (.const A B) (.const C D) (x ω)

lemma res_act (g : s.Switch A C) (h : s.Switch B D) (x : s.Profile R (A+B)) :
    s.res C D (s.act (g.sum h) x) = s.act h (s.res A B x) :=
  funext fun ω => (s.coda ω).W.res_act (g.g ω) (h.g ω)
    (.const A B) (.const C D) (x ω)

def up (x : s.Profile R A) (a : ℝ) : s.Profile R A :=
  fun ω => shift (x ω) a

lemma pr_up (x : s.Profile R (A+B)) (a : ℝ) :
    s.pr A B (s.up x a) = s.up (s.pr A B x) a :=
  funext fun ω => (s.coda ω).W.pr_shift (.const A B) (x ω) a

lemma res_up (x : s.Profile R (A+B)) (a : ℝ) :
    s.res A B (s.up x a) = s.up (s.res A B x) a :=
  funext fun ω => (s.coda ω).W.res_shift (.const A B) (x ω) a

/-! ## Stability of base -/

variable {s} {x : s.Profile R A}

lemma base.sum {y : s.Profile R B} (hx : s.base x) (hy : s.base y) :
    s.base (s.sum x y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  exact ⟨u.sum v, funext fun ω => (s.coda ω).pt_sum R u v⟩

lemma base.perm (hx : s.base x) (B : Slot) (e : A ≃ B) : s.base (s.perm B e x) := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨u.reix e (Rack.Iso.refl R).perm, funext fun ω => ?_⟩
  refine ((s.coda ω).pt_reix R R u e (.refl R)).trans ?_
  rw [WAlgebra.via_refl]
  rfl

lemma base.via (hx : s.base x) (f : R.Iso T) : s.base (s.via f x) := by
  obtain ⟨u,rfl⟩ := hx
  refine ⟨u.reix (.refl _) f.perm, funext fun ω => ?_⟩
  exact ((s.coda ω).pt_reix R T u (.refl _) f).trans ((s.coda ω).W.perm_refl _)

lemma base.act (hx : s.base x) (g : s.Switch A B) : s.base (s.act g x) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u.act g.M g.wide,
    funext fun ω => (s.coda ω).pt_act R u g.M g.wide (g.g ω) (g.entry ω)⟩

lemma base.up (hx : s.base x) (a : ℝ) : s.base (s.up x a) := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨u.shift a, funext fun ω => (s.coda ω).pt_shift R u a⟩

/-! ## Second grade -/

/-- Restriction (second grade) of base. -/
def lower (s : Shoe run cat) {R : Rack cat} {A : Slot} (x : s.Profile R A) : Prop :=
  ∃ (B : Slot) (y : s.Profile R (B+A)), s.base y ∧ s.res B A y = x

lemma base.res {z : s.Profile R (A+B)} (h : s.base z) :
    s.lower (s.res A B z) :=
  ⟨_,_,h,rfl⟩

lemma base.lower (h : s.base x) : s.lower x := by
  simpa only [res_sum] using (h.sum h).res

lemma lower.perm (hx : s.lower x) (B : Slot) (e : A ≃ B) :
    s.lower (s.perm B e x) := by
  obtain ⟨C,y,h,rfl⟩ := hx
  rw [← s.res_perm (C:=C) (Equiv.refl C) e]
  exact (h.perm ..).res

lemma lower.via (hx : s.lower x) (f : R.Iso T) : s.lower (s.via f x) := by
  obtain ⟨C,y,h,rfl⟩ := hx
  rw [via_res]
  exact (h.via f).res

lemma lower.act (hx : s.lower x) (g : s.Switch A B) : s.lower (s.act g x) := by
  obtain ⟨C,y,h,rfl⟩ := hx
  rw [← s.res_act (.id s C) g]
  exact (h.act _).res

lemma lower.up (hx : s.lower x) (a : ℝ) : s.lower (s.up x a) := by
  obtain ⟨C,y,h,rfl⟩ := hx
  rw [← res_up]
  exact (h.up a).res

lemma lower.sum {y : s.Profile R B} (hx : s.lower x) (hy : s.lower y) :
    s.lower (s.sum x y) := by
  obtain ⟨C,z,h,rfl⟩ := hx
  obtain ⟨D,w,k,rfl⟩ := hy
  rw [← res_sumSum]
  exact ((h.sum k).perm _ _).res

lemma lower.res {z : s.Profile R (A+B)} (h : s.lower z) :
    s.lower (s.res A B z) := by
  obtain ⟨C,y,h,rfl⟩ := h
  rw [← s.perm_symm (A:=C+A+B) (Equiv.sumAssoc ..) y, ← res_res]
  exact (h.perm _ _).res

/-! ## Graded -/

lemma lower.pr {z : s.Profile R (A+B)} (h : s.lower z) :
    s.graded (s.pr A B z) := by
  rcases h with ⟨C,_,⟨x,rfl⟩,rfl⟩
  exact ⟨_,_,_,rfl⟩

lemma graded.asLower (h : s.graded x) :
    ∃ (C : Slot) (y : s.Profile R (A+C)), s.lower y ∧ s.pr A C y = x := by
  rcases h with ⟨B,C,x,rfl⟩
  exact ⟨_,_,(s.base_pt ..).res,rfl⟩

lemma lower.graded (h : s.lower x) : s.graded x := by
  simpa only [pr_sum] using (h.sum h).pr

lemma base.graded (h : s.base x) : s.graded x :=
  h.lower.graded

lemma graded.perm (hx : s.graded x) (B : Slot) (e : A ≃ B) :
    s.graded (s.perm B e x) := by
  obtain ⟨C,y,h,rfl⟩ := hx.asLower
  rw [← s.pr_perm (D:=C) e (.refl _)]
  exact (h.perm ..).pr

lemma graded.via (hx : s.graded x) (f : R.Iso T) : s.graded (s.via f x) := by
  obtain ⟨C,y,h,rfl⟩ := hx.asLower
  rw [via_pr]
  exact (h.via f).pr

lemma graded.act (hx : s.graded x) (g : s.Switch A B) : s.graded (s.act g x) := by
  obtain ⟨C,y,h,rfl⟩ := hx.asLower
  rw [← s.pr_act g (.id s C)]
  exact (h.act _).pr

lemma graded.up (hx : s.graded x) (a : ℝ) : s.graded (s.up x a) := by
  obtain ⟨C,y,h,rfl⟩ := hx.asLower
  rw [← pr_up]
  exact (h.up a).pr

lemma graded.sum {y : s.Profile R B} (hx : s.graded x) (hy : s.graded y) :
    s.graded (s.sum x y) := by
  obtain ⟨C,z,h,rfl⟩ := hx.asLower
  obtain ⟨D,w,k,rfl⟩ := hy.asLower
  rw [← pr_sumSum]
  exact ((h.sum k).perm _ _).pr

lemma graded.pr {z : s.Profile R (A+B)} (h : s.graded z) :
    s.graded (s.pr A B z) := by
  obtain ⟨C,y,hy,rfl⟩ := h.asLower
  rw [pr_pr]
  exact (hy.perm _ _).pr

lemma graded.res {z : s.Profile R (A+B)} (h : s.graded z) :
    s.graded (s.res A B z) := by
  obtain ⟨C,y,hy,rfl⟩ := h.asLower
  rw [res_pr]
  exact (hy.perm _ _).res.pr

lemma graded.sup {y : s.Profile R A} (hx : s.graded x) (hy : s.graded y) :
    s.graded (x ⊔ y) := by
  have : s.pr A A (s.act (.shear s A) (s.sum x y)) = x ⊔ y :=
    funext fun ω => (s.coda ω).W.pr_shear (x ω) (y ω)
  rw [← this]
  exact ((hx.sum hy).act _).pr

lemma graded.inf {y : s.Profile R A} (hx : s.graded x) (hy : s.graded y) :
    s.graded (x ⊓ y) := by
  have : s.res A A (s.act (.shear s A) (s.sum x y)) = x ⊓ y :=
    funext fun ω => (s.coda ω).W.res_shear (x ω) (y ω)
  rw [← this]
  exact ((hx.sum hy).act _).res

private lemma graded_ten_aux {y : s.Profile T B} (hy : s.graded y)
    (h : ∀ {C} {z : s.Profile T C}, s.base z → s.graded (s.ten x z)) :
    s.graded (s.ten x y) := by
  obtain ⟨D,_,⟨C,z,hz,rfl⟩,rfl⟩ := hy.asLower
  rw [ten_pr, ten_res]
  exact (((h hz).perm _ _).res.perm _ _).pr

lemma graded.ten {y : s.Profile T B} (hx : s.graded x) (hy : s.graded y) :
    s.graded (s.ten x y) := by
  refine graded_ten_aux hy ?_
  intro C z hz
  have h : s.graded (s.ten z x) :=
    graded_ten_aux hx (fun hw => (s.base_ten hz hw).graded)
  rw [← swap_ten]
  exact (h.perm _ _).via _

end OAI.NumberTheory.BSD.C02.Shoe
