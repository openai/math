module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Embedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Square
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.Cross
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HSystem.Direct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftLimit

/-!
# Doubling at a change of scale

At scale `factor = 1/√2` all widths, heights, etc. are rescaled.
Take square labels. On centered points this gives exactly a Step,
and even a two-input interpolation realizing the average of squares
of distances.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

namespace Sat
open scoped Real

def factor : ℝ := (√2)⁻¹

lemma factor_pos : 0 < factor := by unfold factor; positivity

lemma factor_sq : factor ^ 2 = 2⁻¹ := by
  rw [factor, inv_pow, Real.sq_sqrt (by norm_num)]

variable {P : Places} {G : Rig} {σ : Scale}

structure Shrink (X : Anchored P G σ) (U : HSystem P G) where
  forward (j) : (X.site j).Embedding (U.site j) (𝟭 _) factor
  backward (j) : (U.site j).Embedding (X.site j) (𝟭 _) factor⁻¹
  left (j) {A} (x : (X.site j).pt A) :
    (backward j).map ((forward j).map x) = x
  map_R (v) {A} (x : X.gen.pt A) :
    (forward (some v)).map (X.R v x) = U.R v ((forward none).map x)
  h_map {A} (x : X.gen.pt A) :
    U.h ((forward none).map x) = (factor^2).toNNReal • X.h x

namespace Shrink
variable {X : Anchored P G σ} {U : HSystem P G} (s : Shrink X U)
variable {j : Option P}

section
variable {A B : G}

def go (j) (x : (X.site j).pt A) : (U.site j).pt A := (s.forward j).map x
def back (j) (x : (U.site j).pt A) : (X.site j).pt A := (s.backward j).map x


@[simp] lemma go_inj (x y : (X.site j).pt A) :
    s.go j x = s.go j y ↔ x = y := (s.forward j).map_inj ..

@[simp] lemma go_zero (j) (A : G) :
    s.go j (0 : (X.site j).pt A) = 0 := (s.forward j).map_zero _

@[simp] lemma go_act (e : A ≅ B) (x : (X.site j).pt A) :
    s.go j (e ◃ x) = e ◃ s.go j x := (s.forward j).map_act ..

@[simp] lemma go_ten (x : (X.site j).pt A) (y : (X.site j).pt B) :
    s.go j (x ⊗ₛ y) = s.go j x ⊗ₛ s.go j y :=
  ((s.forward j).map_ten ..).trans ((U.site j).act_refl _)

@[simp] lemma centered_go (x : (X.site j).pt A) :
    Centered (s.go j x) ↔ Centered x := (s.forward j).centered_map ..

lemma dist_go (x y : (X.site j).pt A) :
    dist (s.go j x) (s.go j y) = factor * dist x y := (s.forward j).dist_map ..

@[simp] lemma back_inj (x y : (U.site j).pt A) :
    s.back j x = s.back j y ↔ x = y := (s.backward j).map_inj ..

@[simp] lemma back_zero (j) (A : G) :
    s.back j (0 : (U.site j).pt A) = 0 := (s.backward j).map_zero _

@[simp] lemma back_act (e : A ≅ B) (x : (U.site j).pt A) :
    s.back j (e ◃ x) = e ◃ s.back j x := (s.backward j).map_act ..

@[simp] lemma back_ten (x : (U.site j).pt A) (y : (U.site j).pt B) :
    s.back j (x ⊗ₛ y) = s.back j x ⊗ₛ s.back j y :=
  ((s.backward j).map_ten ..).trans ((X.site j).act_refl _)

@[simp] lemma centered_back (x : (U.site j).pt A) :
    Centered (s.back j x) ↔ Centered x := (s.backward j).centered_map ..

lemma dist_back (x y : (U.site j).pt A) :
    dist (s.back j x) (s.back j y) = factor⁻¹ * dist x y := (s.backward j).dist_map ..

@[simp] lemma back_go (x : (X.site j).pt A) :
    s.back j (s.go j x) = x := s.left ..

@[simp] lemma go_back (x : (U.site j).pt A) :
    s.go j (s.back j x) = x :=
  (s.back_inj ..).mp (s.back_go _)

lemma go_R (v : P) (x : X.gen.pt A) :
    s.go (some v) (X.R v x) = U.R v (s.go none x) := s.map_R ..

lemma h_go (x : X.gen.pt A) :
    U.h (s.go none x) = (factor^2).toNNReal • X.h x := s.h_map x

def shrinkSpin (p : Splitter ((X.site j).pt A)) :
    Splitter ((U.site j).pt A) where
  shift t x := s.go j (p.shift t (s.back j x))
  speed := factor * p.speed
  shift_zero _ := by simp
  line x t u := by rw [s.dist_go, p.line, mul_left_comm]
  short x y t := by
    rw [s.dist_go]
    refine (mul_le_mul_of_nonneg_left (p.short ..) factor_pos.le).trans ?_
    rw [s.dist_back, mul_inv_cancel_left₀ factor_pos.ne']

end

variable {A B : Label σ}

@[instance_reducible] def reindex (X : Anchored P G σ) : Assignment G σ where
  F := Label.square σ ⋙ X.F
  count _ := X.count _

lemma reindex_act {V : Raw G} (e : A ≅ B) (x : X.point V (A ⊗ A)) :
    (reindex X).act e x = X.act (e ⊗ᵢ e) x := rfl

lemma reindex_ten {V : Raw G} (x : X.point V (A ⊗ A)) (y : X.point V (B ⊗ B)) :
    (reindex X).ten x y = X.act (shuffle4 ..) (X.ten x y) := by
  exact Device.pull_comp_ten ..

lemma square_coil (X : Anchored P G σ) (j) :
    Device.Coil (X := (reindex X).dev (X.site j)) Set.univ (fun t A => X.c j t (A ⊗ A)) :=
  Device.coil_pull_comp _ _ _ _ (X.coil j).square

set_option backward.isDefEq.respectTransparency false in
def target : Anchored P G σ where
  toHSystem := U
  toAssignment := reindex X
  c j t A := s.go j (X.c j t (A ⊗ A))
  c_zero j A := by rw [X.c_zero, s.go_zero]
  coil j := (square_coil X j).induce (fun _ => s.back j)
    factor⁻¹ (inv_pos.mpr factor_pos) s.dist_back
    (fun _ _ => s.back_act ..)
    (by intros; rw [Assignment.dev_ten, Assignment.ten, s.back_act, s.back_ten]; rfl)
    (fun _ _ _ => s.back_go _)
  ray_c j A t u ht hu := by
    rw [s.dist_go, X.ray_c j _ ht hu, mul_left_comm, Label.rate_tensor,
      ← two_mul, factor, Real.sqrt_mul (by norm_num), inv_mul_cancel_left₀ (by positivity)]
  centered_c j _ ht A := (s.centered_go _).mpr (X.centered_c j ht _)
  h_c ht A := by rw [s.h_go, X.h_c ht, smul_zero]
  R_c v t A := by rw [← s.go_R, X.R_c]
  spin j A := s.shrinkSpin (X.spin j (A ⊗ A))
  spin_zero j A t := by
    change s.go j ((X.spin ..).shift t (s.back j 0)) = _
    rw [s.back_zero, X.spin_zero]

def join (x y : X.st j A) : s.target.st j A := s.go j (X.ten x y)

lemma join_centered {x y : X.st j A} (hx : Centered x) (hy : Centered y) :
    Centered (s.join x y) :=
  (s.centered_go (X.ten x y)).mpr (hx.as_ten hy)

lemma dist_join {x x' : X.st j A} (hx : Centered x) (hx' : Centered x') (y y' : X.st j A) :
    dist (s.join x y) (s.join x' y')^2 = (dist x x'^2 + dist y y'^2) / 2 := by
  change dist (s.go j (X.ten x y)) (s.go j (X.ten x' y'))^2 = _
  rw [s.dist_go, mul_pow, factor_sq, Assignment.dist_ten, hx.dist_ten hx', inv_mul_eq_div]

lemma join_act (e : A ≅ B) (x y : X.st j A) :
    s.join (X.act e x) (X.act e y) = s.target.act e (s.join x y) := by
  change s.go j (X.ten _ _) = X.act (e ⊗ᵢ e) (s.go j (X.ten x y))
  rw [← Assignment.act_tensor]
  exact s.go_act ..

lemma join_ten (x x' : X.st j A) (y y' : X.st j B) :
    s.join (X.ten x y) (X.ten x' y') = s.target.ten (s.join x x') (s.join y y') := by
  have h : (reindex X).ten (X.ten x x') (X.ten y y') =
      X.ten (X.ten x y) (X.ten x' y') := (reindex_ten ..).trans
        (Device.act_shuffle4 (X := X.dev _) ..)
  exact (congrArg (s.go j) h.symm).trans
    ((s.go_act ..).trans (congrArg (_ ◃ ·) (s.go_ten ..)))

lemma join_R (v : P) (x y : X.st none A) :
    s.join (j := some v) (X.R v x) (X.R v y) = s.target.R v (s.join x y) :=
  (congrArg (s.go _) (Assignment.R_label_ten ..).symm).trans (s.go_R ..)

lemma h_join_self (x : X.st none A) :
    s.target.h (s.join x x) = X.h x := by
  refine (s.h_go (X.ten x x)).trans ?_
  rw [Assignment.h_label_ten, smul_add, ← add_smul, factor_sq]
  have h : (2⁻¹ : ℝ).toNNReal + (2⁻¹ : ℝ).toNNReal = 1 := by
    rw [← Real.toNNReal_add (by norm_num) (by norm_num)]; norm_num
  rw [h, one_smul]

def step : Step X s.target where
  map _ {_} x := s.join x x
  centered hx := s.join_centered hx hx
  dist_map hx hy := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [s.dist_join hx hy]; ring
  map_c j t A := congrArg (s.go j) (X.ten_c j (Set.mem_univ t) A A)
  map_act _ := fun _ => s.join_act ..
  map_ten _ _ := s.join_ten ..
  map_R _ := fun _ => s.join_R ..
  h_le _ := (s.h_join_self _).le

end Shrink

open MeasureTheory

/-- Abstract interface to doubling. -/
structure Doubler (X Y : Anchored P G σ) extends Step X Y where
  combine {A : Label σ} : X.st none A → X.st none A → Y.st none A
  combine_self {A : Label σ} (x : X.st none A) : combine x x = map none x
  center {A : Label σ} {x y : X.st none A} :
    Centered x → Centered y → Centered (combine x y)
  square {A : Label σ} {x x' y y' : X.st none A} :
    Centered x → Centered x' → dist (combine x y) (combine x' y')^2 =
      (dist x x'^2 + dist y y'^2) / 2
  char_rule {A : Label σ} (x : X.st none A) (t : ℝ) :
    charFun (disp 0 (map none x)) t = charFun (disp 0 x) (factor*t)^2
  swap {A B : Label σ} (z : ∀ j, X.st j A) (w : ∀ j, X.st j B)
      (x : X.st none (A ⊗ B)) (t : Finset P) :
    Y.optimum t (fun j => map j (X.ten (z j) (w j))) = map none x →
    X.act (flipSnd A B) (X.ten x x) = X.ten x x

/-- Invariance passes to optimizer. -/
lemma optimum_fixed {X : Anchored P G σ} {A : Label σ}
    (e : X.F.obj A ≅ X.F.obj A) (t : Finset P) {z : ∀ j, X.st j A}
    (hz : ∀ j, e ◃ z j = z j) :
    e ◃ X.optimum t z = X.optimum t z := by
  have h : X.optimum t (fun j => e ◃ z j) = e ◃ X.optimum t z :=
    X.prox_expense_act ..
  rw [funext hz] at h
  exact h.symm

section
variable {V : Raw G} {A B : G}

lemma tensorFactor (V : Raw G) [V.Factor] (A B : G) :
    IsTensorFactor (fun x : V.pt A => fun y : V.pt B => x ⊗ₛ y) where
  massX := V.mass_eq _
  massY := V.mass_eq _
  mono := Raw.ten_mono
  shiftL := V.shift_ten
  shiftR t x y := Raw.ten_shift ..
  dist_sq x y x' y' := by rw [dist_ten_sq, Raw.Factor.eq]; ring

lemma disp_act (e : A ≅ B) (x y : V.pt A) :
    disp (e ◃ x) (e ◃ y) = disp x y :=
  disp_eq_of_gap fun t => by simp [← V.act_shift, gap, ← V.act_sup]

lemma disp_emb {H : Rig} {W : Raw H} {F : G ⥤ H} [F.Additive] [F.Braided] {c : ℝ}
    (i : V.Embedding W F c) (x y : V.pt A) :
    disp (i.map x) (i.map y) = (disp x y).map (fun u => c*u) :=
  disp_covariant i.pos fun t => by
    rw [← i.map_shift, gap, gap, ← i.map_sup, i.vol_map, i.vol_map, mul_sub]

end

namespace Shrink

variable {X : Anchored P G σ} {U : HSystem P G} (s : Shrink X U)
variable {A B : Label σ} {j : Option P}

lemma char_go (x y : X.st none A) (t : ℝ) :
    charFun (disp (s.go none (X.ten x x)) (s.go none (X.ten y y))) t =
      charFun (disp x y) (factor*t)^2 := by
  have e : disp (s.go none (X.ten x x)) (s.go none (X.ten y y)) =
      (disp (X.ten x x) (X.ten y y)).map (factor * ·) :=
    disp_emb (s.forward none) ..
  rw [e, charFun_map_mul, Assignment.ten, Assignment.ten, disp_act,
    (tensorFactor X.gen _ _).convolution, charFun_conv, sq]

lemma fixes (z : X.st j A) (w : X.st j B) :
    X.F.mapIso (flipSnd A B) ◃ s.go j (X.ten (X.ten z w) (X.ten z w)) =
      s.go j (X.ten (X.ten z w) (X.ten z w)) :=
  (s.go_act ..).symm.trans (congrArg (s.go j)
    (Device.act_flipSnd (X := X.dev _) ..))

def doubler : Doubler X s.target where
  toStep := s.step
  combine := s.join
  combine_self _ := rfl
  center := s.join_centered
  square hx hy := s.dist_join hx hy ..
  char_rule x t := by
    have h := s.char_go 0 x t
    rw [Assignment.ten_zero_zero, s.go_zero] at h
    exact h
  swap {A B} z w x t h := by
    apply (s.go_inj ..).mp
    rw [Assignment.act, s.go_act]
    have k := optimum_fixed (X := s.target) (A := A ⊗ B)
      (z := fun j => s.step.map j (X.ten (z j) (w j)))
      (X.F.mapIso (flipSnd A B)) t (fun _ => s.fixes ..)
    rw [h] at k
    exact k

end Shrink
end Sat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
