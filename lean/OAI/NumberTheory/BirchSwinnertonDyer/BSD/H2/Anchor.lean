module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MaxDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.GatesBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Splitter

/-!
# Labeling metric systems with anchor lines

* `Assignment` of labels, strongly braided monoidal, to count-one registers of a rig.
* `Assigned` system with such a labeling.
* `Burner`: anchors at given temperatures. `PRE` before recentering. `Anchored`
  after recentering (anchors extend to splitting lines).
* `Bouquet` after saturation: selection of states satisfying swap test
  and the required minimization properties.

Indexing: `j : Option P` index of geometric **site** (`none`=generic).
`B.st j A` space of states at a label (the *whole* space, not just centered
or selected); defeq `(B.site j).pt (B.F.obj A)`.
Notation `◃`, `⊗ₛ` on them is the **ambient** one (iso or product register
in the rig). Relabeling action: `B.act`; tensor into product label: `B.ten`;
shear test: `B.emits`. All defined on states of any Raw geometry, e.g.
the site, inferred from arguments. These operations are also
Device operations, via pullback: `B.dev X` (`X : Raw G`).
Prefer explicit `act`, etc., unless using the device API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig} {σ : Scale}

@[reducible] def System.site (S : System P G) : Option P → Raw G :=
  Option.rec S.gen S.loc

theorem System.site_none (S : System P G) : S.site none = S.gen := rfl
theorem System.site_some (S : System P G) (v) : S.site (some v) = S.loc v := rfl

/-- Also resolves geometry instances for composite systems after unfolding. -/
instance (priority := low) geo_select
    {I : Type} {X : Raw G} {Y : I → Raw G} [X.Geo] [∀ i, (Y i).Geo] (j : Option I) :
    (Option.rec (motive := fun _ => Raw G) X Y j).Geo := by
  cases j with
  | none => exact inferInstanceAs X.Geo
  | some i => exact inferInstanceAs (Y i).Geo

instance System.geo_site (S : System P G) (j : Option P) : (S.site j).Geo := by
  cases j <;> dsimp only [System.site] <;> infer_instance

structure Assignment (G : Rig) (σ : Scale) where
  F : Label σ ⥤ G.Ob
  [braided : F.Braided]
  count (A : Label σ) : cnt (F.obj A) = 1

namespace Assignment
attribute [instance] braided
attribute [simp] count
variable (B : Assignment G σ)

open Functor.Monoidal

/-- All states at a label. -/
abbrev point (X : Raw G) (A : Label σ) := X.pt (B.F.obj A)

def dev (X : Raw G) : Device.{0,0,0} (Label σ) :=
  X.toDevice.pull B.F

variable {X : Raw G} {A C D : Label σ}

/-- Action at labels. -/
def act (e : A ≅ C) (x : B.point X A) : B.point X C := B.F.mapIso e ◃ x

/-- Tensor with target the product label. -/
def ten (x : B.point X A) (y : B.point X C) : B.point X (A ⊗ C) :=
  μIso B.F A C ◃ (x ⊗ₛ y)

/-- Shear emission test. -/
def emits (x : B.point X A) (f : Label.Map A C) (y : B.point X C) : Prop :=
  B.act (Label.S f) (B.ten x y) = B.ten x y

end Assignment

/-- System with assignment. -/
structure Assigned (P : Places) (G : Rig) (σ : Scale) extends HSystem P G, Assignment G σ

namespace Assigned
variable (B : Assigned P G σ)

/-- State at a label. -/
abbrev st (j : Option P) (A : Label σ) := (B.site j).pt (B.F.obj A)

/-- Ambient optimizer at a label, one generic and one per local reference. -/
def optimum (s : Finset P) {A : Label σ} (z : ∀ j, B.st j A) : B.st none A :=
  prox (expense P.weight (B.solar _) B.h s (fun v => z (some v)) (z none))

end Assigned

/-- Data shared by the one-sided anchors of the pre-recentering system
and the full anchors on a recentered system. -/
structure Burner (P : Places) (G : Rig) (σ : Scale) (S : Set ℝ) extends Assigned P G σ where
  c (j : Option P) (t : ℝ) (A : Label σ) : toAssigned.st j A
  c_zero (j A) : c j 0 A = 0
  coil (j) : Device.Coil (X := toAssignment.dev (toSystem.site j)) S (c j)
  ray_c (j A) : Ray (fun t => c j t A) (√A.rate)
  centered_c (j) {t} (ht : t ∈ S) (A) : Centered (c j t A)
  h_c {t} (ht : t ∈ S) (A) : h (c none t A) = 0
  R_c (v t A) : R v (c none t A) = c (some v) t A

/-- One-sided anchor data on a system. -/
abbrev PRE (P : Places) (G : Rig) (σ : Scale) :=
  Burner P G σ (Set.Ici 0)

/-- Full-line anchor data with splitting at every label and every site. -/
structure Anchored (P : Places) (G : Rig) (σ : Scale) extends Burner P G σ Set.univ where
  spin (j : Option P) (A : Label σ) : Splitter (toAssigned.st j A)
  spin_zero (j A t) : (spin j A).shift t 0 = c j t A

/-- Selected states in an anchored extension. -/
structure Bouquet (B : Anchored P G σ) where
  set (j : Option P) (A : Label σ) : Set (B.st j A)
  closed (j A) : IsClosed (set j A)
  centered {j A} {x} : x ∈ set j A → Centered x
  anchor (j t A) : B.c j t A ∈ set j A
  mix {j A} (t) {x y} : x ∈ set j A → y ∈ set j A → mix t x y ∈ set j A
  act {j A C} (e : A ≅ C) {x} : x ∈ set j A → B.act e x ∈ set j C
  ten {j A C} {x y} :
    x ∈ set j A → y ∈ set j C → B.ten x y ∈ set j (A ⊗ C)
  scale {A} (t) {x} : x ∈ set none A → scale t x ∈ set none A
  spec (v) {A} {x} : x ∈ set none A → B.R v x ∈ set (some v) A
  swap {j A C} {x} :
    x ∈ set j (A ⊗ C) →
    B.act (flipSnd A C) (B.ten x x) = B.ten x x →
    ∃ a ∈ set j A, ∃ b ∈ set j C, x = B.ten a b
  opt (s) {A} {z} :
    (∀ j, z j ∈ set j A) → B.optimum s z ∈ set none A
  opt_split (s) {A C} {z w} :
    (∀ j, z j ∈ set j A) → (∀ j, w j ∈ set j C) →
    B.optimum s (fun j => B.ten (z j) (w j)) = B.ten (B.optimum s z) (B.optimum s w)

namespace Assignment
variable (B : Assignment G σ) {X : Raw G} {A C D E : Label σ}
open Functor.Monoidal

theorem dev_act (e : A ≅ C) (x : B.point X A) :
    (B.dev X).act e x = B.act e x := rfl

theorem dev_ten (x : B.point X A) (y : B.point X C) :
    (B.dev X).ten x y = B.ten x y := rfl

theorem emits_iff (x : B.point X A) (f : Label.Map A C) (y : B.point X C) :
    B.emits x f y ↔ Emit (X := B.dev X) x f y := .rfl

@[simp] theorem dist_act (e : A ≅ C) (x y : B.point X A) :
    dist (B.act e x) (B.act e y) = dist x y := Device.dist_act ..

theorem dist_ten (x x' : B.point X A) (y y' : B.point X C) :
    dist (B.ten x y) (B.ten x' y') = dist (x ⊗ₛ y) (x' ⊗ₛ y') := Device.dist_act ..

@[simp] theorem dist_ten_left (x : B.point X A) (y y' : B.point X C) :
    dist (B.ten x y) (B.ten x y') = dist y y' := (B.dev X).dist_ten_left ..

@[simp] theorem dist_ten_right (x x' : B.point X A) (y : B.point X C) :
    dist (B.ten x y) (B.ten x' y) = dist x x' := (B.dev X).dist_ten_right ..

@[simp] theorem act_refl (x : B.point X A) : B.act (Iso.refl _) x = x :=
  (B.dev X).act_refl x

@[simp] theorem act_trans (e : A ≅ C) (f : C ≅ D) (x : B.point X A) :
    B.act (e ≪≫ f) x = B.act f (B.act e x) := (B.dev X).act_trans _ _ x

@[simp] theorem act_symm_act (e : A ≅ C) (x : B.point X A) :
    B.act e.symm (B.act e x) = x := by rw [← act_trans]; simp

@[simp] theorem act_act_symm (e : A ≅ C) (x : B.point X C) :
    B.act e (B.act e.symm x) = x := B.act_symm_act e.symm x

@[simp] theorem act_inj (e : A ≅ C) (x y : B.point X A) :
    B.act e x = B.act e y ↔ x = y := Device.act_inj ..

@[simp] theorem act_tensor (e : A ≅ C) (f : D ≅ E) (x : B.point X A) (y : B.point X D) :
    B.act (e ⊗ᵢ f) (B.ten x y) = B.ten (B.act e x) (B.act f y) :=
  (B.dev X).act_tensor _ _ x y

@[simp] theorem act_assoc (x : B.point X A) (y : B.point X C) (z : B.point X D) :
    B.act (α_ A C D) (B.ten (B.ten x y) z) = B.ten x (B.ten y z) :=
  (B.dev X).act_assoc x y z

@[simp] theorem act_braid (x : B.point X A) (y : B.point X C) :
    B.act (β_ A C) (B.ten x y) = B.ten y x := (B.dev X).act_braid x y

@[simp] theorem act_zero (e : A ≅ C) :
    B.act e (0 : B.point X A) = 0 := X.act_zero _

@[simp] theorem ten_zero_zero (A C : Label σ) :
    B.ten (0 : B.point X A) (0 : B.point X C) = 0 := by simp [ten]

@[fun_prop] theorem continuous_act (e : A ≅ C) : Continuous (B.act (X := X) e) :=
  Device.continuous_act ..

@[fun_prop] theorem continuous_ten (A C : Label σ) :
    Continuous (fun p : B.point X A × B.point X C => B.ten p.1 p.2) := by
  unfold ten; fun_prop

section
variable [X.Geo]

theorem act_mix (e : A ≅ C) (s : ℝ) (x y : B.point X A) :
    B.act e (mix s x y) = mix s (B.act e x) (B.act e y) := Raw.act_mix ..

theorem ten_mix (s : ℝ) (x x' : B.point X A) (y y' : B.point X C) :
    B.ten (mix s x x') (mix s y y') = mix s (B.ten x y) (B.ten x' y') := by
  rw [ten, Raw.ten_mix, Raw.act_mix]; rfl

variable [X.Conical]

theorem act_scale (e : A ≅ C) (s : ℝ) (x : B.point X A) :
    B.act e (scale s x) = scale s (B.act e x) := Raw.act_scale ..

theorem ten_scale (s : ℝ) (x : B.point X A) (y : B.point X C) :
    B.ten (scale s x) (scale s y) = scale s (B.ten x y) := by
  rw [ten, Raw.ten_scale, Raw.act_scale]; rfl

end

variable (S : System P G)

@[simp] theorem R_label_act (v : P) (e : A ≅ C) (x : B.point S.gen A) :
    S.R v (B.act e x) = B.act e (S.R v x) := S.R_act ..

@[simp] theorem R_label_ten (v : P) (x : B.point S.gen A) (y : B.point S.gen C) :
    S.R v (B.ten x y) = B.ten (S.R v x) (S.R v y) := by
  rw [ten, S.R_act, S.R_ten]; rfl

variable (T : HSystem P G)

@[simp] theorem h_label_act (e : A ≅ C) (x : B.point T.gen A) :
    T.h (B.act e x) = T.h x := T.h_act ..

@[simp] theorem h_label_ten (x : B.point T.gen A) (y : B.point T.gen C) :
    T.h (B.ten x y) = T.h x + T.h y := by rw [ten, T.h_act, T.h_ten]

end Assignment

namespace Burner
variable {S : Set ℝ} (B : Burner P G σ S) (j : Option P) {A C : Label σ}

attribute [simp] c_zero R_c

theorem act_c {t : ℝ} (ht : t ∈ S) (e : A ≅ C) :
    B.act e (B.c j t A) = B.c j t C := ((B.coil j).coherent t ht).act e

theorem ten_c {t : ℝ} (ht : t ∈ S) (A C : Label σ) :
    B.ten (B.c j t A) (B.c j t C) = B.c j t (A ⊗ C) :=
  (((B.coil j).coherent t ht).tensor A C).symm

theorem emits_c {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (h : s ≤ t) (f : Label.Map A C) :
    B.emits (B.c j t A) f (B.c j s C) :=
  ((B.coil j).control ht hs h).emit f

theorem norm_c {t : ℝ} (ht : 0 ≤ t) (A : Label σ) :
    dist 0 (B.c j t A) = t * √A.rate := by
  simpa [abs_of_nonneg ht] using B.ray_c j A le_rfl ht

/-- Direction to hotter anchors. -/
def hot (A : Label σ) : Direction (B.st j A) :=
  (B.ray_c j A).dir

@[simp] theorem hot_speed (A : Label σ) : (B.hot j A).speed = √A.rate :=
  (B.ray_c j A).dir_speed

theorem hot_flow {t : ℝ} (ht : 0 ≤ t) (A : Label σ) :
    (B.hot j A).flow 0 t = B.c j t A := by
  simpa [hot] using (B.ray_c j A).dir_flow ht

theorem c_eq_scale {t : ℝ} (ht : 0 ≤ t) (A : Label σ) :
    B.c none t A = scale t (B.c none 1 A) :=
  (B.ray_c none A).eq_scale (B.c_zero ..) ht

end Burner

namespace Anchored
variable (B : Anchored P G σ) (j : Option P) (A : Label σ)

attribute [simp] spin_zero

@[simp] theorem spin_dir :
    (B.spin j A).dir = B.hot j A :=
  Direction.ext _ _ 0 (fun _ ht => by rw [Splitter.dir_flow _ _ ht, spin_zero, B.hot_flow _ ht])

@[simp] theorem spin_speed :
    (B.spin j A).speed = √A.rate := by
  rw [← Splitter.dir_speed, spin_dir, Burner.hot_speed]

theorem hot_eq_spin (x : B.st j A) {t : ℝ} (ht : 0 ≤ t) :
    (B.hot j A).flow x t = (B.spin j A).shift t x := by
  rw [← spin_dir, Splitter.dir_flow _ _ ht]

theorem dist_c (s t : ℝ) :
    dist (B.c j s A) (B.c j t A) = |s-t| * √A.rate := by
  simp only [← spin_zero, Splitter.line, spin_speed]

@[simp] theorem spin_c (s t : ℝ) :
    (B.spin j A).shift s (B.c j t A) = B.c j (s+t) A := by
  rw [← spin_zero, ← Splitter.shift_add, spin_zero]

end Anchored

lemma Bouquet.zero {B : Anchored P G σ} (Q : Bouquet B) (j A) :
    0 ∈ Q.set j A := by simpa using Q.anchor j 0 A

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
