module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
open Filter Topology

universe v u₀

namespace BSD.Depth


/-- Finite faithful rank on maps. -/
class RankCat (C : Type u₀) [Category.{v} C] [Preadditive C] where
  rk {X Y : C} (f : X ⟶ Y) : ℝ
  rk_nonneg {X Y : C} (f : X ⟶ Y) : 0 ≤ rk f
  rk_eq_zero {X Y : C} (f : X ⟶ Y) : rk f = 0 ↔ f = 0
  rk_add_le {X Y : C} (f g : X ⟶ Y) : rk (f + g) ≤ rk f + rk g
  rk_comp_le_left {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk f
  rk_comp_le_right {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : rk (f ≫ g) ≤ rk g

variable {C : Type u₀} [Category.{v} C] [Preadditive C] [RankCat C]

namespace RankCat

variable {X Y Z : C}

attribute [simp] rk_eq_zero

@[simp] theorem rk_zero : rk (0 : X ⟶ Y) = 0 :=
  (rk_eq_zero _).2 rfl

@[simp] theorem rk_neg (f : X ⟶ Y) : rk (-f) = rk f :=
  le_antisymm (by simpa using rk_comp_le_left f (-(𝟙 Y)))
    (by simpa using rk_comp_le_left (-f) (-(𝟙 Y)))

theorem rk_sub_comm (f g : X ⟶ Y) : rk (f - g) = rk (g - f) := by
  simpa only [neg_sub] using rk_neg (g - f)

instance (priority := 50) : NormedAddCommGroup (X ⟶ Y) where
  norm := rk
  dist f g := rk (f - g)
  dist_self f := by simp
  dist_comm := rk_sub_comm
  dist_triangle f g h := by simpa using rk_add_le (f - g) (g - h)
  eq_of_dist_eq_zero h := sub_eq_zero.mp ((rk_eq_zero _).mp h)
  dist_eq f g := by rw [add_comm, ← sub_eq_add_neg, rk_sub_comm]

instance (priority := 50) : NormedAddCommGroup (End X) :=
  inferInstanceAs (NormedAddCommGroup (X ⟶ X))

theorem norm_eq_rk (f : X ⟶ Y) : ‖f‖ = rk f := rfl

theorem dist_eq_rk (f g : X ⟶ Y) : dist f g = rk (f - g) := rfl

theorem tendsto_iff_rk {I : Type*} {f : I → (X ⟶ Y)} {l : Filter I} {g} :
    Tendsto f l (𝓝 g) ↔ Tendsto (fun i => rk (f i - g)) l (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

theorem continuous_rk : Continuous (rk : (X ⟶ Y) → ℝ) := continuous_norm

theorem rk_sub_comp (f f' : X ⟶ Y) (g g' : Y ⟶ Z) :
    rk (f ≫ g - f' ≫ g') ≤ rk (f - f') + rk (g - g') := by
  have h := rk_add_le ((f - f') ≫ g) (f' ≫ (g - g'))
  refine le_trans ?_ (h.trans (add_le_add (rk_comp_le_left ..) (rk_comp_le_right ..)))
  rw [Preadditive.sub_comp, Preadditive.comp_sub, sub_add_sub_cancel]

theorem continuous_comp :
    Continuous (fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  intro p q
  rw [Prod.dist_eq, NNReal.coe_ofNat, two_mul]
  exact (rk_sub_comp ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

instance (priority := 50) : IsTopCat C where
  isAdd _ _ := inferInstance
  t2 _ _ := inferInstance
  continuous_pre _ := continuous_comp.comp (continuous_const.prodMk continuous_id')
  continuous_post _ := continuous_comp.comp (continuous_id'.prodMk continuous_const)

end RankCat

end BSD.Depth

namespace BSD.TameSys

open Depth Depth.RankCat

variable {C : Type u₀} [Category.{v} C]

/-- All single objects are tame. -/
class AllObj (T : TameSys C) : Prop where
  const_obj {I : Type} (u : I → ℝ) (X : C) : T.GoodObj u (fun _ => X)

/-- All single morphisms are tame. -/
class AllMap (T : TameSys C) : Prop where
  const_map {I : Type} (u : I → ℝ) {X Y : C} (f : X ⟶ Y) : T.GoodMap u (fun _ => f)

variable [Preadditive C]

/-- Closure under a fixed scalar (e.g. rational). -/
class Scalars (T : TameSys C) (R : Type*) [Semiring R] [Linear R C] : Prop where
  smul {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, X i ⟶ Y i}
    (hf : T.GoodMap u f) (r : R) : T.GoodMap u (fun i => r • f i)

namespace GoodMap
export Scalars (smul)
end GoodMap

variable [RankCat C]

class RankComplete (T : TameSys C) : Prop where
  complete {I : Type} {u : I → ℝ} {X Y : I → C} {f : ∀ i, ℕ → (X i ⟶ Y i)}
    (hX : T.GoodObj u X) (hY : T.GoodObj u Y)
    (hf : T.GoodMap (fun p : I × ℕ => |u p.1| + p.2) (fun p => f p.1 p.2))
    (he : ∀ i n, rk (f i (n+1) - f i n) ≤ Real.exp (-(n : ℝ))) :
    ∃ g, T.GoodMap u g ∧ ∀ i, Tendsto (f i) atTop (𝓝 (g i))

end BSD.TameSys

namespace BSD.Depth

/-- Which depth costs are allowed for the *arrows*. Our objects are
in the logarithmic regime throughout. -/
inductive Regime
  | L
  | H
  | G

namespace Regime

def level : Regime → ℕ
  | L => 0
  | H => 1
  | G => 2

instance : LinearOrder Regime := LinearOrder.lift' level (by
  intro a b; cases a <;> cases b <;> simp [level])

@[simp] theorem L_le (r : Regime) : L ≤ r := by cases r <;> decide
@[simp] theorem le_G (r : Regime) : r ≤ G := by cases r <;> decide

end Regime

variable {I : Type}

structure RRegular (u : I → ℝ) (l : I → Label) : Prop extends Regular u l where
  exp_neg_a : Poly u fun i => Real.exp (-(l i).a)
  exp_b : Poly u fun i => Real.exp (l i).b
  poly_K : Poly u fun i => (l i).K

/-- Cost of an entry, for the tameness estimate. For H add negative
part of input depth; for G also add positive part of output depth.
For entries with significant rank this suffices in place of also
paying the missing parts of input/output depth (under polynomial slope
bounds). -/
def Regime.param (r : Regime) (b x y : ℝ) : ℝ :=
  match r with
  | .L => b
  | .H => b + max (-x) 0
  | .G => b + max (-x) 0 + max y 0

abbrev Entry.rparam {S T : I → Shape} (u : I → ℝ) (r : Regime) (e : Entry S T) : ℝ :=
  r.param (e.param u) e.dx e.dy

variable {C : Type u₀} [Category.{v} C]

/-- Joint tameness of depth sequences. -/
structure RTame (T : TameSys C) (u : I → ℝ) (X : I → DSeq C) : Prop where
  format : Format u (fun i => (X i).toShape)
  obj : T.GoodObj
    (fun p : Σ i, (X i).ι => |u p.1| + ell ((X p.1).d p.2))
    (fun p => (X p.1).obj p.2)

/-- On a singleton. -/
abbrev RSeq (T : TameSys C) (X : DSeq C) :=
  RTame T (fun _ : Unit => 0) (fun _ => X)

variable [Preadditive C] [RankCat C]

open RankCat

/-- Rank version of a weight estimate; very negative weight
forces small rank. -/
def Charged (u w : I → ℝ) {X Y : I → C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∃ p : Growth, ∀ i t, 1 ≤ t → Real.exp (-t) < rk (f i) → -w i ≤ p (|u i| + t)

/-- Joint depth estimate. We keep label regularity as a separate
hypothesis; it is needed when composing. In regime L, the (actual,
as opposed to logarithmic) propagation slopes are even allowed
moderate, to match the archimedean theory in later applications. -/
structure RWt (T : TameSys C) (r : Regime) (u : I → ℝ) (l : I → Label)
    {X Y : I → DSeq C} (F : ∀ i, Mat (X i) (Y i)) : Prop where
  source : RTame T u X
  target : RTame T u Y
  entries : T.GoodMap (Entry.rparam u r) (fun e : MEntry X Y => F e.i e.y e.x)
  charge : Charged (Entry.param u) (fun e => (l e.i).phi e.dx e.dy)
    (fun e : MEntry X Y => F e.i e.y e.x)

/-- On a singleton. -/
abbrev RBound (T : TameSys C) (r : Regime) (l : Label) {X Y : DSeq C} (F : Mat X Y) :=
  RWt T r (fun _ : Unit => 0) (fun _ => l) (fun _ => F)

/-- Arrow predicate. -/
def IsRMap (T : TameSys C) (r : Regime) {X Y : DSeq C} (F : Mat X Y) : Prop :=
  ∃ l, RBound T r l F

abbrev rmat (T : TameSys C) (r : Regime) :
    MatSystem C {X : DSeq C // RSeq T X} where
  seq := Subtype.val
  good := IsRMap T r

/-- Arithmetic depth category in regime `r`. -/
abbrev RCat (T : TameSys C) (r : Regime) := (rmat T r).Cat

variable {T : TameSys C} {r : Regime}

abbrev RCat.of (X : DSeq C) (h : RSeq T X) : RCat T r := ⟨X,h⟩

theorem MatSystem.Cat.rseq (X : RCat T r) : RSeq T X.seq := X.out.property

theorem MatSystem.Hom.rbound {X Y : RCat T r} (f : X ⟶ Y) :
    ∃ l, RBound T r l f.mat :=
  f.good

theorem RWt.isRMap {X Y : DSeq C} {F : Mat X Y} {l}
    (h : RBound T r l F) : IsRMap T r F := ⟨_,h⟩

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
