module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Grove
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Arena
import OAI.NumberTheory.Langlands.Tensor.Branching.Grid
import Mathlib.Tactic.FinCases

/-! Embedding a momentum page, key consistency. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Classical

variable {ι : Type}

namespace Optic

def sign (b : Bool) : ℝ := if b then 1 else -1

def raw (a : Fin 3) (t : ℝ) : Branching.Page :=
  ⟨decide (a = 2), if a = 1 then -t else t⟩

def sprout (a : Fin 3) (t : ℝ) : Branching.Page :=
  if t = 0 then 0 else raw a t

@[simp] theorem sprout_zero (a) : sprout a 0 = 0 := ite_eq_left rfl

private theorem raw_sprout (a) (t) (x) : dist (sprout a t) x = dist (raw a t) x := by
  unfold sprout
  split
  · subst t
    rw [Branching.Page.dist_eq,Branching.Page.dist_eq]
    have : (0:Branching.Page).coord = 0 := rfl
    simp [raw,this]
  · rfl

private theorem sprout_dist (a b) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (sprout a s) (sprout b t) = if a = b then |s-t| else s+t := by
  rw [raw_sprout,dist_comm,raw_sprout,dist_comm,Branching.Page.dist_eq]
  fin_cases a <;> fin_cases b <;>
    simp +decide [raw,abs_of_nonneg hs,abs_of_nonneg ht,abs_of_nonneg (add_nonneg hs ht)]
  · rw [show -s-t = -(s+t) by ring,abs_neg,abs_of_nonneg (add_nonneg hs ht)]
  · rw [show -s+t = -(s-t) by ring,abs_neg]

variable (p : Page ι)

def leg (i : ι) (s : ℝ) :=
  if 0 ≤ s then sprout (p.ray i true) s else sprout (p.ray i false) (-s)

@[simp] theorem leg_zero (i) : leg p i 0 = 0 := by simp [leg]

theorem leg_sign (i) {s} (hs : 0 ≤ s) (b) :
    leg p i (s * sign b) = sprout (p.ray i b) s := by
  rcases hs.eq_or_lt with rfl|lt
  · simp
  cases b
  · simp [sign, leg, not_le.mpr lt]
  · simp [sign, leg, hs]

private theorem signed (x : ℝ) : ∃ t, 0 ≤ t ∧ ∃ b, x = t * sign b :=
  (le_total 0 x).elim (fun h => ⟨x,h,true,by simp [sign]⟩)
    (fun h => ⟨-x,neg_nonneg.mpr h,false,by simp [sign]⟩)

theorem leg_dist (i x y) : dist (leg p i x) (leg p i y) = dist x y := by
  obtain ⟨s,hs,a,rfl⟩ := signed x
  obtain ⟨t,ht,b,rfl⟩ := signed y
  rw [leg_sign p i hs, leg_sign p i ht, sprout_dist _ _ hs ht,Real.dist_eq]
  simp only [(p.distinct i).eq_iff]
  cases a <;> cases b <;> simp [sign,abs_of_nonneg (add_nonneg hs ht)]
  · rw [show -s+t = -(s-t) by ring,abs_neg]
  · rw [show -s-t = -(s+t) by ring,abs_neg,abs_of_nonneg (add_nonneg hs ht)]

def patch (x : Mom ι) : Grove ι :=
  WithLp.toLp 2 (rad x, WithLp.toLp 2 fun i => leg p i (x (some i)))

theorem patch_dist [Fintype ι] (x y) : dist (patch p x) (patch p y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [Branching.box_sq, Branching.Grid.dist_sq, PiLp.dist_sq_eq_of_L2, Fintype.sum_option]
  simp [patch,rad,leg_dist]

def ray (s : ℝ) : Mom ι := PiLp.single 2 none s

def axis (d : Dir ι) : Mom ι := ray (sign d.plus) +
  match d.axis with
  | .vert => 0
  | .side i pos => PiLp.single 2 (some i) (sign (pos ^^ d.plus))

theorem patch_ray (s) : patch p (ray s) = radial s := by
  unfold patch radial
  simp [rad,ray]

theorem patch_zero : patch p 0 = radial 0 := by simp [patch,radial,rad]

def tip (k : Key ι) (s : ℝ) (i : ι) : Branching.Page :=
  match k.ray with
  | none => 0
  | some (j,a) => if i = j then sprout a s else 0

def edge (s : ℝ) (k : Key ι) : Grove ι :=
  WithLp.toLp 2 (1 + s * sign k.up, WithLp.toLp 2 (tip k s))

theorem axis_rad (d : Dir ι) : axis d none = sign d.plus := by
  unfold axis
  cases d.axis <;> simp [ray]

theorem patch_edge {s} (hs : 0 ≤ s) (d) :
    patch p (ray 1 + s • axis d) = edge s (d.key p) := by
  unfold patch edge
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (congrArg (WithLp.toLp 2) (funext fun i => ?_)))
  · simp [rad,axis_rad,ray,Dir.key]
  · rcases d with ⟨(_|⟨j,pos⟩),plus⟩
    · simp [axis,ray,Dir.key,tip]
    · rcases eq_or_ne i j with rfl|h
      · simp [axis,ray,Dir.key,tip,leg_sign _ _ hs]
      · simp [axis,ray,Dir.key,tip,h]

variable [Fintype ι]
open scoped RealInnerProductSpace

private theorem single (j) (s : ℝ) (x : Mom ι) :
    ⟪PiLp.single 2 j s,x⟫ = s * x j :=
  (EuclideanSpace.inner_single_left j s x).trans (by simp)

theorem inner_ray (s) (x : Mom ι) : ⟪ray s,x⟫ = s * rad x := by
  exact single _ _ _

theorem inner_axis (d : Dir ι) (x) : ⟪axis d,x⟫ = d.val x := by
  rcases d with ⟨(_|⟨i,(_|_)⟩),(_|_)⟩ <;>
    simp [axis,sign,inner_add_left,inner_ray,single,Dir.val, Axis.val] <;> ring

end Optic

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
