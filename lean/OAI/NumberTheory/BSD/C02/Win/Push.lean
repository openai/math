module
public import OAI.NumberTheory.BSD.C02.Win.Relation
public import OAI.NumberTheory.BSD.C02.Win.Matrix

/-!
# Images and inverse images under rectangular matrices

These are defined by terms in the original operations and slice.
Here we show they compute correctly on every linear box, and respect
compatible relations (the latter with no linearity assumptions).

For a matrix from `I` to `J` we put the source tuple on one axis
and the target tuple on a disjoint axis of a large slot set. We implement
the graph by a shear adding the target to the corresponding coordinates,
and project by lattice operations and slicing.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win.Box

namespace Rect

variable (I J : Slots)

abbrev extra := Slots.two.prod I
abbrev big := (extra J).prod I

def flip : big I J ≃ big J I where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def idx (b : Bool) : extra I := (b, Classical.ofNonempty)

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

abbrev left : (I → V) →ₗ[ℚ] big I J → V :=
  single V (extra J) I (idx J false)

def right : (J → V) →ₗ[ℚ] big I J → V :=
  (LinearEquiv.piCongrLeft' ℚ (fun _ => V) (flip J I)).toLinearMap.comp
    (single V (extra I) J (idx I true))

def readL : (big I J → V) →ₗ[ℚ] I → V where
  toFun z i := z (idx J false, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {V}

lemma right_apply (y : J → V) (p) :
    right I J V y p = single V (extra I) J (idx I true) y (flip I J p) := rfl

lemma right_injective : Function.Injective (right I J V) := by
  intro x y e
  apply single_injective V (extra I) J (idx I true)
  funext p
  exact congrFun e (flip J I p)

lemma readL_left (x : I → V) :
    readL I J V (left I J V x) = x := by
  funext i
  simp [left, single, readL, Slots.only]

lemma readL_right (y : J → V) :
    readL I J V (right I J V y) = 0 := by
  funext i
  change right I J V y _ = 0
  rw [right_apply, single_apply]
  simp [idx, flip, Slots.only]

lemma separate {x x' : I → V} {y y' : J → V}
    (e : left I J V x + right I J V y = left I J V x' + right I J V y') :
    x = x' ∧ y = y' := by
  have h := congrArg (readL I J V) e
  rw [map_add, map_add, readL_left, readL_left, readL_right, readL_right, add_zero, add_zero] at h
  subst x'
  exact ⟨rfl, right_injective I J (add_left_cancel e)⟩

variable (M : Matrix J I ℚ)

def delta : (big I J → ℚ) →ₗ[ℚ] big I J → ℚ :=
  (right I J ℚ).comp ((act ℚ M).comp (readL I J ℚ))

lemma delta_delta (z) :
    delta I J M (delta I J M z) = 0 := by
  simp only [delta, LinearMap.comp_apply]
  rw [readL_right, map_zero, map_zero]

def shear : (big I J).GLQ where
  __ := LinearMap.id + delta I J M
  invFun z := z - delta I J M z
  left_inv z := by
    change z + delta I J M z - delta I J M (z + delta I J M z) = z
    rw [map_add, delta_delta, add_zero, add_sub_cancel_right]
  right_inv z := by
    change z - delta I J M z + delta I J M (z - delta I J M z) = z
    rw [map_sub, delta_delta, sub_zero, sub_add_cancel]

lemma map_right (f : V →ₗ[ℚ] ℚ) (y : J → V) (p) :
    f (right I J V y p) = right I J ℚ (fun j => f (y j)) p := by
  rw [right_apply, right_apply, single_apply, single_apply]
  unfold Slots.only
  split
  · rfl
  · exact map_zero f

lemma act_shear (z : big I J → V) :
    act V (mat (big I J) (shear I J M)) z =
      z + right I J V (act V M (readL I J V z)) := by
  funext p
  apply dual_ext
  intro f
  rw [act_mat_dual, Pi.add_apply, map_add, map_right]
  simp_rw [act_map]
  rfl

lemma act_left (x : I → V) :
    act V (mat (big I J) (shear I J M)) (left I J V x) =
      left I J V x + right I J V (act V M x) := by
  rw [act_shear, readL_left]

end Rect

open Rect

section ops

variable (B : Box) (I J : Slots) (M : Matrix J I ℚ)

/-- Image under a rational matrix. -/
def push (x : B I) : B J :=
  let a := B.axis (extra J) I (idx J false)
  let graph := B.mix (big I J) (Rect.shear I J M) (a x)
  let z := graph ⊔ a ⊤
  B.slice (extra I) J (idx I true)
    (B.perm (big I J) (big J I) (Rect.flip I J) z)

/-- Inverse image under a rational matrix. -/
def pull (y : B J) : B I :=
  let b := B.axis (extra I) J (idx I true) y
  let z := B.axis (extra J) I (idx J false) ⊤ ⊔
    B.perm (big J I) (big I J) (Rect.flip J I) b
  B.slice (extra J) I (idx J false)
    (B.mix (big I J) (Rect.shear I J M).symm z)

section concrete

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

lemma pull_subspaces (y : Submodule ℚ (J → V)) :
    (subspaces V).pull I J M y = y.comap (act V M) := by
  apply Submodule.ext
  intro x
  simp only [pull]
  rw [slice_subspaces, Submodule.mem_comap, mem_mix, LinearEquiv.symm_symm, act_left,
    Submodule.mem_sup, axis_subspaces, axis_subspaces, Submodule.mem_comap]
  constructor
  · rintro ⟨_, ⟨s, _, rfl⟩, _, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, e⟩
    have : t = act V M x := (separate I J (x := s) (y := t) e).2
    exact this ▸ ht
  · intro h
    exact ⟨_, ⟨x, Submodule.mem_top, rfl⟩, _, ⟨_, ⟨_, h, rfl⟩, rfl⟩, rfl⟩

lemma push_subspaces (x : Submodule ℚ (I → V)) :
    (subspaces V).push I J M x = x.map (act V M) := by
  apply Submodule.ext
  intro y
  unfold push
  dsimp only
  rw [slice_subspaces, Submodule.mem_comap, mem_perm V (big I J) (big J I) (Rect.flip I J),
    Submodule.mem_sup, axis_subspaces,
    axis_subspaces]
  constructor
  · rintro ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, _, rfl⟩, e⟩
    refine ⟨_, hs, (separate I J (x := s + t) (x' := 0) ?_).2⟩
    rw [act_left] at e
    rw [map_zero, zero_add, map_add, add_right_comm]
    exact e
  · rintro ⟨s, hs, rfl⟩
    refine ⟨_, ⟨_, ⟨_, hs, rfl⟩, rfl⟩, _, ⟨-s, Submodule.mem_top, rfl⟩, ?_⟩
    rw [act_left, map_neg, add_right_comm]
    change left I J V s + -(left I J V s) + _ = _
    rw [add_neg_cancel, zero_add]
    rfl

end concrete

end ops

variable {B : Box} {C : Box}

namespace Rel

variable (ρ : Rel B C) (I J : Slots) (M : Matrix J I ℚ)

lemma push {x u} (h : ρ.r x u) :
    ρ.r (B.push I J M x) (C.push I J M u) :=
  ρ.slice _ _ _ (ρ.perm _ _ _ (ρ.sup (ρ.mix _ _ (ρ.axis _ _ _ h)) (ρ.axis _ _ _ (ρ.top I))))

lemma pull {y u} (h : ρ.r y u) :
    ρ.r (B.pull I J M y) (C.pull I J M u) :=
  ρ.slice _ _ _ (ρ.mix _ _ (ρ.sup (ρ.axis _ _ _ (ρ.top I)) (ρ.perm _ _ _ (ρ.axis _ _ _ h))))

end Rel

namespace Hom

variable (f : B.Hom C) (h : B.AxisFull) (k : C.AxisInj)
variable (I J : Slots) (M : Matrix J I ℚ)
include h k

lemma map_push (x : B I) :
    f J (B.push I J M x) = C.push I J M (f I x) :=
  (f.graph h k).push I J M (x := x) rfl

lemma map_pull (y : B J) :
    f I (B.pull I J M y) = C.pull I J M (f J y) :=
  (f.graph h k).pull I J M (y := y) rfl

end Hom

namespace Rep

variable (e : B.Rep) (h : B.AxisFull)
variable (I J : Slots) (M : Matrix J I ℚ)
include h

lemma enc_push (x : B I) :
    e.enc J (B.push I J M x) = Submodule.map (act e.V M) (e.enc I x) := by
  rw [e.enc.map_push h (inj_subspaces e.V), push_subspaces]

lemma enc_pull (y : B J) :
    e.enc I (B.pull I J M y) = Submodule.comap (act e.V M) (e.enc J y) := by
  rw [e.enc.map_pull h (inj_subspaces e.V), pull_subspaces]

end Rep

end OAI.NumberTheory.BSD.C02.Win.Box
