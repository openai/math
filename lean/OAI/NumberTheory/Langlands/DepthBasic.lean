module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.Tau

/-!
# Depth structure

Depth images and truncations. These can come from the action of central
scalars. The specialization along a diagonal of Paper 5 motivates the
slightly broader setup: depth images can make sense on an abelian category
without an explicit scalar of each depth.

See also the modules-on-intervals calculus (Paper 1), with `D` here
corresponding to their `D` shifted back. The measure of a depth interval
is in the width units (`ℝ`). As in the central case, we clamp negative
depths to zero.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A formal system of depth subobjects. -/
class Depths (C : Ac) [Abel C] where
  /-- Depth image in the given object. -/
  D (t : ℝ) (X : C) : Sb X
  /-- Largest subobject killed at this depth (its depth image is zero). -/
  K (t : ℝ) (X : C) : Sb X
  D_nonpos {t : ℝ} (ht : t ≤ 0) (X : C) : D t X = ⊤
  D_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (X : C) :
    D (s + t) X = (D t X).incl.push (D s (D t X).obj)
  push_D_le (t : ℝ) {X Y : C} (f : Mor X Y) :
    f.push (D t X) ≤ D t Y
  le_push_D (t : ℝ) {X Y : C} {f : Mor X Y} (hf : f.Epic) :
    D t Y ≤ f.push (D t X)
  le_K_iff (t : ℝ) {X : C} (S : Sb X) :
    S ≤ K t X ↔ D t S.obj = ⊥

variable {C : Ac} [Abel C] {X Y : C}

namespace Depths

variable [Depths C]

/-- Quotient by the depth image. -/
noncomputable abbrev T (t : ℝ) (X : C) : C := (D t X).quot

/-- Assertion that depth `t` kills the object. -/
def Killed (t : ℝ) (X : C) : Prop := D t X = ⊥

end Depths

/-- Compatible central scalars and depth structure: the depth image
and killed part are exactly image and kernel for each central scalar.
Use `Tau.withDepth` when starting with central scalars alone. -/
class TauDepth (C : Ac) [Abel C] extends Tau C, Depths C where
  tau_range (t : ℝ) (X : C) : (tau t X).range = Depths.D t X
  tau_ker (t : ℝ) (X : C) : (tau t X).ker = Depths.K t X

export TauDepth (tau_range tau_ker)

variable [Tau C]

theorem tau_nat_apply (t : ℝ) (f : Mor X Y) (x : El X) :
    f (tau t X x) = tau t Y (f x) := by
  rw [← Mor.seq_apply, tau_nat, Mor.seq_apply]

/-- Transition by central scalars induces depth structure. -/
@[instance_reducible]
def Tau.withDepth (C : Ac) [Abel C] [Tau C] : TauDepth C where
  toTau := inferInstance
  D t X := (tau t X).range
  K t X := (tau t X).ker
  D_nonpos {t} ht X := by
    rw [tau_nonpos ht]
    exact top_unique (fun x _ => ⟨x, Mor.aid_apply x⟩)
  D_add {s t} hs ht X := by
    rw [add_comm, tau_add ht hs]
    apply le_antisymm
    · rintro - ⟨x, rfl⟩
      obtain ⟨z, h⟩ := Sb.mem_iff.mp (Mor.mem_range.mpr ⟨x, show tau t X x = _ from rfl⟩)
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [tau_nat_apply, h, Mor.seq_apply]
    · rintro - ⟨-, ⟨z, rfl⟩, rfl⟩
      obtain ⟨x, h⟩ := (tau t X).range.incl_mem z
      exact ⟨x, by rw [tau_nat_apply, Mor.seq_apply, h]⟩
  push_D_le t {X Y} f := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (tau_nat_apply t f x).symm⟩
  le_push_D t {X Y f} hf := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨_, ⟨x, rfl⟩, tau_nat_apply t f x⟩
  le_K_iff t {X} S := by
    constructor
    · intro h
      apply bot_unique
      rintro _ ⟨x, rfl⟩
      exact Sb.mem_bot.mpr (S.incl_monic (by
        rw [tau_nat_apply, Mor.map_zero]
        exact h (S.incl_mem x)))
    · intro h x hx
      obtain ⟨z, rfl⟩ := Sb.mem_iff.mp hx
      have h' : tau t S.obj z = 0 := h.le (show _ ∈ _ from ⟨z, rfl⟩)
      rw [Mor.mem_ker, ← tau_nat_apply, h', Mor.map_zero]
  tau_range _ _ := rfl
  tau_ker _ _ := rfl

end OAI.NumberTheory.Langlands
