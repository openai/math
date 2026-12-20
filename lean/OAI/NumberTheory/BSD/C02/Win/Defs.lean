module

public import OAI.NumberTheory.HeckeWeil.G.Stage

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

universe u v

namespace OAI.NumberTheory.BSD.C02
namespace Win

/-! Matrix conventions -/

/-- Apply matrix to tuple of vectors. Rows are indexed by the output slots. -/
def act (V : Type u) [AddCommGroup V] [Module ℚ V] {ι κ : Type*} [Fintype κ]
    (M : Matrix ι κ ℚ) : (κ → V) →ₗ[ℚ] ι → V where
  toFun x i := ∑ j, M i j • x j
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [Finset.smul_sum, smul_comm _ c]

/-- Matrix of a slot mix. -/
def mat (I : Slots) (g : I.GLQ) : Matrix I I ℚ := by
  classical
  exact LinearMap.toMatrix' g.toLinearMap

/-- Outer mix, on each column separately. -/
def outer (I J : Slots) (g : I.GLQ) : (I.prod J).GLQ where
  toFun x p := g (fun i => x (i,p.2)) p.1
  invFun x p := g.symm (fun i => x (i,p.2)) p.1
  map_add' x y := by
    funext p
    exact congrFun (g.map_add (fun i => x (i,p.2)) (fun i => y (i,p.2))) p.1
  map_smul' c x := by
    funext p
    exact congrFun (g.map_smul c (fun i => x (i,p.2))) p.1
  left_inv x := by funext p; exact congrFun (g.left_inv (fun i => x (i,p.2))) p.1
  right_inv x := by funext p; exact congrFun (g.right_inv (fun i => x (i,p.2))) p.1

/-! The independent algebraic interface -/

/-- One window across all slot shapes. -/
structure Box where
  L : Slots → Type u
  [lat : ∀ I, Lattice (L I)]
  [bounds : ∀ I, BoundedOrder (L I)]
  mix (I : Slots) : I.GLQ → L I → L I
  perm (I J : Slots) : (I ≃ J) → L I → L J
  block (I J : Slots) : (I → L J) → L (I.prod J)

attribute [instance] Box.lat Box.bounds

instance : CoeFun Box (fun _ => Slots → Type u) := ⟨Box.L⟩

namespace Box

/-- Morphisms of boxes. -/
structure Hom (B : Box) (C : Box) where
  app : ∀ I, B I → C I
  map_bot I : app I ⊥ = ⊥
  map_top I : app I ⊤ = ⊤
  map_inf I x y : app I (x ⊓ y) = app I x ⊓ app I y
  map_sup I x y : app I (x ⊔ y) = app I x ⊔ app I y
  map_mix I g x : app I (B.mix I g x) = C.mix I g (app I x)
  map_perm I J e x : app J (B.perm I J e x) = C.perm I J e (app I x)
  map_block I J x : app _ (B.block I J x) = C.block I J (fun i => app J (x i))

instance {B : Box} {C : Box} : CoeFun (Hom B C) (fun _ => ∀ I, B I → C I) := ⟨Hom.app⟩

/-- The box of ordinary subspaces of powers. -/
abbrev subspaces (V : Type u) [AddCommGroup V] [Module ℚ V] : Box where
  L I := Submodule ℚ (I → V)
  mix I g x := x.map (act V (mat I g))
  perm _ _ e x := x.map (LinearEquiv.piCongrLeft' ℚ (fun _ => V) e).toLinearMap
  block I J x := (Submodule.pi Set.univ x).comap (LinearEquiv.curry ℚ V I J).toLinearMap

/-- A faithful linear representation. -/
structure Rep (B : Box) where
  V : Type 1
  [add : AddCommGroup V]
  [moduleQ : Module ℚ V]
  enc : Hom B (subspaces V)
  inj (I) : Function.Injective (enc I)

attribute [instance] Rep.add Rep.moduleQ

/-- Embed on an axis. -/
def axis (B : Box) (I J : Slots) (i : I) (x : B J) : B (I.prod J) :=
  B.block I J (I.only i x ⊥)

/-- Interval on each axis is covered. -/
def AxisFull (B : Box) : Prop :=
  ∀ (I J : Slots) (i : I) (z : B (I.prod J)), z ≤ B.axis I J i ⊤ →
    ∃ x, B.axis I J i x = z

structure Linear (B : Box) : Prop where
  rep : Nonempty (Rep B)
  full : B.AxisFull

end Box

/-! Web windows -/

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A : F}

/-- Fuse outer and inner slot coordinates. -/
def fuse (I J : Slots) (A : F) :
    F.copy I ▣ F.copy J ▣ A ⟶ᵍ F.copy (I.prod J) ▣ A :=
  (F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.fuse I J ⊠ᵍ F.id A

/-- Constant stack. -/
def diag (I : Slots) (x : W A) : W (F.copy I ▣ A) :=
  stack I (fun _ => x)

lemma diag_fuse (I J : Slots) (x : W A) :
    fuse I J A ▷ᵍ diag I (diag J x) = diag (I.prod J) x :=
  Blocks.fuse_stack _ _ (fun _ _ => x)

private lemma monoStack (I : Slots) : Monotone (stack I (W:=W) (A:=A)) := by
  intro x y h
  rw [← inf_eq_left, ← Blocks.stack_inf]
  exact congrArg _ (funext fun i => inf_eq_left.mpr (h i))

lemma diag_mono (I : Slots) : Monotone (diag I (W:=W) (A:=A)) :=
  fun _ _ h => monoStack I (fun _ => h)

lemma bounds_mix (I : Slots) (g : I.GLQ) (x y : W A)
    (z : Set.Icc (diag I x) (diag I y)) :
    mix I g z.val ∈ Set.Icc (diag I x) (diag I y) := by
  have h : Monotone (mix I g (W:=W) (A:=A)) := by
    intro x y h
    rw [← inf_eq_left, ← Blocks.mix_inf, inf_eq_left.mpr h]
  exact ⟨(Blocks.mix_const _ _ _).symm.trans_le (h z.2.1),
    (h z.2.2).trans_eq (Blocks.mix_const ..)⟩

lemma bounds_perm (I J : Slots) (e : I ≃ J) (x y : W A)
    (z : Set.Icc (diag I x) (diag I y)) :
    (F.perm I J e ⊠ᵍ F.id A) ▷ᵍ z.val ∈ Set.Icc (diag J x) (diag J y) := by
  have h := (W.ord (F.perm I J e ⊠ᵍ F.id A)).monotone
  exact ⟨(Blocks.perm_stack _ _ _ (fun _ => x)).symm.trans_le (h z.2.1),
    (h z.2.2).trans_eq (Blocks.perm_stack _ _ _ (fun _ => y))⟩

lemma bounds_block (I J : Slots) (x y : W A)
    (z : I → Set.Icc (diag J x) (diag J y)) :
    fuse I J A ▷ᵍ stack I (fun i => (z i).val)
      ∈ Set.Icc (diag (I.prod J) x) (diag (I.prod J) y) := by
  rw [← diag_fuse, ← diag_fuse I J y]
  have h := (W.ord (fuse I J A)).monotone
  exact ⟨h (monoStack I (fun i => (z i).2.1)),
    h (monoStack I (fun i => (z i).2.2))⟩

@[implicit_reducible] def box {x y : W A} (h : x ≤ y) : Box where
  L I := Set.Icc (diag I x) (diag I y)
  bounds I :=
    letI : Fact (diag I x ≤ diag I y) := ⟨diag_mono I h⟩
    inferInstance
  mix I g z := ⟨_, bounds_mix I g x y z⟩
  perm I J e z := ⟨_, bounds_perm I J e x y z⟩
  block I J z := ⟨_, bounds_block I J x y z⟩

end Win
open Win

/-- Window conditions on a web.
The `axis` property also implies `Box.AxisFull` on each window. -/
class Windows {F : Frame} [Copies F] (W : Web F) [Lat W] [Blocks W] : Prop where
  axis {A : F} (I : Slots) (i : I) {x y : W A}
      {z : W (F.copy I ▣ A)} :
    diag I x ≤ z → z ≤ stack I (I.only i y x) →
      ∃ a, stack I (I.only i a x) = z
  rep {A : F} {x y : W A} (h : x ≤ y) : Nonempty (Box.Rep (box h))
  mix_fuse {A : F} (I J : Slots) (g : I.GLQ) (x : W (F.copy I ▣ F.copy J ▣ A)) :
    fuse I J A ▷ᵍ mix I g x = mix (I.prod J) (outer I J g) (fuse I J A ▷ᵍ x)

/-- Window conditions on all webs in a bare stage. -/
class Windowed {P : Type} {ν : P → ℝ} (S : Bare ν) : Prop where
  generic : Windows S.X
  loc (p : P) : Windows (S.Y p)

attribute [instance] Windowed.generic Windowed.loc

end OAI.NumberTheory.BSD.C02
