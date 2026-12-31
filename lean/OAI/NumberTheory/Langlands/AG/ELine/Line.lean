module

public import OAI.NumberTheory.Langlands.AG.EQC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.Pow

/-!
# Equivariant lines
-/

@[expose] public section
open CategoryTheory
open scoped TensorProduct

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}

open EQC

/-- Equivariant line -/
structure ELine (G : GD X) where
  sheaf : EQC G
  isLine : sheaf.val.IsLine

namespace ELine

abbrev val (L : ELine G) : QC.Line X := ⟨L.sheaf.val, L.isLine⟩
abbrev bund (L : ELine G) : EQC.Bund G := ⟨L.sheaf,L.isLine.isBundle⟩

@[instance_reducible] def pull (L : ELine H) {f : X ⟶ Y} (u : GD.Map G H f) : ELine G :=
  ⟨(EQC.pull u).obj L.sheaf, L.isLine.pull f⟩

@[instance_reducible] def one (G : GD X) : ELine G :=
  ⟨unit G, QC.unit_isLine X⟩

@[instance_reducible] def mul (L M : ELine G) : ELine G :=
  ⟨L.sheaf.tensor M.sheaf, (L.val.mul M.val).isLine⟩

@[instance_reducible] def dual (L : ELine G) : ELine G :=
  ⟨EQC.dual L.bund, L.val.dual.isLine⟩

variable (L M : ELine H) {f : X ⟶ Y} (u : GD.Map G H f)

lemma pull_one : (one H).pull u = one G := rfl
lemma pull_mul : (L.mul M).pull u = (L.pull u).mul (M.pull u) := rfl
lemma pull_dual : L.dual.pull u = (L.pull u).dual := rfl

structure Raw (G : GD X) where
  val : QC X
  act {A} {x y : X A} {a} (h : G.Edge a x y) : val.obj x →ₗ[A] val.obj y

def raw (M : EQC G) : Raw G := ⟨M.val,fun h => M.act h⟩

def realize (r : Raw G) (hr : ∃ M, raw M = r) : EQC G where
  val := r.val
  act := r.act
  act_bij := by obtain ⟨M,rfl⟩ := hr; exact fun h => M.act_bij h
  act_act := by obtain ⟨M,rfl⟩ := hr; exact fun h => M.act_act h
  map_act := by obtain ⟨M,rfl⟩ := hr; exact fun φ => M.map_act φ

/-- Action recipe: preserves pulls strictly because the action data
is computed purely from the input action linear equivalence. -/
structure Recipe (P : QC.Line.PointOp) where
  act {A : Type} [CommRing A] {M N : ModuleCat.{0} A}
    (f : M ≃ₗ[A] N) : P.obj M →ₗ[A] P.obj N
  valid {k : Type} [CommRing k] {X : Space k} {G : GD X} (L : ELine G) :
    ∃ M : EQC G, raw M = ⟨(P.realize L.val).sheaf, fun h => act (L.sheaf.actEquiv h)⟩

namespace Recipe
variable {P Q : QC.Line.PointOp}

def apply (R : Recipe P) (L : ELine G) : ELine G :=
  ⟨realize _ (R.valid L), (P.realize L.val).isLine⟩

def unit : Recipe .unit where
  act _ := LinearMap.id
  valid _ := ⟨EQC.unit _,rfl⟩

def pos : Recipe .pos where
  act f := f.toLinearMap
  valid L := ⟨L.sheaf,rfl⟩

def neg : Recipe .neg where
  act {A} _ _ _ f := (LinearEquiv.arrowCongr f
    (LinearEquiv.ofBijective (LinearMap.id : A →ₗ[A] A) Function.bijective_id)).toLinearMap
  valid L := ⟨L.dual.sheaf,rfl⟩

def mul (R : Recipe P) (S : Recipe Q) : Recipe (P.mul Q) where
  act f := TensorProduct.map (R.act f) (S.act f)
  valid L := ⟨((R.apply L).mul (S.apply L)).sheaf,rfl⟩

def iter (R : Recipe P) (n : ℕ) : Recipe (P.iter n) :=
  Nat.rec R (fun _ S => S.mul R) n

def power : (n : ℤ) → Recipe (.power n)
  | .ofNat 0 => unit
  | .ofNat (n+1) => pos.iter n
  | .negSucc n => neg.iter n

end Recipe

/-- Integer tensor power. Strictly compatible with both pulls and forgetting. -/
def pow (n : ℤ) : ELine H := (Recipe.power n).apply L

lemma pow_val (n : ℤ) : (L.pow n).val = L.val.pow n := rfl
lemma pull_pow (n : ℤ) : (L.pow n).pull u = (L.pull u).pow n := rfl

@[simp] lemma pow_zero : L.pow 0 = one H := rfl
@[simp] lemma pow_one : L.pow 1 = L := rfl
@[simp] lemma pow_neg_one : L.pow (-1) = L.dual := rfl
lemma pow_succ_succ (n : ℕ) : L.pow (n+2) = (L.pow (n+1)).mul L := rfl
lemma pow_neg_succ_succ (n : ℕ) : L.pow (-(n+2)) = (L.pow (-(n+1))).mul L.dual := rfl

end ELine
end OAI.NumberTheory.Langlands.AG
