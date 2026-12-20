module
public import OAI.NumberTheory.EllipticRank.FQ.Carrier

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
set_option synthInstance.maxSize 4096

namespace Input
open Classical

/-- Rebox dynamically. -/
def want (A : Type) [Zero A] {B : Type} (x : B) : A :=
  if h : B = A then cast h x else 0

@[simp] theorem want_self (A : Type) [Zero A] (x : A) : want A x = x := by simp [want]

variable (z : Input) {I : NSA.Obj.{0}}

/-- Projections. -/
@[internal] def eval (w : I → z.Reg) (i : I) : z.Map (z.many w) (w i) :=
  ★[W := z.skeleton w, g := z.g](
    want _ (LinearMap.proj (R := g.𝕜) (φ := fun j => (W j).Sig) i))

@[internal] def single (w : I → z.Reg) (i : I) : z.Map (w i) (z.many w) :=
  ★[W := z.skeleton w, g := z.g](want _ (LinearMap.single g.𝕜 (fun j => (W j).Sig) i))

@[internal] def tuple {a : z.Reg} {w : I → z.Reg} (f : ∀ i, z.Map a (w i)) :
    z.Map a (z.many w) :=
  ★[W := z.skeleton w, a := a.val, F := opack fun i => ibox (f i)](
    want _ (LinearMap.pi (fun i => want (a.Hom (W i)) (F i).val)))

@[internal] def diag (I : NSA.Obj.{0}) (a : z.Reg) : z.Map a (z.many fun _ : I => a) :=
  ★[a := a.val](want _ (LinearMap.pi (fun _ : I => (LinearMap.id : a.Hom a))))

@[internal] def subtotal (a : z.Reg) (p : IPred I) :
    z.Map (z.many fun _ : I => a) a :=
  ★[a := a.val,g := z.g](want _ (∑ᶠ i, if p i then
    LinearMap.proj (R := g.𝕜) (φ := fun _ : I => a.Sig) i else 0))

@[legal] theorem legal_eval : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @eval z I) := by legal
@[legal] theorem legal_single : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @single z I) := by legal
@[legal] theorem legal_tuple : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @tuple z I) := by legal
@[legal] theorem legal_diag : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => z.diag I) := by legal
@[legal] theorem legal_subtotal : Legal (fun (I : NSA.Obj.{0}) [z.G.Small I] => @subtotal z I) := by legal

abbrev knobs : HX.Knobs where
  Wire := z.Reg
  Arr a b := z.Map a b
  ar := z.G.Small
  prodCore := z.pair
  idCore _ := ★(LinearMap.id)
  compCore g f := ★(g.comp f)
  pairCore {A B D} f g :=
    (★(f.prod g) : z.Map D ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  fstCore A B :=
    (★(LinearMap.fst _ _ _) : z.Map ⟨z.pairShape A.val B.val, (z.pair A B).property⟩ A)
  sndCore A B :=
    (★(LinearMap.snd _ _ _) : z.Map ⟨z.pairShape A.val B.val, (z.pair A B).property⟩ B)
  inlCore A B :=
    (★(LinearMap.inl _ _ _) : z.Map A ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  inrCore A B :=
    (★(LinearMap.inr _ _ _) : z.Map B ⟨z.pairShape A.val B.val, (z.pair A B).property⟩)
  piCore := z.many
  tupleCore := z.tuple
  evalCore := z.eval
  diagCore := z.diag
  singleCore := z.single
  subtotalCore := z.subtotal
