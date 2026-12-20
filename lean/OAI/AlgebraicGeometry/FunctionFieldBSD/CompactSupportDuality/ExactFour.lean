module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportDuality.Kernel
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketComp

/-! # Four-term exact sequences -/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.AbSh

variable {S : Site} {A : AbSh S} {B : AbSh S} {C : AbSh S} {D : AbSh S}

def Hom.kernelLift (f : A.Hom B) (g : B.Hom C) (h : g.comp f = 0) :
    A.Hom g.kernel :=
  f.liftSub _ (fun x a => congrArg (fun k : A.Hom C => k.app x a) h)

structure ExactFour (f : A.Hom B) (g : B.Hom C) (h : C.Hom D) : Prop where
  inj (x) : Injective (f.app x)
  exact₁ (x) : Exact (f.app x) (g.app x)
  exact₂ (x) : Exact (g.app x) (h.app x)
  surj (x) : Surjective (h.app x)

namespace ExactFour

variable {f : A.Hom B} {g : B.Hom C} {h : C.Hom D}
    (e : ExactFour f g h)
include e

lemma comp₂ : h.comp g = 0 :=
  Hom.app_injective (funext fun x => AddMonoidHom.ext fun a =>
    (e.exact₂ x).apply_apply_eq_zero a)

def lift : B.Hom h.kernel := g.kernelLift h e.comp₂


lemma fst : ShortExact f e.lift where
  inj := e.inj
  exact x b := Iff.trans ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩ (e.exact₁ x b)
  surj x c := by
    obtain ⟨b,hb⟩ := (e.exact₂ x c.val).mp c.property
    exact ⟨b,Subtype.ext hb⟩

lemma snd : ShortExact h.kernelι h :=
  h.shortExact_kernelι e.surj

end ExactFour

end OAI.NumberTheory.Transcendence.AbSh

open OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket

variable {S : Site} {T : Bool → Site}
    {A : Pocket S T} {B : Pocket S T} {C : Pocket S T} {D : Pocket S T}

def Hom.kernelLift (f : A.Hom B) (g : B.Hom C)
    (h : g.U.comp f.U = 0) (k : ∀ v, (g.L v).comp (f.L v) = 0) :
    A.Hom g.kernel where
  U := f.U.kernelLift g.U h
  L v := (f.L v).kernelLift _ (k v)
  res v := by
    apply AbSh.Arrow.cancel_postHom (g.kernelι.L v)
      (g.L v).kernelι_injective
    rw [← AbSh.Arrow.comp_assoc, ← g.kernelι.res v,
      AbSh.Arrow.comp_assoc, ← AbSh.Arrow.comp_assoc _ _ (A.res v)]
    rw [← AbSh.Hom.comp_arrow, ← AbSh.Hom.comp_arrow]
    exact f.res v


structure ExactFour (f : A.Hom B) (g : B.Hom C) (h : C.Hom D) : Prop where
  U : AbSh.ExactFour f.U g.U h.U
  L (v) : AbSh.ExactFour (f.L v) (g.L v) (h.L v)

namespace ExactFour

variable {f : A.Hom B} {g : B.Hom C} {h : C.Hom D}
    (e : ExactFour f g h)
include e

def lift : B.Hom h.kernel :=
  g.kernelLift h e.U.comp₂ (fun v => (e.L v).comp₂)

lemma ι_lift : h.kernelι.comp e.lift = g := rfl

lemma fst : ShortExact f e.lift :=
  ⟨e.U.fst,fun v => (e.L v).fst⟩

lemma snd : ShortExact h.kernelι h :=
  ⟨e.U.snd,fun v => (e.L v).snd⟩

end ExactFour


namespace Hom

lemma kernel_pre {A B C D : AbSh S}
    {f : A.Hom B} {g : C.Hom D} {u : A.Hom C} {v : B.Hom D}
    (h : g.comp u = v.comp f) : g.comp (u.comp f.kernelι) = 0 := by
  rw [← AbSh.Hom.comp_assoc, h, AbSh.Hom.comp_assoc, f.comp_kernelι]
  ext; simp

variable (f : A.Hom B) (g : C.Hom D) (u : A.Hom C) (v : B.Hom D)

def kernelMap (h : g.comp u = v.comp f) : f.kernel.Hom g.kernel :=
  (u.comp f.kernelι).kernelLift g (kernel_pre (congrArg U h))
    (fun t => kernel_pre (congrArg (fun i => i.L t) h))

lemma ι_kernelMap (h : g.comp u = v.comp f) :
    g.kernelι.comp (f.kernelMap g u v h) = u.comp f.kernelι := rfl

private lemma ker_ext {A B C : AbSh S}
    (f : A.Hom B) {u v : C.Hom f.kernel}
    (h : f.kernelι.comp u = f.kernelι.comp v) : u = v :=
  AbSh.Hom.app_injective (funext fun x => AddMonoidHom.ext fun a =>
    f.kernelι_injective x
      (congrArg (fun i : C.Hom A => i.app x a) h))

lemma kernel_ext {u v : C.Hom f.kernel}
    (h : f.kernelι.comp u = f.kernelι.comp v) : u = v :=
  ext (ker_ext f.U (congrArg U h))
    (fun t => ker_ext _ (congrArg (fun i => i.L t) h))

end Hom

end OAI.AlgebraicGeometry.FunctionFieldBSD.Sel.Pocket
