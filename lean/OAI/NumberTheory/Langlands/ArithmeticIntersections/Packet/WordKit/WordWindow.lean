module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
public import OAI.NumberTheory.Langlands.RankPP.Window.Compat

/-!
# Windows on word kits

Observations with common scale, compatible with passive extension.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit

/-- A compatible family of windows. -/
structure Window (K : WordKit) where
  atWord : ∀ X, (K.sys X).Window
  scale : ℝ
  scale_eq : ∀ X, (atWord X).scale = scale
  compat {X Y : Word} (f : X.Ar Y) :
    (atWord X).Compat (atWord Y) (K.cyl f)

variable {K : WordKit}

instance : CoeFun K.Window (fun _ => ∀ X, (K.sys X).Window) :=
  ⟨Window.atWord⟩

attribute [simp] Window.scale_eq

/-- Specialization intersection identity for rectangles formed from two words. -/
def Window.Rect (W : K.Window) : Prop :=
  ∀ {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b),
    let p' := K.cyl (X.inl Y) p
    let q' := K.cyl (X.inr Y) q
    let w := W (X.pair Y)
    w.sp ((K.sys (X.pair Y)).rect p' q') = w.dst.rect (w.sp p') (w.sp q')

def Window.Depth (U V W : K.Window) : Prop :=
  ∀ X, (U X).Depth (V X) (W X)

def Height.Pays (h : K.Height) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (W : ι → K.Window) : Prop :=
  ∀ X, (h X).Pays w fun i => W i X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WordKit
