module

public import OAI.NumberTheory.Langlands.Cloud.ThroughCloud
public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.Wires.Running.RunMap

/-!
# Specialization on through windows

A `Spree` relates two clouds over a neutral functor. At every width it is
an observation (specialization) of cuts, preserving incidence and scaling
length by one positive constant. Also commutes with taking preimage
along down.

`s.Rel d f g` is **graph** specialization; an arbitrary window arrow
might not specialize as an arrow.
Optional compatibilities `Scalar`, `Move`, `Whisk`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac

open Wires

structure Spree (A B : Cloud) (F : AF A.N B.N) where
  scale : ℝ
  pos : 0 < scale
  sp {d : ℝ} {X : A.N} (p : Sb (A.W.eval d X)) : Sb (B.W.eval d (F X))
  sp_bot (d : ℝ) (X : A.N) : sp (⊥ : Sb (A.W.eval d X)) = ⊥
  sp_top (d : ℝ) (X : A.N) : sp (⊤ : Sb (A.W.eval d X)) = ⊤
  inc {d : ℝ} {X Y : A.N} (u : Mor X Y) {p q} (h : ((A.W.eval d).map u).push p ≤ q) :
    ((B.W.eval d).map (F.map u)).push (sp p) ≤ sp q
  len_sp {d : ℝ} {X : A.N} (p : Sb (A.W.eval d X)) :
    (len B.C).sb (sp p) = scale * (len A.C).sb p
  sp_pull_down {c d : ℝ} {X : A.N} (h : c ≤ d) (p : Sb (A.W.eval c X)) :
    sp ((A.W.down h X).pull p) = (B.W.down h (F X)).pull (sp p)

namespace Spree

attribute [simp] sp_bot sp_top len_sp sp_pull_down

variable {A B : Cloud} {F : AF A.N B.N} (s : A.Spree B F)
variable {X Y : A.N}

/-- `f` specializes as an arrow to `g`. -/
def Rel (d : ℝ) (f : Mor (A.W.eval d X) (A.W.eval d Y))
    (g : Mor (B.W.eval d (F X)) (B.W.eval d (F Y))) : Prop :=
  s.sp ((A.W.eval d).graphSb f) = (F.seq (B.W.eval d)).graphSb g

/-- Specializes as some arrow. -/
def Print (d : ℝ) (f : Mor (A.W.eval d X) (A.W.eval d Y)) : Prop :=
  ∃ g, s.Rel d f g

/-- Specializes and exactly hits its specialized range. -/
def Covers (d : ℝ) (f : Mor (A.W.eval d X) (A.W.eval d Y)) : Prop :=
  ∃ g, s.Rel d f g ∧ g.range = s.sp f.range

def Scalar [A.Central] [B.Central] : Prop :=
  ∀ (d r : ℝ) (X : A.N), s.Rel d (tau r (A.W.eval d X)) (tau r _)

variable [ExtensionKit.{0,0}]

def Move (a : A.S.Move) (b : B.S.Move) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃X : A.N⦄ (p : Sb (A.W.eval d X)),
    s.sp (A.R.moveSb a p) = B.R.moveSb b (s.sp p)

/-- Compatibility with right whiskering by `Z`, over a comparison
(typically natural). -/
def Whisk (Z : A.N) (T : B.N) (mul : ∀ Y, IsoA (F Y ⊗ₒ T) (F (Y ⊗ₒ Z))) : Prop :=
  ∀ ⦃d : ℝ⦄ ⦃X : A.N⦄ (p : Sb (A.W.eval d X)),
    s.sp (A.R.cyl Z p) = ((B.W.eval d).map (mul X).hom).push (B.R.cyl T (s.sp p))

end Spree
end OAI.NumberTheory.Langlands.Cloud
