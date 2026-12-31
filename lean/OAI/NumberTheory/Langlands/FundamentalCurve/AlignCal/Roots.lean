module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import OAI.NumberTheory.Langlands.BiproDefs

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

noncomputable section
open scoped Ac


open Var

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] {σ : Type}

/-- Presentation of an A roster. Keeps each sector separate at the API. -/
structure Roots (S : Stage M N C) (w : Ctx Noise) (X : σ → C) where
  tail : σ → N
  mat : σ → Matching w
  enter : ∀ i, Mor (X i) (S.room w (tail i))

namespace Roots

variable {S : Stage M N C} {w : Ctx Noise} {X : σ → C}

structure Valid (r : Roots S w X) : Prop where
  monic (i : σ) : (r.enter i).Monic
  range (i : σ) : (r.enter i).range = (S.matched (r.mat i)).tensor ⊤

variable [Finite σ]

def roster (r : Roots S w X) : Roster w (bipro r.tail) σ :=
  ⟨r.mat, r.tail, bipro.incl _⟩

def map (r : Roots S w X) : Mor (bipro X) (S.room w (bipro r.tail)) :=
  bipro.desc (fun i => r.enter i ≫ₐ S.move w (bipro.incl _ i))

def Regular (r : Roots S w X) (U : Sb (bipro X)) : Prop :=
  S.Regular w _ (r.map.push U)

def g (r : Roots S w X) (U : Sb (bipro X)) :=
  S.g w _ (r.map.push U)

end Roots
end
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
