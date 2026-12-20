module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Repeat
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

variable {C : Sheet} [C.Linear KB] {V : C.Ob}
  {I Λ : Type} (g : Grid V I Λ)

def Grid.GridEntries (c : V.Col) (f : C.Arr) : Prop :=
  ∀ i j, ∃ a u, c.pr i ⊚ f ⊚ c.inc j = (g.σ a * g.B u).arr

variable [Fintype I]

def Grid.EvalShape (A : Atlas I Λ) (x : I → ℤ)
    (h : ℕ) (c : V.Col) (X : c.total.Lat) : Prop :=
  ∃ (S : Λ → Finset c.I) (f : C.Arr),
    (∀ i, ((S i).card : ℤ) = h + A.width i x) ∧
    (f :ₒ c.total ⟶ c.total) ∧ f.Iso ∧
    g.GridEntries c f ∧ g.GridEntries c f.inv ∧
    X.val = f.map (c.stack.box (fun j ↦ g.lane.cut {i | j ∈ S i}))

def evalScore [C.Length] [C.Complete]
    (h : ℕ) (c : V.Col) (X : c.total.Lat) (P : F V.Lat) : ℝ :=
  pair (pushF c.rep P) (indic X) - h * pair P (indic ⊤)

class SectionEval : Prop where
  criterion
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ)
    (P : F V.Lat) (b : (I → ℤ) → ℝ)
    (test : ∀ (x : I → ℤ) (h : ℕ) (c : V.Col) [Nonempty c.I] (X : c.total.Lat),
      g.EvalShape A x h c X →
      (∀ Q, (g.dLat A).Adm Q →
        ((1 : Beta).sq (fun i ↦ x i)).dot ((g.dLat A).fd Q) ≤ evalScore h c X Q) →
      b x ≤ evalScore h c X P) :
    (g.dLat A).Adm P ∧ ∀ x : I → ℤ,
      b x ≤ ((1 : Beta).sq (fun i ↦ x i)).dot ((g.dLat A).fd P)

end OAI.NumberTheory.BSD.RADCOM.C11
