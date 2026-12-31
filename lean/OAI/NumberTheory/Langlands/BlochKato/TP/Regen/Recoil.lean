module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Gambit
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Standard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fanout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Wage

/-!
# Regenerating after feedback

Interface for Beacon. Given two gamuts of moves on two
realizations at a Dock, we ask for unary feedback at each axis.
It is natural, commutes with movement and row operations,
and is epic on X in certain vertex settings. Upon applying
feedback, Broad candidates project into the catalyst Γ.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen

open Scale Studio Studio.Fabric CX

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {I : Batch} {E : Point} {U P X : Hull E I K}

structure Harmony (S : Finset (Place ℚ)) (d : Dock U P X)
    {J : Type} (gp : Gambit P.F J) (gx : Gambit X.F J)
    {f : HD I K} (mu : U.F.Op U.F ∅ f) (mp : P.F.Op P.F ∅ f) (mx : X.F.Op X.F ∅ f) :
    Prop where
  natural_p : mp.comp d.p = (d.p.comp mu).pay (add_comm ..).le
  natural_x : mx.comp d.x = (d.x.comp mu).pay (add_comm ..).le
  stirs_u : ∀ g, mu.Stirs U.spin U.spin g
  stirs_p : ∀ g, mp.Stirs P.spin P.spin g
  stirs_x : ∀ g, mx.Stirs X.spin X.spin g
  calm_p : gp.Calm S mp
  calm_x : gx.Calm S mx


variable {D ι : Type} [Fintype ι]

abbrev tax (S : Finset (Place ℚ)) (x : ℕ) : HD I K :=
  mark x (HP.stamp S (HB.natScale ^ 5))

def Regenerates (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (d : Dock U P X) (rp : Roll P.F (D × ι)) (rx : Roll X.F (D × ι))
    (x : ℕ) (mp : P.F.Op P.F ∅ (mark x wage)) (mx : X.F.Op X.F ∅ (mark x wage)) :
    Prop :=
  ∀ {y s J b t B c}, x ≠ y → Fanout p x y s J → Angle p x y HB.wide s t →
    Broad p.P B c →
    ∀ (eq : b + mark x wage = t)
      (v : ι → U.co (insert (seam x y B) J) (b - tax S x + seam x y B) (2-1)),
    ((fun j => P.τH J t 2 (((mp.cut (Set.empty_subset J)).map eq.le).H 2
      (Op.mpop (Rotor.gCount (rp.move x y B (tax S x))) J b 2
        (fun i => d.pH _ _ _ (v i)) j))),
    (fun j => X.τH J t 2 (((mx.cut (Set.empty_subset J)).map eq.le).H 2
      (Op.mpop (Rotor.gCount (rx.move x y B (tax S x))) J b 2
        (fun i => d.xH _ _ _ (v i)) j)))) ∈
      (standard p S π d rp rx x y).gamma J t 2


def Recoil (p : Panel K) (S : Finset (Place ℚ)) (π : I.Blocks)
    (d : Dock U P X) (gp : Gambit P.F (D × ι)) (gx : Gambit X.F (D × ι)) :
    Prop :=
  ∀ x, ∃ mu mp mx,
    Harmony S d gp gx mu mp mx ∧
    Epic p X.spin x mx ∧
    Regenerates p S π d gp.r gx.r x mp mx

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
