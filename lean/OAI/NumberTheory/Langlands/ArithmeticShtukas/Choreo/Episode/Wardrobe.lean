module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.CargoAuth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Move

/-!
# Terminal wardrobe

`Wardrobe`: almost every ground year has costume rental.
Input to episode invitation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode

set_option autoImplicit false

open LatticeModifications Rush Lander Supply Emission Anchor Stereo Cuisine Tide Mountain MGL
open _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    {Z : Backdrop} {S : FieldSetup F} {G : Foundry Z S} {s : G.Shop}
    [GenericKit.{0}]
    {J : Type} {V : UFrame J} {o : Outpost Z} {l : S.Scope o.p} {a : S.QuakeShape}
    [Serre.Available.{0}] [VelocityKit.{0}]
    {u : Hut s o l}
    {L₀ : LabelKit} {R₀ : RateAtlas L₀}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {v : Vox R₀ o.p C} {H : Fleet R₀ o.p}
    [MintLaw] [HaveLocale]

open Wall AG AG.Space

variable
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws o.p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
    [Orientation l.ground.k] [ChainOrientation o.p l.ground.k S.n S.Emb]
    [TileOrientation o.p l.ground.k S.n S.Emb]

def Wardrobe (e : Episode l a V) (D : Daylight S) {x : Tape u.plate v} (sx : x.Slot H)
    (g : Tune l a) (X : g.pair.fx → ℚ) (Y : g.pair.fy → ℚ) (B : BoxOffice.Board)
    (r : e.Streets u) (A : Set (AutoSpace S.n F)) (U : Set (Offset S.n F)) (c : ℝ)
    (L : RowAward (e.crew u r) (diagonal V) (e.headliner u) g.pair.fx l.Weight)
    (R : RowAward (e.crew u r) (diagonal V) (e.headliner u) g.pair.fy l.Weight) : Prop :=
  ∀ᶠ i in V.f, ∀ b : e.Ground D g i,
    (b.persona sx).Weathered g.D (g.player X Y) →
    (b.persona sx).Voucher B (g.player X Y) (fun j => r ⟨i,j⟩) A U c (L i) (R i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Episode
