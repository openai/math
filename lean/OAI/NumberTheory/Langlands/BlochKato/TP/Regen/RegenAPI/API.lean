module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Regen.Recoil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Bindery
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Breeze.Rustle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Binding.Meridian.Chord
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Gnomon.Balanced
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Chime

/-!
# Regeneration theorem
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Regen
open Studio Scale CX Local

/-- Epic feedback loops with regeneration of catalysts. -/
def RegenAPI (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] : Prop :=
  ∀ {R : Rates K} {A : Aura K}, A.Shines R → ∀ b : A.Bindery,
    ∀ {G : ℕ → Globe} {g : A.D.Gnomon G} {m : A.L.Meridian g}
      {C : Carillon A.fixed.stage.spools (tack K) G},
      g.Balanced A.dye → Chimes C → m.Chord C →
    ∀ {I : Batch} (_ : QBatch I) {π : I.Blocks}, ManyBlocks π →
    ∀ {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
      {S : Finset (Place ℚ)} {w : Wind ι} {wt : Wind Unit}, Breeze S w →
    ∀ {p : ℕ} [Fact p.Prime]
      {gp : Gambit (A.reef p I).F (D × ι)} {gx : Gambit (b.sky I).F (D × ι)},
    gp.Right S (A.reef p I).spin w wt → gx.Right S (b.sky I).spin w wt →
    (∀ {x} (u : A.Feedback p x) (ok : u.Returns),
      gp.Calm S (ok.POp I) ∧ gx.Calm S (ok.XOp I)) →
    Recoil A.quay S π (b.dock p I) gp gx

end OAI.NumberTheory.Langlands.BlochKato.TP.Regen
