module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Predawn
public import OAI.NumberTheory.Langlands.CutsRealization
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.PlateBundle
import OAI.NumberTheory.Langlands.BaseVoice
import OAI.NumberTheory.Langlands.SeenTrace
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.RotorRoll
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Rotor.RotorPack
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.LeverGate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Stage.Phase.PhaseFlaw

/-!
# From rotated plates to dawn
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac _root_.Topology
open Filter

open FundamentalCurve

theorem PredawnKit.of [HasRealizations.{0}] [LevelSourceAPI] [HaveDiagLength] :
    PredawnKit where
  choose := by
    intro _ _ _ _ B _ _ T _ _ _ κ M G H _ _ L J J' _ _ g h x y i r A _ _ hr
      E F w north _ _ σ wt O laws v sings
    obtain ⟨I,U,ci,⟨S,focus,_⟩,_⟩ := Border.chooseFocus L.H Unit one_pos
    refine ⟨I,U,ci,?_⟩
    intro mask b k p cover d t hd hdt
    have n : TrueNorth x y g k.w :=
      fun hm j q a => (cover.trace g sings _ _ _ _).trans (north hm j q a)
    have m : Masked A x y g k.w := by
      obtain ⟨r,mask⟩ := mask
      refine ⟨r,?_⟩
      intro i j e h s hs hi c hc h' p q hp hq u hu hu'
      exact (cover.cut_le sings _ _ _).mpr (mask e h hs hi hc h' p q hp hq hu hu')
    let c : Carousel A L J J' := ⟨x,y,i,r,hr⟩
    have tie := g.tie_laws h r.op c.inc.op (fun p => hr.back p)
    let vat : Vat M.op b.stage (L.prod J).op (L.prod J').op O :=
      ⟨g,h,r.op,c.inc.op,laws,tie,p,k,cover,cover.sings sings⟩
    have ht := hd.trans hdt
    obtain ⟨ρ,roll,pack⟩ := c.bundle vat rfl rfl wt n m focus hd ht
    have size (x : ℝ) (hx : 0 ≤ x) : ∃ V, σ.mass V = x :=
      ⟨(A.tapeWire ⟨x,hx⟩).op,(wt _).trans (Border.length A _)⟩
    obtain ⟨roll',normal⟩ := pack.normal cover.laws.floor size ht
    obtain ⟨D,works⟩ := normal.dial ht hd cover
    let f : Stage.Phase k g d t p vat.ζ :=
      ⟨D,works,hd,hdt,laws,cover,fun z a => (vat.sings.graph z a).symm,
        Key.opening tie (fun i => (g.gate h r.op c.inc.op i).imp fun _ => And.left)⟩
    exact ⟨f.day,f.dawn⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
