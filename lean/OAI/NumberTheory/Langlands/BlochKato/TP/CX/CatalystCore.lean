module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CatalystAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Nacre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.StarAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI

/-!
# Core catalyst, assuming stellar propagation
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Function Studio Scale Studio.Fabric Pixel

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K]
variable {I : Batch} {E : Point}

variable [ForestTheorem] [PaletteAPI K] [HitchAPI K]

variable [StellarAPI K]

section
variable {U P X : Hull E I K} {D ι : Type} [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι]
variable {p : Panel K} {S : Finset (Place ℚ)} {π : I.Blocks}
  {m : Dock U P X} {mp : Roll P.F (D × ι)} {mx : Roll X.F (D × ι)} {w : Wind ι}

open HB (natScale cubeFee)
open scoped Studio.RowGrowth Studio.Slices

theorem Launch.mast (L : Launch p S π m mp mx w) : Mast p S π m mp mx := by
  let key : HP I K := HP.stamp S cubeFee
  let k := standard p S π m mp mx
  have cost : key.width ≪ₙ 1 := .of_le
    ((Dawn.stamp_le S).2.1.trans slack_small.le) zero_le_one
  have cfg (x y) (ne : x ≠ y) : Stellar.Config (k x y) p x y 1 key := by
    obtain ⟨_,g⟩ := PaletteAPI.sample I p.P
    exact ⟨L.ok,L.nat.uUse,L.nat.pUse,L.nat.xUse,ne,le_rfl,by ultra; simp,rfl,cost,fun _=>rfl,
      fun h => ⟨π,h⟩, fun a hw => L.connect ne a hw g⟩
  refine ⟨fun ne f a => (StellarAPI.fire (cfg _ _ ne) f a).1,
    fun ne f a => (StellarAPI.fire (cfg _ _ ne) f a).2,?_⟩
  intro x y s J d G ne f a g
  have single : Stellar.Config ((k x y).onlyOne G) p x y (natScale^20) key := by
    refine ⟨L.ok,L.nat.xUse,L.nat.xUse,L.nat.xUse,ne,by row_growth [],by ultra; simp,
      rfl,cost,fun _ => rfl,?_,?_⟩
    · intro H h
      obtain rfl : H = G := h
      exact ⟨π,g.pencil π⟩
    · intro d a h
      exact ⟨(k x y).onlyOne_connect ..,(k x y).onlyOne_ports (L.epic ne a h g) .empty a.laid⟩
  have lg : Laid I.all G := g.flat
  exact (k x y).epic_of_onlyOne (StellarAPI.fire single f a).2
    (fun j i => L.stirs ne g I.τ _ _) f.spread a.laid (lg.seam ..) ((key_laid S).mark x)

end

theorem catalyst_core (glyph : GlyphAPI K) : CatalystAPI K := by
  constructor
  intro E I D ι _ _ _ _ p π S U P X dock q _ l ok nation out long mp g r sound lesser awake
    w breeze pl pt xl xt wallet valid m coef pays copper guides
  have sing : Singing p S dock mp (g.roll r) w :=
    ⟨nation,breeze,pl.stirs,xl.stirs,pt,xt⟩
  exact (sing.launch ok out long xl.glides glyph valid pays copper guides sound lesser awake).mast

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
