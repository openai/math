module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Trim
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXLaunch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.SheerStarAPI.StarAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.TransverseLaunch

/-!
# Sheer conclusion of first catalyst
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Function Studio Studio.Fabric Studio.Fabric.Op CX Scale

set_option autoImplicit false

open HB (cubeFee)
open scoped Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable [ForestTheorem] [PaletteAPI K] [HitchAPI K] [SheerStarAPI K]
variable {I : Batch} {E : Point} {U P X : Hull E I K}
variable {D ι ι' : Type} [Fintype D] [Fintype ι] [Fintype ι'] [DecidableEq D] [DecidableEq ι]
variable {p : Panel K} {S : Finset (Place ℚ)} {π : I.Blocks}
  {m : Dock U P X} {mp : Roll P.F (D × ι)} {mx : Roll X.F (D × ι)} {w : Wind ι}

theorem launchSheer (L : CX.Launch p S π m mp mx w)
    {rp : Roll P.F (D × ι')} {rx : Roll X.F (D × ι')}
    {u : Cord X.F ι ι'} {q : Cord P.F ι' ι}
    (su : Steady X u) (sq : Steady P q) (firm : Firm u)
    (bp : rp.Braid mp (Envoy S) (ml D q))
    (bx : mx.Braid rx (Envoy S) (ml D u))
    (cross : Cross m p.Use u q) :
    SheerMast p S π m mp mx (ml D u) (ml D q) := by
  intro x y s J d ne
  obtain ⟨_,g⟩ := PaletteAPI.sample I p.P
  let key : HP I K := HP.stamp S cubeFee
  have cost : key.width ≪ₙ 1 := .of_le
    ((Dawn.stamp_le S).2.1.trans slack_small.le) zero_le_one
  have cfg : Stellar.Config (standard p S π m mp mx x y) p x y 1 key :=
    ⟨L.ok,L.nat.uUse,L.nat.pUse,L.nat.xUse,ne,le_rfl,by ultra; simp,rfl,cost,fun _ => rfl,
      fun h => ⟨π,h⟩,fun a hw => L.connect ne a hw g⟩
  have fl : Firm (ml D u) := fun h => Firm.ml D @firm h
  have fr : Firm (mr D (ml D u)) := fun h => Firm.mr D @fl h
  exact SheerStarAPI.sheer cfg ((su.ml D).mr D) ((sq.ml D).mr D) @fr
    (fun a hw => ⟨L.sheer ne a hw g @firm bp bx cross, (L.detect ne a hw g).2.1⟩)

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
