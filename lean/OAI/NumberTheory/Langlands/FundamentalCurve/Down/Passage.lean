module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Depot.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.LoomAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.VistaAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LinearUnder

/-! Final internal seam of Depot. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var Mirror ArithmeticIntersections Arith
open scoped Ac Analysis.Langlands.Frobenius
set_option autoImplicit false

variable [Serre.Available.{0}]

private theorem harmony
    {I : Type} {U : UFrame I}
    {R T L : Arith} {m : Map T L} {l : ALim U (fun _ => R) m}
    [Space R.G] [SpaceTensor R.G] {s₀ : Scalar R} (hs₀ : Mint s₀)
    {s : Scalar T} (hs : s.Valid)
    (across : ∀ a, l.pass.unit.mor l.pass.unit (fun _ => s₀ a) = s a)
    (r : Track l) :
    Harmonious r.g (pigment _) s := by
  intro X b a
  let A := T.gen b.obj
  let f := T.gen.map (s.target.scalar a b.obj)
  let e := r.cycle.app A
  have he : r.g.map f = Space.scalar _ a := by
    apply l.under_scales.faithful_one
    apply e.hom_epic.cancel.mp
    exact (r.cycle.natural f).symm.trans
      (scalar_threads l across hs₀ hs (A := b.obj) e a)
  apply b.lens.i.hom_epic.cancel.mp
  refine (b.lens.commute b.lens f).trans ?_
  rw [he]
  exact Space.nat a _

theorem passage [Division] [TorsionData] [Code.Phases] [DisplayAPI] [LoomAPI] [VistaAPI] :
    Depot where
  issue l := fun hs₀ => fun hs across => fun law idle => fun hp => fun ha => fun stamped =>
    fun π hπ unitary => fun cabinet => fun dim => by
    obtain ⟨r⟩ := DisplayAPI.track l
    obtain ⟨c,y,b,loom⟩ := LoomAPI.loom ha stamped cabinet.clear
    refine VistaAPI.issue r hs (harmony hs₀ hs across r) law ?_ hp ha.studio loom
      π hπ unitary cabinet dim
    exact ⟨idle.idle_tensor, idle.idle_plus, fun X K => idle.idle_zero X _ ⟨K,rfl⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
