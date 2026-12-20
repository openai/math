module
public import OAI.NumberTheory.BSD.C11.Tape
public import OAI.NumberTheory.BSD.C11.C.GrLim.Interpol
public import OAI.NumberTheory.BSD.C11.H.W.Limit
public import OAI.NumberTheory.BSD.C11.C.Lift.PrintTag
public import OAI.NumberTheory.BSD.C11.C.Lift.Framed
public import OAI.NumberTheory.BSD.C11.C.Lift.QShift
public import OAI.NumberTheory.BSD.C11.F.Opt.Interface

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.C11.G
open ShaFiniteness Stage RawW

class SurfaceMoment : Prop where
  moment {C₀ : ℕ → Stage} [∀ n, (C₀ n).Tensor] [∀ n, (C₀ n).Full]
    [∀ n, (C₀ n).TensorFlat] [∀ n, (C₀ n).TensorVol]
    {C : Stage} [C.Tensor] [C.Full] [C.TensorFlat] [C.TensorVol]
    {tr : Transport C₀ C} [tr.Exact] [tr.Monoidal] {hu : tr.Ultra wFilter}
    {k₀ : ∀ n, (C₀ n).KLin Kalg} {k : C.KLin Kalg}
    {R : RawW C₀} {p : R.Print tr} {garden : R.Garden}
    {a : ℝ} {β : Set.Ioc (0:ℝ) 1}
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {G : Gauge (Obj.tensor fun _ : J => p.Y) (J × Fin 2)}
    {A : G.F.Rep (p.ctr.col (.of _ _ J)).domain}
    {x : Label G.F.base.Cut (Tape J)}
    (hp : p.Limit hu a β) (hg : garden.Good k₀)
    (hi : p.Interpolates k₀ k garden G)
    (hf : G.QFramed A (p.ctr.col (.of _ _ J)).port (p.ctr.col (.of _ _ J)).win)
    (hv : FValid β (p.ctr.col (.of _ _ J)) A)
    (hs : FResolved (p.ctr.col (.of _ _ J)) A x Prod.fst)
    (ht : x.map Prod.snd = (p.tagWord J).sheetWindow A.base) :
    TagLaw (a * Fintype.card J) x.mass Tape.tag ∧ Tape.Moment β a x.mass

end OAI.NumberTheory.BSD.C11.G
