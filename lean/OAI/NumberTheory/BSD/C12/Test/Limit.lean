module

public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.C06.PLim.Basic
public import OAI.NumberTheory.BSD.C12.Test.Defs

set_option autoImplicit false

public section

open OAI.NumberTheory.RankCircuits.EC Filter Topology
open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.Probes

class LimitAPI : Prop where
  tendsto_H {ι : Type} {C : ι → Stage} {D : Stage}
    [∀ i, (C i).Tensor] [∀ i, (C i).TensorFlat] [∀ i, (C i).TensorVol]
    [D.Tensor] [D.TensorFlat] [D.TensorVol] [D.Strict]
    {P : Transport C D} [P.Exact] [P.Monoidal] {u : Ultrafilter ι}
    {K : ∀ i, (C i).KLin Kalg} {k : D.KLin Kalg}
    {E : Geo} {Q : ∀ i, Probes E (C i)} {q : Probes E D}
    {s : Scope} {F : ∀ i, LexMod (widthChart E s) (C i)}
    {f : LexMod (widthChart E s) D} {W : Width} :
    P.LLink F f →
    (∀ t, P.LLink (fun i => (Q i).one t) (q.one t)) →
    P.Limit u 1 →
    (∀ i, (Q i).Good (K i)) → q.Good k →
    (∀ i, (F i).IsLinear (K i).toScalars) → f.IsLinear k.toScalars →
    (∀ᶠ i in (u : Filter ι), (F i).Good W) →
    Tendsto (fun i => (Q i).H (F i)) u (𝓝 (q.H f))

end OAI.NumberTheory.BSD.Probes

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink
export BSD.Probes.LimitAPI (tendsto_H)
end OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink
