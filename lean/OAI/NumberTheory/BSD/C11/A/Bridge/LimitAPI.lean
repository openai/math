module

public import OAI.NumberTheory.BSD.C11.A.Twin.Bounds
public import OAI.NumberTheory.BSD.C11.A.Bridge.Defs
public import OAI.NumberTheory.BSD.C11.B.Limit

/-!
# Bridge in the rank limit

Vertical data converge in the EI sense (accounting for nonclosedness at
a moving singular probe). Horizontal data converge by relaxation.

This is the version for the final passage to W: the centered energies
and Bridge corrections tend to zero.
-/

@[expose] public section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

namespace OAI.NumberTheory.BSD.C11

class BridgeLimit : Prop where
  pass
    {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
    {L M : ι → Type 1} [∀ i, RankLat (L i)] [∀ i, RankLat (M i)]
    {K N : Type 1} [RankLat K] [RankLat N]
    {r : RLim U 1 L K} {p : RLim U 1 M N}
    {D : ∀ i, QDegree κ (L i)} {E : QDegree κ K}
    {H : ∀ i, Degree (M i)} {J : Degree N}
    {v : ι → QCol κ} {x : QCol κ}
    {β : Set.Ioc (0:ℝ) 1} {c : ι → ℝ}
    {f : ∀ i, L i → M i} {g : K → N}
    (hD : QDegree.IsLimit r D E β) (hH : p.Relax H J)
    (hf : ∀ i, Embed 1 (f i)) (hg : Embed 1 g)
    (hfg : ∀ a, p.lim (fun i => f i (a i)) = g (r.lim a))
    (hm : ∀ i, Matches (f i) ((D i).probe (v i)) (H i))
    (hb : ∀ i, Bridge (f i) (D i).reg ((D i).probe (v i)) (H i) β (c i))
    (hv : Tendsto v U (𝓝 x)) (hc : Tendsto c U (𝓝 0))
    (he : Tendsto (fun i => ((D i).probe (v i)).energy) U (𝓝 0)) :
    Matches g (E.probe x) J ∧
    Bounds (Seen r (fun i => (D i).reg)) g (E.probe x) J ∧
    Bridge g (Seen r (fun i => (D i).reg)) (E.probe x) J β 0

end OAI.NumberTheory.BSD.C11
