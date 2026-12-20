module

public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Function Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.AC

namespace Transport

class LimitAPI : Prop where
  exists_limit {ι : Type 0} (u : Ultrafilter ι) [UFree u]
      (A : ι → AC) [∀ i, (A i).Tensor] [∀ i, (A i).Conv] :
    ∃ (B : AC) (_ : B.Tensor) (P : Transport u A B), P.IsLimit
  conv {ι : Type 0} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)
      [P.IsOnto] [∀ i, (A i).Conv] : B.Conv
  tilted {ι : Type 0} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)
      [P.IsOnto] [∀ i, (A i).Tilted] : B.Tilted
  exists_limit_one {ι : Type 1} (u : Ultrafilter ι) [UFree u]
      (A : ι → AC) [∀ i, (A i).Tensor] [∀ i, (A i).Conv] :
    ∃ (B : AC) (_ : B.Tensor) (P : Transport u A B), P.IsLimit
  conv_one {ι : Type 1} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)
      [P.IsOnto] [∀ i, (A i).Conv] : B.Conv
  tilted_one {ι : Type 1} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
      [∀ i, (A i).Tensor] [B.Tensor] (P : Transport u A B)
      [P.IsOnto] [∀ i, (A i).Tilted] : B.Tilted

export LimitAPI (exists_limit conv tilted exists_limit_one conv_one tilted_one)

end Transport
end OAI.NumberTheory.BSD.AC
