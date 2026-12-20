module

public import OAI.NumberTheory.BSD.Central.Arith.Transport

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.ArithSys

open Filter ShaFiniteness

structure Meets {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} [∀ i, (A i).Tensor]
    {Ω : ι → Amb} (c : ∀ i, (A i).Coord (Ω i)) [∀ i, (c i).HasPlaces]
    (T : ArithSys) (P : AC.Transport u A T.A) : Prop where
  rat (p) (w : ∀ i, (A i).Place)
    (hw : ∀ᶠ i in (u : Filter ι), (w i).toBarePlace = (c i).place p) :
    P.PlaceLink w (T.rat p)
  spot {K : Amb} [NumberField K] {p} (v : Spot K p) (w : ∀ i, (A i).Place)
    (hw : ∀ᶠ i in (u : Filter ι), ∀ h : K ≤ Ω i, (w i).toBarePlace = (c i).loc v h) :
    P.PlaceLink w (T.spot v)

class Build : Prop where
  /-- Obtain a limit (untrimmed). -/
  exists_limit {ι : Type} (u : Ultrafilter ι) [UFree u] (S : ι → ArithSys) :
    ∃ (T : ArithSys) (P : Transport u S T), P.IsLimit
  /-- Supply the enrichments for any given limit of arithmetic categories. -/
  exists_transport {ι : Type} {u : Ultrafilter ι} (S : ι → ArithSys)
    {B : AC} [B.Tensor] [B.Ambient] [B.Ntensor] [B.Scalable]
    (P : AC.Transport u (fun i => (S i).A) B) [P.IsLimit] :
    ∃ d : B.Arithmetic, Nonempty (TransportData S d.sys P)
  /-- Supply the enrichments and place links for varying fields. -/
  exists_vary {ι : Type} {u : Ultrafilter ι} {A : ι → AC}
    [∀ i, (A i).Tensor] [∀ i, (A i).Dense] [∀ i, (A i).Ambient]
    {B : AC} [B.Tensor] [B.Ambient] [B.Ntensor] [B.Scalable]
    (P : AC.Transport u A B) [P.IsLimit]
    {Ω : ι → Amb} (c : ∀ i, (A i).Coord (Ω i)) [∀ i, (c i).HasPlaces]
    (exhausts : ∀ K : Amb, [NumberField K] → ∀ᶠ i in (u : Filter ι), K ≤ Ω i) :
    ∃ d : B.Arithmetic, Meets c d.sys P

export Build (exists_limit exists_transport exists_vary)

end OAI.NumberTheory.BSD.ArithSys
