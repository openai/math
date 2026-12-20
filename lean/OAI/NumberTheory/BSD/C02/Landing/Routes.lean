module

public import OAI.NumberTheory.BSD.C02.Assembly.Construction
public import OAI.NumberTheory.BSD.C02.Compare.Supply
public import OAI.NumberTheory.BSD.C02.Transfer.API
public import OAI.NumberTheory.BSD.C02.Backup.API
public import OAI.NumberTheory.BSD.C02.Extremal.API
public import OAI.NumberTheory.BSD.C02.Sync.Result
public import OAI.NumberTheory.BSD.C02.Compare.Column

import OAI.NumberTheory.BSD.C02.Landing.Preflight
import OAI.NumberTheory.BSD.C02.Landing.Horizon

namespace OAI.NumberTheory.BSD.C02.Landing

open Assign

attribute [local instance] Store.nonemptyTime

variable {B : Bench} {R : Run B} {C : Catalog Arena2}
  {f : Sep.Schedule} {P : Album B} {d : B.F.Pl → Diorama B.size.ent}
  {goals : Set (Set (Request d))}

variable [MomentAPI]

private theorem orthogonal (s : Shoe R C) (ω : s.mesh.Ω) :
    (s.web ω).Orthogonal where
  sq := ((s.coda ω).B.moment (s.coda ω).recov).sq

variable [FixedAPI] [Backup.Release] [CoreAPI] [Enlarge] [Sync.SyncAPI] [ColumnAPI]

private theorem route (hc : P.Close) (hv : P.Valid R) (hrec : Recording R P d goals)
    (s : Shoe R C)
    (prop : Fixed.Proposal f s.mesh s.web s.common) (hl : s.LenBase)
    (cmp : Comparison s.web slimRoster s.base s.test (s.vow P) s.mesh.Compare) :
    ∃ S : HeckeWeil.G.Stage B.F.wt, Windowed S.toBare ∧ MSeparates f S ∧
      HasGraphs B.F B.S S ∧ Raw goals B.S S := by
  have := orthogonal s
  have t := test_laws s
  have v := vow_laws s hc hv
  have c := FixedAPI.common_laws s hl
  have cmp' := Backup.Release.amplify s _ _ _ hl t v (test_sum s) cmp
  obtain ⟨L,Y,hy,sep⟩ := prop
  obtain ⟨D,r,i⟩ := Enlarge.obtain_system _ _ _ _ _ c t v cmp' L Y hy
  exact runway (ready i hc hv hrec (sep _ _ _ D r t i))

variable [ComparisonAPI] [StoreAPI]

public theorem construction [TransferAPI] : Construction where
  exists_raw := by
    obtain ⟨C,hC,supply⟩ := ComparisonAPI.supply
    obtain ⟨f,w,prop⟩ := StoreAPI.exists_store
    refine ⟨C,hC,f,fun scale F => ?_⟩
    obtain ⟨a,supply⟩ := supply F scale
    refine ⟨a, fun n => ?_⟩
    obtain ⟨p,hp,pn⟩ := Nat.exists_infinite_primes (n+1)
    let q : Nat.Primes := ⟨p,pn⟩
    refine ⟨q,hp, ?_⟩
    obtain ⟨g,R,P,cold,tune,close,valid,⟨comp⟩,⟨recorder⟩⟩ := supply q
    obtain ⟨s,hs,cmp⟩ := TransferAPI.shoe R P cold tune close valid comp w
    rw [← F.coe_segFin]
    exact route close valid recorder s (prop s hs) hs.common_len cmp

end OAI.NumberTheory.BSD.C02.Landing
