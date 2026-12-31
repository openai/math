module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentBoost
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormCompleteAPI
import OAI.NumberTheory.Langlands.SeqUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMixDiag
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Unit
import OAI.NumberTheory.Langlands.Relay

/-! Large return: boost to a runner into some EC. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

public theorem boostAPI [ExistsECAPI] [RunnerAPI] [FlatMixAPI] [LimitsAPI]
    [DiagonalAPI] [FormCompleteAPI] : BoostAPI := by
  constructor
  intro G _ _ _ _ _ L I U _ R P t l m s h hs T W _ _ j a sT hT
  have := h.arith
  have := h.trimmed
  obtain ⟨f, ⟨d⟩⟩ := DiagonalAPI.diag a.pass
  have scalar (b) : f.cT.mapUnit (s b) = sT b := (d.unit_mapUnit _).symm.trans (hT b)
  have valid : sT.Valid := by
    have := FormCompleteAPI.limit a
    obtain ⟨_,_,_,_,s',r⟩ := RunnerAPI.forward h hs d
    have eq : s' = sT := funext fun b => (r.scalar b).symm.trans (scalar b)
    exact eq ▸ r.right_valid
  obtain ⟨T',_,_,b,u,v,_⟩ := LimitsAPI.trim UFrame.omega (fun _ => T)
  obtain ⟨S,Λ,e,k,hk⟩ := T'.exists_extension
  have := e.full
  have := e.trimmed
  have := FormCompleteAPI.ec e
  let q := b.passAlong k hk (reg_of_coherent _)
  have : Full q.T := u
  have : Trimmed q.T := v
  obtain ⟨g,⟨d'⟩⟩ := DiagonalAPI.diag q
  obtain ⟨w,⟨flat⟩⟩ := FlatMixAPI.passage (fun _ => a) q
  obtain ⟨Q,t',l',m',s',r⟩ := RunnerAPI.forward h hs (flat.diagonal (fun _ => d) d')
  have sc b : g.cT.mapUnit (sT b) = s' b := by
    rw [← scalar, ← f.seq_c_mapUnit, r.scalar]
  exact ⟨S,Q,t',l',m',s',⟨Λ,e⟩,⟨q,g,d',valid,sc,fun b => (d'.unit_mapUnit _).trans (sc b),
    w,flat,f.seq g,r⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
