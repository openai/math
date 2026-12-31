module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.MapInverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.FlatPost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.FlatMixExtend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionStrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps

/-! Deduce flat mix by flattening at the core and inverting the equivalence. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem FlatMixAPI.of_flatten [FlattenAPI] [LimitsAPI] :
    FlatMixAPI := by
  constructor
  intro I J U V _ R T Tw S t l q _ _ _
  obtain ⟨C, L, map, r, _, _, _, _⟩ :=
    LimitsAPI.trim (U.bind V) (fun ij => R ij.1 ij.2)
  obtain ⟨m, hm, ⟨g⟩⟩ := FlattenAPI.trim l q.core r
  let n := m.inverse hm
  have hn : n.Strong := n.strong_of_isEquiv (m.inverse_isEquiv hm)
  let i := (m.inverseUnit hm).symm
  let w := r.passAlong (n.seq q.outMap) (hn.seq q.strong) q.reg
  have k : Nonempty (MapIso ((m.seq n).seq q.outMap) ((Map.id _).seq q.outMap)) :=
    ⟨i.post q.outMap.toTMap⟩
  rw [Map.seq_assoc, Map.id_seq] at k
  obtain ⟨i'⟩ := k
  exact ⟨w, ⟨(Flattening.post w (m:=m) g i' q.strong).mix⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
