module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpanningPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireHom
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.PairDegree

/-! Based lifting by completion of pairing -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem basedLiftProof [TensorExtension.{0}] [HasDenseExtensions.{0}]
    [HasWireExtensions.{0}] [LiftAPI] [PairingAPI] (close : Bool) :
    BasedLiftAPI close where
  additive {C R S} F G h {a b} hF hc hd := by
    obtain ⟨g,hg,i,hi⟩ := hF.generic.exists_extension (G := G.seq S.gen) h
    have he : (pairAlong F G g i).Degree a b :=
      pairAlong_degree _ _ _ _ fun _ U hu => by erw [hi]; exact hd U hu
    obtain ⟨Q,ha,hq,hs,hle,-⟩ := spanningPair hg hF hc he
    obtain ⟨m,hm,hd⟩ := LiftAPI.additive g Q hg ha hq hs
    obtain ⟨j,hj⟩ := m.liftAI F G g i (fun _ _ _ k => hm (hle k))
    refine ⟨⟨m.map,j⟩, ?_, hd⟩
    intro X p
    change (S.gen.iso (j.app X)).hom.push (g.sub p) = _
    rw [hj]
    exact hi p
  tensor {C} _ {R S} F G h {a} hF hc hd ht := by
    obtain ⟨g,i,hg,hi⟩ := extend_wire_hom F G hF.generic h ht
    have he : (pairAlong F.toAF G.toAF g.toAF i.toAI).Degree a 0 :=
      pairAlong_degree _ _ _ _ fun _ U hu => by erw [hi]; exact hd U hu
    obtain ⟨Q,ha,hq,hs,hle,ht⟩ := spanningPair hg hF hc he
    obtain ⟨m,hm,hd⟩ := LiftAPI.tensor g Q hg ha hq hs (ht (pairAlong_monoidal F G g i))
    obtain ⟨j,hj⟩ := m.liftTI F G g i (fun _ _ _ k => hm (hle k))
    refine ⟨m.map.based j, ?_, hd⟩
    intro X p
    change (S.gen.iso (j.app X)).hom.push (g.sub p) = _
    rw [hj]
    exact hi p
  map {C} _ {R S} F G h hF hc hd := by
    obtain ⟨g,i,hg,hi⟩ := HasWireExtensions.exists_wire_extension
      (F := F.seq R.genT) (G := G.seq S.genT) hF.generic h
    have he : (pairAlong F.toAF G.toAF g.toAF i.toAI).SameDegree :=
      pairAlong_sameDegree _ _ _ _ fun _ U hu => by erw [hi]; exact hd U hu
    obtain ⟨Q,ha,hq,hs,hle,ht⟩ := spanningPair hg.exact hF hc
      ((PairingAPI.sameDegree_iff _).mp he)
    obtain ⟨m,hm⟩ := LiftAPI.map g Q hg.exact hg.len_eq ha
      ((PairingAPI.sameDegree_iff _).mpr hq) hs (ht (pairAlong_monoidal F G g i))
    obtain ⟨j,hj⟩ := m.toTOver.liftTI F G g i (fun _ _ _ k => hm (hle k))
    refine ⟨m.map.based j, ?_⟩
    intro X p
    change (S.gen.iso (j.app X)).hom.push (g.sub p) = _
    rw [hj]
    exact hi p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
