module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pairing.PairingSeqClosure
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WrapperPairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic

/-! Close a wire pairing through all intervals and limits -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} {C : Ac} {a b : ℝ} {close : Bool}

public theorem spanningPair [PairingAPI]
    {F : AF C R.B} {G : AF C S.B} {g : AF R.G S.G}
    {i : AI ((F.seq R.gen).seq g) (G.seq S.gen)}
    (hg : g.Exact) (hF : F.FormGenerates close)
    (hc : close = true → S.FormComplete)
    (hd : (pairAlong F G g i).Degree a b) :
    ∃ Q : Pairing R S g, Q.Additive ∧ Q.Degree a b ∧ Q.Spans ∧
      (∀ ⦃X L M⦄, pairAlong F G g i X L M → Q X L M) ∧
      ∀ ⦃t⦄, (pairAlong F G g i).Monoidal t → Q.Monoidal t := by
  let P := pairAlong F G g i
  have ha := PairingAPI.extend_additive hg (pairAlong_additive F G g i)
  have he := PairingAPI.extend_degree hg hd
  refine ⟨P.extend.seqClosure, ha.seqClosure, he.seqClosure, ?_,
    (fun _ _ _ h => Pairing.toSeqClosure (PairingAPI.le_extend P hg h)),
    (fun _ ht => (PairingAPI.extend_monoidal hg ht).seqClosure)⟩
  intro Y L
  have sub : F.intervals Y ⊆ {L' | P.extend.dom Y L'} :=
    fun _ ⟨X,h⟩ => PairingAPI.extend_dom hg hd ⟨_,pairAlong_at F G g i X⟩ h
  refine ⟨Y,L,?_,.refl _⟩
  by_cases h : close = true
  · have := hc h
    exact he.dom_seqClosure ha (closure_mono sub (hF.dense Y L))
  · obtain ⟨_,k⟩ := sub (by simpa [h] using hF.forms Y L : L ∈ F.intervals Y)
    exact ⟨_,Pairing.toSeqClosure k⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
