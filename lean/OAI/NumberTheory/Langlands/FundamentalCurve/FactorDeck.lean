module

public import OAI.NumberTheory.Langlands.PointDeck
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.RestrictsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.FullSub.TensorFullSub

/-!
# Lifting triangle through a larger horizontal subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R S T : Arith}

theorem lift_triangle [BasedLiftAPI false] [BasedUniqueAPI]
    {C : Ac.{0}} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B} {H : TFun C T.B}
    (gen : F.FormGenerates false)
    (m : BasedMap F H) (n : BasedMap G H)
    (em : m.CutExact) (en : n.CutExact)
    (inc : ∀ ⦃X⦄ (p : (F.bundle X).Cut), ∃ q, n.cut q = m.cut p) :
    ∃ i : BasedMap F G, (∀ ⦃X⦄ (p : (F.bundle X).Cut), n.cut (i.cut p) = m.cut p) ∧
      (∀ x : Point T, (x.restrict n.toMap).restrict i.toMap = x.restrict m.toMap) := by
  have le : m.emb.range ≤ n.emb.range := by
    rintro _ _ ⟨p,rfl⟩
    exact inc p
  obtain ⟨i,hi⟩ := BasedLiftAPI.map F G (m.emb.liftThrough n.emb le) gen (by simp) (by
    intro X p _
    rw [← n.d_cut en, ← m.d_cut em]
    exact congrArg _ (m.emb.app_liftThrough n.emb le p))
  have eq {X} (p : (F.bundle X).Cut) : n.cut (i.cut p) = m.cut p := by
    rw [hi p]
    exact m.emb.app_liftThrough n.emb le p
  refine ⟨i,@eq,fun x => Point.ext fun A => ?_⟩
  have ag := RestrictsProof.agree gen (i.seq n).toBasedTMap m.toBasedTMap
    (fun p => (i.seq_cut _ _).trans (eq p)) x A
  exact ag

namespace WireClass

variable [R.NeutralTensor] {W W' : WireClass R} {U V : R.wires.Sub}
  (sub : ∀ A, W.OK A → W'.OK A)

abbrev changeWires : TFun W.N W'.N :=
  W'.fullSub.liftT W.incl (fun X => sub _ (W.ok_ofN X))

def relRealize (V : R.wires.Sub) :
    BasedMap ((changeWires sub).seq (W'.deck V).F) W.incl :=
  let m := (W'.deck V).realize.restrict (changeWires sub)
  { toMap := m.toMap
    iso := m.iso
    iso_mul X Y := (m.iso_mul X Y).trans (by
      congr 1
      change aid _ ≫ₐ aid _ = aid _
      rw [Mor.aid_seq])
    iso_unit := m.iso_unit.trans (by
      change aid _ ≫ₐ aid _ = aid _
      rw [Mor.aid_seq]) }


variable [BasedUniqueAPI] [ResolutionAPI false] [BasedLiftAPI false]

include sub in
theorem exists_commutes (le : U ≤ V) :
    ∃ i : Map (W.deck U).H (W'.deck V).H, ∀ x : Point R,
      (W'.down V x).restrict i = W.down U x := by
  have h := W.horiz_valid U false (by simp)
  have h' := W'.horiz_valid V false (by simp)
  obtain ⟨i,-,k⟩ := lift_triangle h.generates (W.deck U).realize (relRealize sub V)
    h.cutExact h'.cutExact (by
      intro X p
      have : (W'.deck V).HasCut (X := changeWires sub X) (W.showCut U p) :=
        (W'.hasCut_iff h').mpr (le (W.mem_realize h p))
      obtain ⟨q,e⟩ := this
      exact ⟨q,e⟩)
  exact ⟨i.toMap,k⟩

end WireClass
end OAI.NumberTheory.Langlands.FundamentalCurve
