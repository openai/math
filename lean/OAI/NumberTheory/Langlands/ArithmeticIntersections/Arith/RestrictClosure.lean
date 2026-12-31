module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReSeed.RestrictProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
import OAI.NumberTheory.Langlands.AFSq

/-! # RestrictAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal

private theorem interval_d {R S : Arith} (m : AddMap R S)
    {X Y : R.G} {L : Form X} {M : Form Y} (e : L.Interval M)
    (h : ∀ U, (m.form L).d (m.g.sub U) = L.d U) (V) :
    (m.form M).d (m.g.sub V) = M.d V := by
  obtain ⟨q,e⟩ := e
  have g := h (q.pull V)
  rw [m.exactG.sub_sq_pull, (m.segment e).d_pull, m.exactG.sq_lo, e.d_pull, h,
    ← EReal.coe_toReal (L.d_ne_top _) e.lo] at g
  exact (EReal.addLECancellable_coe _).inj_right.mp g

namespace ReSeed

variable {g : Gen} {R : Arith} (s : ReSeed g R) (E : Envelope s.proto)

private def pair : Pairing E.R R s.F.toAF := fun _ L M =>
  ∃ x : s.Sym _, E.form x = L ∧ x.val = M

private theorem additive : (pair s E).Additive := by
  rintro X Y _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
  exact ⟨s.add x y,E.form_plus x y,rfl⟩

private theorem same : (pair s E).SameDegree := by
  rintro X _ _ ⟨x,rfl,rfl⟩ U _
  exact (E.d_eq x U).symm

private theorem monoidal : (pair s E).Monoidal s.F.monoidal where
  unit := ⟨s.unit,E.form_unit,rfl⟩
  tensor := by
    rintro X Y _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨s.mul x y,E.form_tensor x y,rfl⟩

private theorem spans : (pair s E).Spans := by
  intro Y M
  obtain ⟨X,x,h⟩ := E.interval M
  exact ⟨X,E.form x,⟨_,x,rfl,rfl⟩,h⟩

private theorem exists' :
    ∃ T : Restriction s.F s.p, ∀ κ, ℵ₀ ≤ κ → g.G.SizeLE κ →
      (∀ X, #(s.Sym X) ≤ κ) → T.over.toArith.C.SizeLE κ := by
  obtain ⟨E,k⟩ := envelopeAPI.exists_envelope s.proto
  obtain ⟨m,h⟩ := @LiftAPI.map LiftAPI.proved E.R R s.F (pair s E) s.exact s.rank
    (additive s E) (same s E) (spans s E) (monoidal s E)
  have eq {X} (x : s.Sym X) : m.map.form (E.form x) = x.val := h ⟨x,rfl,rfl⟩
  refine ⟨⟨E.over,m,?_,?_,?_⟩,k⟩
  · intro Y M
    obtain ⟨_,x,i⟩ := E.interval M
    refine interval_d m.map.toAddMap i (fun U => ?_)
    rw [eq,E.d_eq]; rfl
  · intro X M hx
    exact ⟨_,eq ⟨M,hx⟩⟩
  · intro Y M
    obtain ⟨_,x,i⟩ := E.interval M
    refine ⟨_,E.form x,?_,i⟩
    dsimp only
    rw [eq]
    exact x.2

end ReSeed

public theorem RestrictAPI.proved : RestrictAPI where
  restrict g F p he hr h := ReSeed.exists' (g := g) ⟨F,p,he,hr,h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
