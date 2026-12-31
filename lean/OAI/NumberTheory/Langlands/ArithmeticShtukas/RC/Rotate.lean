module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.FiniteLaw
public import OAI.NumberTheory.Langlands.WireSys.Model.ModelSquare

/-! Choosing the last axis. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve Filter

variable {D : Base} {T : Tower D} {L J : Type} {U : UFrame L}
  {z : L → J → T.Z}

def center (z : L → J → T.Z) (o : J) (i : L) (j : J) : T.Z :=
  z i j * (z i o)⁻¹

theorem center_self (o : J) (i) : center z o i o = 1 := mul_inv_cancel _

theorem center_escapes (o : J) (h : T.Escapes z U.f) :
    T.Escapes (center z o) U.f := by
  intro j j' hj
  apply (h j j' hj).congr
  intro i
  simp [center]


variable [Finite J]

theorem exists_last [Nonempty J] (h : T.Escapes z U.f) :
    ∃ o : J, ∀ j ≠ o, Tendsto (fun i => (center z o i j).1.toAdd) U.f atBot := by
  have h' : ∃ᶠ i in U.f, ∃ o, ∀ j, (z i j).1.toAdd ≤ (z i o).1.toAdd :=
    (Eventually.of_forall (fun i => Finite.exists_max (fun j => (z i j).1.toAdd))).frequently
  obtain ⟨o,ho⟩ := frequently_exists.mp h'
  refine ⟨o,fun j hj => (tendsto_neg_atTop_atBot.comp (h j o hj)).congr' ?_⟩
  exact ho.eventually.mono fun i hi => by
    simp only [Function.comp_apply, abs_of_nonpos (sub_nonpos.mpr (hi j)),neg_neg]
    rfl

variable [Serre.Available.{0}] [D.R.NeutralTensor] {m : T.unary.Model}
  {k : (T.prod J).Model} {s : WireSquare k.wire (m.diagonal U)}

theorem Places.centered [HasWireExtensions.{0}] (hp : Places k m z s) (o : J) :
    ∃ v : WireSquare (m.diagonal U) (m.diagonal U), Places k m (center z o) (s.seq v) := by
  obtain ⟨v,hv⟩ := m.pointwise m U (fun i => T.D.action.act ((z i o)⁻¹))
  refine ⟨v,fun j X p => ?_⟩
  rw [WireSquare.seq_cut,WireSys.Emb.comp_app,hp,hv]
  exact congrArg _ (funext (fun i => (T.D.action.act_mul_app ..).symm))

theorem Places.reframe (hp : Places k m z s) {L' : Type} {V : UFrame L'} (r : V.Reindex U) :
    Places k m (z ∘ r) (s.seq (m.reindexSquare r)) := by
  intro j X p
  rw [WireSquare.seq_cut,WireSys.Emb.comp_app,hp,m.reindexSquare_cut]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
