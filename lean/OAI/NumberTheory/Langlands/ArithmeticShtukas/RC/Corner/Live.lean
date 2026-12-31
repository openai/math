module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Power
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
public import OAI.NumberTheory.Langlands.WireSquare.ModelTI
import OAI.NumberTheory.Langlands.LawReverse

/-!
A live corner gives power (uniform narrow comparison) in all intermediate
stages satisfying the arrow condition. We only use this either for the
generics themselves, or (when the corner is at the old arithmetic) to
deduce unary HC.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
open ArithmeticIntersections Law
open scoped Ac

theorem neutral_scales (R : Arith) [R.NeutralTensor] : R.nGenT.Scales 1 :=
  AF.scales_one_iff.mpr ⟨R.exact_nGen, fun _ => rfl⟩

variable {N M : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    {m : TFun N M} {R : Arith} [R.NeutralTensor] (c : Corner R m)

abbrev wireGen := c.wire.seq R.nGenT

@[instance_reducible]
def top (sc : c.emb.Scales 1) : Stage c.wire m c.wireGen :=
  ⟨.post _ _ (neutral_scales R),⟨c.emb,c.iso,sc⟩⟩

def Live : Prop :=
  ∀ {B : Ac.{0}} [Abel B] [Tensor B] [Measured B] [TensorMeasured B]
    {b : TFun N B} (sc : c.emb.Scales 1) (p : Stage c.wire m b)
    (v : WireSquare b c.wireGen),
    (∃ i, (p.act.seq v).Agrees (c.top sc).act i) →
    (∃ i, (p.low.seq v).Agrees (c.top sc).low i) →
    p.act.emb.ArrowCofinal →
    Power p

variable {c}

omit [TensorMeasured M] [Abel N] [Measured N] in
private theorem seq_refl {A : Ac.{0}} [Abel A] [Tensor A] [Measured A]
    {a : TFun N A} (s : WireSquare a m) :
    ∃ i, (s.seq (.refl _)).Agrees s i := by
  refine ⟨(TI.refl s.emb).copyEnds (TFun.seq_id _).symm rfl,fun X => ?_⟩
  change aid _ ≫ₐ (s.iso.app X).hom = (s.iso.app X).hom ≫ₐ aid _
  simp

theorem Live.top (h : c.Live) (sc : c.emb.Scales 1) (co : R.nGenT.ArrowCofinal) :
    Power (c.top sc) :=
  h _ _ (.refl _) (seq_refl _) (seq_refl _) co

omit [TensorMeasured M] in
private theorem act_cofinal (s : WireSquare c.wire m)
    (wx : c.wire.Scales 1) (hm : m.ArrowCofinal) : s.emb.ArrowCofinal := by
  refine ⟨s.scales, fun {U V} g => ?_⟩
  obtain ⟨b,X,Y,hb,f,e,d,he⟩ := hm.cofinal g
  refine ⟨c.wire b,c.wire X,c.wire Y, (wx.len_eq b).trans hb,c.wire.map f,
    ((tLeft U).iso (s.iso.app b)).trans (e.trans (s.iso.app X).symm),
    ((tLeft V).iso (s.iso.app b)).trans (d.trans (s.iso.app Y).symm), ?_⟩
  change g ▷ₐ _ ≫ₐ V ◁ₐ _ ≫ₐ d.hom ≫ₐ (s.iso.app Y).inv =
    (U ◁ₐ _ ≫ₐ e.hom ≫ₐ (s.iso.app X).inv) ≫ₐ (c.wire.seq s.emb).map f
  rw [← Mor.seq_assoc,wr_seq_wl,← wl_seq_wr,Mor.seq_assoc,← Mor.seq_assoc _ d.hom,he]
  have k : m.map f ≫ₐ (s.iso.app Y).inv =
      (s.iso.app X).inv ≫ₐ (c.wire.seq s.emb).map f := s.iso.symm.natural _
  simp only [Mor.seq_assoc, k]

omit [TensorMeasured M] [Measured N] [Abel M] [Measured M] in
private theorem wire_unique (eqv : c.wire.IsEquiv)
    {S : WireSys N} (f g : c.wire.wireSys.Emb S) : f = g := by
  refine WireSys.Emb.ext (fun {X} p => ?_)
  obtain ⟨q,rfl⟩ := eqv.sub_surjective p
  have e : c.wire.wireSys.map q.incl ⊤ = c.wire.sub q :=
    Mor.push_top (c.wire.map q.incl)
  rw [← e]
  simp

variable [TensorMeasured N]
private theorem wide (p : Stage c.wire m m)
    (hp : p.low = .refl m)
    (x : WireSquare (.id N) c.wire) : (p.change x).Full := by
  apply top_unique
  intro X q hq
  apply WireSys.Sub.le_attain
  have h : p.low.cut.range ≤
      ((p.change x).act.cut.range ⊔ (p.change x).low.cut.range) := le_sup_right
  apply h
  rw [hp,WireSquare.refl_cut]
  exact (WireSys.Emb.id _).app_mem_range q

variable [HasWireExtensions.{0}] [PortCriterion] [PortExtension] [CaptureAPI]
    [Calc] [RankGenerationAPI] [EnvelopeAPI]

theorem Live.unary (h : c.Live)
    (eqv : c.wire.IsEquiv) (wx : c.wire.Scales 1) (sc : c.emb.Scales 1)
    (sn : Slot (.id N)) (sm : Slot m) (inter : CountableInterFilter (batteryFilter (len N))) :
    m.HC := by
  let x := WireSquare.base _ wx
  obtain ⟨s,hs,_⟩ := WireSquare.reverse_equiv eqv wx
  let p : Stage c.wire m m := ⟨s.seq (.base _ sm.scales), .refl _⟩
  have co := act_cofinal p.act wx sm.cofinal
  have d : c.wire.SubquotDense := by
    intro Y
    obtain ⟨X,⟨i⟩⟩ := eqv.essSurj Y
    exact ⟨X,_,aid _,i.hom,(IsoA.refl _).hom_monic,i.hom_epic⟩
  have pow : Power p :=
    h sc _ (c.top sc).low
      (WireSquare.exists_ti d (wire_unique eqv _ _))
      (WireSquare.exists_ti sm.dense (by simp [p])) co
  have nar :=
    pow sn sm x (TFun.external_equiv eqv wx) (p.change x)
      (v := .refl _) (w := .refl _) ⟨rfl,rfl⟩
  exact TFun.HC.of_seq (nar.hc sn sm inter (wide p rfl _) co) hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
