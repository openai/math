module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Full
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Bridge

/-!
# Narrow comparison

Two stages over `I,M`: source in `B`, target in `K`.
Solver may run in narrower choice `L` of low vocabulary generating
the same field. This comparison gives HC and externality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open Law

variable {N I M B K A E : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    [Tensor I] [Abel I] [Measured I] [TensorMeasured I]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
    [Tensor A] [Abel A] [Measured A]
    [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {i : TFun N I} {m : TFun N M} {b : TFun N B} {k : TFun N K} {e : TFun N E}

/-- Narrow comparison. -/
def Narrow (j : TFun A B) (s : Stage i m b) (t : Stage i m k) : Prop :=
  ∃ (L : Ac.{0}) (_ : Tensor L) (_ : Abel L) (_ : Measured L) (_ : TensorMeasured L)
    (l : TFun N L) (u : WireSquare l m),
    Slot l ∧ u.cut.range.attain = ⊤ ∧
      Solver j (s.narrow u).arena (t.narrow u).arena

abbrev Stage.post (s : Stage i m b) (v : WireSquare b e) : Stage i m e :=
  ⟨s.act.seq v,s.low.seq v⟩

abbrev Stage.change (s : Stage i m b) {a : TFun N A} (v : WireSquare a i) :
    Stage a m b :=
  ⟨v.seq s.act,s.low⟩

structure Aligned (s : Stage i m b) (t : Stage i m k)
    (v : WireSquare b e) (w : WireSquare k e) : Prop where
  act : v.cut.comp s.act.cut = w.cut.comp t.act.cut
  low : v.cut.comp s.low.cut = w.cut.comp t.low.cut

variable [CaptureAPI] [RankGenerationAPI] [PortExtension] [Calc]


theorem Narrow.hc [TensorMeasured A] [EnvelopeAPI]
    {t : Stage i m k} {j : TFun A K}
    (h : Narrow j t t)
    (hi : Slot i) (hk : Slot k)
    (c : CountableInterFilter (batteryFilter (len N)))
    (ht : t.Full) (hj : j.ArrowCofinal) : j.HC := by
  obtain ⟨_,_,_,_,_,_,_,hl,hu,h⟩ := h
  have := hk.all
  exact h.hc ((ht.narrow hu).detects hi hl hk c) hj

theorem Narrow.external
    {s : Stage i m b} {t : Stage i m k} {v : WireSquare b e} {w : WireSquare k e}
    {j : TFun A B}
    (h : Narrow j s t)
    (hi : Slot i) (hk : Slot k)
    (c : CountableInterFilter (batteryFilter (len N)))
    (ht : t.Full) (a : Aligned s t v w)
    (ext : (j.seq v.emb).External) :
    w.emb.External := by
  obtain ⟨_,_,_,_,_,_,u,hl,hu,h⟩ := h
  have := hk.all
  let r := (t.narrow u).post w
  exact h.external (v := v.arm) (w := w.arm) (e := r.arena) ((ht.narrow hu).detects hi hl hk c)
    ((s.narrow u).compatible hi.dense hl.dense r v
      (a.act.trans (t.act.seq_cut w).symm)
      (by
        change v.cut.comp (u.seq s.low).cut = ((u.seq t.low).seq w).cut
        simp only [WireSquare.seq_cut, ← WireSys.Emb.comp_assoc,a.low]))
    ((t.narrow u).compatible hi.dense hl.dense r w
      (t.act.seq_cut w).symm ((u.seq t.low).seq_cut w).symm)
    v.scales w.scales ext

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
