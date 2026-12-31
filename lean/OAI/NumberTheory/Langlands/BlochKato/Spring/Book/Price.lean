module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Book
import OAI.NumberTheory.Langlands.RankedSamples
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Concave.MoreauSlope

/-!
# Prices are linear on the flags we need
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open _root_.Filter Topology
open scoped NNReal ENNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Book
variable (T : Book L)

def mix (p : Weight) := p.an • T.h + p.bn • T.v

structure Priced (X : Score2 L) : Prop where
  hor : X ∈ T.h.potential.dom
  ver : X ∈ T.v.potential.dom
  mem (p) : X ∈ (T.B p).potential.dom
  val (p) : (T.B p).potential X =
    p.a * T.h.potential X + p.b * T.v.potential X

end Book

namespace Book.Strong

variable {T : Book L} (h : T.Strong)
include h
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]


omit [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}] in
private lemma at_cut (p : Weight) {x} (hx : T.R x) :
    T.B p x = T.mix p x := by
  rw [Book.mix, Degree.add_apply,Degree.smul_apply,Degree.smul_apply]
  nth_rw 1 [← EReal.coe_toReal ((T.B p).ne_top x) (h.regular p hx).finite]
  rw [h.price p hx, EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    EReal.coe_toReal (T.h.ne_top _) (h.hor hx).finite,
    EReal.coe_toReal (T.v.ne_top _) (h.ver hx).finite]
  rfl

lemma mixl (p) : (T.mix p).hn.L2 :=
  (Degree.pf _ ((T.h.pf h.hl).smul_l2 p.an)).add_l2 ((T.v.pf h.vl).smul_l2 p.bn)

lemma mix (p) :
    ((T.h.pairWith T.v).mix p.a p.b).Same (T.mix p).potential :=
  (T.h.pf h.hl).pair_mix h.vl (a := p.an) (b := p.bn) p.ha p.hb

private lemma priced {X : Score2 L} (hx : ∀ t, T.R (X.ge t))
    {p} (f : X ∈ (T.B p).potential.dom) : T.Priced X := by
  have eq (q) : (T.B q).lovasz X = (T.mix q).lovasz X := by
    have : (T.B q).layer X = (T.mix q).layer X := by
      funext t
      rw [Degree.layer,Degree.layer,h.at_cut q (hx t), h.at_cut q h.top]
    rw [Degree.lovasz,Degree.lovasz,this]
  have iff (q) : X ∈ (T.B q).potential.dom ↔
      X ∈ T.h.potential.dom ∩ T.v.potential.dom := by
    rw [((T.B q).pf (h.bl q)).mem_dom, eq, ← ((T.mix q).pf (h.mixl q)).mem_dom,
      ← (h.mix q).1]
    rfl
  obtain g := (iff p).mp f
  refine ⟨g.left, g.right, fun q => (iff q).mpr g, fun q => ?_⟩
  rw [((T.B q).pf (h.bl q)).val, eq, ← ((T.mix q).pf (h.mixl q)).val]
  exact ((h.mix q).2 g).symm.trans ((T.h.pairWith T.v).mix_apply q.ha q.hb X)

lemma priced_hn (p) : T.Priced (T.B p).hn2 := by
  refine h.priced ?_ (((T.B p).pf (h.bl p)).hn_mem)
  intro t
  rw [(T.B p).hn2_eq (h.bl p)]
  exact (h.reg p _).mp ((T.B p).ef.regular_ge t (h.bl p))

lemma priced_prox (p) {t : ℝ} (ht : 0 < t) (X) :
    T.Priced ((T.B p).potential.prox t X) := by
  let g := (T.B p).potential
  refine h.priced ?_ (g.prox_mem ht X)
  intro z
  exact (h.reg p _).mp (((T.B p).sf (h.bl p)).regular_level
    (g.regular_prox ht X) ((g.prox t X).ge_mem_levelSet z))

end Book.Strong

end OAI.NumberTheory.Langlands.BlochKato.Spring
