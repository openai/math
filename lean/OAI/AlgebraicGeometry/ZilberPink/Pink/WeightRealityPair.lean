module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AdjointProduct

/-!
# Pairs preserve varnish and frost
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Hodge
variable {G H : QGrp} (h : Hodge G) (k : Hodge H)

def pair : Hodge (G.pair H) where
  hom := (duo G H).toMonoidHom.comp (h.hom.prod k.hom)
  regular := (regular_duo ..).comp (h.regular.prodMk k.regular)

lemma pair_apply (s) : h.pair k s = both (h s) (k s) := rfl

lemma pair_fst (s) : h s = fst (h.pair k s) := by rw [pair_apply,fst_both]
lemma pair_snd (s) : k s = snd (h.pair k s) := by rw [pair_apply,snd_both]

variable {h k} {U : G.QSub} {V : H.QSub}

lemma WeightReality.pair (v : h.WeightReality U) (w : k.WeightReality V) :
    (h.pair k).WeightReality (U.cross V) where
  conn := conn_pair _ _ v.conn w.conn
  drop := v.drop.cross w.drop
  real t := by
    simp only [QSub.mem_cross,map_mul,map_inv,Hom.gal,pair_apply,fst_both,snd_both]
    exact ⟨v.real t,w.real t⟩
  shape := by
    refine (h.pair k).shape_of_test (v.drop.cross w.drop).normal (fun i X hX hn => ?_)
    change _ ∧ _ ∧ _ ∧ (X ∈ (U.cross V).skin ↔ _) ∧ (X ∈ (G.pair H).unipRad.skin ↔ _)
    rw [rind_pair,QSub.skin_cross,QSub.skin_cross]
    have h₁ := v.shape.test (X := fst.d X)
      ((h.pair k).map_adj_piece fst h (pair_fst h k) i ⟨_,hX,rfl⟩)
    have h₂ := w.shape.test (X := snd.d X)
      ((h.pair k).map_adj_piece snd k (pair_snd h k) i ⟨_,hX,rfl⟩)
    by_cases hfst : fst.d X = 0
    · simp only [hfst,Submodule.zero_mem,true_and]
      exact h₂ (fun e => hn (d_ext (by rw [hfst,map_zero]) (by rw [e,map_zero])))
    by_cases hsnd : snd.d X = 0
    · simp only [hsnd,Submodule.zero_mem,and_true]
      exact h₁ hfst
    obtain ⟨a,b,c,l,m⟩ := h₁ hfst
    obtain ⟨-,-,-,l',m'⟩ := h₂ hsnd
    exact ⟨a,b,c,(and_congr l l').trans (by simp),(and_congr m m').trans (by simp)⟩

lemma Frost.pair (u : h.Frost) (v : k.Frost) (cg : G.Conn) (ch : H.Conn) :
    (h.pair k).Frost := by
  obtain ⟨R,q,hq⟩ := G.exists_red_quotient
  obtain ⟨T,r,hr⟩ := H.exists_red_quotient
  obtain ⟨A,a,ha⟩ := R.exists_adjoint
  obtain ⟨B,b,hb⟩ := T.exists_adjoint
  rw [frost_iff cg hq ha] at u
  rw [frost_iff ch hr hb] at v
  rw [frost_iff (conn_pair _ _ cg ch) (Hom.RQ.cross hq hr) (ha.cross hb),
    pair_apply,Hom.cross_both,Hom.cross_both]
  exact ⟨u.1.both v.1,noCompact_pair
    (ha.crest (q.conn hq.1 cg) hq.red) (hb.crest (r.conn hr.1 ch) hr.red) u.2 v.2⟩
