module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeightRealityMap
public import OAI.AlgebraicGeometry.ZilberPink.Pink.SimpleFactors

/-!
# Checking the pure-adjoint clauses
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H J : QGrp}

namespace QGrp

lemma Hom.mem_center (f : G.Hom H) (hf : Function.Surjective f)
    {g} (hg : g ∈ Subgroup.center G) : f g ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff,hf.forall]
  intro x; rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hg x]

lemma Hom.kernel_red (f : G.Hom H) (hf : Function.Surjective f)
    (hr : H.Red) : G.unipRad ≤ f.kernel := by
  rw [kernel,← push_le, f.push_rind hf,H.red_iff.mp hr]

abbrev Hom.RQ (q : G.Hom H) := q.QuotientBy G.unipRad.sub

lemma eq_bot_of_drop (hr : G.Red) {S : G.QSub} (hs : S.Drop) :
    S = ⊥ := bot_unique (hs.le.trans_eq (G.red_iff.mp hr))

lemma rq_id (hr : G.Red) : G.id.RQ := by
  unfold Hom.RQ
  rw [G.red_iff.mp hr]
  exact ⟨fun g => ⟨g,rfl⟩, fun g => (QSub.mem_bot g).symm⟩

lemma Hom.QuotientBy.red_factor {q : G.Hom H} (hq : q.RQ)
    (f : G.Hom J) (h : G.unipRad ≤ f.kernel) :
    ∃ g : H.Hom J, g.comp q = f := by
  obtain ⟨g,e⟩ := q.factor hq.1 f (fun x hx => (f.mem_kernel _).mp (h ((hq.2 x).mp hx)))
  exact ⟨g,Hom.ext_fun e⟩

lemma through_head {A : QGrp} {q : G.Hom H} (hq : q.RQ) {a : H.Hom A} (ha : a.Adjoint)
    (f : G.Hom J) (hf : Function.Surjective f) (cj : J.AdjointReductive) :
    ∃ g : A.Hom J, f = g.comp (a.comp q) := by
  obtain ⟨g,rfl⟩ := hq.red_factor f (f.kernel_red hf cj.red)
  have hg : Function.Surjective g := Function.Surjective.of_comp (g := q) hf
  obtain ⟨j,e⟩ := a.factor ha.1 g (fun x hx =>
    Subgroup.mem_bot.mp (cj.centerless.le (g.mem_center hg ((ha.2 x).mp hx))))
  exact ⟨j, Hom.ext_fun (fun x => (e (q x)).symm)⟩

end QGrp

namespace Hodge

variable {h : Hodge G} {k : Hodge H}

lemma frost_of_all (hc : G.Conn)
    (hall : ∀ (J : QGrp) (f : G.Hom J), Function.Surjective f → J.AdjointReductive →
      J.Cartan (f (h iDel)) ∧ J.NoCompactFactor) :
    h.Frost :=
  fun _ _ q a hq ha => hall _ (a.comp q) (ha.1.comp hq.1)
    (ha.crest (q.conn hq.1 hc) hq.red)

lemma from_head (hc : G.Conn)
    {A : QGrp} {q : G.Hom H} (hq : q.RQ) {a : H.Hom A} (ha : a.Adjoint)
    (hct : A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor)
    (J : QGrp) (f : G.Hom J) (hf : Function.Surjective f) (cj : J.AdjointReductive) :
    J.Cartan (f (h iDel)) ∧ J.NoCompactFactor := by
  have ca := ha.crest (q.conn hq.1 hc) hq.red
  obtain ⟨g,rfl⟩ := through_head hq ha f hf cj
  have hg : Function.Surjective g := Function.Surjective.of_comp (g := a.comp q) hf
  obtain ⟨i,hi⟩ := ca.factor g hg
  exact ⟨hi.cartan hct.1,ca.noCompact_quotient hct.2 g hg⟩

lemma frost_iff (hc : G.Conn)
    {A : QGrp} {q : G.Hom H} (hq : q.RQ) {a : H.Hom A} (ha : a.Adjoint) :
    h.Frost ↔ A.Cartan (a (q (h iDel))) ∧ A.NoCompactFactor :=
  ⟨fun hf => hf _ _ q a hq ha, fun he => frost_of_all hc (from_head hc hq ha he)⟩

lemma frost_crest (cg : G.AdjointReductive) :
    h.Frost ↔ G.Cartan (h iDel) ∧ G.NoCompactFactor := by
  have ha : G.id.Adjoint := ⟨fun y => ⟨y,rfl⟩,fun y => by
    rw [cg.centerless,Subgroup.mem_bot]; rfl⟩
  exact frost_iff cg.conn (rq_id cg.red) ha

lemma Frost.on_quotient (hs : h.Frost) (hc : G.Conn)
    (f : G.Hom J) (hf : Function.Surjective f) (cj : J.AdjointReductive) :
    J.Cartan (f (h iDel)) ∧ J.NoCompactFactor := by
  obtain ⟨R,q,hq⟩ := G.exists_red_quotient
  obtain ⟨A,a,ha⟩ := R.exists_adjoint
  exact from_head hc hq ha (hs _ _ q a hq ha) J f hf cj

lemma Frost.push (hs : h.Frost) (hc : G.Conn)
    (f : G.Hom H) (e : ∀ t, k t = f (h t)) (hf : Function.Surjective f) :
    k.Frost := by
  refine frost_of_all (f.conn hf hc) (fun _ g hg cj => ?_)
  rw [e]
  exact hs.on_quotient hc (g.comp f) (hg.comp hf) cj
