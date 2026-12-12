module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.CharacterSymmetry
public import OAI.AlgebraicGeometry.ZilberPink.Pink.WeilDecomposition
public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate
public import OAI.AlgebraicGeometry.ZilberPink.Pink.RealTwist
import OAI.AlgebraicGeometry.ZilberPink.Pink.TwistReductivity
import OAI.AlgebraicGeometry.ZilberPink.Pink.CompactTwists

/-!
# Pure groups with Cartan axiom.
If rich (full MT), one gets Frost including no compact
factor. Connected subgroups through a point are themselves
pure and have Cartan axiom.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

lemma score_eq : score = (Units.mk0 2 (by norm_num),Units.mk0 2 (by norm_num)) * iDel :=
  Prod.ext (Units.ext rfl) (Units.ext (mul_neg (2 : ℂ) Complex.I).symm)

namespace Hodge

variable {G H : QGrp} {h : Hodge G} {k : Hodge H}

namespace PureWeights
variable (s : h.PureWeights)
include s

lemma cool : RealTwist (h iDel) := ⟨s.real_i,s.sq_i⟩

lemma still_i (X) : G.ad (h iDel) X = X ↔ X ∈ h.still := by
  rw [← h.axis_zero s.types]
  change _ ↔ X - G.ad (h score) X = 0
  rw [sub_eq_zero,score_eq,map_mul,map_mul, Module.End.mul_apply,
    (center_iff s.conn _).mp (s.diag _), eq_comm]

lemma center_i (c : h iDel ∈ Subgroup.center G) (t) : h t ∈ Subgroup.center G := by
  rw [center_iff s.conn] at *
  exact fun X => (h.mem_still _).mp ((s.still_i _).mp (c X)) t

lemma trivial (hr : h.Rich) (hz : G.Centerless) (ct : G.Cartan (h iDel)) (w : G.CompactType) :
    Subsingleton G := by
  have l : h.mumfordTate ≤ ⊥ := (h.pigment_le _).mpr fun t => (QSub.mem_bot _).mpr
    (Subgroup.mem_bot.mp (hz.le (s.center_i (s.cool.center_of_compact s.conn ct w) t)))
  rw [hr] at l
  have e (x : G) : x = 1 := (QSub.mem_bot _).mp (l x.property)
  exact ⟨fun x y => (e x).trans (e y).symm⟩

lemma no_compact (hr : h.Rich) (hz : G.Centerless) (ct : G.Cartan (h iDel)) :
    G.NoCompactFactor := by
  intro A f i e c
  have m : f.Factor i := ⟨e,c⟩
  exact (s.push (k := h.map f) f (fun _ => rfl) m.surj).trivial
    (hr.push f _ (fun _ => rfl) m.surj)
    (m.crest ⟨s.conn,s.red,hz⟩).centerless (m.cartan ct)

end PureWeights

structure CartanDatum (h : Hodge G) : Prop where
  silver : h.PureWeights
  chilly : CompactTwist silver.conn (h iDel)

lemma PureWeights.chrome (s : h.PureWeights) (f : h.Frost) : h.CartanDatum :=
  let ⟨_,_,ha⟩ := G.exists_adjoint
  ⟨s,(s.cool.cartan s.conn s.red ha).mp (f _ _ _ _ (rq_id s.red) ha).1⟩

lemma WeightReality.chrome {U : G.QSub} (v : h.WeightReality U) (f : h.Frost)
    {q : G.Hom H} (hq : q.RQ) : (h.map q).CartanDatum :=
  ((v.push (k := h.map q) q (fun _ => rfl) hq.1).silver hq.red).chrome
    (f.push v.conn q (fun _ => rfl) hq.1)

namespace CartanDatum

lemma frost (m : h.CartanDatum) (hr : h.Rich) : h.Frost := by
  obtain ⟨A,a,ha⟩ := G.exists_adjoint
  have s := m.silver
  have ct := (s.cool.cartan s.conn s.red ha).mpr m.chilly
  rw [frost_iff s.conn (rq_id s.red) ha]
  exact ⟨ct, (s.push (k := h.map a) a (fun _ => rfl) ha.1).no_compact
    (hr.push a _ (fun _ => rfl) ha.1) (ha.crest s.conn s.red).centerless ct⟩

lemma pull (m : k.CartanDatum) (f : G.Hom H) (e : ∀ t, k t = f (h t))
    (hf : Function.Injective f) (hc : G.Conn) : h.CartanDatum := by
  have s := m.silver
  have d := s.cool
  have q := m.chilly
  rw [e] at d q
  have c : RealTwist (h iDel) := by
    constructor
    · apply hf
      rw [f.gal,d.real]
    · rw [Subgroup.mem_center_iff]
      intro x
      apply hf
      rw [map_mul,map_mul,map_mul,Subgroup.mem_center_iff.mp d.center (f x), map_mul]
  have hr := c.red hc s.red f hf d q
  have hi : f.pull H.unipRad = G.unipRad := by
    rw [G.red_iff.mp hr, H.red_iff.mp s.red, ← f.push_bot, f.pull_push hf]
  exact ⟨(s.varnish.pull f e hf hc hi).silver hr,q.pull f hf⟩

end CartanDatum

lemma CartanDatum.frost_rq {f : G.Hom H} (hc : G.Conn) (rich : h.Rich)
    (hb : f.RQ) (s : (h.map f).CartanDatum) : h.Frost := by
  have ft := s.frost (rich.push f (h.map f) (fun _ => rfl) hb.1)
  obtain ⟨A,a,ha⟩ := H.exists_adjoint
  exact (frost_iff hc hb ha).mpr (ft _ _ _ _ (rq_id s.silver.red) ha)

lemma WeightReality.pull_chrome {V : H.QSub} (v : k.WeightReality V) (w : k.Frost)
    (f : G.Hom H) (e : ∀ t, k t = f (h t))
    (hf : Function.Injective f) (hc : G.Conn) :
    h.WeightReality (f.pull V) ∧ (h.Rich → h.Frost) := by
  obtain ⟨R,q,hq⟩ := H.exists_red_quotient
  let b := q.comp f
  have s : (h.map b.toIm).CartanDatum := (v.chrome w hq).pull b.im.inc
    (fun t => congrArg q.hom (e t)) b.im.injective (b.conn_im hc)
  have hr := f.pull_rind hf hq s.silver.red
  refine ⟨v.pull f e hf hc hr,fun rich => ?_⟩
  have hb : b.toIm.RQ := by
    refine ⟨b.surj_toIm,fun g => ?_⟩
    rw [← b.im.injective.eq_iff,map_one]
    change q (f g) = 1 ↔ g ∈ G.unipRad.inside
    rw [← hr,f.mem_pull]
    exact hq.2 _
  exact CartanDatum.frost_rq hc rich hb s
