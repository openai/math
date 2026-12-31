module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Swivel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Comparison
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.AFExact

/-! External spectator on substring tapes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open CategoryTheory.Langlands
open ArithmeticIntersections Arith Toric
open scoped Ac
variable {B : Base} {L : ℝ} {E : B.R.Bundle}

@[implicit_reducible]
def Radii.withE (t : Radii B) (E : B.R.Bundle) : Radii B where
  obj w := (t.obj w).tensor E
  rad p u w := t.rad p u w ⊗ₐ aid _

lemma ext_map {A D : B.R.Bundle} (f : Mor A.obj D.obj) :
    (A.tensor E).map (D.tensor E) (f ⊗ₐ aid _) = A.map D f ⊗ₐ aid _ := by
  rw [Bundle.map_tensor,Bundle.map_aid]

lemma Radii.with_gen (t : Radii B) (p u w) :
    (t.withE E).gen p u w = t.gen p u w ⊗ₐ aid _ := ext_map _

lemma Radii.Square.withE {t : Radii B} {σ} (h : t.Square σ) : (t.withE E).Square σ where
  refl i j := by rw [with_gen, h.refl i j]; simp; rfl
  trans i j k l := by simp only [with_gen, tMap_seq_tMap, Mor.aid_seq, h.trans i j k l]
  comm i j k l m n := by simp only [with_gen,tMap_seq_tMap,h.comm i j k l m n]

lemma ext_rank {R : Arith} (A E : R.Bundle) : (A.tensor E).rank = A.rank * E.rank :=
  R.rank_tensor ..

lemma ext_deg {R : Arith} (A E : R.Bundle) :
    (A.tensor E).deg = A.rank * E.deg + A.deg * E.rank := by
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
  exact R.deg_tensor ..

lemma ext_rk {R : Arith} (A E : R.Bundle) (x : A.Cut) :
    rk (x.cyl E.gen) = rk x * E.rank := by
  rw [Sb.cyl, ← Sb.tensor_top,Sb.rk_tensor,Sb.rk_top]; rfl

lemma Radii.Spine.withE [NeutralTensor B.R] {t : Radii B} {σ c}
    (h : t.Spine σ c) (e : Alive E) :
    (t.withE E).Spine σ (c * E.rank) where
  toSquare := h.toSquare.withE
  rank u := (ext_rank ..).trans (by rw [h.rank u]; ring)
  neutral u := (h.neutral u).tensor e.neutral
  pair i j k m n o := by
    rw [with_gen,with_gen,disjoint_iff]
    have r := tRight_exact E.gen
    have a := congrArg (tRight E.gen).sub (h.pair i j k m n o).eq_bot
    rw [r.sub_inf,r.sub_ker,r.sub_ker,AF.sub_bot] at a
    exact a


lemma Damped.withE {A D : B.R.Bundle} {f : Mor A.gen D.gen} {p l h}
    (m : Damped A D f p l h) :
    Damped (A.tensor E) (D.tensor E) (f ⊗ₐ aid _) p l h := by
  have e := Bundle.budget_zero.mpr E.integral_aid
  constructor
  · simpa using m.down.tensor e
  · obtain ⟨g,a,b,c⟩ := m.up
    refine ⟨g ⊗ₐ aid _, by rw [tMap_seq_tMap,a,Mor.aid_seq,tMap_aid]; rfl,
      by rw [tMap_seq_tMap,b,Mor.aid_seq,tMap_aid]; rfl,?_⟩
    simpa using c.tensor e


lemma ext_sum {R : Arith} {A : R.Bundle} {ι : Type*} (E : R.Bundle)
    (s : Finset ι) (f : ι → A.Cut) :
    (s.sup f).cyl E.gen = s.sup fun i => (f i).cyl E.gen := by
  classical
  unfold Sb.cyl
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, AF.sub_bot]
  | insert i s _ ih => rw [Finset.sup_insert, Finset.sup_insert,(tRight_exact _).sub_sup, ih]

namespace Reed

@[implicit_reducible] def withE (t : Reed B L) (E : B.R.Bundle) : Reed B L where
  g := t.g
  c := t.c * E.rank
  split := t.split
  wire := t.wire.withE E
  slot I := (t.slot I).withE E
  emit I w := t.emit I w ⊗ₐ aid E.obj
  res I K w := t.res I K w ⊗ₐ aid E.obj
  cross p I K w a b := (B.prime p).roll a b (t.S K w) (t.S I w) E (t.cross p I K w a b)

lemma amp_em (t : Reed B L) (I w) :
    (t.withE E).emitG I w = t.emitG I w ⊗ₐ aid _ := ext_map _

lemma amp_res (t : Reed B L) (I K w) :
    (t.withE E).resG I K w = t.resG I K w ⊗ₐ aid _ := ext_map _

lemma amp_t (t : Reed B L) (p u w) : (t.withE E).wire.gen p u w =
    t.wire.gen p u w ⊗ₐ aid E.gen := t.wire.with_gen ..

lemma amp_s (t : Reed B L) (I p u w) : ((t.withE E).slot I).gen p u w =
    (t.slot I).gen p u w ⊗ₐ aid E.gen := (t.slot I).with_gen ..

lemma Laws.withE [NeutralTensor B.R] {t : Reed B L}
    (h : t.Laws) (e : Alive E) : (t.withE E).Laws where
  spine := h.spine.withE e
  square I := (h.square I).withE
  pos := h.pos
  g_pos := h.g_pos
  c_pos := mul_pos h.c_pos e.pos
  pulse := h.pulse
  rank I _ u := (ext_rank ..).trans (show _ = t.c * E.rank * t.mass I by rw [h.rank I u]; ring)
  emit_rad I _ _ i j k := by
    rw [amp_em,amp_em,amp_t,amp_s,tMap_seq_tMap,tMap_seq_tMap,h.emit_rad I i j k]
  res_emit i j := by rw [amp_res,amp_em,amp_em,tMap_seq_tMap,h.res_emit i j,Mor.aid_seq]
  cross_emit i j k := Place.roll_run _ _ _ _ _ E (h.cross_emit i j k)
  together {s w} i j := by
    have eq : (fun I => ((t.withE E).emitG I w).range) =
        fun I => (t.emitG I w).range.cyl E.gen := by
      funext I
      rw [amp_em]
      exact ((tRight_exact _).sub_range _).symm
    rw [eq,←ext_sum,ext_rk,h.together i j]
    change _ = t.c * E.rank * ∑ I ∈ s, t.mass I
    ring
  damped I _ _ i j k := by
    rw [amp_s]
    exact (h.damped I i j k).withE

  price ℓ := by
    obtain ⟨C,hC⟩ := h.price ℓ
    refine ⟨C,fun I w i j => ?_⟩
    change -((t.S I w).tensor E).deg ≤ t.c * E.rank * t.mass I * _ * _
    rw [ext_deg,e.neutral.deg,mul_zero,zero_add,←neg_mul]
    exact (mul_le_mul_of_nonneg_right (hC I w i j) e.pos.le).trans (by apply le_of_eq; ring)
end Reed

namespace Cable
variable [NeutralTensor B.R] (t : Cable B L)

@[implicit_reducible] def amp (e : Alive E) : Cable B L where
  toReed := t.toReed.withE E
  p := t.p
  q := t.q
  hp := t.hp
  hq := t.hq
  apart := t.apart
  law := t.law.withE e

variable (e : Alive E)

lemma amp_head (u w) : (t.amp e).head u w = t.head u w ⊗ₐ aid E.gen :=
  t.toReed.amp_t ..
lemma amp_tail (u w) : (t.amp e).tail u w = t.tail u w ⊗ₐ aid E.gen :=
  t.toReed.amp_t ..
lemma amp_block (u z w) : (t.amp e).block u z w = t.block u z w ⊗ₐ aid E.gen := by
  rw [cut,cut,amp_head,amp_tail,tMap_seq_tMap,Mor.aid_seq]
lemma amp_emitG (I w) : (t.amp e).emitG I w = t.emitG I w ⊗ₐ aid E.gen :=
  t.toReed.amp_em ..
lemma amp_resG (I K w) : (t.amp e).resG I K w = t.resG I K w ⊗ₐ aid E.gen :=
  t.toReed.amp_res ..

lemma amp_late {u w} (hu : 0 ≤ u) (k : u ≤ w) :
    (t.amp e).late u w = t.late u w ⊗ₐ aid E.gen := by
  have hg := sub_nonneg.mpr k
  have h := add_sub_cancel u w
  apply (t.amp e).extend hg hu (sub_add_cancel _ _)
  · rw [(t.amp e).lh hu hg h.le,amp_head,tMap_seq_tMap,t.lh hu hg h.le]
    rw [Mor.aid_seq]; exact ((tRight E.gen).map_zero _ _).symm
  · rw [(t.amp e).lt' hu k,amp_tail,tMap_seq_tMap,t.lt' hu k,Mor.aid_seq,tMap_aid]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
