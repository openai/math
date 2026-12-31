module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Straight

/-!
# Unary families, generic rank and saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {x y : F}

namespace Straight

variable [F.Sound] [BasicAPI] (h : F.Straight i x) (k : F.Straight i y)
include h k

lemma band_gap (a) : F.band i a x y = F.len i a x y := by
  apply (ENNReal.add_left_inj ((h.inf k).narrow.small.finite (wp i a 1) ⊥).ne).mp
  conv_lhs => rw [← (h.inf k).band]
  rw [← (F.band i a).split x bot_le, ← (F.len i a).split x bot_le, h.band]

lemma scale_gap (a b) : F.ell (wp i a b) x y = ofReal b * F.len i a x y := by
  apply (ENNReal.add_left_inj ((h.inf k).narrow.small.finite (wp i a b) ⊥).ne).mp
  rw [← (F.ell _).split x bot_le, (h.inf k).scale a b, ← mul_add,
    ← (F.len i a).split x bot_le, h.scale a b]

lemma reflect (g : ∀ a, F.len i a x y = 0) : x ≤ y :=
  F.reflect fun w => wp_eta i w ▸ by rw [h.scale_gap k, g, mul_zero]

lemma tendsto_gen :
    Tendsto (fun a => (F.len i a x y).toReal / a) atTop (𝓝 (gap (F.gen x) (F.gen y))) :=
  (F.basic.tendsto_gen i h.narrow.small y).congr (fun a => by rw [h.band_gap k])

omit h k

lemma iSup {ι : Sort*} {z : ι → F} (g : ∀ j, F.Straight i (z j))
    (b : F.Narrow i (⨆ j, z j)) : F.Straight i (⨆ j, z j) := by
  refine ⟨b, fun a b => ?_⟩
  let t : {u | F.Straight i u ∧ u ≤ ⨆ j, z j} → F := fun u => u.val
  have d : Directed (· ≤ ·) t := fun u v =>
    ⟨⟨_, u.prop.1.sup v.prop.1, sup_le u.prop.2 v.prop.2⟩, le_sup_left, le_sup_right⟩
  have e : (⨆ j, z j) = ⨆ j, t j :=
    le_antisymm (iSup_le fun j => le_iSup t ⟨_,g j,le_iSup z j⟩) (iSup_le fun u => u.prop.2)
  rw [e, F.lower _ d, F.lower _ d, ENNReal.mul_iSup]
  exact iSup_congr fun u => u.prop.1.scale a b

lemma iInf {ι : Sort*} [Nonempty ι] {z : ι → F} (g : ∀ j, F.Straight i (z j)) :
    F.Straight i (⨅ j, z j) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have k := iInf_le z j
  refine ⟨(g j).narrow.mono k, fun a b => ?_⟩
  let t : {u | F.Straight i u ∧ (⨅ j, z j) ≤ u} → F := fun u => u.val
  have d : Directed (· ≥ ·) t := fun u v =>
    ⟨⟨_, u.prop.1.inf v.prop.1, le_inf u.prop.2 v.prop.2⟩, inf_le_left, inf_le_right⟩
  have e : (⨅ j, z j) = ⨅ j, t j :=
    le_antisymm (le_iInf fun u => u.prop.2)
      (le_iInf fun n => iInf_le t ⟨_,g n,iInf_le z n⟩)
  have v : F.ell (wp i a b) (z j) (⨅ j, z j) =
      ofReal b * F.len i a (z j) (⨅ j, z j) := by
    rw [e, F.upper _ d, F.upper _ d, ENNReal.mul_iSup]
    exact iSup_congr fun u => (g j).scale_gap u.prop.1 a b
  apply (ENNReal.add_right_inj ((g j).narrow.small.finite (wp i a b) (⨅ j, z j)).ne).mp
  rw [(F.ell _).add k bot_le, v, ← mul_add, (F.len i a).add k bot_le, (g j).scale a b]

end Straight

/-- Unary actual cuts: generic images of unary families. -/
def Single (F : Fam D) (i : Bool) (z : F.Generic) : Prop :=
  ∃ x, F.Straight i x ∧ F.gen x = z

/-- Generic saturation in unary families: the largest such family below the
given bound, with generic ≤ the given generic cut. -/
def singleRep (F : Fam D) (i : Bool) (x : F) (z : F.Generic) : F :=
  ⨆ u : {u // F.Straight i u ∧ u ≤ x ∧ F.gen u ≤ z}, u.val

lemma le_singleRep (h : F.Straight i y) (k : y ≤ x) {z} (l : F.gen y ≤ z) :
    y ≤ F.singleRep i x z := le_iSup_of_le ⟨_,h,k,l⟩ le_rfl

lemma singleRep_le (F : Fam D) (i x z) : F.singleRep i x z ≤ x :=
  iSup_le fun y => y.prop.2.1

lemma singleRep_le_rep (F : Fam D) (i x z) : F.singleRep i x z ≤ F.rep z :=
  iSup_le fun y => F.le_rep_of y.prop.2.2

lemma gen_singleRep_le (F : Fam D) (i x z) : F.gen (F.singleRep i x z) ≤ z :=
  (F.gen_gc ..).mpr (F.singleRep_le_rep ..)

variable {u v : F.Generic}

lemma Straight.single (h : F.Straight i x) : F.Single i (F.gen x) := ⟨_, h, rfl⟩

lemma Single.actual (h : F.Single i u) : F.Actual u := by
  obtain ⟨x,-,rfl⟩ := h
  exact F.actual_gen _

variable [F.Sound] [BasicAPI]

lemma Narrow.singleRep (h : F.Narrow i x) (z) : F.Straight i (F.singleRep i x z) :=
  Straight.iSup (fun y => y.prop.1) (h.mono (F.singleRep_le ..))

lemma Single.gen_singleRep (h : F.Single i u) (k : F.Straight i x) (g : F.gen x = ⊤) :
    F.gen (F.singleRep i x u) = u := by
  obtain ⟨y,t,rfl⟩ := h
  have e : F.gen (y ⊓ x) = F.gen y := by rw [gen_inf, g, inf_top_eq]
  exact le_antisymm (F.gen_singleRep_le ..)
    (e.symm.trans_le (F.gen_mono (le_singleRep (t.inf k) inf_le_right e.le)))

lemma Single.inf (h : F.Single i u) (k : F.Single i v) : F.Single i (u ⊓ v) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,k,rfl⟩ := k
  rw [← F.gen_inf]
  exact (h.inf k).single

lemma single_iSup {ι : Sort*} {z : ι → F.Generic} (h : ∀ j, F.Single i (z j)) :
    F.Single i (⨆ j, z j) := by
  have k := F.straight_free i
  refine ⟨⨆ j, F.singleRep i F.free.val (z j),
    Straight.iSup (fun _ => k.narrow.singleRep _)
      (k.narrow.mono (iSup_le (fun _ => F.singleRep_le ..))), ?_⟩
  rw [gen_iSup]
  exact iSup_congr fun j => (h j).gen_singleRep k (F.basic.gen_model _)

lemma Single.sup (h : F.Single i u) (k : F.Single i v) : F.Single i (u ⊔ v) := by
  obtain ⟨x,h,rfl⟩ := h
  obtain ⟨y,k,rfl⟩ := k
  rw [← F.gen_sup]
  exact (h.sup k).single

lemma Broad.gen (h : F.Broad i x) : F.gen x = ⊤ := by
  obtain ⟨p,-,k⟩ := h
  exact top_unique ((F.basic.gen_scalar _).symm.trans_le (F.gen_mono k))

lemma Straight.band_off (h : F.Straight i x) (k : F.Straight i y) (b) :
    (F.band (!i) b x y).toReal = max b 0 * gap (F.gen x) (F.gen y) := by
  apply tendsto_nhds_unique (F.basic.tendsto_band (!i) b h.narrow.small y)
  refine (tendsto_const_nhds.mul (h.tendsto_gen k)).congr (fun a => ?_)
  rw [wp_flip, h.scale_gap k a b, ENNReal.toReal_mul, ENNReal.toReal_ofReal', mul_div_assoc]

lemma Straight.band_off_bot (h : F.Straight i x) (b) :
    (F.band (!i) b x ⊥).toReal = max b 0 * rk (F.gen x) := by
  rw [h.band_off (F.straight_bot i), gen_bot, gap_eq, sup_bot_eq, rk_bot, sub_zero]

lemma Narrow.beta_off (h : F.Narrow i x) (k : F.Broad i y) :
    F.beta (!i) x y = 0 := by
  obtain ⟨p,hp,X⟩ := h
  obtain ⟨q,hq,Y⟩ := k
  refine nonpos_iff_eq_zero.mp (((F.beta (!i)).mono X Y).trans ?_)
  have g := F.basic.beta_twist_self (!i)
    (show 0 ≤ (p:D) + q from add_nonneg hp.nonneg hq.nonneg) (F.line (-q:D))
  rw [F.basic.twist_line, add_neg_cancel_right, val_line, val_line, neg_neg,
    map_add, Pi.add_apply, hp.off, hq.off, add_zero, ENNReal.ofReal_zero] at g
  exact g.le

lemma Narrow.le_bd_iff (h : F.Narrow i x) (k : F.Broad i y) :
    x ≤ F.bd y ↔ F.beta i x y = 0 := by
  rw [F.basic.le_bd_iff, k.gen]
  refine ⟨fun p => p.2 i, fun p => ⟨le_top, fun j => ?_⟩⟩
  rcases show j = i ∨ j = !i by cases i <;> cases j <;> decide with e | e
  · exact e ▸ p
  · exact e ▸ h.beta_off k

lemma Straight.tendsto_beta (h : F.Straight i x) (k : F.Straight i y) (l : F.Broad i y) :
    Tendsto (fun a => (F.len i a x y).toReal) atTop (𝓝 (F.beta i x y).toReal) :=
  (F.basic.tendsto_beta i h.narrow.small l.large).congr (fun _ => by rw [h.band_gap k])

lemma Straight.le_bd_iff (h : F.Straight i x) (k : F.Straight i y) (l : F.Broad i y) :
    x ≤ F.bd y ↔ Tendsto (fun a => (F.len i a x y).toReal) atTop (𝓝 0) := by
  rw [h.narrow.le_bd_iff l, ← ENNReal.toReal_eq_toReal_iff' (F.basic.beta_finite i
    h.narrow.small l.large).ne ENNReal.zero_ne_top, ENNReal.toReal_zero]
  exact ⟨fun e => e ▸ h.tendsto_beta k l, tendsto_nhds_unique (h.tendsto_beta k l)⟩

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
