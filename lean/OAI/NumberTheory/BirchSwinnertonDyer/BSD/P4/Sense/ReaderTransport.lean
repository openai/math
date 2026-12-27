module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeRed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.PtZone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BreezeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AxBlock.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence

/-!
# Transport of arch slots

Observations of the arch slot are unchanged through support enlargement,
and compatible with reduction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {R : Realization} [R.World] {p : Nat.Primes}
section
variable {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable (S : Sense R p I)
variable {B : AxBlock (Refinement.Axis 0) J}

/-! ## Transporting columns -/

section
variable {x : Wrd I} {j : I}
variable {ps : List (Cut (STw p I))}

abbrev archZone (j : I) (c : Cut ℝ) := (WKey.pin j (.infinite ()) c).zone

abbrev ArchBound (S : Sense R p I) (ps : List (Cut (STw p I))) (j : I) (c : Cut ℝ) :=
  S.Restr ((archZone j c).scuts p) ps

omit [Finite I] [LinearOrder I] in
private lemma archZone_wf (c) : (archZone j c).WFAt p :=
  ⟨by simp, c, le_rfl⟩

omit [Finite I] [LinearOrder I] in
private lemma fits_col (c) (i : x.ι) :
    ∀ k ∈ (WOp.colAt x j i 0).keys, (archZone j c).Fits k :=
  (WOp.single_colAt x j i 0).fits ⟨c,le_rfl⟩

lemma pt_grow_prismC {e} (h : S.B.Sub e B)
    (hx : x.axes ⊆ {j}) (i : x.ι)
    {qs : List (Cut (STw p J))} {c}
    (src : S.ArchBound ps j c) (tgt : (S.withB B).ArchBound qs (e j) c)
    (reg : QSlot.Regular (S.X 1) ps)
    (d : (S.grow e h 1).Descends ps qs)
    (dx : (S.grow e h x).Descends ps qs)
    (v : Pt (S.slot 1 ps)) :
    ((S.grow e h x).qslot dx).pt (v.ap (S.prismC ps x j i)) =
    (((S.grow e h 1).qslot d).pt v).ap
      ((S.withB B).prismC qs (x.reaxis e) (e j) i) := by
  have hy : (x.reaxis e).axes ⊆ {e j} := by
    rw [WW.axes_reaxis, ← Set.image_singleton]
    exact Set.image_mono hx
  refine Pt.eq_of_le ?_ rfl
  simp only [prismC,WOp.still, Sat.ap_nat]
  exact S.pt_eval_grow_le e h reg d dx (archZone_wf c) src tgt
    ((WOp.colAt_avail hx i 0).ready _) ((WOp.colAt_avail hy i 0).ready _)
    (fits_col c i) (fits_col (x := x.reaxis e) (j := e j) c i)
    (fun g _ => by rw [← WOp.colAt_reaxis,WOp.testMat_reaxis])
    _ _ (by simp) v

lemma pt_red_prismC {n} (h : n ≤ S.n)
    (hx : x.axes ⊆ {j}) (i : x.ι)
    {c}
    (src : S.ArchBound ps j c) (tgt : (S.withN n).ArchBound ps j c)
    (reg : QSlot.Regular (S.X 1) ps)
    (d : (S.red h 1).Descends ps ps)
    (dx : (S.red h x).Descends ps ps)
    (v : Pt (S.slot 1 ps)) :
    ((S.red h x).qslot dx).pt (v.ap (S.prismC ps x j i)) =
    (((S.red h 1).qslot d).pt v).ap ((S.withN n).prismC ps x j i) := by
  refine Pt.eq_of_le ?_ rfl
  simp only [prismC,WOp.still, Sat.ap_nat]
  exact S.pt_eval_red_le h reg d dx (archZone_wf c) src tgt
    ((WOp.colAt_avail hx i 0).ready _) ((WOp.colAt_avail hx i 0).ready _)
    (fits_col c i) (fits_col c i) (fun _ _ => rfl) _ _ le_rfl v

end

lemma regular_one (x) (z) : QSlot.Regular (S.X x) [z] :=
  QSlot.regular_singleton.mpr (S.reg _ _)

end

variable (S : Sense R p Unit)
variable (w : Wrd Unit)
variable {s t : ℝ} {D : Pole} {z : Cut (STw p Unit)}

abbrev widthCut (s t : ℝ) : Cut ℝ := ⟨(t-s)⁺,posPart_nonneg _⟩

lemma arch_bound (h : STw.Files p (AP s t) D z) :
    S.ArchBound [z] () (widthCut s t) := by
  have e : z = STw.ordPin p () (WKey.duration (.infinite ()) (widthCut s t)) := by
    apply Subtype.ext
    rw [h.eq]
    change STw.path p (AP s t).depth = _
    rw [AP,Pane.band_depth]; exact STw.ofTT_unary ..
  rw [e]
  exact fun _ => QSlot.Restr.refl _ _

section Reduction

variable {n} (k : n ≤ S.n)

lemma red_descends_one (z) :
    (S.red k w).Descends [z] [z] :=
  S.red_descends k w (S.regular_one _ _) ((S.withN n).regular_one _ _)

lemma pt_red_sample (h : STw.Files p (AP s t) D z) (i) :
    ((S.red k w).qslot (S.red_descends_one w k z)).pt (S.samplePt w s t D z i) =
    (S.withN n).samplePt w s t D z i := by
  rw [samplePt, S.pt_red_prismC k (unary_axes w) _ (S.arch_bound h)
      ((S.withN n).arch_bound h) (S.regular_one _ _) (S.red_descends_one 1 k z), samplePt]
  exact congrArg (Pt.ap _) (S.breeze.txn_fp (S.red k 1) (S.withN n).breeze
    (S.red_breeze k) h h (S.red_descends_one _ k z) _)

/-- Compatibility of the plate through reduction, assuming sections
are represented at source precision. -/
lemma imprint_red (h : STw.Files p (AP s t) D z)
    (rep : (reps _).essImage ((Γ (S.X w)).obj (STw.path p D))) :
    (S.imprint w s t D z).push ((S.eyeRed k).app _) = (S.withN n).imprint w s t D z :=
  imprint_push h (S.channels_red k)
    (S.red k w) (S.red_descends_one _ k z) rfl _
    (S.epi_redApply k rep)
    (fun i => ⟨i,S.sampleEye_red w s t k i,S.pt_red_sample w k h i⟩)

end Reduction

/-- Minimal support on the axis. -/
abbrev tiny : Sense R p Unit := S.withB (S.B.only ())

omit [R.World] in
lemma tiny_sub : S.tiny.B.Sub (.refl Unit) S.B :=
  S.B.only_sub ()

lemma tiny_descends (z) :
    (S.tiny.grow _ S.tiny_sub w).Descends [z] [z] := by
  apply S.tiny.grow_descends _ _ _ (S.tiny.regular_one _ _) (S.regular_one _ _)
  rw [LegTwist.inflateTMap_refl]
  exact fun _ => Iff.rfl

attribute [local instance_reducible] AxBlock.spot

lemma tiny_breeze (a v) :
    (S.tiny.grow _ S.tiny_sub 1).pt (S.tiny.breeze.pt a v) =
      S.breeze.pt a v := by
  rw [breeze_eq,breeze_eq,breezeCore_pt,breezeCore_pt,grow_base]
  have eq :=
    (R.refine p).agree_grow S.n S.tiny_sub
      ((R.wireTxn (p.val ^ S.n) S.tiny.B.ord () (x := S.dir) rfl).pt a v)
  rw [R.grow_wireTxn] at eq
  exact congrArg S.basePt eq.symm

private lemma pt_tiny_sample (h : STw.Files p (AP s t) D z) (i) :
    ((S.tiny.grow _ S.tiny_sub w).qslot (S.tiny_descends w z)).pt
        (S.tiny.samplePt w s t D z i) =
    S.samplePt (w.reaxis (.refl Unit : Unit ↪ Unit)) s t D z i := by
  rw [samplePt, S.tiny.pt_grow_prismC S.tiny_sub (unary_axes w) _ (S.tiny.arch_bound h)
      (S.arch_bound h) (S.tiny.regular_one _ _) (S.tiny_descends 1 z), samplePt]
  exact congrArg (Pt.ap _) (S.tiny.breeze.txn_fp (S.tiny.grow _ S.tiny_sub 1)
    S.breeze S.tiny_breeze h h (S.tiny_descends 1 z) _)

/-- Independence of supporting set. -/
lemma imprint_tiny (h : STw.Files p (AP s t) D z) :
    S.tiny.imprint w s t D z = S.imprint w s t D z := by
  let w' := w.reaxis (.refl Unit : Unit ↪ Unit)
  have e₁ : S.tiny.imprint w s t D z = S.imprint w' s t D z := by
    rw [← Subobject.push_id (S.tiny.imprint w s t D z)]
    exact imprint_push h (S.tiny.channels_grow S.tiny_sub.subset)
      (S.tiny.grow _ S.tiny_sub w) (S.tiny_descends w z) (LegTwist.inflate_refl ..)
      _ (by infer_instance)
      (fun i => ⟨i,(Category.comp_id _).trans (Category.id_comp _).symm,S.pt_tiny_sample w h i⟩)
  have wt : w'.tree = w.tree :=
    eq_of_heq (WW.mk.inj (show WW.mk _ w'.tree = WW.mk _ w.tree from w.reaxis_id)).2
  let f : WTree (Unit × ℝ) w.ι → Subobject (S.eyeL w.ι s t) :=
    fun t' => S.imprint ⟨w.ι,t'⟩ s t D z
  exact e₁.trans (congrArg f wt)

lemma imprint_tiny_cut (h : STw.Files p (AP s t) D z) :
    S.tiny.imprint w s t D (APcut p s t) = S.imprint w s t D z := by
  have ez : z = APcut p s t := h.eq
  rw [← ez]
  exact S.imprint_tiny w h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
