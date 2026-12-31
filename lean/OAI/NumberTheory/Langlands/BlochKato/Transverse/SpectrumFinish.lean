module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Compare

/-!
# Spectral projection

Remote comparison with scalar changes gives the recovery hypothesis
on spectra for a relative-slot change. Composite and prefix versions
follow by splicing.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


open Gauge TimeGroup
open scoped RealInnerProductSpace

local notation "κ" => kappa G

lemma Part.signal {f : Age G} {l} (h : Part f l) :
    Integrable (fun y => Age.rt y * l y) κ := by
  refine f.regular.integrable.mono'
    (Age.continuous_rt.aemeasurable.mul h.meas).aestronglyMeasurable ?_
  filter_upwards [h.bounds] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (Age.rt_pos y).le hy.1)]
  exact mul_le_mul_of_nonneg_left hy.2 (Age.rt_pos y).le

namespace Deck

variable {R : Radar F} {c : Corners F} {M N : F.Model}
variable (k : Deck c R)
include k

private lemma integ (h : Move M N) {f} (ht : B.score.Test f) :
    Integrable (fun y => Age.rt y * delta R.rel M N y * B.score.K f y) κ := by
  have ker : B.score.Kernel f (B.score.K f) := by
    rw [Age.Score.K,dite_eq_left ht]
    exact ht.choose_spec
  obtain ⟨C,b⟩ := ker.bounded
  obtain ⟨_,d⟩ := h.hop
  exact (k.cal.portion d.toStep).signal.mul_bdd ker.continuous.aestronglyMeasurable
    (c := C) (.of_forall b)

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [SecondCountableTopology G]
  [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]

variable (pr : ProjectionLaws R) (hb : B.score.Valid) (hk : B.goodᶜ.Finite)
    (aff : F.Affine) (cv : Covers B)
include pr hb hk aff cv

private lemma moves (h : Move M N)
    {g : Age G} (hc : g.Compact) (ht : B.score.Test g) :
    ⟪N.spectral ⊤ - M.spectral ⊤,B.score.vec g⟫ =
      ∫ y, Age.rt y * delta R.rel M N y * B.score.K g y ∂κ := by
  refine h.pieces k.adm (fun M N => ⟪N.spectral ⊤ - M.spectral ⊤,B.score.vec g⟫ =
      ∫ y, Age.rt y * delta R.rel M N y * B.score.K g y ∂κ) span_pos ?_ ?_ ?_
  · intro i q t M N u
    rw [aff.spectral_axis u.left.adm u.right.adm u.nonneg (B.age_lane ..)
      u.near F.rr.regular_top,sub_self,inner_zero_left]
    have b := k.cal.portion u.toStep
    rw [B.age_lane] at b
    symm
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [b.bounds] with y hy
    simp [le_antisymm hy.2 hy.1]
  · intro a f M N u hf
    have sh : Short a f := ⟨rel_pos u.toStep,hf⟩
    obtain ⟨C,r⟩ := k.compare (.of_affine aff hb.dense) pr hb.distant hk cv sh
    have b := k.cal.part u.toStep
    refine hb.relative _ _ sh.nn _ b.integrable b.bounds C (a+spanLen+1) _ span_pos ?_ g hc ht
    intro b far v nn pitch
    obtain ⟨D,w⟩ := r b v ⟨⟨nn,pitch⟩,far⟩
    refine ⟨D,fun t et => ?_⟩
    have s := Hop.scalar k.adm (sh.of_le et).cap u.left
    specialize w _ _ _ _ u (Hop.make (s.toStep.mono (B.rel.monotone et.2))
      u.cap s.left s.right)
    rw [aff.spectral_twist u.left.adm _ F.rr.regular_top,F.basic.rk_top,one_smul,
      B.cls_rel,add_sub_cancel_left] at w
    refine w.trans_eq ?_
    congr 2
    apply integral_congr_ae
    filter_upwards [k.cal.relFit.delta_twist (B.rel t) M] with y e
    rw [e,B.age_rel]
  · intro X Y Z u v d e
    have j := integral_add (k.integ u ht) (k.integ v ht)
    simp_rw [← add_mul,← mul_add,delta_trans] at j
    rw [j, ← d, ← e, ← inner_add_left,add_comm (_ - _),sub_add_sub_cancel]

lemma spectral (hm : M.Tame) {x} (hx : F.Regular x) {g : Age G}
    (hc : g.Compact) (ht : B.score.Test g) :
    ⟪M.spectral x - F.free.spectral x,B.score.vec g⟫ =
      ∫ y, Age.rt y * (R.rel y).J x M * B.score.K g y ∂κ := by
  have sp := HasSpectra.of_affine aff hb.dense
  let P := M ⊓ F.free
  have a : Move P M := ⟨hm.inf k.adm (.free k.adm),hm,inf_le_left⟩
  have b : Move P F.free := ⟨a.left,.free k.adm,inf_le_right⟩
  have u := (a.spec hx).1
  have v := (b.spec hx).1
  have e (y) : (R.rel y).J x M =
      delta R.rel P (P.spec M x) y - delta R.rel P (P.spec F.free x) y := by
    have r := k.cal.relFit.reads y
    have xa := (F.rr.regular_good hx).1
    rw [delta,delta, ← r.J_spec a.le xa, ← r.J_spec b.le xa,
      Radar.Calibrated.free_read r]; ring
  simp_rw [e,mul_sub,sub_mul]
  rw [integral_sub (k.integ u ht) (k.integ v ht),
      ← k.moves pr hb hk aff cv u hc ht, ← k.moves pr hb hk aff cv v hc ht,
      sp.splice a.left.adm hm.adm a.le hx,
      sp.splice a.left.adm b.right.adm b.le hx, ← inner_sub_left,
      sub_sub_sub_cancel_right]

end Deck
end OAI.NumberTheory.Langlands.BlochKato.Transverse
