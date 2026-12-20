module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Grade
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Collect
public import OAI.NumberTheory.EllipticRank.QBar.Base

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open HX Classical

namespace Batch

variable (x : Batch (prod a b))

/-- Projection read, cold minus hot at rebate depth. -/
def gap (i : z.loc) :=
  let f := x.scan (snd a b)
  z.G.res z.B * f.h Oracle.master - (f.tap (hot z i) z.B).fare Oracle.master

@[internal] def gapRead : z.loc ⟶ᵢ Oracle.Read :=
  let f := x.scan (snd a b)
  opack fun i => (f.tap (cold z) z.B).reader - (f.tap (hot z i) z.B).reader

theorem gap_reads (h : x.Ready) (i : z.loc) : Reads z Oracle.master (x.gapRead i) (x.gap i) := by
  let f := x.scan (snd a b)
  rw [show x.gapRead i = (f.tap (cold z) z.B).reader - (f.tap (hot z i) z.B).reader from by
    standardize; rfl]
  exact (f.scaled _ h (by trop) (by trop)).reads.sub ((f.good h _ (by trop)).reads _)

theorem legal_gap (h : x.Ready) : Legal x.gap := by
  legal_intro P i hi
  exact plot_reads (r := fun p => x.gapRead (i p)) (by legal) fun p => x.gap_reads h _

theorem rebate_reads (h : x.Ready) :
    Reads z Oracle.master x.rebate (reval (cloud z) x.gap) := by
  have e : x.rebate = Oracle.blend (cloud z) x.gapRead := by
    standardize; funext w
    rw [eval_rain]; rfl
  rw [e]; exact reads_blend _ _ (x.gap_reads h)

theorem gap_nn (h : x.Ready) (i : z.loc) : 0 ≤ x.gap i :=
  sub_nonneg.mpr (Scan.cool _ _ h _ (by trop) (by trop))

/-- Pays for local projection loss, by monotonicity in depth. -/
theorem gap_ge (h : x.Ready) (i : z.loc) :
    z.G.res z.D * ((x.sale Oracle.master h).image (snd a b)).dim -
      ((x.pane Oracle.master (hot z i) h).image (snd a b)).dim ≤ x.gap i := by
  rw [← x.scan_eq,← (x.image_record _ _ h _).fare, span_hot]
  exact Scan.gap _ _ h _ (by trop) (by trop) z.d_size.2.2.1

variable (y : Batch a) (f : z.sig.Arr a b)

theorem gap_chart (h : y.Ready) (i : z.loc) :
    z.G.res z.D * ((y.zone h).image f).dim -
      ((y.pane Oracle.master (hot z i) h).image f).dim ≤ (y.chart f).gap i := by
  have k := gap_ge _ (h.chart f) i
  rw [y.sale_chart f Oracle.master h,y.pane_chart f _ _ h, ← Zone.image_comp,
    ← Zone.image_comp, show (snd a b).comp ((Knobs.id _).pair f) = f from by
      standardize; rfl] at k
  exact k

/-- Thus graph rebate pays for selected losses (groups disjoint). -/
theorem gap_sum (h : y.Ready) :
    Scale.sumOn z.marks (fun p =>
      z.G.res z.D * ((y.zone h).image f).dim - ((red p (y.zone h)).image f).dim) ≤
    reval (cloud z) (y.chart f).gap := by
  let c := z.G.res z.D * ((y.zone h).image f).dim
  let l := fun p i => (if Inside p i then c else 0) -
    Lab.length Oracle.master (hot z i) ((y.pan p h).map f)
  have hl : Legal l := by legal
  apply le_trans _ (combine hl (legal_gap _ (h.chart f)) (gap_nn _ (h.chart f)) _ _)
  · refine Scale.sumOn_mono _ (by legal) (by legal) fun p hp => ?_
    unfold l
    rw [red_eq, ← Lab.zone_map, ambient_dim,
      reval_sub _ (by legal) (by legal), ingress hp]
  · intro p i e
    simp [l,Lab.length,e]
  · intro p i e
    unfold l
    change _ - ((localAt i).zone _).dim ≤ _
    rw [ite_eq_left e, Lab.zone_map, pan_local, ite_eq_left e]
    exact gap_chart ..

end Batch

/-- Height inequality by graph split. -/
theorem ht_grade (U : (C z).Zone a) (f : z.sig.Arr a b) :
    ht (U.ker f) + ht (U.image f) +
        Scale.sumOn z.marks (fun p =>
          z.G.res z.D * (U.image f).dim - ((red p U).image f).dim) ≤
      (1 + disc z) * ht U := by
  obtain ⟨y,h,rfl⟩ := rep U
  exact (add_le_add le_rfl (y.gap_sum f h)).trans
    (Batch.chart_bonus h f (Batch.rebate_reads _ (h.chart f)))

abbrev gauge (z : Input) :
    QGauge z.G z.P z.marks (z.G.res z.D) z.sig where
  C := C z
  H := H z
  red := red
  legal_red := legal_red
  depth_nonneg := D_nonneg z
  free_red hp := free_red hp
  red_off hp := red_off hp
  red_carries p := red_carries p
  δ := disc z
  δ_nonneg := disc_nonneg
  lip := lip z
  lip_nonneg := lip_nonneg
  ht := ht
  ht_isWeight := ht_weight
  ht_change := ht_change
  ht_grade := ht_grade
