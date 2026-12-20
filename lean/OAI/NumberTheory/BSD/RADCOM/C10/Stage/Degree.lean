module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal

/-!
# Degrees on terms and templates

Consequences of convergence to the finite degree (`CostLimit`).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Filter Topology

variable {s : Kit} [s.CostLimit]

namespace Term

variable {I : Type} [Fintype I] {P : Pins I} {Y : s.N.Ob}
  {X : HMat I} {t r : ℝ}
variable [s.StarLaw]

theorem BReached.le_h {U : Term s P Y} {z d} (h : U.BReached X z d) (hx : P.Legal X) :
    d ≤ U.h X z :=
  neg_le_neg_iff.mp <|
    le_of_tendsto (U.tendsto_F_term hx z)
      ((eventually_ge_atTop 0).mono fun _ ht => F_le_of_BReached hx h ht ht)

variable [s.PPRank]
variable (hx : P.Legal X) (z : QCol I)
include hx

theorem F_le_neg_h (U : Term s P Y) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    U.F X z t r ≤ -U.h X z :=
  ge_of_tendsto (U.tendsto_F_term hx z)
    (((eventually_ge_atTop t).and (eventually_ge_atTop r)).mono fun _ h =>
      U.F_mono hx z ht hr h.1 h.2)

theorem h_nonpos (U : Term s P Y) : U.h X z ≤ 0 :=
  neg_nonneg.mp ((U.F_nonneg hx z le_rfl le_rfl).trans (U.F_le_neg_h hx z le_rfl le_rfl))

theorem h_zero (U : Term s P Y) : U.h X 0 = 0 :=
  le_antisymm (U.h_nonpos hx 0) ((BReached.zero U X).le_h hx)

omit [s.StarLaw] [s.PPRank] in
theorem h_eq {U : Term s P Y} {d}
    (hf : Tendsto (fun t => U.F X z t t) atTop (𝓝 (-d))) :
    U.h X z = d :=
  neg_injective (tendsto_nhds_unique (U.tendsto_F_term hx z) hf)

theorem h_bot : (⊥ : Term s P Y).h X z = 0 :=
  h_eq hx z (by
    rw [neg_zero]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
      (F_bot hx z ht ht).symm))

theorem h_top : (⊤ : Term s P Y).h X z = 0 :=
  h_eq hx z (by
    rw [neg_zero]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ht =>
      (F_top hx z ht ht).symm))

omit [s.PPRank] in
theorem h_supermod (U V : Term s P Y) :
    U.h X z + V.h X z ≤ (U ⊓ V).h X z + (U ⊔ V).h X z := by
  rw [← neg_le_neg_iff, neg_add, neg_add]
  exact le_of_tendsto_of_tendsto
    ((tendsto_F_term _ hx z).add (tendsto_F_term _ hx z))
    ((tendsto_F_term _ hx z).add (tendsto_F_term _ hx z))
    ((eventually_ge_atTop 0).mono fun _ ht => U.F_submod hx z V ht ht)

theorem h_scale (U : Term s P Y) {c : ℝ} (hc : 0 ≤ c) :
    U.h X (c • z) = c^2 * U.h X z := by
  rcases hc.eq_or_lt with hc | hc
  · rw [← hc, zero_smul, h_zero hx, sq, zero_mul, zero_mul]
  apply neg_injective
  refine tendsto_nhds_unique ((U.tendsto_F_term hx (c • z)).comp
    (tendsto_id.const_mul_atTop (show 0 < c^2 from pow_pos hc _))) ?_
  rw [← mul_neg]
  exact ((U.tendsto_F_term hx z).const_mul _).congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (U.F_scale hx z ht ht hc).symm)

theorem h_amp (U : Term s P Y) (Z : s.N.Ob) :
    (U.amp Z).h X z = U.h X z * Z.rk := by
  apply h_eq hx
  rw [← neg_mul]
  exact ((U.tendsto_F_term hx z).mul_const _).congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (U.F_amp hx z Z ht ht).symm)

open Sheet in
theorem h_map {Z : s.N.Ob} {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (hi : f.Iso) (U : Term s P Y) :
    (U.map Z f).h X z = U.h X z :=
  h_eq hx z ((U.tendsto_F_term hx z).congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (U.F_map hx z hf hi ht ht).symm))

theorem h_lift {I' : Type} [Fintype I'] {P' : Pins I'}
    {e : PinEmb P' P} (he : e.Free) (U : Term s P' Y) :
    (U.lift e).h X z = U.h (X.select e.anc) (QMat.select e.anc * z) :=
  h_eq hx z ((U.tendsto_F_term (hx.select e) _).congr'
    ((eventually_ge_atTop 0).mono fun _ ht => (U.F_lift hx z he ht ht).symm))

omit hx in
theorem upperSemicontinuousAt_h [s.PPLL] (U : Term s P Y)
    {v : HMat I × QCol I} (hx : P.Legal v.1) :
    UpperSemicontinuousAt (fun w : HMat I × QCol I => U.h w.1 w.2) v := by
  intro r hr
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and
    ((U.tendsto_F_term hx v.2).eventually (lt_mem_nhds (neg_lt_neg hr)))).exists
  have hl := ((Pins.isOpen_legal P).preimage
    (continuous_fst (Y := QCol I))).mem_nhds (x := v) hx
  have hf := (U.locallyLipschitzOn_F ht ht).continuousOn.continuousAt hl
  filter_upwards [hl, hf.eventually (lt_mem_nhds h)] with w hw h
  exact neg_lt_neg_iff.mp (h.trans_le (U.F_le_neg_h hw _ ht ht))

end Term

namespace Stage

variable {Ω : Samples} {D C : Type} {a : D → C} {Z : HMat D}
  {t r : ℝ} (S : Stage s Ω a)

section

variable (hZ : Z ∈ S.dom) (x : QCol D)
include hZ

theorem spread_h (U : S.Tpl) :
    Spread Ω S.r (S.h Z x U) (fun ω => U.h (S.cov Z ω) (S.B * x)) :=
  S.spread_avg (S.integrable_h hZ _ U)

variable [s.StarLaw]

theorem h_supermod (U V : S.Tpl) :
    S.h Z x U + S.h Z x V ≤ S.h Z x (U ⊓ V) + S.h Z x (U ⊔ V) :=
  Spread.le S.r_pos ((S.spread_h hZ x _).add (S.spread_h hZ x _))
    ((S.spread_h hZ x _).add (S.spread_h hZ x _)) fun ω =>
      U.h_supermod (S.cov_legal hZ ω) _ V

variable [s.PPRank]

theorem h_nonpos (U : S.Tpl) : S.h Z x U ≤ 0 :=
  Spread.le S.r_pos (S.spread_h hZ x U) .zero fun ω => U.h_nonpos (S.cov_legal hZ ω) _

theorem h_bot : S.h Z x ⊥ = 0 :=
  Spread.congr S.r_pos (S.spread_h hZ x _) .zero fun ω => Term.h_bot (S.cov_legal hZ ω) _

theorem h_top : S.h Z x ⊤ = 0 :=
  Spread.congr S.r_pos (S.spread_h hZ x _) .zero fun ω => Term.h_top (S.cov_legal hZ ω) _

theorem h_zero (U : S.Tpl) : S.h Z 0 U = 0 :=
  Spread.congr S.r_pos (S.spread_h hZ _ U) .zero fun ω => by
    rw [QMat.mul_zero, U.h_zero (S.cov_legal hZ ω)]

theorem h_scale (U : S.Tpl) {c : ℝ} (hc : 0 ≤ c) :
    S.h Z (c • x) U = c^2 * S.h Z x U :=
  Spread.congr S.r_pos (S.spread_h hZ _ U) ((S.spread_h hZ x U).const_mul _) fun ω => by
    rw [QMat.mul_smul, U.h_scale (S.cov_legal hZ ω) _ hc]

variable [s.PPLL]

theorem F_le_neg_h (U : S.Tpl) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    S.F Z x U t r ≤ -S.h Z x U :=
  Spread.le S.r_pos (S.spread_F hZ x U ht hr) ((S.spread_h hZ x U).neg) fun ω =>
    U.F_le_neg_h (S.cov_legal hZ ω) _ ht hr

omit hZ in
theorem upperSemicontinuousAt_h (U : S.Tpl)
    {v : HMat D × QCol D} (hZ : v.1 ∈ S.dom) :
    UpperSemicontinuousAt (fun w : HMat D × QCol D => S.h w.1 w.2 U) v := by
  intro r hr
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop 0).and
    ((S.tendsto_F hZ v.2 U).eventually (lt_mem_nhds (neg_lt_neg hr)))).exists
  have hf := S.continuousAt_F U ht ht (v := v) hZ
  have hl := (S.isOpen_dom.preimage (continuous_fst (Y := QCol D))).mem_nhds
    (x := v) hZ
  filter_upwards [hl, hf.eventually (lt_mem_nhds h)] with w hw h
  exact neg_lt_neg_iff.mp (h.trans_le (S.F_le_neg_h hw _ U ht ht))

end

variable [s.StarLaw] [s.PPRank]
variable {S} {T : Stage s Ω a} (e : S.Ext T) (hZ : Z ∈ T.dom) (x : QCol D)
include hZ

theorem Ext.raw_h_lift (U : S.Tpl) (ω : Ω) :
    (e.lift U).h (T.cov Z ω) (T.B * x) =
      U.h (S.cov Z ω) (S.B * x) * e.amp.W.rk := by
  have hx := T.cov_legal hZ ω
  rw [lift, Term.fat, Term.h_map hx _ e.amp.f_on e.amp.f_iso,
    Term.h_amp hx, Term.h_lift hx _ e.geo.free,
    e.geo.cov_eq, ← QMat.mul_assoc, e.geo.B_eq]

theorem Ext.h_lift (U : S.Tpl) :
    T.h Z x (e.lift U) = S.h Z x U :=
  e.avg_eq (e.raw_h_lift hZ x U)

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
