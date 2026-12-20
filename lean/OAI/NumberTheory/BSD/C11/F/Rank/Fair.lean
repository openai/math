module

public import OAI.NumberTheory.BSD.AG.Rel.Chart
public import OAI.NumberTheory.BSD.C05.Energy.Grad.API
public import OAI.NumberTheory.BSD.C11.B.Dye
public import OAI.NumberTheory.BSD.C11.C.Lift.Restriction
public import OAI.NumberTheory.BSD.C11.F.Built.Basic
public import OAI.NumberTheory.BSD.C11.F.ColProbe
public import OAI.NumberTheory.BSD.C11.F.Rank.Market
public import OAI.NumberTheory.BSD.C11.F.Resolve.Defs
public import OAI.NumberTheory.BSD.C11.H.W.QNeutral
public import OAI.NumberTheory.BSD.C12.Action.Defs
public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import Mathlib.MeasureTheory.Measure.Support
import OAI.NumberTheory.BSD.C05.Energy.Grad.Grade
import OAI.NumberTheory.BSD.C11.F.Built.Chart
import OAI.NumberTheory.BSD.C11.F.Built.Grading
import OAI.NumberTheory.BSD.C11.F.Resolve.Add
import OAI.NumberTheory.BSD.C11.F.Resolve.Chart
import OAI.NumberTheory.BSD.C11.F.Resolve.Energy
import OAI.NumberTheory.BSD.C11.F.Resolve.Map
import OAI.NumberTheory.BSD.C12.Action.Slice
import OAI.NumberTheory.BSD.Prob.Label.Embed
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.ShaFiniteness.Flags.Push

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Degree

def tax (k a b c x y z : ℝ) : ℝ :=
  (x+y)^2 / 2 -
    ((a-k*c)*x + (b-k*c)*y + (k*c)*z - ((a^2+b^2)/2 + k*c^2))

lemma tax_same (k x y z : ℝ) :
    tax k x y ((z-x-y)/2) x y z = x*y - k*((z-x-y)/2)^2 := by unfold tax; ring

variable {L : Type*} [RankLat L]

/-- An admissible cost for a resolved cell. -/
def Taxed (X Y Z : Degree L) (k m r : ℝ) : Prop :=
  total L = m ∧
  ∃ (α : Type) (_ : MeasurableSpace α) (l : Label L α) (x y z : α → ℝ) (a b c : ℝ),
    X.Resolved l x ∧ Y.Resolved l y ∧ Z.Resolved l z ∧
    ∀ᵐ s ∂l.mass, tax k a b c (x s) (y s) (z s) ≤ r

variable {L' : Type*} [RankLat L'] {k m r : ℝ}

private lemma moveResolved {α : Type} [MeasurableSpace α] {X : Degree L'} {e : RIso L L'}
    {l : Label L α} {x : α → ℝ} (h : (X.pullIso e.toOrderIso).Resolved l x) :
    X.Resolved (l.embed e.embed) x := by
  apply h.restrict Set.univ e.toOrderIso.symm
  · intro t _
    rw [Label.ev_embed, e.toOrderIso.symm_apply_apply, Set.univ_inter]
  · exact e.symm.len_eq
  · intro u
    rw [reg_pullIso, e.toOrderIso.apply_symm_apply]
  · intro u _
    rw [d_pullIso, e.toOrderIso.apply_symm_apply]
  · simp

private lemma moveTax {X Y Z : Degree L'} {e : RIso L L'}
    (h : Taxed (X.pullIso e.toOrderIso) (Y.pullIso e.toOrderIso) (Z.pullIso e.toOrderIso) k m r) :
    Taxed X Y Z k m r := by
  obtain ⟨hm,α,s,l,x,y,z,a,b,c,hx,hy,hz,h⟩ := h
  refine ⟨?_,α,s,_,x,y,z,a,b,c,moveResolved hx, moveResolved hy, moveResolved hz, ?_⟩
  · rw [← hm]; simpa only [total, OrderIso.map_top] using e.len_eq ⊤
  · simpa only [Label.mass_embed, ENNReal.ofReal_one, one_smul] using h

private lemma tangent {k m r x y z a b c : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) :
    (a-k*c)*(m*x) + (b-k*c)*(m*y) + (k*c)*(m*z) + m*(r-((a^2+b^2)/2 + k*c^2)) ≤
    m*r + m*(x+y)^2/2 - m*x*y + k*(m*((2:ℝ)⁻¹*(z-x-y))^2) := by
  have h : 0 ≤ m*((x-a)^2 + (y-b)^2)/2 + k*m*((z-x-y)/2-c)^2 := by positivity
  apply sub_nonneg.mp
  refine h.trans (le_of_eq ?_)
  cash only

private lemma Taxed.bounds {X Y Z W : Degree L} {u v w : ℝ}
    (h : Taxed X Y Z k m r) (hk : 0 ≤ k)
    (hr : ∀ p, W.reg p ↔ X.reg p ∧ Y.reg p)
    (hd : ∀ p, W.reg p → W.d p = X.d p + Y.d p)
    (ex : X.d ⊤ = total L * u) (ey : Y.d ⊤ = total L * v) (ez : Z.d ⊤ = total L * w) :
    W.Finite ∧ W.energy ≤ m*r + total L*(u+v)^2/2 - total L*u*v +
      k*(total L*((2:ℝ)⁻¹*(w-u-v))^2) := by
  obtain ⟨rfl,α,s,l,x,y,z,a,b,c,hx,hy,hz,h⟩ := h
  have hw := hx.add' hy hr hd
  let d := r-((a^2+b^2)/2 + k*c^2)
  have i₁ := hx.integrable.const_mul (a-k*c)
  have i₂ := hy.integrable.const_mul (b-k*c)
  have i₃ := hz.integrable.const_mul (k*c)
  have i := ((i₁.add i₂).add i₃).add (integrable_const d)
  have e : ∀ᵐ t ∂l.mass, (x+y) t ^ 2 / 2 ≤
      (a-k*c)*x t + (b-k*c)*y t + (k*c)*z t + d := by
    filter_upwards [h] with t ht
    rw [tax] at ht
    rw [Pi.add_apply]
    unfold d
    cash only [ht]
  have j : Integrable (fun t => (x+y) t ^ 2) l.mass := by
    apply (i.const_mul 2).mono' ((hw.integrable.aemeasurable.pow_const 2).aestronglyMeasurable)
    filter_upwards [e] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp ht
  refine ⟨hw.finite_iff_integrable.mpr j, ?_⟩
  rw [hw.energy_eq, ← integral_div]
  refine (integral_mono_ae (j.div_const _) i e).trans ?_
  rw [integral_add' ((i₁.add i₂).add i₃) (integrable_const _),
    integral_add' (i₁.add i₂) i₃, integral_add' i₁ i₂, integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← hx.d_top, ← hy.d_top, ← hz.d_top, ex, ey, ez]
  rw [measureReal_def, l.mass_univ, ENNReal.toReal_ofReal (show 0 ≤ total L from len_nonneg _), smul_eq_mul]
  exact tangent hk (len_nonneg _)

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree
open Paint

variable {P : Paint} {L : Type 1} [RankLat L] {D : MatrixDegree P L}
  (i : P.I) (x y : P.axis i → ℝ) {m : ℝ}

private lemma mean_d (X : P.Swatch) (h : 0 ≤ X) :
    (D.view X).d ⊤ = total L * (X ⬝ₘ D.mean) := by
  rw [D.d_view h, ← dot_smul_right, D.total_smul_mean]

private lemma cell_tax {r : ℝ} :
    let X := P.probe i x
    let Y := P.probe i y
    let Z := P.probe i (x+y)
    let B := P.mix i x y
    Degree.Taxed (D.view X) (D.view Y) (D.view Z) (P.k i) m r →
    (D.view (X+Y)).Finite ∧
    (D.view (X+Y)).energy ≤ m*r + total L*((X+Y) ⬝ₘ D.mean)^2/2 -
      total L*(X ⬝ₘ D.mean)*(Y ⬝ₘ D.mean) + P.k i*(total L*(B ⬝ₘ D.mean)^2) := by
  intro X Y Z B h
  have hx : 0 ≤ X := P.probe_nonneg _ _
  have hy : 0 ≤ Y := P.probe_nonneg _ _
  rw [dot_add_left, show B = (2:ℝ)⁻¹ • (Z-X-Y) from rfl, dot_smul_left,
    dot_sub_left, dot_sub_left]
  exact h.bounds (P.k_pos i).le (by simp)
    (by intro p _; rw [d_view _ (add_nonneg hx hy), d_view _ hx, d_view _ hy, dot_add_left])
    (mean_d _ hx) (mean_d _ hy) (mean_d _ (P.probe_nonneg _ _))

variable [GradeTheory]

private lemma sum_tax {g : Grading L} {r : g.I → ℝ}
    (he : D.EI 0) (hg : D.GradingRegular g) :
    let X := P.probe i x
    let Y := P.probe i y
    let Z := P.probe i (x+y)
    (∀ j, Degree.Taxed ((D.cell hg j).view X) ((D.cell hg j).view Y)
      ((D.cell hg j).view Z) (P.k i) m (r j)) →
    0 ≤ m * ∑ j, r j := by
  intro X Y Z h
  let B := P.mix i x y
  have R := fun j => cell_tax i x y (h j)
  have e : (D.graded hg).view (X+Y) = Degree.pi fun j => (D.cell hg j).view (X+Y) :=
    view_pi _ (add_nonneg (P.probe_nonneg _ _) (P.probe_nonneg _ _))
  have hf : ((D.graded hg).view (X+Y)).Finite := by
    rw [e, Degree.finite_pi]
    exact fun j => (R j).1
  have hb := he.pair_le_graded i x y hf
  change 0 - D.cellCov g X Y + P.k i * D.squareMean g B ≤ _ at hb
  have hc : ((D.graded hg).view (X+Y)).energy ≤ m * (∑ j, r j)
      + D.squareMean g (X+Y)/2 - D.cellCov g X Y + P.k i * D.squareMean g B := by
    rw [e, Degree.energy_pi _ (fun j => (R j).1), cellCov_apply, squareMean, squareMean,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by simpa only [mean_cell] using (R j).2
  cash only [hb,hc]

end OAI.NumberTheory.BSD.Paints.MatrixDegree

namespace OAI.NumberTheory.BSD.Degree
open Paints

variable [GradeTheory] {L : Type 1} [RankLat L]
  {ι : Type} [Fintype ι] {β : Set.Ioc (0:ℝ) 1} {D : QDegree ι L}

omit [GradeTheory] in
private lemma cell_congr {g : Grading L} {X Y : Degree L}
    (hx : X.GradingRegular g) (hy : Y.GradingRegular g) (j : g.I) (e : X = Y) :
    X.cell hx j = Y.cell hy j := by cases e; rfl

theorem BuiltFrom.sum_tax {α : Type*} {bs : List α} {w : α → Profile (QCol ι)}
    (h : BuiltFrom D.probe (bs.map w))
    (he : (D.real β).EI 0) (x y : QCol ι) {m : ℝ} {r : α → ℝ} (hm : 0 < m)
    (ht : ∀ a ∈ bs, Taxed ((w a).d x) ((w a).d y) ((w a).d (x+y)) β m (r a)) :
    0 ≤ (bs.map r).sum := by
  obtain ⟨g,hg,t,hmem,hcell,hsum⟩ := h.grading
  let P := qPaint ι β
  let R := QCol.realEquiv (ι := ι)
  have view z : (D.real β).view (P.probe () (R z)) = D.probe z :=
    (D.view_real_probe β (R z)).trans (congrArg _ (R.symm_apply_apply z))
  have hg' : (D.real β).GradingRegular g := by
    rw [← MatrixDegree.gradingRegular_view _ (P.probe () (R x)), view]
    exact hg x
  rw [← hsum]
  refine nonneg_of_mul_nonneg_right ?_ hm
  apply MatrixDegree.sum_tax () (R x) (R y) he hg'
  intro j
  have cel z : ((D.real β).cell hg' j).view (P.probe () (R z)) = (D.probe z).cell (hg z) j := by
    rw [MatrixDegree.view_cell _ (P.probe_nonneg () (R z))]
    exact cell_congr _ _ _ (view z)
  rw [← map_add, cel, cel, cel]
  obtain ⟨e, ee⟩ := hcell j
  exact moveTax (e := e) (by rw [← ee, ← ee, ← ee]; exact ht _ (hmem j))

end OAI.NumberTheory.BSD.Degree

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR MeasureTheory AG

variable {G : Stage} [G.Full] {P : Palette G}
  {S : LexChart} {F : LexMod S G}
  {T : Type*}

section

open Obj Degree
variable {R : P.Domain} {A : F.Rep R}
  {stock : T → VB S.X} {V : VB S.X} {l : List T}

omit [G.Full] in
private lemma bot_top_zero : (⊥ : (F.on (VB.zero S.X)).Cut) = ⊤ := by
  rw [← Hom.range_id, ← F.hom_id, VB.isZero_iff.mp (VB.isZero_zero _),
    F.hom_zero, Hom.range_zero]

lemma LexMod.Rep.Valid.built {ι : Type*} {D : ι → Chart R.palette}
    (ha : ∀ i, A.Valid (D i)) (h : VB.Bag.Build stock V l) :
    BuiltFrom (fun i => (D i).d (A.on V).expr)
      (l.map fun t => profile fun i => (D i).d (A.on (stock t)).expr) := by
  induction h with
  | nil => exact .nil _ bot_top_zero
  | unit => exact .single _
  | iso e _ ih => exact ih.chart_iso fun i => (ha i).isom_homIso e
  | append he _ _ hl hr =>
    rw [List.map_append]
    exact hl.chart_append hr (fun i => (ha i).satMono_hom he.inj)
      (fun i => (ha i).strictEpi_hom he.surj) (F.hom_ses he).2

end

variable {ι : Type} [Fintype ι] {D : QChart ι P} {A : F.Rep D.domain}
  {β : Set.Ioc (0:ℝ) 1}

namespace LexMod.Rep

open Degree

lemma QValid.built {stock : T → VB S.X} {V : VB S.X} {l : List T}
    (ha : A.QValid D.win) (h : VB.Bag.Build stock V l) :
    BuiltFrom (D.wd (A.on V)).probe (l.map fun t => profile (D.wd (A.on (stock t))).probe) := by
  simpa only [QChart.d_probe, QChart.win_d] using Valid.built ha h

abbrev plain (S : LexChart) (n : ℕ) : VB S.X :=
  VB.pi (fun _ : Fin n => (0 : Line S.X).vb)

variable {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}

structure EventEI (D : QChart ι P) (A : F.Rep D.domain) (x : Label F.base.Cut α)
    (β : Set.Ioc (0:ℝ) 1) : Prop where
  hr : F.HomRank
  act : F.Act x
  splits U p : (F.label x U).All ((D.wd (A.obj U)).probe p).Splits
  subvalid (X : F.Cut) (h : A.Reg X) : (A.sub X h).QValid D.win
  neutral (n) : (D.wd (A.on (plain S n))).Neutral
  ei (n) {Y : G.Obj} (w : D.Win Y) (f : Y ⟶ₒ F.on (plain S n))
    (h : ∀ p, (D.win.probe p).SatMono w.expr (A.on (plain S n)).expr f)
    (hz : (D.wd (A.on (plain S n))).d f.range = 0) : ((D.wd w).real β).EI 0

namespace EventEI

private lemma d_split {L : Type*} [RankLat L] {D : QDegree ι L} (hn : D.Neutral) (c : Cell L)
    (hc : ∀ p, (D.probe p).Splits c) :
    D.d c.yes = 0 := by
  refine QHerm.ext_eval fun p => ?_
  rw [← QDegree.d_probe, QHerm.eval_zero]
  apply le_antisymm ((hn.probe p).nonpos _)
  rw [← (hn.probe p).top, ← (hc p).d_add]
  exact add_le_of_nonpos_right ((hn.probe p).nonpos _)

variable (h : A.EventEI D x β) (s : Set α)
include h

private lemma fixed_reg : A.Reg (F.projector x s).fixed := by
  intro U
  rw [h.act.fixed_obj h.hr, ← Label.yes_cell, ← D.reg_wd, ← QDegree.reg_probe _ 0]
  exact (h.splits U 0 s).yes

private abbrev sub : ((F.projector x s).slice).Rep D.domain :=
  A.sub _ (h.fixed_reg s)

private lemma sat U p :
    (D.win.probe p).SatMono ((h.sub s).obj U).expr (A.obj U).expr
      ((F.projector x s).sliceIncl.app U) := by
  rw [D.probe_win]
  exact A.satMono_incl _ _ (h.fixed_reg s) U

private lemma sub_ei (n) :
    ((D.wd ((h.sub s).on (plain S n))).real β).EI 0 := by
  refine h.ei n _ _ (h.sat s (.ofVB (plain S n))) ?_
  rw [h.act.range_sliceIncl h.hr, ← Label.yes_cell]
  exact d_split (h.neutral n) _ fun p => h.splits _ p s

private lemma restrict {U p} {g : α → ℝ}
    (hr : ((D.wd (A.obj U)).probe p).Resolved (F.label x U) g) :
    ((D.wd ((h.sub s).obj U)).probe p).Resolved
      ((F.projector x s).slice.label (F.sublabel x s) U) g := by
  rw [← D.win_d, ← QChart.d_probe] at hr ⊢
  exact (h.sat s U p).resolved (h.act.intertwines_sliceIncl_app h.hr s U)
    (h.act.range_sliceIncl h.hr s U) hr

private lemma sub_tax (L : Line S.X) {p q : QCol ι} {f g k : α → ℝ} {a b c r : ℝ}
    (hf : ((D.wd (A.sec L)).probe p).Resolved (F.label x (.ofVB L.vb)) f)
    (hg : ((D.wd (A.sec L)).probe q).Resolved (F.label x (.ofVB L.vb)) g)
    (hk : ((D.wd (A.sec L)).probe (p+q)).Resolved (F.label x (.ofVB L.vb)) k)
    (ht : ∀ᵐ o ∂x.mass.restrict s, tax β a b c (f o) (g o) (k o) ≤ r) :
    let E := D.wd ((h.sub s).sec L)
    Taxed (E.probe p) (E.probe q) (E.probe (p+q)) β (x.mass.real s) r := by
  let U : S.Obj := .ofVB L.vb
  have hm := ((h.act.slice h.hr s).label_mass_of_rank_one
    (h.act.slice_homRank h.hr s) (U := U) L.rank_vb).trans (h.act.mass_sublabel h.hr s)
  rw [← hm] at ht
  refine ⟨?_, α,_,_,_,_,_,_,_,_, h.restrict s (U := U) hf,
    h.restrict s (U := U) hg, h.restrict s (U := U) hk, ht⟩
  let y := (F.projector x s).slice.label (F.sublabel x s) U
  have et : total ((F.projector x s).slice.obj U).Cut = y.mass.real Set.univ := by
    rw [measureReal_def, y.mass_univ]
    exact (ENNReal.toReal_ofReal (len_nonneg _)).symm
  exact et.trans (by unfold y; rw [hm, measureReal_def, Measure.restrict_apply_univ]; rfl)

variable [Paints.GradeTheory]

open Filter Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {v : α → E} {u : E}

omit h [Nonempty α] [Paints.GradeTheory] in
private lemma event {μ : Measure α} [IsFiniteMeasure μ]
    (hv : Measurable v) (hu : u ∈ (μ.map v).support)
    (l : List T) (f : T → E → ℝ) (r : T → ℝ)
    (hc : ∀ t, Continuous (f t)) (hr : ∀ t, f t u < r t) :
    ∃ s, 0 < μ.real s ∧ ∀ t ∈ l, ∀ᵐ o ∂μ.restrict s, f t (v o) ≤ r t := by
  have hn : ∀ᶠ w in 𝓝 u, ∀ t ∈ l, f t w ≤ r t := by
    induction l with
    | nil => simp
    | cons a _ ih =>
      filter_upwards [ih,(hc a).continuousAt.eventually (gt_mem_nhds (hr a))] with w h h'
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact le_of_lt h'
      · exact h t ht
  obtain ⟨b,hb,op,ub⟩ := mem_nhds_iff.mp hn
  have hp := (Measure.mem_support_iff_forall _).mp hu b (op.mem_nhds ub)
  rw [Measure.map_apply hv op.measurableSet] at hp
  refine ⟨_, ENNReal.toReal_pos hp.ne' (measure_ne_top _ _), fun t ht => ?_⟩
  filter_upwards [ae_restrict_mem (hv op.measurableSet)] with o ho
  exact hb ho t ht

omit h [Paints.GradeTheory] in
private lemma limit (l : List T) (c : T → ℝ)
    (h : ∀ r : T → ℝ, (∀ t, c t < r t) → 0 ≤ (l.map r).sum) :
    0 ≤ (l.map c).sum := by
  have e (b : ℝ) : (l.map (fun t => c t + b)).sum = (l.map c).sum + l.length * b := by
    clear h
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]; ring
  let g (b : ℝ) := (l.map c).sum + l.length * b
  have z : g 0 = (l.map c).sum := by simp [g]
  have ct : Continuous g := by unfold g; fun_prop
  rw [← z]
  apply ge_of_tendsto (ct.continuousWithinAt (s := Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (e b).symm.ge.trans' (h _ (fun _ => lt_add_of_pos_right _ hb))

theorem fair (hv : Measurable v) (hu : u ∈ (x.mass.map v).support)
    (L : T → Line S.X)
    (p q : QCol ι) (f g k : T → E → ℝ)
    (cf : ∀ t, Continuous (f t)) (cg : ∀ t, Continuous (g t)) (ck : ∀ t, Continuous (k t))
    (hf : ∀ t, ((D.wd (A.sec (L t))).probe p).Resolved
      (F.label x (.ofVB (L t).vb)) (fun o => f t (v o)))
    (hg : ∀ t, ((D.wd (A.sec (L t))).probe q).Resolved
      (F.label x (.ofVB (L t).vb)) (fun o => g t (v o)))
    (hk : ∀ t, ((D.wd (A.sec (L t))).probe (p+q)).Resolved
      (F.label x (.ofVB (L t).vb)) (fun o => k t (v o))) :
    VB.Bag.Fair (fun t => (L t).vb)
      (fun t => f t u * g t u - β * ((k t u - f t u - g t u)/2)^2) := by
  intro n l hb
  apply limit
  intro r hr
  let j (t : T) (w : E) :=
    tax β (f t u) (g t u) ((k t u - f t u - g t u)/2) (f t w) (g t w) (k t w)
  have cj t : Continuous (j t) := by unfold j tax; fun_prop
  obtain ⟨s,hs,ht⟩ := event hv hu l j r cj (fun t => by simpa only [j,tax_same] using hr t)
  have ha : (h.sub s).QValid D.win := h.subvalid _ _
  exact (ha.built hb).sum_tax (h.sub_ei s n) p q hs (fun t hmem =>
    h.sub_tax s (L t) (hf t) (hg t) (hk t) (ht t hmem))

end EventEI
end LexMod.Rep
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD.LexMod.Rep.EventEI
open ShaFiniteness.Stage AG
open C11 AuxGeom
open scoped AuxFast

private lemma contLin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ) : Continuous f :=
  f.continuous_of_finiteDimensional

variable {G : Stage} [G.Full] {P : Palette G}
  {ι : Type} [Fintype ι] {F : LexMod (powChart (ι × Fin 2)) G}
  {D : QChart (ι × Fin 2) P} {A : F.Rep D.domain} {β : Set.Ioc (0:ℝ) 1}
  {α : Type} [MeasurableSpace α] [Nonempty α] {x : Label F.base.Cut α}
  {v : α → Score ι}

theorem boundedRank
    [Paints.GradeTheory] [Curve.CubeAPI] [Curve.CoordAPI] [Curve.ThetaAPI]
    [Curve.TurnAPI] [AuxGeom.Serre]
    (h : A.EventEI D x β)
    (hv : Measurable v) (hs : ∀ᵐ o ∂x.mass, IsScore (v o))
    (hr : ∀ (L : Double (ι × Fin 2)) r z,
      ((D.wd (A.sec L.line)).probe (colProbe r z)).Resolved
      (F.label x (.ofVB L.line.vb)) (fun o => Score.mixed z r L (v o)))
    (a : ℕ) (ha : 0 < a) (hβ : β.val = (a:ℝ)⁻¹) :
    ∀ᵐ o ∂x.mass, Score.BoundedRank a (v o) := by
  filter_upwards [hs, ae_of_ae_map hv.aemeasurable Measure.support_mem_ae] with o ho hu
  apply Tariff.rank_of_tariffs a ha ho
  rw [← hβ]
  intro z
  apply Tariff.exists_sound _ z β.property.1.le
  let u := Frame2.std.x
  let w := Frame2.std.y
  let s (r) (L : Double (ι × Fin 2)) := fun t => Score.mixed z r L t
  have c r L : Continuous (s r L) := contLin (E := Score ι) (Score.mixed z r L)
  have eq : Tariff.cost (v o) z β = fun L =>
      s u L (v o) * s w L (v o) - β * ((s (u+w) L (v o) - s u L (v o) - s w L (v o))/2)^2 :=
    funext fun _ => by rw [Tariff.cost, Tariff.b_apply]; rfl
  rw [eq]
  refine h.fair hv hu Double.line (colProbe u z) (colProbe w z)
    (s u) (s w) (s (u+w)) (c _) (c _) (c _)
    (fun L => hr L u z) (fun L => hr L w z) (fun L => ?_)
  rw [← LinearMap.add_apply, ← _root_.map_add]
  exact hr L _ _

end OAI.NumberTheory.BSD.LexMod.Rep.EventEI
