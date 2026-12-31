module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit.Podium
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Boost.Fits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Theory

/-!
# Boost and peel a reading

Towards `Digit` contract. Extract a squarefree packet through the
boost. Along with the qualitative and covariance properties,
we show how single-line estimates give the strengthened
transverse derivative estimates: use larger poses but keep the
absolute slot time, then **read in its own seat**.

No pilot equation is used; in the last step, single-line goodness
(which will use the pilot equation) is a hypothesis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pen DSL PoseChart ZoomCalc.KC
open WZ (Slip Coupon Leaf)
open scoped Matrix

variable [Zoom] {s : Staff} {a : Seat} {u : Slip s} {r : Stave.Gear}

local notation "p" => u.snap
local notation "d" => a.chart u.snap
local notation "k" => u.k
local notation "C" => a.stage u
local notation "Scope" => PoseChart.domain d k

variable [Chief]
variable {t : Ticket s} {c : Coupon u} {v : K} {I : Finset u.Leaves}

open Finset Pen.Armor

local notation "Q" => a.anchor t.i v
local notation "X" => a.actual u.snap t.i v
local notation "L" => t.line a c v
local notation "cm" => a.cm u.snap t.i v
local notation "live" => u.snap.live a.e t.i Q
local notation "ph" => u.snap.part a.e t.i Q
local notation "V" => Leaf.voice u.neg
local notation "B" => t.band a u
local notation "P" => t.paint u
variable {y : K4}

local notation "RunLane" => t.lane a c
local notation "Strip" => Lane.strip (t.lane a c) C
local notation "cost" => t.cost a u
local notation "Frm" => PoseChart.boostFrame d
local notation "dest" => PoseChart.hit d

/-! ## Boost -/

namespace Pass

open EE.Formal Cal Filter

variable (h : Pass r t a c v)
include h

-- The reader's parameters are useful for rewrites.

set_option linter.unusedSectionVars false in
theorem Y (I y) :
    (L).Y I y = (cost I)⁻¹ • (Frm y).metric (c.y cm I (dest y)) := rfl

theorem bg (y) : (L).Y ∅ y = (C).bg y := by
  rw [h.Y, Ticket.cost, prod_empty, inv_one, one_smul, h.good.empty, h.metric]

theorem top (y) : (L).Y univ y = 0 := by
  rw [h.Y, h.good.full, Pi.zero_apply, map_zero, smul_zero]

theorem symm (I y) : ((L).Y I y).IsSymm := by
  rw [h.Y, Matrix.IsSymm, Matrix.transpose_smul, Boost.Frame.metric_symm _ (h.good.y.symm ..)]

private theorem metricAt (x) : IsMetricAt (c.series cm) x := by
  constructor
  · intro n
    dsimp only [Coupon.series, Series.squarefree]
    split
    · rename_i e
      obtain ⟨w,f⟩ := h.good.y.uniform e.choose
      have g : Hol (c.y cm e.choose) (disc w x) :=
        (f.hol (cm,x)).comp ((Hol.const cm).pair Hol.id)
          (fun _ hy => by rw [disc_prod]; exact ⟨mem_disc_self,hy⟩)
      exact ⟨fun i j => ⟨w,(g.apply i).apply j⟩, Eventually.of_forall (h.good.y.symm _ _)⟩
    · exact ⟨fun _ _ => ⟨0,.const _⟩, Eventually.of_forall (fun _ => Matrix.isSymm_zero)⟩
  · rw [Coupon.series, ← MI.mark_empty, Series.squarefree_mark, h.good.empty]
    obtain ⟨_,_,_,e⟩ := h.good.background
    intro z
    have := (e x).negative
    simp [z] at this

private theorem rotate (I) :
    ∀ J, J ⊆ I → (L).series (MI.mark J) =ᶠ[hood y]
      fun z => (∏ j ∈ J, (t.fee a u j)⁻¹) •
        (Frm z).metric (c.series cm (MI.mark J) (dest z)) :=
  fun _ _ => Eventually.of_forall fun z => by
    rw [Line.series, Coupon.series, Series.squarefree_mark, Series.squarefree_mark,
      prod_inv_distrib]
    exact h.Y _ _

section

variable [Cal.ZoomTheory] [EE.Theory] [FolioTheory]

theorem charge (hy : y ∈ Scope) (I) :
    (Frm y).charge (c.F cm I (dest y)) = cost I • (L).F C I y := by
  have e := h.porch.valid.fits (h.cell hy) h.porch.boost.ne_zero
  have g := e.density_form (h.metricAt _) _ (h.rotate I) u.Λ (h.volume hy)
  rw [prod_inv_distrib] at g
  symm
  apply (eq_inv_smul_iff₀ (h.ticket.cost_ne I)).mp
  unfold Line.F Line.density Line.vol Coupon.F Coupon.vol Ticket.cost
  rw [show (C).Λ = (Frm y).cosmo u.Λ from rfl]
  refine g.trans ?_
  -- Compare as series *before* extracting coefficient (faster conversion).
  refine congrArg (fun s : Series u.Leaves MF =>
    (cost I)⁻¹ • (Frm y).charge (s (MI.mark I) (dest y))) ?_
  rfl

theorem upper (hy : y ∈ Scope) (I) :
    let f := Frm y
    let U := EE.Formal.upper (c.series cm) (MI.mark I)
    (f.α ^ 2 : KC) • (f.j⁻¹ * U (dest y) * (f.j⁻¹)ᵀ) = cost I • (L).up I y := by
  dsimp only
  have e := h.porch.valid.fits (h.cell hy) h.porch.boost.ne_zero
  have g := e.upper_form (h.metricAt _) _ (h.rotate I)
  rw [prod_inv_distrib] at g
  symm
  apply (eq_inv_smul_iff₀ (h.ticket.cost_ne I)).mp
  exact g

end
end Pass

/-! ## Canonical fields -/

section
omit [Chief]
variable (t a c v)

def phaseCut (I : Finset u.Leaves) (y : K4) :=
  (L).phase I y / ph (u.label I).canon y

def plainY (I : Finset u.Leaves) (y : K4) :=
  phaseCut a t c v I y • (L).y C I y

def plainF (I : Finset u.Leaves) (y : K4) :=
  phaseCut a t c v I y • (L).f C I y

end

local notation "cut" => phaseCut a t c v
local notation "newY" => plainY a t c v
local notation "newF" => plainF a t c v

namespace Pass

-- Intentionally keeping reading parameters, to disambiguate
-- the seat, charging ticket, coupon and anchor in equations.

set_option linter.unusedSectionVars false

variable (h : Pass r t a c v)
include h

theorem cut_exact (I y) : ExactPrice 0 (cut I y) := by
  simpa only [sub_zero] using!
    (h.phase_exact I y).div ((p).price_part a.e t.i Q (u.label I).canon y)

theorem cut_single (i y) : cut {i} y = 1 := by
  rw [phaseCut, h.phase, u.label_singleton, Label.canon_single, Leaf.voice_singleton,
    div_self ((p).price_part ..).ne_zero]

theorem label_rest (i) :
    u.label (rest i) = Label.single (Leaf.species i) (-sign (Leaf.sign u.neg i)) := by
  rw [Label.single_neg, ← u.label_singleton, eq_neg_iff_add_eq_zero,
    rest_eq, ← u.label_union disjoint_compl_left, union_comm, union_compl, u.label_full]

theorem cut_rest (i y) : cut (rest i) y = (L).payment y := by
  have e : (u.label (rest i)).canon = -(V {i}) := by
    rw [h.label_rest, Label.canon_single, Leaf.voice_singleton]
    funext j
    simp only [Pi.neg_apply, Voice.single]
    split
    · rfl
    exact (neg_zero).symm
  rw [phaseCut, e, Snap.part_neg, div_inv_eq_mul, ← h.phase, rest_eq,
    Line.payment, Line.phase, Line.phase, Line.phase,
    ← prod_union disjoint_compl_left, union_comm, union_compl]

theorem single_y (i) : newY {i} = (L).y C {i} := by
  funext y; rw [plainY, h.cut_single, one_smul]

theorem single_f (i) : newF {i} = (L).f C {i} := by
  funext y; rw [plainF, h.cut_single, one_smul]

theorem rest_y (i) : newY (rest i) = (L).yOpp C i := by
  funext y; rw [plainY, h.cut_rest]; rfl

theorem rest_f (i) : newF (rest i) = (L).fOpp C i := by
  funext y; rw [plainF, h.cut_rest]; rfl

theorem n_exact : ExactPrice (-(C).N) (C).n :=
  h.built.fine.dials.n.ofK

theorem enh_ne (I : Finset u.Leaves) : (C).enh I ≠ 0 := by
  unfold Scene.enh; split
  · exact h.n_exact.ne_zero
  exact one_ne_zero

private theorem changePhase (I y) :
    ((C).enh I * ph (u.label I).canon y) * cut I y = (L).factor C I y := by
  rw [mul_assoc, phaseCut, mul_div_cancel₀ _ ((p).price_part ..).ne_zero,
    mul_comm, Line.factor]

theorem factor_ne (I y) : (L).factor C I y ≠ 0 :=
  mul_ne_zero (h.phase_exact ..).ne_zero (h.enh_ne _)

/-- Recover the boosted metric and density coefficients. -/
theorem boostY (I y) :
    (Frm y).metric (c.y cm I (dest y)) =
      (cost I * (C).enh I * ph (u.label I).canon y) • newY I y := by
  rw [mul_assoc, plainY, smul_smul, mul_assoc, h.changePhase, mul_smul,
    Line.y, smul_inv_smul₀ (h.factor_ne I y), h.Y, smul_inv_smul₀ (h.ticket.cost_ne _)]

theorem boostF [Cal.ZoomTheory] [EE.Theory] [FolioTheory] (hy : y ∈ Scope) (I) :
    (Frm y).charge (c.F cm I (dest y)) =
      (cost I * (C).enh I * ph (u.label I).canon y) • ((C).n^2 • newF I y) := by
  rw [plainF, smul_comm _ (cut I y), smul_smul, mul_assoc (cost I), mul_assoc,
      h.changePhase, mul_smul, Line.f, smul_smul ((L).factor ..),
      smul_inv_smul₀ (mul_ne_zero (h.factor_ne I y) (pow_ne_zero _ h.n_exact.ne_zero))]
  exact h.charge hy I

/-! ## Dark slots -/

variable [SpotTheory]

theorem darkY (hd : ¬live) (hn : I.Nonempty) (hy : y ∈ Scope) : (L).Y I y = 0 := by
  have w : c.y cm I (dest y) = 0 :=
    by_contra fun ne => hd ((h.present hy).mp ((h.good.y.shows ne).present hn))
  rw [h.Y,w,map_zero,smul_zero]

theorem dark_plainY (hd : ¬live) (hn : I.Nonempty) (hy : y ∈ Scope) :
    newY I y = 0 := by rw [plainY, Line.y, h.darkY hd hn hy, smul_zero,smul_zero]

theorem darkF [Cal.ZoomTheory] [EE.Theory] [FolioTheory]
    (hd : ¬live) (hn : I.Nonempty) (hy : y ∈ Scope) : (L).F C I y = 0 := by
  have w : c.F cm I (dest y) = 0 :=
    by_contra fun ne => hd ((h.present hy).mp ((h.good.F.shows ne).present hn))
  have z := (h.charge hy I).symm
  rw [w,map_zero] at z
  exact (smul_eq_zero.mp z).resolve_left (h.ticket.cost_ne I)

theorem dark_plainF [Cal.ZoomTheory] [EE.Theory] [FolioTheory]
    (hd : ¬live) (hn : I.Nonempty) (hy : y ∈ Scope) :
    newF I y = 0 := by rw [plainF, Line.f, h.darkF hd hn hy, smul_zero,smul_zero]

theorem dark_input (hd : ¬live) (hy : y ∈ Scope) (j) :
    (L).input j y = 0 := by
  have hf : (p).face a.e (X y) := h.porch.faces ((d).domain_sub hy) _
  have hg : ((p).badge a.e t.i (X y)).glow = 0 :=
    by_contra fun ne => hd ((h.walk hy).mp ⟨hf, (h.built.spotAPI.badge ..).glow_ok ne⟩)
  simp only [Ticket.input, Ticket.seed, glow, hg, mul_zero, ofK_zero, zero_mul, Pi.single_zero]

/-- Even using an absolute slot time nearby (and so changing the mask clock),
presence entails the anchor is live. -/
private theorem supported {z} (hy : y ∈ (d).yard k)
    (hz : z ∈ disc ((k).w 101000) (Q).t)
    (hs : u.present ((p).clkM a.e ((d).spot y z)) (dest y)) : live := by
  obtain ⟨i,e,_,q,hf,hl⟩ := hs
  have w := h.built.spotAPI
  have f := w.face (h.porch.faces hy z)
  have f' := w.face hl.1
  obtain rfl : e = a.e := w.separate (fun _ => h.built.mast)
    f'.lit f'.positive hf.1 hf.2.1 f.lit f.positive rfl (h.clock y z)
  have g := (w.live_iff f.lit ⟨rfl,h.clock y z,by simp⟩ i).mpr ⟨q,hf,hl⟩
  have b := (h.box.live_iff i hy (disc_anti (by digitfee) hz)).mp g
  exact h.lane h.bank b ▸ b

end Pass

/-! ## Absolute-time sheet -/

section
omit [Chief]
variable (a t c)

/-- Physical field, peeled via the canonical voice at the actual spot. -/
private def raw (I : Finset u.Leaves) (x : K4 × K) : KM :=
  let q := (d).spot x.1 x.2
  ((p).rep a.e t.i (u.label I) q)⁻¹ • c.y ((p).clkM a.e q) I (dest x.1)

/-- Canonically stripped field, extended with a slot time parameter. -/
private def sheet (I : Finset u.Leaves) (x : K4 × K) : KM :=
  (cost I * (C).enh I)⁻¹ • (Frm x.1).metric (raw a t c I x)

end

local notation "rowSlot" => PoseChart.row k (u.k.w 104000)
local notation "nearSlot" => ZoomCalc.disc (u.k.w 101000) (Spot.t Q)
local notation "page" => sheet a t c

namespace Pass

variable [SpotTheory] (h : Pass r t a c v)
include h

omit h [Chief] [SpotTheory] in
private theorem baySlot {s'} : rowSlot s' ⊆ bay k s' :=
  fun _ hz => ⟨hz.1, disc_anti (by digitfee) hz.2⟩

private theorem raw_dark (hn : I.Nonempty) (hd : ¬live) {x : K4 × K}
    (hx : x ∈ (d).yard k ×ˢ nearSlot) : raw a t c I x = 0 := by
  have z : c.y ((p).clkM a.e ((d).spot x.1 x.2)) I (dest x.1) = 0 :=
    by_contra fun ne => hd (h.supported hx.1 hx.2 ((h.good.y.shows ne).present hn))
  dsimp only [raw]
  rw [z,smul_zero]

private theorem raw_hol (hi : Proper I) {z} (hz : z ∈ (d).times) :
    Hol (raw a t c I) (rowSlot z ×ˢ nearSlot) := by
  by_cases hl : live
  · refine hol_pi_iff.mpr (fun i => hol_pi_iff.mpr fun j => ?_)
    have w := h.box.peel hl (h.fits.clk _ _)
      (h.good.y.peel _ _ (wz hi) (u.takes h.ticket.batch _) i j) z hz
    refine w.congr (fun x _ => ?_)
    exact div_eq_inv_mul ..
  · exact (Hol.const 0).congr (fun _ hx =>
      (h.raw_dark (wz hi).1 hl ⟨h.porch.bay_sub hz (baySlot hx.1),hx.2⟩).symm)

private theorem sheet_hol (hi : Proper I) {z} (hz : z ∈ (d).times) :
    Hol (page I) (rowSlot z ×ˢ nearSlot) := by
  have hj : Hol (fun x : K4 × K => (Frm x.1).j) (rowSlot z ×ˢ nearSlot) :=
    ((h.porch.clear h.porch.valid.jac).hol hz).cmat.comp Hol.id.fst
      (fun _ hx => baySlot hx.1)
  exact (Hol.const _).smul' ((Hol.const ((ofK (d).β ^ 2)⁻¹)).smul'
    ((hj.transposeZ.mul (h.raw_hol hi hz)).mul hj))

private theorem sheet_plain (hn : I.Nonempty) (hy : y ∈ Scope) :
    page I (y, (X y).t) = newY I y := by
  by_cases hl : live
  · dsimp only [sheet, raw]
    have e : (d).spot y (X y).t = X y := rfl
    rw [e, h.clkM, map_smul, h.boostY, ← h.canonical hl hy, smul_smul,
      ← mul_inv, inv_smul_smul₀]
    exact mul_ne_zero (mul_ne_zero (h.ticket.cost_ne _) (h.enh_ne _))
      ((p).price_part ..).ne_zero
  rw [h.dark_plainY hl hn hy, sheet,
    h.raw_dark (x := (y,(X y).t)) hn hl ⟨(d).domain_sub hy,h.closeT hy⟩,
    map_zero,smul_zero]

theorem plain_width (hi : Proper I) : Width Scope (C).R (C).w (newY I) := by
  intro y hy
  have d' := h.stable.mono le_rfl (show (C).g ≤ (C).w from by digitfee) hy
  refine ((h.sheet_hol hi hy.2).comp (Hol.id.pair (h.timeHol.mono d')) ?_).congr
    (fun _ hz => h.sheet_plain (wz hi).1 (d' hz))
  exact fun _ hz => ⟨⟨span_sub (d' hz).1,(panel hy hz).2⟩,h.closeT (d' hz)⟩

theorem width [ArcTheory] (hi : Proper I) : Width Scope (C).R (C).w ((L).y C I) := by
  intro y hy
  have cutHol : Hol (cut I) (patch (C).R (C).w y) :=
    (h.slow hy.2 I).mono (fun _ hz =>
      ⟨span_sub (panel hy hz).1, disc_anti (by digitfee) (panel hy hz).2⟩)
  exact ((cutHol.inv (fun _ _ => h.cut_exact ..)).smul' (h.plain_width hi hy)).congr
    (fun _ _ => inv_smul_smul₀ (h.cut_exact ..).ne_zero _)

end Pass

/-! ## Qualitative bounds -/

namespace Run

theorem Y [SpotTheory] (h : Run r t a c) (I) :
    LiftsOn (fun x => (t.line a c x.1).Y I x.2) Strip := by
  obtain ⟨_, g⟩ := h.good.y.uniform I
  have w : LiftsOn (fun x => c.y (a.cm p t.i x.1) I (dest x.2)) Strip :=
    g.lifts.comp ((h.cm_lifts.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).pair
      (h.porch.valid.hit.lifts.comp LiftsOn.id.snd (fun _ hx => h.cell hx.2))) (Set.mapsTo_univ ..)
  have j : LiftsOn (fun x => (Frm x.2).j) Strip := by
    have z := h.porch.valid.jac.lifts.comp (U := Strip) LiftsOn.id.snd (fun _ hx => h.cell hx.2)
    exact .matrix (fun i l => (z.entry i l).ofK)
  have jt : LiftsOn (fun x => (Frm x.2).jᵀ) Strip := .matrix (fun _ _ => j.entry _ _)
  exact (LiftsOn.const _).smul ((LiftsOn.const ((ofK (d).β ^ 2)⁻¹)).smul ((jt.matMul w).matMul j))

end Run

theorem Pass.qual [ArcTheory] [SpotTheory] (h : Pass r t a c v) (hi : Proper I) :
    ∃ b, Quality Scope (C).R (C).w b ((L).y C I) := by
  obtain ⟨b, w⟩ := h.good.y.bounded I
  obtain ⟨e, we⟩ := exists_price ((C).enh I)⁻¹
  obtain ⟨j, wj⟩ := exists_price (cost I)⁻¹
  refine ⟨(-0 + e) + (j + (b-12*(k).w 400000)), h.width hi, ?_, ?_⟩
  · have g : LiftsOn (ph (-(V I))) Scope := by
      have g' := (h.box.part_lifts t.i (-(V I))).comp (U := Scope)
        ((LiftsOn.const (Q).t).pair LiftsOn.id) (fun _ hy => ⟨Set.mem_univ _,(d).domain_sub hy⟩)
      exact g'
    have l := (h.toRun.Y I).comp (U := Scope) ((LiftsOn.const v).pair LiftsOn.id)
      (fun _ hy => ⟨h.bank,hy⟩)
    unfold Line.y Line.factor
    simp_rw [h.phase,mul_inv,← Snap.part_neg]
    exact (g.mul (.const _)).smul l
  · intro y hy
    rw [Line.y, Line.factor, mul_inv, h.Y]
    exact ((h.phase_exact ..).low.inv.mul we).smul
      (wj.smul ((h.frame hy).metric (w (cm,dest y))))

/-! ## Rebooking -/

/-- For a given coupon, single-line goodness for all passes. -/
def Sound (c : Coupon u) : Prop :=
  ∀ ⦃r t a v⦄, Pass r t a c v → (t.line a c v).Good (a.stage u) (t.band a u)

private def fresh (a : Seat) (u : Slip s) (y : K4) : Seat :=
  { a with
    z := (a.chart u.snap).Z y
    l := ((a.chart u.snap).a y).1
    base := y 3 }

namespace Pass

local notation "axis" => Solo.axis

variable (h : Pass r t a c v)

include h in
private theorem fresh_pass [PorchTheory] (hy : y ∈ (d).yard k) :
    Pass r t (fresh a u y) c v := by
  have f : (fresh a u y).Fits u := ⟨h.porch.faces hy 0,h.clock y 0,h.fits.Λ,h.fits.venue⟩
  have bills (n) (b : t.Bills a u n) : t.Bills (fresh a u y) u n :=
    ⟨b.ne,b.ink,b.lifts,b.shift,b.price⟩
  exact {
    fits := f
    built := h.built
    porch := f.porch h.built
    atTime := fun _ => PorchTheory.chamber h.built f.face
    good := h.good
    ticket := ⟨h.ticket.batch,h.ticket.drum,bills _ h.ticket.ink,
      fun hm => bills _ (h.ticket.muted hm)⟩
    bank := h.bank }

include h in
private theorem fresh_dom (hy : y ∈ (d).yard k) :
    axis (y 3) ∈ ((fresh a u y).chart p).domain k := by
  rw [axis_eq]
  exact ⟨by rw [trans_axis]; exact High.zero,
    by rw [axis_end]; exact (h.porch.times_iff hy.1 _).mp hy.2⟩

variable [SpotTheory]
include h

private theorem axis_plain {z} (hz : axis z ∈ Scope) (hn : I.Nonempty) :
    page I (axis z, bell t.i v) = newY I (axis z) := by
  have e := h.sheet_plain hn hz
  rw [a.actual_axis] at e
  exact e

variable [Solo.Theory] [PorchTheory] (g : Sound c)
include g

/-- Place the center anew: every point in the big yard has its own
seat and axis. We price on that axis at the *same* absolute time. -/
private theorem rebook (hy : y ∈ (d).yard k) (hn : I.Nonempty) :
    Price (-(10^40 * (C).p)) (page I (y, bell t.i v)) := by
  have h' := h.fresh_pass hy
  have hy' := h.fresh_dom hy
  have e : page I (y,bell t.i v) = sheet (fresh a u y) t c I (axis (y 3),bell t.i v) := by
    dsimp only [sheet,raw]
    rw [axis_eq, boostFrame_axis, boostFrame_wing, spot_axis, hit_axis]
    rfl
  rw [e, h'.axis_plain hy' hn]
  exact zero_add (-(10^40 * (C).p)) ▸ (h'.cut_exact ..).price.smul
    (((Solo.Theory.bounds (g h')).y I).price hy')

end Pass

/-! ## Transverse derivatives -/

open Filter

omit [Chief] in
-- As for stress accounting
private theorem near_bank (hv : v ∈ Set.Ioo (-3) 3) : NearZ v bank := by
  have l := sub_pos.mpr hv.1
  have r' := sub_pos.mpr hv.2
  obtain ⟨e, he⟩ := exists_low l.ne'
  obtain ⟨b, hb⟩ := exists_low r'.ne'
  refine ⟨max e b, fun x hx => ?_⟩
  have s' := (mem_disc.mp hx).abs_lt (he.mono (le_max_left _ _))
  have t' := (mem_disc.mp hx).abs_lt (hb.mono (le_max_right _ _))
  rw [abs_of_pos l, abs_lt] at s'
  rw [abs_of_pos r', abs_lt] at t'
  exact ⟨((sub_lt_sub_iff_right v).mp (by simpa using s'.1)).le,
    ((sub_lt_sub_iff_right v).mp t'.2).le⟩

omit [Chief] in
private theorem shift2 [ArcTheory] {f : K → K4 → KM} {F : K4 × K → KM}
    {g : K4 → K} {b : K → K} {α β : K} {i : Fin 4} {fee : ℝ}
    (hf : HolAt F (y,b v)) (eq : g y = b v)
    (hg : HasDifZ g y (Pi.single i 1) β) (hb : HasDifZ b v α β)
    (m : ∀ᶠ x in nhdsZ y, F (x,g x) = f v x)
    (n : ∀ᶠ w in nhdsZ v, F (y,b w) = f w y)
    (pr : Price fee (difZ (fun x => F (x,b v)) y (Pi.single i 1))) :
    Shift fee v α (fun w => f w y) (Cal.D i (f v) y) := by
  refine ⟨_, (((HasDifZ.const y).pair hb).comp hf).congr n, ?_⟩
  have hm := (((HasDifZ.id.pair hg).comp (g := F) (eq.symm ▸ hf)).congr m).difZ

  rw [Cal.D_zoom, hm, eq, show (Pi.single i 1,β) =
        ((Pi.single i 1 : K4), (0 : K)) + (0,β) by simp,
      hf.difZ_dir_add, add_sub_cancel_right]
  have w := (((HasDifZ.id (x := y) (v := Pi.single i 1)).pair (HasDifZ.const (b v))).comp
    (g := F) hf).difZ
  rw [w] at pr
  exact pr

namespace Run

variable [Solo.Theory] [SpotTheory] [PorchTheory] [ArcTheory]
variable (h : Run r t a c) (g : Sound c)
include h g

private theorem shift_axis {z} (hz : Solo.axis z ∈ Scope) {i} (hi : i ≠ 3) :
    ∃ α, ∀ I, Proper I → (RunLane).Shifts (2 * (C).N) (Solo.axis z) i α
      (fun v => plainY a t c v I) := by
  let y := Solo.axis z
  let jmp := fun x => (d).jump p (PoseChart.trans x)
  have hj : HolAt jmp y :=
    ((h.atTime 0).jump_hol.comp (hol_pi_iff.mpr (fun i => Hol.id.apply i.castSucc))
      (show Set.MapsTo PoseChart.trans Scope (reach k) from fun _ e => span_sub e.1)).atZ
      (h.stable.near hz)
  let β := difZ jmp y (Pi.single i 1)
  let α := β / Badge.step s.lanes
  refine ⟨α, fun I hiI v hv => ?_⟩
  have m := h.pass (v := v) ⟨hv.1.le,hv.2.le⟩
  have hol := m.sheet_hol hiI hz.2
  have near : NearZ y (rowSlot (y 3)) :=
    (NearZ.mono (show NearZ y (patch (C).R (C).w y) from
      (WideZ.box ..).near mem_box_self) (fun _ hx => ⟨span_sub (panel hz hx).1,(panel hz hx).2⟩))
  let time := fun x => (a.actual p t.i v x).t
  apply shift2 (F := page I) (g := time) (b := bell t.i) (β := β)
  · exact hol.atZ (near.prod ⟨_,Set.Subset.rfl⟩)
  · unfold time; rw [a.actual_axis]; rfl
  · exact ((HasDifZ.const (bell t.i v)).add (hj.hasDifZ _)).congr_value (zero_add _)
  · have e := (HasDifZ.const (Badge.center t.i)).add
      ((HasDifZ.const (Badge.step s.lanes)).mul (HasDifZ.id (x := v) (v := α)))
    apply e.congr_value
    rw [zero_mul, zero_add, zero_add, mul_div_cancel₀]
    unfold Badge.step; positivity
  · exact (show ∀ᶠ x in nhdsZ y, x ∈ Scope from h.stable.near hz).mono
      (fun _ hx => m.sheet_plain (wz hiI).1 hx)
  · exact (show ∀ᶠ w in nhdsZ v, w ∈ bank from near_bank hv).mono
      (fun _ hw => (h.pass hw).axis_plain hz (wz hiI).1)
  · exact (trans_price (D := rowSlot (y 3)) (span_sub hz.1)
      (fun _ e q => ⟨e,by rw [q]; exact mem_disc_self⟩)
      (hol.comp (Hol.id.pair (.const _)) (fun _ hx => ⟨hx, mem_disc_self⟩))
      (fun _ hx => m.rebook g (h.porch.bay_sub hz.2 (Pass.baySlot hx)) (wz hiI).1)
      hi).mono (by digitfee)

end Run

/-! ## Assembling the credit -/

omit [Chief] in
private theorem shift_congr {y : K4} {i : Fin 4} {α : K} {fee : ℝ} {f g : K → K4 → KM}
    (hs : (RunLane).Shifts fee y i α f) (he : Set.EqOn f g bank) :
    (RunLane).Shifts fee y i α g := by
  intro z hz
  obtain ⟨m,hd,hp⟩ := hs hz
  rw [← he ⟨hz.1.le,hz.2.le⟩]
  exact ⟨m,hd.congr ((show ∀ᶠ w in nhdsZ z, w ∈ bank from near_bank hz).mono
    (fun _ hw => congrFun (he hw) y)),hp⟩

variable [SpotTheory]

private theorem Pass.end_dark (h : Pass r t a c v) (hv : v = -3 ∨ v = 3) :
    ¬live := by
  intro hl
  have hb := bell_unit t.i h.bank
  obtain ⟨e,g⟩ := h.slot ⟨hb.1.le,hb.2.le⟩ hl
  rcases hv with rfl|rfl
  · exact lt_irrefl _ e
  exact lt_irrefl _ g

private theorem Run.edge (h : Run r t a c) (hv : v = -3 ∨ v = 3) (i) (hy : y ∈ Scope) :
    (L).y C {i} y = 0 := by
  have h' := h.pass (v := v) (by rcases hv with rfl|rfl <;> constructor <;> norm_num)
  rw [Line.y,h'.darkY (h'.end_dark hv) (singleton_nonempty _) hy,smul_zero]

theorem Run.rich [Solo.Theory] [ArcTheory] [PorchTheory]
    (h : Run r t a c) (g : Sound c) : (RunLane).Rich C B where
  good := {
    pos := by change (0 : K) < 3; norm_num
    rad := (Price.ofNat 3).mono (by digitfee)
    good := fun _ hv => g (h.pass hv)
    hz := h.freq
    tune := h.freq
    theta := h.theta
    «k» := h.wave_k
    input := h.input
    Y := h.Y }
  left i _ hy := h.edge (.inl rfl) i hy
  right i _ hy := h.edge (.inr rfl) i hy
  still _ _ hy := h.still hy
  shifts _ _ hy hj := by
    have b := (h.pass bank_zero).band
    obtain ⟨α,w⟩ := h.shift_axis g hy hj
    exact ⟨α, fun i =>
      ⟨shift_congr (w _ (b.singleton i)) (fun _ hv => (h.pass hv).single_y i),
       fun _ => shift_congr (w _ (b.proper_rest i)) (fun _ hv => (h.pass hv).rest_y i)⟩⟩

variable [ArcTheory] [Cal.ZoomTheory] [EE.Theory] [FolioTheory]

theorem Pass.track (h : Pass r t a c v) : t.Track a c v where
  present := h.present
  «live» := h.walk
  hit _ := rfl
  clkT y := h.clock y _
  clkM := h.clkM
  copy := h.copy
  ratio := h.ratio
  retouch := h.retouch
  hol hy := h.coords.mono (h.disc_scope hy)
  close hy := h.close hy
  charge := h.charge
  upper := h.upper
  solo := h.pay_solo
  bill := h.bill_tx
  moment := h.moment
  copy_axis := h.copy_axis

variable [IntegrationTheory] [PorchTheory] [Solo.Theory]

theorem Run.credit (h : Run r t a c) (g : Sound c) : t.Credit a c where
  rich := h.rich g
  track hv := (h.pass hv).track
  vac muted := by
    dsimp only
    intro y hy
    let f := fun z => c.F z univ (dest y)
    have fp : PeriodicZ f :=
      fun _ _ e => congrFun (h.good.F.periodic _ _ _ e) _
    obtain ⟨_,w⟩ := h.good.F.uniform univ
    have fl : Lifts f := by
      have r := w.lifts.comp (U := Set.univ) (LiftsOn.id.pair (.const (dest y)))
        (Set.mapsTo_univ ..)
      exact r
    have m := h.range.mask hy fp fl {t.i} (fun z ne => by
      obtain ⟨j,e,b,q,n⟩ := (h.good.F.shows ne).staged (mem_univ _)
      obtain rfl := h.same hy q
      have eq : j = t.i := by_contra fun nj => n (muted j (u.mem_pool.mpr b) nj)
      exact ⟨j,mem_singleton.mpr eq,_,q⟩)
    rw [sum_singleton] at m
    let l := (Frm y).charge.restrictScalars K
    let n := (C).n
    change l (integralZ unitZ (fun z : Clock (Fin 1) => f (z 0))) =
      (ofK (Badge.step _) * n^2 * cost univ) • wash (fun v =>
        (n^2)⁻¹ • (t.line a c v).F C univ y)
    rw [m,map_smul,mul_assoc,mul_smul]
    have sq (b : K) (z : KM) : ofK b • z = b • z := IsScalarTower.algebraMap_smul KC b z
    rw [sq]
    congr 1
    let mlt : KM →ₗ[K] KM := (n^2 * cost univ) • LinearMap.id
    change _ = mlt (wash _)
    rw [wash,wash,map_integralZ,map_integralZ]
    apply integralZ_congr
    rw [boxZ_set_k, Set.uIcc_of_le (by norm_num)]
    intro v hv
    have b := h.pass (v := v) hv
    change (Frm y).charge (c.F (a.cm p t.i v) univ (dest y)) =
      (n^2 * cost univ) • (n^2)⁻¹ • _
    rw [b.charge hy, mul_comm, mul_smul, smul_inv_smul₀ (pow_ne_zero _ b.n_exact.ne_zero)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Digit
