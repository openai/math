module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj

open scoped Names

open_stabilization_methods

/-!
# Operator coefficients, cone partition, and escape data

We can estimate fine-scale coefficients by subtracting off the
reference at scaled jets first, then using homogeneity.
The reference terms are macro.
This supplies both parts of the pointwise bounds used in the commutator.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.Cyl SmoothBranching.WJ SmoothBranching.EAlg Branching.Rig.Adj.Mode SmoothBranching.Render.Mode SmoothBranching.Rig.Adj.Mode

section
/-- Codegree. -/
def Wd.co (i : Wd) : ℕ := 2 - i.len

def gmatrix (l : Wd) (η : X4) (g : Jet2 RV) (b : Jet2 Block) : RM :=
  match l with
  | .nil => linC η g b
  | .one i => linB g.1 b.1 i
  | .two i j => linA g.1.1 b.1.1 i j

abbrev Slot := X4 × Jet2 RV × Jet2 Block

def pack (l : Wd) (q : Slot) : CM :=
  (innerMask q.1 * (rad q.1)⁻¹ ^ l.co) • cx (gmatrix l (dir q.1) q.2.1 q.2.2)

def raw (g : Tensor) (B : BlockField) (l : Wd) (x : X4) : CM :=
  pack l (x, rj2 g x, rj2 B x)

/-- Gravitational operator on the torus, with inner mask.
The metric and block field arguments are already recentered. -/
def Ptor (g : Tensor) (B : BlockField) : Op :=
  ⟨fun l => wrapFun (raw g B l)⟩

def Profile.P (d : Profile) : Op := Ptor d.g d.B
def Profile.base (d : Profile) : Op := Ptor d.ref d.B

lemma raw_zero {x : X4} (hx : x ∉ middle) (g : Tensor) (B : BlockField) (l : Wd) :
    raw g B l =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [inner_cut.off hx] with y hy
  simp [raw, pack, hy]

lemma raw_short (g : Tensor) (B : BlockField) (l : Wd) :
    Cyl.Short (raw g B l) := by
  intro x hx
  by_cases h : x ∈ middle
  · exact (ann_norm (middle_ann h)).le
  · exact (hx (raw_zero h ..).eq_of_nhds).elim

lemma Lor.det {g : RV} (h : Lor g) : (mat g).det ≠ 0 := h.1.det_ne

def slotOK (q : Slot) : Prop := q.1 ∈ ann ∧ Lor q.2.1.1.1

lemma pack_cd (l : Wd) {q : Slot} (hq : slotOK q) (n : ℕ) :
    ContDiffAt ℝ n (pack l) q := by
  have hx : ContDiffAt ℝ n Prod.fst q := contDiffAt_id.fst
  have hg : ContDiffAt ℝ n (fun q => q.2.1) q := contDiffAt_id.snd.fst
  have hb : ContDiffAt ℝ n (fun q => q.2.2) q := contDiffAt_id.snd.snd
  have hn := ann_ne hq.1
  have hη := (contDiffAt_dir hn).comp q hx
  have hsm := ((inner_cut.smooth.of_le (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp q hx).mul
    (((contDiffAt_rad hn).comp q hx |>.inv (ann_rad hq.1).ne').pow l.co)
  suffices h : ContDiffAt ℝ n (fun q => gmatrix l (dir q.1) q.2.1 q.2.2) q from
    hsm.smul (cx.contDiff.contDiffAt.comp q h)
  cases l using Wd.split with
  | nil => exact linC_cd hη hg hb hq.2.det
  | one i => exact contDiffAt_pi.mp (linB_cd hg.fst hb.fst hq.2.det) i
  | two i j => exact contDiffAt_pi.mp (contDiffAt_pi.mp (linA_cd hg.fst.fst hb.fst.fst hq.2.det) i) j

lemma pack_diff_scale [Gravity.API] (l : Wd) (x : X4) {g h : Jet2 RV} (b : Jet2 Block)
    (hg : Lor g.1.1) (hh : Lor h.1.1) (t : ℝ) :
    pack l (x, scaleJet2 t g, b) - pack l (x, scaleJet2 t h, b) =
      t^l.co • (pack l (x, g, b) - pack l (x, h, b)) := by
  have e : gmatrix l (dir x) (scaleJet2 t g) b - gmatrix l (dir x) (scaleJet2 t h) b =
      t^l.co • (gmatrix l (dir x) g b - gmatrix l (dir x) h b) := by
    cases l using Wd.split with
    | nil =>
      simp only [gmatrix, linC, add_sub_add_right_eq_sub,
        Gravity.API.einC_scale _ hg.det, Gravity.API.einC_scale _ hh.det, ← smul_sub]
      rfl
    | one i =>
      simp only [gmatrix, linB, scaleJet2, Pi.add_apply, add_sub_add_right_eq_sub,
        Gravity.API.einB_scale _ hg.det, Gravity.API.einB_scale _ hh.det, Pi.smul_apply,
        ← smul_sub, Wd.co, Wd.len, Wd.l]
      simp
    | two i j => simp [Wd.co, Wd.len, Wd.l, gmatrix, scaleJet2, scaleJet1]
  simp only [pack, ← smul_sub, ← map_sub, e, map_smul]
  exact smul_comm ..

/-! ## Estimates at the pulse scale -/

section
variable {x : Hy X4}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Hy (X4 → E)} {n : ℕ} {δ A : Hy ℝ} {B : Budget}

lemma SJ.view (hx : Ev (x ∈ ann)) (hp : Ev (δ ≠ 0)) (he : δ ≲[B] 1)
    (h : SJ B (n+2) (sc δ) x A f) :
    SJ B n (sc δ) x A (fun y => scaleJet2 δ (rj2 f y)) := by
  have hr : SJ B n (sc δ) x 1 rad :=
    .sc_macro (.of_compact (ring_compact ..) (fun _ e => contDiffAt_rad (ann_ne e)) hx) hp he
  have ht : SJ B n (sc δ) x 1 (fun y => rad y ^ 2) := by
    simpa only [sq, mul_one] using hr.mul hr
  have hi : SJ B n (sc δ) x (δ⁻¹*A) (grad f) :=
    .pi fun i => (h.pd hp i).lower (by omega)
  have hj : SJ B n (sc δ) x (δ⁻¹*(δ⁻¹*A)) (hess f) :=
    .pi fun i => .pi fun j => (h.pd hp j).pd hp i
  exact ((h.lower (by omega)).prod (((hr.smul hi).const_smul (.refl δ)).mono (by ugrow []))).prod
    (((ht.smul hj).const_smul (.refl (δ^2))).mono (by ugrow []))

lemma jet_rj (hx : Ev (x ∈ ann)) (h : JetAt B (n+2) A f x) :
    JetAt B n A (rj2 f) x := by
  have p : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero
  have hi : SJ B n (sc 1) x A (rj2 f) :=
    ((SJ.sc_macro h p (.refl _)).view hx p (.refl _)).congr
      (.of_forall (.of_forall fun _ => by simp only [scaleJet2, scaleJet1, one_pow, one_smul]))
  have e : sc (E := X4) 1 = .refl ℝ X4 := by ext; rw [sc_apply one_ne_zero]; simp
  rwa [e, SJ.unit] at hi

lemma view_sub {g h : X4 → E} (hg : IsCd 2 g) (hh : IsCd 2 h) (t : ℝ) (y : X4) :
    scaleJet2 t (rj2 (g - h) y) =
      scaleJet2 t (rj2 g y) - scaleJet2 t (rj2 h y) := by
  rw [rj2_linear.sub hg hh, Pi.sub_apply]
  simp [scaleJet2, scaleJet1, smul_sub]

end

lemma fits_slot (q : Hy Slot) (h : ‖q‖ ≲[mac] 1)
    (hx : Ev (q.1 ∈ ann)) (hg : Fits q.2.1.1.1 Lor) : Fits q slotOK :=
  letI := FiniteDimensional.proper_real (Jet2 Block)
  (Fits.any h).mono fun _ e _ =>
    ((fits_ann hx).pred (e.map (.const Prod.fst) (.of_forall (fun [_] =>
      continuous_fst.continuousAt)))).and
      (hg.pred (e.map (.const (fun q : Slot => q.2.1.1.1))
        (.of_forall (fun [_] => continuous_snd.fst.fst.fst.continuousAt))))

variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile}

namespace Sound

variable (h : Sound c d)
include h

lemma block_rj (hx : Ev (x ∈ ann)) (n : ℕ) :
    JetAt mac n 1 (rj2 d.B) x := jet_rj hx (h.block_jet hx _)

lemma raw_ref (hx : Ev (x ∈ ann)) (l : Wd) (n : ℕ) :
    JetAt mac n 1 (raw d.ref d.B l) x := by
  have hq := (JetAt.id (fits_ann hx).bound).prodMk
    ((jet_rj hx (h.ref_jet hx _)).prodMk (h.block_rj hx n))
  exact hq.comp_left (g := pack l)
    ((fits_slot _ hq.val hx (h.fits_ref hx)).jet
      (.const _) (.of_forall (fun _ g => pack_cd l g n))) (.const _)

lemma raw_ref_any (x : Hy X4) (l : Wd) (n : ℕ) :
    JetAt mac n 1 (raw d.ref d.B l) x := by
  by_cases hx : Ev (x ∈ middle)
  · exact h.raw_ref (hx.mono fun e => middle_ann e) l n
  · exact JetAt.zero.congr ((ev_not.mpr hx).mono fun e => raw_zero e ..)

lemma cd_ref (n : ℕ) : Ev (IsCd n d.ref) := by
  obtain ⟨_, g, _⟩ := h.refBound n
  exact g.mono fun g => g.isCd

lemma cd_block (n : ℕ) : Ev (IsCd n d.B) := by
  obtain ⟨_, g, _⟩ := h.block.bound n
  exact g.mono fun g => g.isCd

end Sound

def fill (t : ℝ) (B : BlockField) (g : Tensor) (x : X4) : Slot :=
  (x, scaleJet2 t (rj2 g x), rj2 B x)

namespace Sound

variable [Early] [Slow]
variable (h : Sound c d) (hx : Ev (x ∈ ann))
include h hx

lemma fill_ref :
    SJ mac 202 (sc c.δ) x 1 (fill c.δ d.B d.ref) :=
  (SJ.sc_id c.δne c.δbound (fits_ann hx).bound).prod
    (((h.ref_sj hx _).view hx c.δne c.δbound).prod
      (SJ.sc_macro (h.block_rj hx _) c.δne c.δbound))

lemma fill_diff :
    SJ subp 202 (sc c.δ) x (rate (d.w x)) (fun y =>
      fill c.δ d.B d.g y - fill c.δ d.B d.ref y) := by
  have hij := (h.diff_sj hx).view (n := 298) hx c.δne (c.δbound.mono mac_subp)
  refine (SJ.zero.prod (hij.lower.prod SJ.zero)).congr ?_
  filter_upwards [h.metricCd, h.cd_ref 2] with _ hg hr
  exact .of_forall fun y => Prod.ext (sub_self y)
    (Prod.ext (view_sub hg hr _ y).symm (sub_self _))

lemma pack_diff (l : Wd) :
    SJ subp 202 (sc c.δ) x (rate (d.w x)) (fun y =>
      pack l (fill c.δ d.B d.g y) - pack l (fill c.δ d.B d.ref y)) :=
  ((h.fill_ref hx).mono_budget mac_subp).mac_diff (h.fill_diff hx)
    (rate_small (h.wpos hx)) (fits_slot _ (h.fill_ref hx).val hx (h.fits_ref hx)) _
    (.const _) (.of_forall (fun _ e => pack_cd l e _))

omit [Slow] in
lemma near_lor :
    Ev (∀ᶠ y in 𝓝 x, Lor (d.g y) ∧ Lor (d.ref y)) := by
  have hL : Ev (Lor (d.ref x)) :=
    (h.fits_ref hx).open_pred (.const _) (.of_forall (fun _ e => e.near))
  filter_upwards [hx, h.lor_g hx, hL, h.metricCd, h.cd_ref 2] with _ hx g r gc rc
  exact ((gc.contDiffAt (ann_ne hx)).continuousAt.eventually g.near).and
    ((rc.contDiffAt (ann_ne hx)).continuousAt.eventually r.near)

lemma raw_diff [Gravity.API] (l : Wd) :
    SJ subp 202 (sc c.δ) x (rate (d.w x)/c.δ^l.co)
      (fun y => raw d.g d.B l y - raw d.ref d.B l y) := by
  refine (((h.pack_diff hx l).const_smul (.refl (c.δ^l.co)⁻¹)).mono (by ugrow [])).congr ?_
  filter_upwards [h.near_lor hx, c.δne] with _ g hp
  filter_upwards [g] with y hy
  unfold fill
  rw [pack_diff_scale _ _ _ _ _ _, inv_smul_smul₀ (pow_ne_zero _ hp)]
  · rfl
  · exact hy.1
  · exact hy.2

end Sound

omit [Zoom] [Depth] in
lemma Ptor_local (g : Tensor) (B : BlockField) (l : Wd) {x : X4} (hx : ‖x‖ ≤ 1/2) :
    (Ptor g B).c l =ᶠ[𝓝 x] raw g B l := by
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (lt_of_le_of_lt hx (by norm_num : (1:ℝ)/2 < 3/4)))] with y hy
  exact (raw_short ..).wrap_eq hy

omit [Zoom] [Depth] in
lemma Ptor_period (g : Tensor) (B : BlockField) (l : Wd) : Micro.TPer ((Ptor g B).c l) :=
  tPer_wrapFun (raw g B l)

namespace Sound

variable (h : Sound c d)
include h

lemma base_c (l : Wd) (x : Hy X4) (n : ℕ) : JetAt mac n 1 (d.base.c l) x := by
  rw [← SJ.unit]
  refine SJ.of_period (.of_forall (Ptor_period d.ref d.B l)) ?_
  exact (SJ.unit.mpr (h.raw_ref_any (wrap x) l n)).congr (.of_forall (Ptor_local _ _ _ (norm_wrap x)))

variable [Early] [Slow] [Gravity.API]

lemma delta_c (l : Wd) (x : Hy X4) :
    SJ subp 202 (sc c.δ) x (rate (d.W x)/c.δ^l.co)
      (fun y => d.P.c l y - d.base.c l y) := by
  refine SJ.of_period ?_ ?_
  · exact .of_forall ((Ptor_period d.g d.B l).sub (Ptor_period d.ref d.B l))
  · refine SJ.congr ?_ (.of_forall ((Ptor_local d.g d.B l (norm_wrap x)).fun_sub
      (Ptor_local d.ref d.B l (norm_wrap x))))
    by_cases hx : Ev (wrap x ∈ middle)
    · have he : Ev (rate (d.W x) = rate (d.w (wrap x))) := by
        filter_upwards [hx] with _ hx
        rw [Profile.W, wrapFun, (far_cut.on_ (middle_inside hx)).eq_of_nhds, one_mul, add_sub_cancel]
      exact (h.raw_diff (hx.mono fun e => middle_ann e) l).mono (by ugrow [he])
    · refine SJ.zero.congr ?_
      filter_upwards [ev_not.mpr hx] with _ e
      simpa only [sub_self] using! (raw_zero e d.g d.B l).fun_sub (raw_zero e d.ref d.B l)

lemma c_rule (l : Wd) (x : Hy X4) {A : Hy ℝ} (ha : 1 ≲[subp] A)
    (hd : rate (d.W x)/c.δ^l.co ≲[subp] A) :
    SJ subp 202 (sc c.δ) x A (d.P.c l) :=
  (((SJ.sc_macro (h.base_c l x _) c.δne c.δbound).mono_budget mac_subp).mono ha).add_to _
    ((h.delta_c l x).mono hd)

lemma dc_rule (l : Wd) (x : Hy X4) (i : Ix4) {A : Hy ℝ} (ha : 1 ≲[subp] A)
    (hd : c.δ⁻¹ * (rate (d.W x)/c.δ^l.co) ≲[subp] A) :
    SJ subp 201 (sc c.δ) x A (pd i (d.P.c l)) := by
  have hb := h.base_c l x 202
  have hb' : SJ mac 201 (sc c.δ) x 1 (pd i (d.base.c l)) :=
    SJ.sc_macro (hb.pd i) c.δne c.δbound
  have g := h.delta_c l x
  refine ((hb'.mono_budget mac_subp).mono ha).add_to _ (((g.pd c.δne i).mono hd).congr ?_)
  filter_upwards [hb.cd, g.cd] with _ hb g
  filter_upwards [hb.eventually (by decide), g.eventually (by decide)] with y hb g
  have hp : ContDiffAt ℝ 202 (d.P.c l) y := by
    simpa only [sub_add_cancel] using! g.add hb
  exact (pd_sub (hp.differentiableAt (by decide)) (hb.differentiableAt (by decide))).symm

variable {k : Hy ℝ}

lemma coeff_high (hk : c.High k) (x : Hy X4) (l : Wd) :
    SJ subp 202 (sc c.δ) x (k^2 / k^l.len) (d.P.c l) ∧
    (∀ i, SJ subp 201 (sc c.δ) x ((c.eps (d.W x)/c.δ*k^2) / k^l.len) (pd i (d.P.c l))) ∧
    (l.len < 2 → SJ subp 202 (sc c.δ) x ((c.eps (d.W x)/c.δ*k) / k^l.len) (d.P.c l)) := by
  have hw := h.Wpos x
  have he := c.δ_eps (show 1 ≲[subp] d.W x by ugrow [h.W_one x])
  have hf := c.rate_eps hw
  have hg := rate_small hw
  have hl : l.len = 0 ∨ l.len = 1 ∨ l.len = 2 := by have := l.len_le; omega
  have hδ : 1 ≲[subp] c.δ * k := by tempoB [hk.high]
  have p : 1 ≲[subp] k^2 / k^l.len ∧
      c.δ⁻¹ ^ l.co ≲[subp] k^2 / k^l.len := by
    rcases hl with e|e|e <;> norm_num only [Wd.co, e] <;>
      ugrow [hk.pos, c.δne, hδ, c.δbound, mac_subp]
  have z : c.δ⁻¹ ^ l.co ≐ (c.δ ^ l.co)⁻¹ := by simp only [inv_pow]; ugrow []
  refine ⟨h.c_rule l x p.1 (by ugrow [hg, p, z]), fun i => h.dc_rule l x i
    (by ugrow [p, he, c.δne]) (by ugrow [hf, p, z]), fun hlo => h.c_rule l x ?_ ?_⟩
  all_goals rcases (show l.len = 0 ∨ l.len = 1 by omega) with e|e <;>
    norm_num only [Wd.co, e] <;> ugrow [hk.pos, c.δne, hδ, c.δbound, mac_subp, he, hf]

/-- Global jet data for commutator calculations, including near
the taper of the torus extension. -/
lemma opAt (hk : c.High k) (x : Hy X4) {s : Hy ℝ} (hs : Ev (0 < s)) :
    OpAt (c.cost k) c.δ k (c.q k) c.E (c.L k) s (d.W x) (c.eps (d.W x)) x d.P := by
  have hw := h.Wpos x
  have t := c.subp_cost k
  have p : 1 ≲[c.cost k] d.W x := by ugrow [h.W_one x]
  exact ⟨hk.scales hs, ⟨hw, p, (h.Wsmall x).mono t⟩, hk.eps hw p,
    fun l => (h.coeff_high hk x l).1.lower.mono_budget t,
    fun l i => ((h.coeff_high hk x l).2.1 i).lower.mono_budget t,
    fun l hl => ((h.coeff_high hk x l).2.2 hl).lower.mono_budget t⟩

end Sound

end

/-! ## Principal symbol

The degree-zero parametrix V multiplying the principal symbol into a
scalar is the residue from the TT algebra. We use the same factorization
for recovery later. -/

def ell (g : RV) (B : Block) (ξ : X4) : CM :=
  cx (TT.symbol g ξ (gaugeSymbol B ξ) B.A)

def vv (g : RV) (B : Block) (ζ : X4) : CM :=
  cx (TT.residue g ζ (gaugeSymbol B ζ) B.A)

/-- Parametrix symbol, local version (no wrapping). -/
def Profile.V (d : Profile) (z : Phase) : CM :=
  vv (d.g z.1) (d.B z.1) (dir z.2)

/-- The characteristic quadratic form. -/
def Profile.p (d : Profile) (z : Phase) : ℝ :=
  quadChar (d.g z.1) z.2

lemma ell_eq (g : RV) (B : Block) (ξ : X4) :
    ell g B ξ = ∑ i, ∑ j, (ξ i * ξ j) • cx (linA g B i j) := by
  simp only [ell, ← sum_linA, map_sum, map_smul]

lemma lead_core (d : Profile) {z : Phase} (hx : ‖z.1‖ ≤ 1/2) (hm : innerMask z.1 = 1) :
    d.P.lead z = ell (d.g z.1) (d.B z.1) z.2 := by
  rw [Op.lead_eq, ell_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Profile.P, (Ptor_local ..).eq_of_nhds, raw, pack, hm]
  · simp only [Wd.co, Wd.len, Wd.l]
    simp; rfl
  · exact hx

lemma star_ell {g : RV} (hg : Lor g) (B : Block) (ξ : X4) :
    star (ell g B ξ) = ell g B ξ := by
  rw [ell, star_cx, TT.transpose_symbol hg.det, B.isSymm_A.eq]

lemma ell_smul (g : RV) (B : Block) (t : ℝ) (ξ : X4) :
    ell g B (t • ξ) = t^2 • ell g B ξ := by
  rw [ell_eq, ell_eq]
  simp only [Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm, sq]

lemma quad_smul (g : RV) (t : ℝ) (ξ : X4) :
    quadChar g (t • ξ) = t^2 * quadChar g ξ := by
  simp only [quadChar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]

lemma vv_left {g : RV} (hg : Lor g) {B : Block} (hb : B.Pos) {ζ : X4} (hz : ζ ≠ 0) :
    vv g B ζ * ell g B ζ = quadChar g ζ • 1 := by
  rw [vv, ell, ← cx_mul, TT.residue_symbol hg.det (gaugeSymbol_pos hb hz).det_ne hb.1.det_ne,
    map_smul, cx_one]

lemma vv_right {g : RV} (hg : Lor g) {B : Block} (hb : B.Pos) {ζ : X4} (hz : ζ ≠ 0) :
    ell g B ζ * vv g B ζ = quadChar g ζ • 1 := by
  rw [vv, ell, ← cx_mul, TT.symbol_residue hg.det (gaugeSymbol_pos hb hz).det_ne hb.1.det_ne,
    map_smul, cx_one]

lemma factor {d : Profile} {z : Phase}
    (hx : ‖z.1‖ ≤ 1/2) (hm : innerMask z.1 = 1) (hg : Lor (d.g z.1))
    (hb : (d.B z.1).Pos) (hz : z.2 ≠ 0) :
    d.V z * d.P.lead z = d.p z • 1 ∧ d.P.lead z * d.V z = d.p z • 1 := by
  have hn : dir z.2 ≠ 0 := fun e => by simpa [e] using rad_dir hz
  rw [lead_core _ hx hm]
  let R := rad z.2 ^ 2
  have hp : d.p z = R * quadChar (d.g z.1) (dir z.2) := by
    rw [show R = _ from rfl, ← quad_smul, rad_smul_dir]; rfl
  have he : ell (d.g z.1) (d.B z.1) z.2 =
      R • ell (d.g z.1) (d.B z.1) (dir z.2) := by
    rw [show R = _ from rfl, ← ell_smul, rad_smul_dir]
  rw [hp, he, mul_smul, mul_smul_comm, smul_mul_assoc, Profile.V,
    vv_left hg hb hn, vv_right hg hb hn]
  exact ⟨rfl, rfl⟩

/-! ## Phase-space scaling for V and other symbols -/

abbrev Params := X4 × RV × Block × X4

def paramOK (q : Params) : Prop :=
  q.1 ∈ ann ∧ Lor q.2.1 ∧ q.2.2.1.Pos ∧ q.2.2.2 ≠ 0

def vForm (q : Params) : CM := vv q.2.1 q.2.2.1 (dir q.2.2.2)
def pForm (q : Params) : ℝ := quadChar q.2.1 q.2.2.2

lemma vForm_cd (n : ℕ) {q : Params} (h : paramOK q) : ContDiffAt ℝ n vForm q := by
  obtain ⟨_, g, b, hz⟩ := h
  have hi : ContDiffAt ℝ n (fun y => y) q := contDiffAt_id
  have hb := hi.snd.snd.fst
  have hd : ContDiffAt ℝ n (fun q => dir q.2.2.2) q :=
    ContDiffAt.comp (g := dir) q (contDiffAt_dir hz) hi.snd.snd.snd
  have he : dir q.2.2.2 ≠ 0 := fun e => by simpa [e] using rad_dir hz
  have ha : ContDiffAt ℝ n (fun q => q.2.2.1.A) q :=
    (symmMat : Mat 4 4 →L[ℝ] Mat 4 4).contDiff.contDiffAt.comp q hb.fst
  exact cx.contDiff.contDiffAt.comp q (TT.residue_cd hi.snd.fst hd (gaugeSymbol_cd hb hd) ha
    g.det (gaugeSymbol_pos b he).det_ne b.1.det_ne)

lemma pForm_cd (n : ℕ) {q : Params} (h : paramOK q) : ContDiffAt ℝ n pForm q :=
  quadChar_cd contDiffAt_id.snd.fst contDiffAt_id.snd.snd.snd h.2.1.det

def param (g : Tensor) (B : BlockField) (k : ℝ) (z : Phase) : Params :=
  (z.1, g z.1, B z.1, k⁻¹ • z.2)

lemma vForm_param (d : Profile) {k : ℝ} (hk : 0 < k) (z : Phase) :
    vForm (param d.g d.B k z) = d.V z := by
  simp [vForm, param, dir_smul (inv_pos.mpr hk), Profile.V]

lemma pForm_param (d : Profile) {k : ℝ} (hk : k ≠ 0) (z : Phase) :
    k^2 * pForm (param d.g d.B k z) = d.p z := by
  simp only [pForm, param, Profile.p, quad_smul, inv_pow]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hk)]

variable {k : Hy ℝ} {z : Hy Phase}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma SJ.tighten {B : Budget} {n : ℕ} {A : Hy ℝ} {f : Hy (Phase → F)}
    (h : SJ B n (sc2 1 k) z A f) {δ : Hy ℝ}
    (hp : Ev (δ ≠ 0)) (he : δ ≲[B] 1) : SJ B n (sc2 δ k) z A f := by
  have hx : JetAt B n 1 (fun y : Phase => y) 0 := .id (.const _)
  have hy := hx.fst.const_smul he
  simp only [one_mul] at hy
  refine h.pull _ (hy.prodMk hx.snd) (.of_forall (by simp)) ?_
  filter_upwards [hp] with _ hp y
  simp [sc2_apply, sc_apply hp, sc_apply one_ne_zero]

/-- Annular frequency at k, spatial point on annulus. -/
structure Node (k : Hy ℝ) (z : Hy Phase) : Prop where
  x : Ev (z.1 ∈ ann)
  ξ : ‖z.2‖ ≐ k
  pos : Ev (0 < k)

namespace Node

variable (h : Node k z)
include h

lemma kne : Ev (k ≠ 0) := h.pos.mono ne_of_gt

lemma ne : Ev (z.2 ≠ 0) := by
  have : Ev (‖z.2‖ ≠ 0) := by ugrow [h.ξ, h.kne]
  exact this.mono (norm_ne_zero_iff.mp)

lemma normalize : ‖k⁻¹ • z.2‖ ≐ 1 := by
  simp only [norm_smul]; ugrow [h.ξ, h.kne]

lemma fits_ξ : Fits (k⁻¹ • z.2) (· ≠ 0) := by
  refine (Fits.any (by ugrow [h.normalize])).mono fun X hx _ => ?_
  by_contra! g
  have g := ev_not.mpr g
  have : Ev (dist (k⁻¹ • z.2) X = ‖k⁻¹ • z.2‖) :=
    g.mono fun e => by rw [not_ne_iff.mp e, dist_zero_right]
  exact hx.near (by ugrow [h.normalize, this])

lemma params {g : Hy Tensor} {B : Hy BlockField}
    (hg : Fits (g z.1) Lor) (hb : Fits (B z.1) Block.Pos) :
    Fits (param g B k z) paramOK :=
  (fits_ann h.x).prod (hg.prod (hb.prod h.fits_ξ))

lemma param_sj {g : Hy Tensor} {B : Hy BlockField} {δ : Hy ℝ}
    (hp : Ev (δ ≠ 0)) (he : δ ≲[mac] 1) {n : ℕ}
    (hg : SJ mac n (sc δ) z.1 1 g) (hb : SJ mac n (sc δ) z.1 1 B) :
    SJ mac n (sc2 δ k) z 1 (param g B k) := by
  have hj : SJ mac n (sc k) z.2 k (fun y => y) :=
    SJ.sc_id h.kne (.refl _) (by ugrow [h.ξ])
  have ht := (hj.const_smul (.refl k⁻¹)).mono (B := 1) (by ugrow [])
  exact ((SJ.sc_id hp he (fits_ann h.x).bound).of_fst).prod
    (hg.of_fst.prod (hb.of_fst.prod ht.of_snd))

end Node

namespace Sound

variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile}
variable (h : Sound c d) (q : Node k z)
include h q

lemma fits_param_ref : Fits (param d.ref d.B k z) paramOK :=
  q.params (h.fits_ref q.x) (h.fits_block q.x)

lemma param_ref (n : ℕ) :
    SJ mac n (sc2 1 k) z 1 (param d.ref d.B k) := by
  have p : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero
  exact q.param_sj p (.refl _) (SJ.sc_macro (h.ref_jet q.x n) p (.refl _))
    (SJ.sc_macro (h.block_jet q.x n) p (.refl _))

lemma through_ref (a : Hy (Params → F)) (hs : Std 2 a) {n : ℕ}
    (hc : Ev (∀ X, paramOK X → ContDiffAt ℝ n a X)) :
    SJ mac n (sc2 1 k) z 1 (fun y => a (param d.ref d.B k y)) :=
  (h.param_ref q n).through ((h.fits_param_ref q).jet hs hc)

variable [Early]

lemma fits_param : Fits (param d.g d.B k z) paramOK :=
  q.params (h.fits_g q.x) (h.fits_block q.x)

lemma param_diff : SJ subp 300 (sc2 c.δ k) z (rate (d.w z.1))
    (fun y => param d.g d.B k y - param d.ref d.B k y) := by
  simp only [param, Prod.mk_sub_mk, sub_self]
  exact SJ.zero.prod ((h.diff_sj q.x).of_fst.prod (SJ.zero.prod SJ.zero))

variable [Slow]

lemma param_g :
    SJ mac 300 (sc2 c.δ k) z 1 (param d.g d.B k) :=
  q.param_sj c.δne c.δbound (h.g_sj q.x) (h.block_sj q.x _)

lemma through (a : Hy (Params → F)) (hs : Std 2 a)
    (hc : Ev (∀ X, paramOK X → ContDiffAt ℝ 300 a X)) :
    SJ mac 300 (sc2 c.δ k) z 1 (fun y => a (param d.g d.B k y)) :=
  (h.param_g q).through ((h.fits_param q).jet hs hc)

lemma through_diff [CompleteSpace F] (a : Hy (Params → F)) (hs : Std 2 a)
    (hc : Ev (∀ X, paramOK X → ContDiffAt ℝ 301 a X)) :
    SJ subp 300 (sc2 c.δ k) z (rate (d.w z.1))
      (fun y => a (param d.g d.B k y) - a (param d.ref d.B k y)) :=
  (((h.param_ref q 300).tighten c.δne c.δbound).mono_budget mac_subp).mac_diff
    (h.param_diff q) (rate_small (h.wpos q.x)) (h.fits_param_ref q) a hs hc

lemma V_sj : SJ mac 300 (sc2 c.δ k) z 1 d.V :=
  (h.through q vForm (.const _) (.of_forall fun _ e => vForm_cd 300 e)).congr
    (q.pos.mono fun hk => .of_forall fun y => (vForm_param _ hk y).symm)

lemma p_sj : SJ mac 300 (sc2 c.δ k) z (k^2) d.p := by
  have hp := (h.through q pForm (.const _) (.of_forall fun _ e => pForm_cd 300 e)).const_smul
    (.refl (k^2))
  simp only [mul_one] at hp
  exact hp.congr (q.kne.mono fun hk => .of_forall fun y => (pForm_param _ hk y).symm)

lemma V_dx (i : Ix4) : SJ subp 299 (sc2 c.δ k) z (c.eps (d.w z.1) / c.δ) (dx i d.V) := by
  let ref : Hy Code := fun y => vForm (param d.ref d.B k y)
  have hr : SJ mac 300 (sc2 1 k) z 1 ref :=
    h.through_ref q vForm (.const _) (.of_forall fun _ e => vForm_cd _ e)
  have hd : SJ subp 300 (sc2 c.δ k) z (rate (d.w z.1)) (fun y => d.V y - ref y) :=
    (h.through_diff q vForm (.const _) (.of_forall fun _ e => vForm_cd _ e)).congr
      (q.pos.mono fun hk => .of_forall fun y => congrArg (· - ref y) (vForm_param _ hk y).symm)
  have ha := ((hr.dx (.of_forall one_ne_zero) i).tighten c.δne c.δbound).mono_budget mac_subp
  have hv := c.δ_eps (h.wlarge q.x)
  refine (ha.mono (by ugrow [hv, c.δne])).add_to _
    (((hd.dx c.δne i).mono (by ugrow [c.rate_eps (h.wpos q.x)])).congr ?_)
  filter_upwards [(h.V_sj q).cd, hr.cd] with _ hv hr
  filter_upwards [hv.eventually (by decide), hr.eventually (by decide)] with y hv hr
  exact (pd_sub ((cd_dxslice hv).differentiableAt (by simp))
    ((cd_dxslice hr).differentiableAt (by simp))).symm

omit [Slow] in
lemma factor_near (hx : Ev (z.1 ∈ heart)) :
    Ev (∀ᶠ y in 𝓝 z, d.V y * d.P.lead y = d.p y • 1 ∧ d.P.lead y * d.V y = d.p y • 1) := by
  obtain ⟨_, _, hb⟩ := h.block.range
  filter_upwards [hx, hb, q.ne, h.near_lor q.x] with _ hx hb hn hg
  have hi := continuous_fst.continuousAt (x := z)
  filter_upwards [hi.eventually hg, hi.eventually (inner_cut.on_ hx),
    hi.eventually (continuous_norm.continuousAt.eventually
      (gt_mem_nhds ((ann_norm (heart_ann hx)).trans (by norm_num : (1:ℝ)/4 < 1/2)))),
    hi.eventually (eventually_ne_nhds (ann_ne (heart_ann hx))),
    continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)] with y h hm hnorm h0 hξ
  exact factor hnorm.le hm h.1 (hb.2.1 _ (hb.2.2 _ h0)) hξ

end Sound

/-! ## Adjusting to the cone -/

lemma quad_shift {g : RV} (hg : Lor g) (ξ : X4) (t : ℝ) :
    quadChar g (ξ + t • (mat g *ᵥ ξ)) =
      quadChar g ξ + 2 * t * rad ξ ^ 2 + t ^ 2 * ((mat g *ᵥ ξ) ⬝ᵥ ξ) := by
  have e : (mat g *ᵥ ξ) ⬝ᵥ ((mat g)⁻¹ *ᵥ ξ) = ξ ⬝ᵥ ξ := by
    rw [dotProduct_comm, mv_dot, (isSymm_mat g).inv.eq, inv_mv hg.det]
  simp only [quadChar, Matrix.mulVec_add, Matrix.mulVec_smul, inv_mv hg.det, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, e, rad_sq]
  ring

def smaller (p s c : ℝ) : ℝ := -p / (s + √(s^2-c*p))

lemma smaller_eq (p s c : ℝ) (hs : 0 < s) (hp : c*p ≤ s^2) :
    p + 2 * smaller p s c * s + smaller p s c ^ 2 * c = 0 := by
  unfold smaller
  field_simp
  linear_combination (norm := ring_nf) p * (Real.sq_sqrt (sub_nonneg.mpr hp))

lemma rad_same (x : Hy X4) : rad x ≐ ‖x‖ := by
  have : Ev (‖x‖ ≤ rad x ∧ rad x ≤ √((4:ℕ):ℝ)*‖x‖) := .of_forall ⟨norm_le_rad _, rad_le _⟩
  ugrow [this]

lemma adjust {B : Budget} {g : Hy RV} {ξ : Hy X4}
    (hg : Ev (Lor g)) (hb : ‖mat g‖ ≲[B] 1) (hne : Ev (ξ ≠ 0))
    (hp : quadChar g ξ ≺[B] ‖ξ‖ ^ 2) :
    ∃ η : Hy X4, ‖η - ξ‖ ≺[B] ‖ξ‖ ∧ Ev (quadChar g η = 0) := by
  let s : Hy ℝ := rad ξ ^ 2
  let v : Hy X4 := mat g *ᵥ ξ
  let p : Hy ℝ := quadChar g ξ
  let c : Hy ℝ := v ⬝ᵥ ξ
  let t : Hy ℝ := smaller p s c
  have hn := hne.mono (norm_pos_iff.mpr)
  have se : s ≐ ‖ξ‖^2 := by unfold s; ugrow [rad_same ξ]
  have hs : Ev (0 < s) := by unfold s; ugrow [rad_same ξ, hn]
  have hv : ‖v‖ ≲[B] ‖ξ‖ := by simp only [v, ← mulVecB_apply]; vgrow [hb]
  have hc : c ≲[B] ‖ξ‖^2 := by simp only [c, ← dotProductB_apply]; vgrow [hv]
  have ht : t ≺[B] 1 := by
    have h : Ev (0 ≤ √(s^2-c*p)) := .of_forall (Real.sqrt_nonneg _)
    change p ≺[B] ‖ξ‖^2 at hp
    unfold t smaller; ugrow [h, hp, se, hs]
  refine ⟨ξ + t • v, by simp only [add_sub_cancel_left, norm_smul]; ugrow [ht, hv, hn], ?_⟩

  have hle : Ev (c*p ≤ s^2) := by unfold p; ugrow [hc, hp, se]
  filter_upwards [hg, hs, hle] with _ hg hs hle
  rw [show v = _ from rfl, quad_shift hg]
  exact smaller_eq p s c hs hle

lemma Sound.adjust [Zoom] [Depth] [Early] {c : Adj.Mode} {d : Hy Profile}
    (h : Sound c d) (q : Node k z) (hp : d.p z ≺[c.cost k] k^2) :
    ∃ η : Hy X4, ‖η - z.2‖ ≺[c.cost k] k ∧ Ev (d.p (z.1, η) = 0) := by
  have hb : ‖mat (d.g z.1)‖ ≲[c.cost k] 1 := by
    vgrow [(h.fits_g q.x).bound, mac_subp, c.subp_cost k]
  unfold Profile.p at hp
  obtain ⟨η, hη, e⟩ := Adj.adjust (h.lor_g q.x) hb q.ne (by ugrow [hp, q.ξ])
  exact ⟨η, by ugrow [hη, q.ξ], e⟩

end

/-! ## Cone sheets and escape estimates -/

def temporal (g : RV) (ξ : X4) : ℝ := ((mat g)⁻¹ *ᵥ ξ) 0

lemma temporal_scale (g : RV) (ξ : X4) (t : ℝ) :
    temporal g (t • ξ) = t * temporal g ξ := by
  rw [temporal, Matrix.mulVec_smul]; rfl

variable {g : RV} {ξ : X4}

lemma temporal_ne (hg : Lor g) (hz : ξ ≠ 0) (hp : quadChar g ξ = 0) :
    temporal g ξ ≠ 0 := by
  intro he
  let v := (mat g)⁻¹ *ᵥ ξ
  have hm : mat g *ᵥ v = ξ := mv_inv hg.det ξ
  have hn : bil (mat g) v v = 0 := by rw [bil, hm, dotProduct_comm]; exact hp
  rw [Sliced.spacelikeTime hg v hn.le he, Matrix.mulVec_zero] at hm
  exact hz hm.symm

def β (g : RV) (ξ : X4) : ℝ := rad ξ * temporal g ξ

/-- Homogeneous degree zero; on the cone takes values ±1. -/
def ang (g : RV) (ξ : X4) : ℝ :=
  β g ξ / √(β g ξ ^ 2 + quadChar g ξ ^ 2)

lemma rad_pos (hz : ξ ≠ 0) : 0 < rad ξ := (norm_pos_iff.mpr hz).trans_le (norm_le_rad _)

lemma β_sq (hg : Lor g) (hz : ξ ≠ 0) : 0 < β g ξ ^ 2 + quadChar g ξ ^ 2 := by
  by_cases hp : quadChar g ξ = 0
  · have : β g ξ ≠ 0 := mul_ne_zero (rad_pos hz).ne' (temporal_ne hg hz hp)
    positivity
  · positivity

lemma ang_cone (hg : Lor g) (hz : ξ ≠ 0) (hp : quadChar g ξ = 0) :
    ang g ξ = 1 ∧ 0 < temporal g ξ ∨ ang g ξ = -1 ∧ temporal g ξ < 0 := by
  rw [ang, hp, sq (0:ℝ), zero_mul, add_zero, Real.sqrt_sq_eq_abs, β]
  rcases (temporal_ne hg hz hp).lt_or_gt with h|h
  · have p := mul_neg_of_pos_of_neg (rad_pos hz) h
    rw [abs_of_neg p, div_neg, div_self p.ne]; exact .inr ⟨rfl, h⟩
  · have p := mul_pos (rad_pos hz) h
    rw [abs_of_pos p, div_self p.ne']; exact .inl ⟨rfl, h⟩

lemma ang_scale {t : ℝ} (ht : 0 < t) (g : RV) (ξ : X4) :
    ang g (t • ξ) = ang g ξ := by
  have e : β g (t • ξ) = t^2 * β g ξ := by
    rw [β, β, rad_smul, abs_of_pos ht, temporal_scale]; ring
  rw [ang, ang, e, quad_smul, mul_pow, mul_pow (t^2), ← mul_add,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _),
    mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]

def aForm (q : Params) : ℝ := ang q.2.1 q.2.2.2

lemma a_cd (n : ℕ) {q : Params} (h : paramOK q) : ContDiffAt ℝ n aForm q := by
  obtain ⟨_, g, _, z⟩ := h
  have hi : ContDiffAt ℝ n (fun y => y) q := contDiffAt_id
  have v := hi.snd.snd.snd
  have b : ContDiffAt ℝ n (fun y => β y.2.1 y.2.2.2) q :=
    ((contDiffAt_rad z).comp (g := rad) q v).mul (contDiffAt_pi.mp
      (((mat.contDiff.contDiffAt.comp q hi.snd.fst).matrix_inv g.det).matrix_mulVec v) 0)
  have p := quadChar_cd hi.snd.fst v g.det
  have e := β_sq g z
  exact b.div (((b.pow 2).add (p.pow 2)).sqrt e.ne') (Real.sqrt_pos.mpr e).ne'

def flip (a : ℝ) := 2 * Real.smoothTransition (a + 0.5) - 1
def openOff (a : ℝ) :=
  Real.smoothTransition (10*a + 9) * Real.smoothTransition (9 - 10*a)

lemma flip_cd (n : ℕ) : ContDiff ℝ n flip := by
  have t : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  exact (contDiff_const.mul (t.comp (contDiff_id.add contDiff_const))).sub contDiff_const

lemma openOff_cd (n : ℕ) : ContDiff ℝ n openOff := by
  have t : ContDiff ℝ n Real.smoothTransition := Real.smoothTransition.contDiff
  have s : ContDiff ℝ n (fun a : ℝ => 10*a) := contDiff_const.mul contDiff_id
  exact (t.comp (s.add contDiff_const)).mul (t.comp (contDiff_const.sub s))

variable {a : ℝ}

lemma flip_pos (h : 0.5 < a) : flip =ᶠ[𝓝 a] fun _ => 1 := by
  filter_upwards [lt_mem_nhds h] with x hx
  rw [flip, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x+0.5)]
  norm_num

lemma flip_neg (h : a < -0.5) : flip =ᶠ[𝓝 a] fun _ => -1 := by
  filter_upwards [gt_mem_nhds h] with x hx
  rw [flip, Real.smoothTransition.zero_of_nonpos (by linarith : x+0.5 ≤ 0)]
  norm_num

lemma openOff_on (h : -0.8 < a) (g : a < 0.8) :
    openOff =ᶠ[𝓝 a] fun _ => 1 := by
  filter_upwards [lt_mem_nhds h, gt_mem_nhds g] with x hx gx
  rw [openOff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 10*x+9),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 9-10*x), mul_one]

lemma openOff_cone (hg : Lor g) (hz : ξ ≠ 0) (hp : quadChar g ξ = 0) :
    openOff =ᶠ[𝓝 (ang g ξ)] fun _ => 0 := by
  rcases ang_cone hg hz hp with h|h <;> rw [h.1]
  · filter_upwards [lt_mem_nhds (by norm_num : (0.9:ℝ) < 1)] with x hx
    rw [openOff, Real.smoothTransition.zero_of_nonpos (by linarith : 9-10*x ≤ 0), mul_zero]
  · filter_upwards [gt_mem_nhds (by norm_num : (-1:ℝ) < -0.9)] with x hx
    rw [openOff, Real.smoothTransition.zero_of_nonpos (by linarith : 10*x+9 ≤ 0), zero_mul]

def recip (q : Params) : ℝ := openOff (aForm q) / pForm q

lemma recip_cd (n : ℕ) {q : Params} (h : paramOK q) : ContDiffAt ℝ n recip q := by
  by_cases hp : pForm q = 0
  · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(a_cd n h).continuousAt.eventually
      (openOff_cone h.2.1 h.2.2.2 hp)] with y hy
    rw [recip, hy, zero_div]
  exact ((openOff_cd n).contDiffAt.comp q (a_cd n h)).div (pForm_cd n h) hp

def look (g : Tensor) (z : Phase) : ℝ := ang (g z.1) z.2

namespace Profile

variable (d : Profile)

/-- Use macro metric so as not to inherit spikes in derivatives. -/
def sign : Scalar := flip ∘ look d.ref

def off : Scalar := openOff ∘ look d.g

def quot (z : Phase) : ℝ := d.off z / d.p z

def inv (z : Phase) : CM := d.quot z • d.V z

lemma off_cone {z : Phase} (g : Lor (d.g z.1)) (hz : z.2 ≠ 0) (hp : d.p z = 0) :
    d.off z = 0 := (openOff_cone g hz hp).eq_of_nhds

lemma cancel {z : Phase} (g : Lor (d.g z.1)) (hz : z.2 ≠ 0)
    (he : d.V z * d.P.lead z = d.p z • 1) : d.inv z * d.P.lead z = d.off z • 1 := by
  rw [inv, smul_mul_assoc, he, smul_smul, quot]
  by_cases hp : d.p z = 0
  · rw [d.off_cone g hz hp, hp, mul_zero]
  · rw [div_mul_cancel₀ _ hp]

end Profile

lemma a_param (g : Tensor) (B : BlockField) {k : ℝ} (hk : 0 < k) (z : Phase) :
    aForm (param g B k z) = look g z :=
  ang_scale (inv_pos.mpr hk) _ _

lemma recip_param (d : Profile) {k : ℝ} (hk : 0 < k) (z : Phase) :
    d.quot z = (1/k^2) * recip (param d.g d.B k z) := by
  rw [Profile.quot, ← pForm_param d hk.ne', recip, a_param _ _ hk]
  rw [one_div, mul_comm (k^2)⁻¹, ← div_eq_mul_inv, div_div, mul_comm]; rfl

section
namespace Sound

variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile} {k : Hy ℝ} {z : Hy Phase}
variable (h : Sound c d) (q : Node k z)
include h q

lemma flip_ref {n : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ n f) :
    SJ mac n (sc2 1 k) z 1 (f ∘ look d.ref) :=
  (h.through_ref q (f ∘ aForm) (.const _)
    (.of_forall fun _ g => hf.contDiffAt.comp _ (a_cd n g))).congr
    (q.pos.mono fun hk => .of_forall fun _ => congrArg f (a_param _ _ hk _).symm)

lemma sign_sj (n : ℕ) : SJ mac n (sc2 1 k) z 1 d.sign :=
  h.flip_ref q flip (flip_cd n)

lemma look_cont : Ev (ContinuousAt (look d.ref) z) :=
  (h.flip_ref q (n := 1) id contDiff_id).cd.mono ContDiffAt.continuousAt

variable [Early]

lemma cone_off (hp : Ev (d.p z = 0)) : Ev (d.off z = 0) := by
  filter_upwards [h.lor_g q.x, q.ne, hp] with _ hg hz hp using d.off_cone hg hz hp

lemma cancel (hx : Ev (z.1 ∈ heart)) :
    Ev ((fun y => d.inv y * d.P.lead y) =ᶠ[𝓝 z] fun y => d.off y • 1) := by
  filter_upwards [h.factor_near q hx, h.near_lor q.x, q.ne] with _ e g hz
  filter_upwards [e, continuous_fst.continuousAt.eventually g,
    continuous_snd.continuousAt.eventually (eventually_ne_nhds hz)] with y e g hz
  exact d.cancel g.1 hz e.1

variable [Slow]

lemma flip_g (f : ℝ → ℝ) (hf : ContDiff ℝ 300 f) :
    SJ mac 300 (sc2 c.δ k) z 1 (f ∘ look d.g) :=
  (h.through q (f ∘ aForm) (.const _)
    (.of_forall fun _ g => hf.contDiffAt.comp _ (a_cd 300 g))).congr
    (q.pos.mono fun hk => .of_forall fun _ => congrArg f (a_param _ _ hk _).symm)

lemma off_sj : SJ mac 300 (sc2 c.δ k) z 1 d.off :=
  h.flip_g q openOff (openOff_cd 300)

lemma inv_sj : SJ mac 300 (sc2 c.δ k) z (1/k^2) d.inv := by
  have ht := (h.through q recip (.const _) (.of_forall fun _ e => recip_cd 300 e)).const_smul
    (.refl (1/k^2))
  simp only [mul_one] at ht
  have t : SJ mac 300 (sc2 c.δ k) z (1/k^2) d.quot :=
    ht.congr (q.pos.mono fun hk => .of_forall (recip_param d hk))
  simpa only [mul_one] using! t.smul (h.V_sj q)

lemma look_near : Ev (|look d.g z - look d.ref z| < 0.1) := by
  have ht := (h.through_diff q aForm (.const _) (.of_forall fun _ e => a_cd 301 e)).val
  have ht : Ev (|aForm (param d.g d.B k z) - aForm (param d.ref d.B k z)| < 0.1) := by
    ugrow [ht, rate_small (h.wpos q.x)]
  filter_upwards [q.pos, ht] with _ hk ht
  rwa [a_param _ _ hk, a_param _ _ hk] at ht

lemma region :
    Ev ((d.off =ᶠ[𝓝 z] fun _ => 1) ∨ (d.sign =ᶠ[𝓝 z] fun _ => d.sign z)) := by
  filter_upwards [h.look_near q, h.look_cont q, (h.flip_g q id contDiff_id).cd] with _ e g t
  rcases lt_or_ge 0.5 (look d.ref z) with p|p
  · have u : d.sign =ᶠ[𝓝 z] fun _ => 1 := (flip_pos p).comp_tendsto g
    right; rw [u.eq_of_nhds]; exact u
  rcases lt_or_ge (look d.ref z) (-0.5) with n|n
  · have u : d.sign =ᶠ[𝓝 z] fun _ => -1 := (flip_neg n).comp_tendsto g
    right; rw [u.eq_of_nhds]; exact u
  left
  obtain ⟨_, _⟩ := abs_lt.mp e
  have t : ContinuousAt (look d.g) z := t.continuousAt
  exact (openOff_on (by linarith) (by linarith)).comp_tendsto t

lemma cone_sign (hp : Ev (d.p z = 0)) :
    Ev ((d.sign =ᶠ[𝓝 z] fun _ => d.sign z) ∧ |d.sign z| = 1 ∧
      0 < d.sign z * temporal (d.g z.1) z.2) := by
  filter_upwards [h.look_near q, h.look_cont q, h.lor_g q.x, q.ne, hp] with _ e t g hz hp
  obtain ⟨_, _⟩ := abs_lt.mp e
  rcases ang_cone g hz hp with ⟨p, s⟩|⟨p, s⟩
  · change look d.g z = 1 at p
    have u : d.sign =ᶠ[𝓝 z] fun _ => 1 := (flip_pos (by linarith)).comp_tendsto t
    rw [u.eq_of_nhds]; exact ⟨u, by simp, by simpa⟩
  · change look d.g z = -1 at p
    have u : d.sign =ᶠ[𝓝 z] fun _ => -1 := (flip_neg (by linarith)).comp_tendsto t
    rw [u.eq_of_nhds]; exact ⟨u, by simp, by simpa⟩

end Sound
end

/-! ## Escape -/

open SmoothBranching.Damping

namespace Profile

variable (d : Profile)

lemma ham_p (z : Phase) : ham d.p z = Damping.H d.g z := by
  refine Prod.ext ?_ rfl
  let A := (mat (d.g z.1))⁻¹
  have h : DifferentiableAt ℝ (fun _ => A) z.2 := differentiableAt_const _
  have e : Aᵀ = A := (isSymm_mat _).inv.eq
  funext i
  change pd i (fun y => id y ⬝ᵥ A *ᵥ id y) z.2 = 2 * (A *ᵥ z.2) i
  rw [pd_dotProduct differentiableAt_id (h.matrix_mulVec differentiableAt_id),
    pd_matrix_mulVec h differentiableAt_id, pd_const, Matrix.zero_mulVec, zero_add,
    pd_id, single_one_dotProduct, dot_mv, e, dotProduct_comm, single_one_dotProduct, two_mul]; rfl

def drive (z : Phase) : ℝ := Damping.D d.g d.a z

def fdrive (z : Phase) : ℝ := fderiv ℝ d.f z (ham d.p z)

lemma ham_pts (z : Phase) :
    ham d.p z = ((2:ℝ) • ((mat (d.g z.1))⁻¹ *ᵥ z.2),
      - grad (fun x => quadChar (d.g x) z.2) z.1) := d.ham_p z

end Profile

/-- Scale the frequency. -/
def tune (t : ℝ) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ _ _) (t • ContinuousLinearMap.snd ℝ _ _)

lemma tune_apply (t : ℝ) (z : Phase) : tune t z = (z.1, t • z.2) := rfl

namespace Profile

variable (d : Profile)

lemma ham_tune (t : ℝ) (z : Phase) :
    ham d.p (tune t z) = t • tune t (ham d.p z) := by
  have e : (fun y => quadChar (d.g y) (t • z.2)) =
      t^2 • fun y => quadChar (d.g y) z.2 := funext fun _ => quad_smul ..
  rw [d.ham_pts, d.ham_pts, tune_apply, tune_apply]
  apply Prod.ext
  · exact (congrArg ((2:ℝ) • ·) (Matrix.mulVec_smul _ _ _)).trans (smul_comm ..)
  · funext i
    simp only [Prod.smul_snd, e, smul_smul, ← sq, smul_neg, Pi.neg_apply, Pi.smul_apply,
      grad, pd_const_smul]

lemma drive_tune (t : ℝ) (z : Phase) :
    d.drive (tune t z) = t * d.drive z := by
  rw [drive, drive, D, D, ← d.ham_p, ← d.ham_p, d.ham_tune]
  simp only [tune_apply, Prod.smul_fst, map_smul, smul_eq_mul]
  ring

end Profile

/-- Escape properties, including covariance of log frequencies. -/
structure Flight (ν : ℝ) (d : Profile) : Prop where
  flight : ∃ p, Escape d.g p ν d.a d.f

def Live (z : Phase) := z.1 ≠ 0 ∧ z.2 ≠ 0

lemma Live.near {z} (hz : Live z) : ∀ᶠ y in 𝓝 z, Live y :=
  (continuous_fst.continuousAt.eventually (eventually_ne_nhds hz.1)).and
    (continuous_snd.continuousAt.eventually (eventually_ne_nhds hz.2))

lemma Live.tune {z} (hz : Live z) {t : ℝ} (ht : t ≠ 0) : Live (tune t z) :=
  ⟨hz.1, smul_ne_zero ht hz.2⟩

namespace Flight

variable {d : Profile} {ν : ℝ} (h : Flight ν d) {z : Phase} (hz : Live z)
include h

lemma a_diff {x : X4} (hx : x ≠ 0) : DifferentiableAt ℝ d.a x := by
  obtain ⟨_, h⟩ := h.flight; exact (h.cd_a x hx).differentiableAt (by decide)

include hz

lemma f_diff : DifferentiableAt ℝ d.f z := by
  obtain ⟨_, h⟩ := h.flight; exact (h.cd_f z hz).differentiableAt (by decide)

lemma f_tune {t : ℝ} (ht : t ≠ 0) : d.f (tune t z) = Real.log |t| + d.f z := by
  obtain ⟨_, h⟩ := h.flight; exact h.homo hz.1 hz.2 ht

lemma fderiv_tune {t : ℝ} (ht : t ≠ 0) (v : Phase) :
    fderiv ℝ d.f (tune t z) (tune t v) = fderiv ℝ d.f z v := by
  have e : d.f ∘ tune t =ᶠ[𝓝 z] fun y => Real.log |t| + d.f y :=
    hz.near.mono fun _ hy => h.f_tune hy ht
  exact DFunLike.congr_fun (((h.f_diff (hz.tune ht)).hasFDerivAt.comp z
    (tune t).hasFDerivAt).unique
      (((h.f_diff hz).hasFDerivAt.const_add _).congr_of_eventuallyEq e)) v

lemma fdrive_tune {t : ℝ} (ht : t ≠ 0) :
    d.fdrive (tune t z) = t * d.fdrive z := by
  rw [Profile.fdrive, d.ham_tune, map_smul, h.fderiv_tune hz ht]; rfl

lemma strict (hp : d.p z = 0) (ht : 0 < temporal (d.g z.1) z.2) :
    0 < d.drive z ∧ 2 * |d.a z.1| * |d.fdrive z| < ν * d.drive z := by
  rw [Profile.fdrive, d.ham_p]
  obtain ⟨_, h⟩ := h.flight
  exact h.strict hz.1 hp ht

lemma both (hp : d.p z = 0) {t : ℝ} (ha : |t| = 1)
    (ht : 0 < t * temporal (d.g z.1) z.2) :
    0 < t * d.drive z ∧ 2 * |d.a z.1| * |d.fdrive z| < ν * (t * d.drive z) := by
  have hn := left_ne_zero_of_mul ht.ne'
  have pp : d.p (tune t z) = 0 := by
    change quadChar (d.g z.1) (t • z.2) = 0
    rw [quad_smul, show quadChar _ _ = 0 from hp, mul_zero]
  have tt : 0 < temporal (d.g z.1) (t • z.2) := by rwa [temporal_scale]
  have e := h.strict (hz.tune hn) pp tt
  rw [d.drive_tune, h.fdrive_tune hz hn, abs_mul, ha, one_mul] at e
  exact e

end Flight

def Profile.carry (d : Profile) (x : X4) : ℝ := rad x ^ 2 * d.a x

lemma Flight.carry_diff {d : Profile} {ν : ℝ} (h : Flight ν d)
    {x : X4} (hx : x ≠ 0) : DifferentiableAt ℝ d.carry x :=
  (((contDiffAt_rad hx).differentiableAt (by decide : (1:ℕ∞ω) ≠ 0)).pow _).mul
    (h.a_diff hx)

lemma Flight.carry_drive {d : Profile} {ν : ℝ} (h : Flight ν d)
    {z : Phase} (hx : z.1 ≠ 0) :
    fderiv ℝ d.carry z.1 (ham d.p z).1 = rad z.1 ^ 2 * d.drive z := by
  have ee {x : X4} (hx : x ≠ 0) : Real.exp (2 * Cyl.ell x) = rad x ^ 2 := by
    rw [Cyl.ell, two_mul, Real.exp_add, Real.exp_log (rad_pos hx), sq]
  have e : d.carry =ᶠ[𝓝 z.1] (fun x => Real.exp (2 * Cyl.ell x) * d.a x) := by
    filter_upwards [eventually_ne_nhds hx] with x hx
    rw [ee hx]; rfl
  have t := ((contDiffAt_ell hx).differentiableAt (by decide : (1:ℕ∞ω) ≠ 0)).hasFDerivAt
  rw [(((t.const_mul 2).exp.mul (h.a_diff hx).hasFDerivAt).congr_of_eventuallyEq e).fderiv,
    Profile.drive, D, ← d.ham_p]
  simp [ee hx]
  ring

variable {k : Hy ℝ} {z : Hy Phase}

lemma Node.live (q : Node k z) : Ev (Live z) := (q.x.mono ann_ne).and q.ne

section
variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile}

lemma Sound.flight (h : Sound c d) : Ev (Flight Exit.rate d) := by
  obtain ⟨p, h⟩ := h.escape; exact h.mono fun g => ⟨p, g⟩

namespace Sound

variable (h : Sound c d) (q : Node k z)
include h q

variable [Early] [Slow]

lemma strict (hp : Ev (d.p z = 0)) :
    Ev (0 < d.sign z * d.drive z ∧
      2 * |d.a z.1| * |d.fdrive z| < Exit.rate * (d.sign z * d.drive z)) := by
  filter_upwards [h.flight, q.live, hp, h.cone_sign q hp] with _ h q hp σ
  exact h.both q hp σ.2.1 σ.2.2

lemma drive_lower (hp : Ev (d.p z = 0)) :
    Positive subp (k * d.w z.1) (d.sign z * d.drive z) := by
  let t : Hy ℝ := k⁻¹ * d.sign z
  have σ := h.cone_sign q hp
  have he : Ev (|d.sign z| = 1) := σ.mono fun g => g.2.1
  have l : d.w z.1 ≲[subp] d.drive (tune t z) := by
    refine h.lower (k := t • z.2) q.x ?_ ?_ ?_
    · simp only [norm_smul, t]; ugrow [he, q.kne, q.ξ]
    · filter_upwards [hp] with _ hp
      change quadChar (d.g z.1) _ = 0
      rw [quad_smul, show quadChar _ _ = 0 from hp, mul_zero]
    · filter_upwards [q.pos, σ] with _ hk g
      change 0 < temporal (d.g z.1) _
      rw [temporal_scale, show t = _ from rfl, mul_assoc]
      exact mul_pos (inv_pos.mpr hk) g.2.2
  simp only [Profile.drive_tune, t] at l
  exact ⟨(h.strict q hp).mono And.left, by ugrow [l]⟩

end Sound

end

/-! ## Estimates with controlled first spatial derivatives -/

structure Amp (B : Budget) (δ k : Hy ℝ) (z : Hy Phase) (W A : Hy ℝ) (f : Hy Scalar) : Prop where
  sj (n : ℕ) : SJ B n (sc2 δ k) z A f
  dx (n : ℕ) (i : Ix4) : SJ B n (sc2 δ k) z (W * A) (dx i f)

lemma dx_congr {f g : Scalar} {z} (h : f =ᶠ[𝓝 z] g) (i : Ix4) :
    dx i f =ᶠ[𝓝 z] dx i g := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y e
  exact (EventuallyEq.comp_tendsto e
    ((continuous_id.prodMk continuous_const : Continuous (fun x => (x, y.2))).tendsto y.1)).pd_eq

namespace Amp

variable {B : Budget} {δ W A R : Hy ℝ} {f g : Hy Scalar}

lemma congr (h : Amp B δ k z W A f) (he : Ev (g =ᶠ[𝓝 z] f)) : Amp B δ k z W A g :=
  ⟨fun n => (h.sj n).congr he, fun n i => (h.dx n i).congr (he.mono fun e => dx_congr e i)⟩

lemma mono (h : Amp B δ k z W A f) (he : A ≲[B] R) : Amp B δ k z W R f :=
  ⟨fun n => (h.sj n).mono he, fun n i => (h.dx n i).mono (by ugrow [he])⟩

lemma mono_budget {C : Budget} (h : Amp B δ k z W A f) (he : B ≤ C) : Amp C δ k z W A f :=
  ⟨fun n => (h.sj n).mono_budget he, fun n i => (h.dx n i).mono_budget he⟩

lemma mul (h : Amp B δ k z W A f) (h' : Amp B δ k z W R g) :
    Amp B δ k z W (A * R) (fun y => f y * g y) :=
  ⟨fun n => (h.sj n).mul (h'.sj n), fun n i =>
    (rp_dx (h.sj (n+1)) (h'.sj _) i (h.dx _ i) (h'.dx _ i)
      (by ugrow []) (by ugrow [])).lower (by omega)⟩

lemma const {c : Hy ℝ} (hc : c ≲[B] A) : Amp B δ k z W A (fun _ => c) :=
  ⟨fun _ => .const (by ugrow [hc]), fun _ _ => SJ.zero.congr (.of_forall (.of_forall fun _ => pd_const _))⟩

lemma tighten (hp : Ev (δ ≠ 0)) (he : δ ≲[B] 1) (hw : 1 ≲[B] W)
    (h : ∀ n : ℕ, SJ B n (sc2 1 k) z A f) : Amp B δ k z W A f :=
  ⟨fun n => (h n).tighten hp he, fun n i =>
    (((h (n+1)).dx (.of_forall one_ne_zero) i).tighten hp he).mono (by ugrow [hw])⟩

lemma through {p : Hy (ℝ → ℝ)} (h : Amp B δ k z W 1 f)
    (hp : AllJetAt B A p (f z)) : Amp B δ k z W A (fun y => p (f y)) := by
  refine ⟨fun n => (h.sj n).through (hp n), fun n i => ?_⟩
  have a := (h.sj n).through (hp (n+1)).fderiv
  refine ((a.bilin (.id ℝ _) (h.dx n i)).mono (by ugrow [])).congr ?_
  filter_upwards [(hp 1).cd, (h.sj 1).cd] with _ hp hf
  filter_upwards [hf.continuousAt.eventually (hp.eventually (by decide)), hf.eventually (by decide)]
    with y hp hf
  exact pd_comp (hp.differentiableAt (by decide)) ((cd_dxslice hf).differentiableAt (by decide))

lemma shift_through {p : Hy (ℝ → ℝ)} (r : Hy ℝ) (h : Amp B δ k z W 1 (fun y => f y - r))
    (hp : AllJetAt B A p (f z)) : Amp B δ k z W A (fun y => p (f y)) := by
  have t : AllJetAt B A (fun y => p (r+y)) (f z - r) :=
    fun n => ((hp n).congr_point (.of_forall (by simp))).comp_add_left r
  simpa using h.through t

end Amp

lemma of_fjet {B : Budget} {δ A : Hy ℝ} {f : Hy Scalar} {n : ℕ}
    (hd : Ev (δ ≠ 0)) (hk : Ev (k ≠ 0))
    (h : JetAt B n A (fun y : Phase => f (z.1 + δ • y.1, y.2)) (0, k⁻¹ • z.2)) :
    SJ B n (sc2 δ k) z A (f ∘ tune k⁻¹) := by
  refine ((h.congr_point (y := (0, k⁻¹ • z.2) + 0) (.of_forall (by simp))).comp_add_left _).congr ?_
  filter_upwards [hd, hk] with _ hd hk
  exact .of_forall fun _ => by simp [tune_apply, sc2_apply, sc_apply hd, sc_apply hk, smul_add, hk]

variable [Zoom] [Depth] {c : Adj.Mode} {d : Hy Profile}

namespace Sound

variable (h : Sound c d) (q : Node k z)
include h q

lemma log_tune : Ev ((fun y => d.f y - Real.log k) =ᶠ[𝓝 z] d.f ∘ tune k⁻¹) := by
  filter_upwards [h.flight, q.live, q.pos] with _ h g p
  filter_upwards [g.near] with y gy
  rw [Function.comp_apply, h.f_tune gy (inv_ne_zero p.ne'),
    abs_of_pos (inv_pos.mpr p), Real.log_inv, neg_add_eq_sub]

lemma exp_f : Real.exp (d.f z) ≐[subp] k := by
  have f : Real.exp (d.f (tune k⁻¹ z)) ≐[subp] 1 := h.exp q.x q.normalize
  have e : Ev (Real.exp (d.f z)/k = Real.exp (d.f (tune k⁻¹ z))) := by
    filter_upwards [h.log_tune q, q.pos] with _ t p
    have u : d.f z - Real.log k = d.f (tune k⁻¹ z) := t.eq_of_nhds
    rw [← u, Real.exp_sub, Real.exp_log p]
  ugrow [f, e, q.kne]

variable [Early]

lemma amp_f : Amp c.coarse c.δ k z (d.w z.1) 1 (fun y => d.f y - Real.log k) := by
  refine Amp.congr ?_ (h.log_tune q)
  refine ⟨fun n => of_fjet c.δne q.kne (h.fjet q.x q.normalize n), fun n i => ?_⟩
  simp only [mul_one]
  exact of_fjet (f := dx i d.f) c.δne q.kne
    ((h.dfjet q.x q.normalize n).map (.proj i))

lemma amp_a : Amp subp c.δ k z (d.w z.1) 1 (fun y => d.a y.1) := by
  refine ⟨fun n => ((SJ.sc_jet c.δne).mpr (h.ajet q.x n)).of_fst, fun n i => ?_⟩
  simp only [mul_one]
  have t : SJ subp n (sc c.δ) z.1 (d.w z.1) (grad d.a) :=
    (SJ.sc_jet c.δne).mpr (h.dajet q.x n)
  exact (t.map (.proj i)).of_fst

variable [Slow]

lemma amp_macro {f : Hy Scalar} {A : Hy ℝ}
    (hf : ∀ n : ℕ, SJ mac n (sc2 1 k) z A f) :
    Amp subp c.δ k z (d.w z.1) A f :=
  .tighten c.δne (c.δbound.mono mac_subp) (h.wlarge q.x) (fun n => (hf n).mono_budget mac_subp)

lemma amp_sign : Amp subp c.δ k z (d.w z.1) 1 d.sign :=
  h.amp_macro q (h.sign_sj q)

lemma amp_carry : Amp subp c.δ k z (d.w z.1) 1 (fun y => d.carry y.1) := by
  have r : Amp subp c.δ k z (d.w z.1) 1 (fun y => rad y.1 ^ 2) := h.amp_macro q fun n =>
    h.through_ref q (fun y => rad y.1 ^ 2) (.const _)
      (.of_forall fun y g => ((contDiffAt_rad (ann_ne g.1)).comp (g := rad) y contDiffAt_id.fst).pow 2)
  simpa only [one_mul] using! r.mul (h.amp_a q)

end Sound

omit [Zoom] [Depth] in
lemma pb_carry {d : Profile} {ν : ℝ} (h : Flight ν d) {z : Phase} (hz : Live z)
    (hp : DifferentiableAt ℝ d.p z)
    {κ : ℝ → ℝ} (hk : DifferentiableAt ℝ κ (d.f z))
    {a : Scalar} {t : ℝ} (he : a =ᶠ[𝓝 z] fun y => t * d.carry y.1 * κ (d.f y) ^ 2) :
    pb d.p a z =
      rad z.1 ^ 2 * (t * d.drive z * κ (d.f z)^2 +
        t * d.a z.1 * d.fdrive z * (2 * κ (d.f z) * deriv κ (d.f z))) := by
  have dc := (((h.carry_diff hz.1).hasFDerivAt.comp z hasFDerivAt_fst).const_mul t)
  have dk := (hk.hasDerivAt.hasFDerivAt.comp z (h.f_diff hz).hasFDerivAt).pow 2
  have da := (dc.mul dk).congr_of_eventuallyEq he
  rw [pb_eq hp da.differentiableAt, da.fderiv]
  simp [h.carry_drive hz.1]
  unfold Profile.carry Profile.fdrive
  ring

omit [Zoom] [Depth] in
lemma ann_same {x : Hy X4} (hx : Ev (x ∈ ann)) : rad x ≐ 1 := by
  change Ev (1/128 ≤ rad x ∧ rad x ≤ 1/5) at hx
  ugrow [hx]

/-- Positivity of the scalar bracket on the cone; `a` is our escape
symbol locally, away from frequency borders. `κ` will be the frequency
weight in log coordinates. The strict escape inequality absorbs its
derivative, since the orders are standard. -/
lemma Sound.escape_pb [Early] [Slow] (h : Sound c d) (q : Node k z) (hp : Ev (d.p z = 0))
    {κ : Hy (ℝ → ℝ)} {s : Hy ℝ} (hs : Ev (s ≠ 0))
    (hk : Ev (DifferentiableAt ℝ κ (d.f z)))
    (hw : κ (d.f z) ≐[subp] s) (ht : deriv κ (d.f z) ≲ κ (d.f z))
    {a : Hy Scalar}
    (he : Ev (a =ᶠ[𝓝 z] fun y => d.sign y * d.carry y.1 * κ (d.f y)^2)) :
    Positive subp (k * s^2 * d.w z.1) (pb d.p a z) := by
  have σ := h.cone_sign q hp
  have hs' : Ev (|d.sign z| = 1) := σ.mono fun e => e.2.1
  have eq : Ev (pb d.p a z =
      rad z.1 ^ 2 * (d.sign z * d.drive z * κ (d.f z)^2 +
        d.sign z * d.a z.1 * d.fdrive z * (2 * κ (d.f z) * deriv κ (d.f z)))) := by
    filter_upwards [h.flight, q.live, (h.p_sj q).cd, hk, he, σ] with _ h q hp hk he σ
    refine pb_carry h q (hp.differentiableAt (by decide)) hk ?_
    filter_upwards [he, σ.1] with y g e using g.trans (by rw [e])
  have r : Exit.rate ≺ 1 := by unfold Exit.rate; ugrow [S_tick]
  unfold Positive
  ugrow [hw, ht, hs, hs', eq, h.strict q hp, r, (h.drive_lower q hp).2, ann_same q.x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Adj
