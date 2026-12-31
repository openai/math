module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch.PouchBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Ward

/-!
# Pocket-chart calculus (proofs)

The geometric regularity data give determinants not just nonzero but
also with lower price bounds. We obtain the needed quantitative
estimates on a slightly smaller band, by differentiation and algebra.

The equation here transforms as a contravariant density, including with
the change of units, since the dimension is 4 and we also transform
the cosmological constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open ZoomCalc T.Glide

section
open scoped RealArith

open Ultra Cal Filter
open scoped Matrix

/-! ## Prices -/

variable [Zoom] {b : Ann K} {w : ℝ} {u : K4}

theorem ofK_rate {U : Set K4} {f : K4 → K} (h : Rate w U f) :
    Rate w U (fun x => (f x : KC)) :=
  ⟨⟨h.lifts.ofK, fun x hx _ ha hm => (h.hol x hx ha hm).ofK⟩, fun x hx y hy =>
    (h.val x hx y hy).ofK⟩

/-- For the absolute Jacobian. -/
theorem abs_rate [ArcTheory]
    {U : Set K4} {f : K4 → K} (h : Rate w U f) {s : ℝ}
    (lo : ∀ x ∈ U, Low s (f x)) (hw : 0 ≤ w) (hs : 0 ≤ s) :
    Rate (2 * w + s) U (fun x => |f x|) := by
  let h' := h.mono (show w ≤ 2 * w + s by rarith [hw, hs])
  refine ⟨⟨h.lifts.abs, ?_⟩, fun x hx y hy => (h'.val x hx y hy).abs⟩
  intro x hx
  have d {y} (hy : y ∈ disc (2 * w + s) x) : |f y - f x| < |f x| :=
    (mem_disc.mp ((h.shift hw).mapsTo_disc hx hs hy)).abs_lt (lo x hx)
  rcases le_total 0 (f x) with he | he
  · apply (h'.hol x hx).congr
    intro y hy
    specialize d hy
    rw [abs_of_nonneg he, abs_lt] at d
    exact (abs_of_pos (by linarith only [d.1] : 0 < f y)).symm
  · apply (h'.hol x hx).neg.congr
    intro y hy
    specialize d hy
    rw [abs_of_nonpos he, abs_lt] at d
    exact (abs_of_neg (by linarith only [d.2] : f y < 0)).symm

open Geo

theorem jac_rate [ArcTheory] [TransferTheory] [FilterTheory]
    (h : b.Regular w) : Rate (3 * w) (domain b) (T.Glide.jac b.pocketChart) := by
  let B := {y | ∃ x ∈ domain b, y ∈ disc (2 * w + w) x}
  have wide : WideZ B := by
    refine ⟨2 * w + w, ?_⟩
    rintro y ⟨x, hx, hy⟩ z hz
    exact ⟨x, hx, disc_subset hy hz⟩
  have sub : B ⊆ b.pocketBand := by
    rintro y ⟨x, hx, hy⟩
    change |b.pocket x 2 - b.p₀| < b.near at hx
    have low : Low w b.near := by
      simpa only [inv_inv, neg_neg] using h.near.inv.inv (inv_ne_zero h.near.pos.ne')
    have mv := ((mem_disc.mp
      ((Spring.pocket h).mapsTo_disc trivial h.width hy)).apply 2).abs_lt low
    rw [Pi.sub_apply, abs_of_pos h.near.pos] at mv
    exact (abs_sub_le _ (b.pocket x 2) _).trans_lt
      ((add_lt_add mv hx).trans (by linarith only [h.near_small, h.near.pos]))
  exact (((Spring.chart h).restrict sub).jac wide).restrict fun x hx => ⟨x, hx, mem_disc_self⟩

variable [PocketTheory]

theorem jac_ne (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    (T.Glide.jac b.pocketChart u).det ≠ 0 := by
  rw [h.jac_pocketChart hu, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (h.chart_det hu) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
  fin_cases i
  · exact mul_ne_zero h.pocketUnit_pos.ne' h.red_pos.ne'
  · exact div_ne_zero h.pocketUnit_pos.ne' (by norm_num)
  · exact inv_ne_zero h.a.pos.ne'
  · exact inv_ne_zero h.a.pos.ne'

theorem jac_low (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    Low (12 * w) (T.Glide.jac b.pocketChart u).det := by
  have det := congrArg Matrix.det (h.pocket_pull hu)
  rw [Matrix.det_smul, Fintype.card_fin, ← inv_pow, T.Glide.pull, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose] at det
  have hc : b.pocketChart u ∈ b.tube := h.toCharted.into hu
  have jn := jac_ne h hu
  have nd : (b.gPocket u).det ≠ 0 := by
    have pu : b.pocketUnit⁻¹ ≠ 0 := inv_ne_zero h.pocketUnit_pos.ne'
    rw [det]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ pu))
      (mul_ne_zero (mul_ne_zero jn (h.cart_det hc).ne) jn)
  have d := (h.pocket_inv_reg.price hu).detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin] at d
  have low := d.inv (inv_ne_zero nd)
  rw [inv_inv, det] at low
  intro bad
  apply low
  have cp := (h.cart_reg.price hc).detZ
  rw [Fintype.card_fin] at cp
  exact ((((Spring.unit h).inv.pow 2).pow 4).mul_high ((bad.mul_price cp).mul bad)).mono
    (by push_cast; rarith)

theorem all_rates [ArcTheory] [TransferTheory] [FilterTheory]
    (h : b.Regular w) : Rates b w := by
  have hw := h.width
  have j := jac_rate h
  have d : Rate (12 * w) (domain b) (fun x => (T.Glide.jac b.pocketChart x).det) :=
    (j.det (by rarith [hw])).mono (by rw [Fintype.card_fin]; push_cast; rarith)
  have s : domain b ⊆ b.pocketBand := fun _ hu => h.near_wide hu
  have lo := fun x hx => jac_low h (@s x hx)
  have v := ofK_rate (abs_rate d lo (by rarith [hw]) (by rarith [hw]))
  have sci : 1000 * w ≤ 1e3 * w := by norm_num
  refine ⟨((Spring.chart h).restrict s).mono (by rarith [hw, sci]),
    (Spring.unit h).mono (by rarith [hw, sci]), ?_, ?_, v.mono (by rarith [hw, sci]),
    (v.inv (fun x hx => (lo x hx).abs.ofK) (by rarith [hw]) (by rarith [hw])).mono
      (by rarith [hw, sci])⟩
  · exact .matrix fun i k => (ofK_rate (j.entry i k)).mono (by rarith [hw, sci])
  · have ji := j.matrix_inv lo (by rarith [hw]) (by rarith [hw])
    have eq (x) : (matrix b x)⁻¹ =
        (T.Glide.jac b.pocketChart x)⁻¹.map (algebraMap K KC) :=
      EE.Spot.inv_map_field _ _
    simp only [eq]
    exact .matrix fun i k => (ofK_rate (ji.entry i k)).mono
      (by rw [Fintype.card_fin]; push_cast; rarith [hw, sci])

/-! ## Equation -/

open EE.Spot

omit [PocketTheory] in
theorem sqrt_shift {a : K} {z : KC} (ha : 0 < a) (hz : z.re < 0) :
    let t := (a : KC) ^ 2 * z
    t.re < 0 ∧ KC.sqrt (-t) = a * KC.sqrt (-z) := by
  have hz' : 0 < (-z).re := by rwa [KC.neg_re, neg_pos]
  have h : ((a : KC) ^ 2 * z).re < 0 := by
    rw [← KC.ofK_pow, KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (pow_pos ha _) hz
  refine ⟨h, KC.sqrt_eq (by rwa [KC.neg_re, neg_pos]) ?_ ?_⟩
  · rw [KC.mul_re, KC.ofK_re, KC.ofK_im, zero_mul, sub_zero]
    exact mul_pos ha (KC.sqrt_re_pos hz')
  · rw [mul_pow, KC.sq_sqrt hz', mul_neg]

theorem volume (h : b.Regular w) (hu : u ∈ b.pocketBand)
    {g : MF} (hd : (g (b.pocketChart u)).det.re < 0) :
    (pull b g u).det.re < 0 ∧ Raw.vol (pull b g) u =
      ((b.pocketUnit : KC) ^ 4)⁻¹ * volJac b u * Raw.vol g (b.pocketChart u) := by
  let a := (b.pocketUnit ^ 4)⁻¹ * |(T.Glide.jac b.pocketChart u).det|
  have pa := mul_pos (inv_pos.mpr (pow_pos h.pocketUnit_pos 4)) (abs_pos.mpr (jac_ne h hu))
  have cast : (a : KC) = ((b.pocketUnit : KC) ^ 4)⁻¹ * volJac b u := by
    rw [KC.ofK_mul, KC.ofK_inv, KC.ofK_pow]; rfl
  have v : (volJac b u) ^ 2 = (matrix b u).det ^ 2 := by
    have j : (matrix b u).det = (T.Glide.jac b.pocketChart u).det := det_jac KC _ _
    rw [volJac, j, ← KC.ofK_pow, ← KC.ofK_pow, sq_abs]
  have det : (pull b g u).det = (a : KC) ^ 2 * (g (b.pocketChart u)).det := by
    rw [pull, cov, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Fintype.card_fin, cast, mul_pow, v]
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    change ((_ : KC) ^ 8)⁻¹ * _ = ((_ : KC) ^ 8)⁻¹ * _ * _
    rw [sq, mul_right_comm (matrix b u).det, ← mul_assoc]
  rw [Raw.vol, ← cast, det]
  exact sqrt_shift pa hd

theorem cart (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    pull b (fun X => (b.gCart X).map fun r : K => (r : KC)) u =
      (b.gPocket u).map (fun r : K => (r : KC)) := by
  rw [h.pocket_pull hu, T.Glide.pull]
  change _ = Matrix.map _ (algebraMap K KC)
  have aux (a : K) (m : KMat 4 4) : (a • m).map (algebraMap K KC) =
      (a : KC) • m.map (algebraMap K KC) :=
    Matrix.ext fun i k => KC.ofK_mul _ _
  rw [aux, KC.ofK_inv, KC.ofK_pow, Matrix.map_mul, Matrix.map_mul]
  rfl

omit [PocketTheory] in
theorem det_sign [ZoomTheory] (hc : IsChartAt b.pocketChart u) :
    ∃ s : KC, ∀ᶠ x in hood u,
      volJac b x = s * (matrix b x).det := by
  let d := fun x => (T.Glide.jac b.pocketChart x).det
  have hn : nice d u := (nice_jac K hc.nice).det
  have e (x) : (matrix b x).det = d x := det_jac KC _ _
  rcases lt_or_gt_of_ne (show d u ≠ 0 from hc.det_ne) with h | h
  · refine ⟨-1, (hn.neg.eventually_pos (neg_pos.mpr h)).mono fun x hx => ?_⟩
    have hx : d x < 0 := neg_pos.mp hx
    change (|d x| : K) = (-1 : KC) * _
    rw [abs_of_neg hx, KC.ofK_neg, e, neg_one_mul]
  · refine ⟨1, (hn.eventually_pos h).mono fun x hx => ?_⟩
    change (|d x| : K) = (1 : KC) * _
    rw [abs_of_pos hx, e, one_mul]

variable [ArcTheory] [ZoomTheory] [EE.Theory]

theorem all_sound (h : b.Regular w) (hu : u ∈ b.pocketBand) :
    Sound b u := by
  have hc : IsChartAt b.pocketChart u :=
    ⟨niceV_zoom.mpr ((Spring.chart h).atZ hu), jac_ne h hu⟩
  let a := ((b.pocketUnit : KC) ^ 2)⁻¹
  have hn : a ≠ 0 := inv_ne_zero (pow_ne_zero _ (mt (KC.ofK_eq_zero _).mp h.pocketUnit_pos.ne'))
  have ca (Λ) : cosm b Λ = a⁻¹ * Λ := by rw [cosm, inv_inv]
  let μ (g : MF) x := volJac b x * Raw.vol g (b.pocketChart x)
  have va (g : MF) (hd : (g (b.pocketChart u)).det.re < 0) :
      Raw.vol (pull b g) u = a ^ 2 * μ g u := by
    rw [(volume h hu hd).2, mul_assoc, inv_pow, ← pow_mul]
  refine ⟨hc.det_jac_ne KC, mt (KC.ofK_eq_zero _).mp (abs_pos.mpr (jac_ne h hu)).ne',
    cart h hu, fun hg => (hg.pull hc).smul (nice_const a) hn,
    fun hd => (volume h hu hd).1, fun hd => (volume h hu hd).2, ?_, ?_, ?_⟩
  · intro Λ g hg hd
    rw [ca]
    exact (density_smul hn (hg.pull hc).nice Λ (μ g) (va g hd)).trans
      (eq_of_push (hc.det_jac_ne KC).isUnit
        (hc.density_push hg Λ (Raw.vol g) _ rfl))
  · intro Λ g t hg hd ht hs
    rw [ca]
    exact (linDensity_smul_metric hn (hg.pull hc).nice Λ (μ g) (nice_pull hc.nice ht)
        (va g hd)).trans
      (eq_of_push (hc.det_jac_ne KC).isUnit
        (hc.linDensity_push hg ⟨ht, hs⟩ Λ (Raw.vol g) _ rfl))
  · intro g f hg hf hs
    obtain ⟨s, hs'⟩ := det_sign hc
    have he : (fun x => s • EE.Spot.pullDen b.pocketChart f x) =ᶠ[hood u] pullDen b f := by
      refine hs'.mono fun x hx => ?_
      change s • EE.Spot.pullDen b.pocketChart f x = pullDen b f x
      rw [EE.Spot.pullDen, pullDen, den, hx, mul_smul]
      rfl
    apply (divDen_smul_metric hn (hg.pull hc).nice _).trans
    have n := nice_pullDen hc hf
    rw [← (divDen_linear _).congr (n.smul (nice_const s)) he,
      (divDen_linear _).smul s n, hc.divDen_pull hg hf, hood_self hs', mul_smul]
    rfl

/-! ## Formal density

We also use covariance for the "bare" (no waves added) studio equation,
with series coefficients. The studio bare operation, defined using the
logic meter, is matched here to the bare stress operation using jets;
both are the formal density in different packaging. Since the studio
coefficients above the read cap needn't have symmetric jets, cut them
to zero for applying the formal covariance law. -/

section

variable {σ : Type} [Finite σ]

open EE.Formal

section

-- Work at series level in changes of packaging to keep defeq costs low.

omit [PocketTheory] [ArcTheory] [EE.Theory] [ZoomTheory]
def read (d : MI σ) (s : Series σ KM) := s d

omit [Finite σ] in
theorem read_eq (d : MI σ) (s : Series σ KM) : read d s = s d := rfl

def bareMat (Λ : KC) (g : Series σ MF) (X : K4) :=
  packM (EE.Formal.density (Series.C Λ) (EE.Formal.vol g (Raw.vol (g 0))) g) X

def bare (Λ : KC) (g : Series σ MF) (d : MI σ) (X : K4) : KM :=
  read d (Series.mat (bareMat Λ g X))

theorem bare_series (Λ : KC) (g : Series σ MF) (X : K4) :
    Series.mat (bareMat Λ g X) =
      Bare.density Λ (Raw.vol (g 0) X) (g.map fun f => jet f X) := by
  rewrite [bareMat, packM_density, pack_vol, packM_upper, Bare.density]
  rfl

variable {α : Type} {ι : α → Type}

theorem meter_formal (Λ : KC) {g : Series σ MF} {X : K4}
    {m : Logic.Meter σ ι} (hm : m = g.map inert) (hg : (g 0 X).det ≠ 0) :
    bareMat Λ g X = Logic.pack (Logic.dens Λ m) (0, X) := by
  have hg' : (m 0 (0, X)).det ≠ 0 := by subst m; exact hg
  rewrite [Logic.pack_dens, Logic.pack_upper hg', Logic.point_volume hg',
    bareMat, packM_density, pack_vol, packM_upper, hm]
  rfl

theorem bare_congr (Λ : KC) {g g' : Series σ MF} {d : MI σ}
    {X : K4} (hg : (g 0 X).det ≠ 0) (h : ∀ e ≤ d, g e = g' e) :
    bare Λ g d X = bare Λ g' d X := by
  have hg' : (g' 0 X).det ≠ 0 := by rwa [← h 0 bot_le]
  let ι := fun _ : Unit => Unit
  have hm : ∀ e ≤ d, (g.map inert : Logic.Meter σ ι) e = g'.map inert e :=
    fun e he => congrArg inert (h e he)
  have aux {m m' : Logic.Meter σ ι} (e : m d = m' d) :
      read d (Series.mat (Logic.pack m (0, X))) =
      read d (Series.mat (Logic.pack m' (0, X))) :=
    congrFun e (0, X)
  rewrite [bare, bare, meter_formal (ι := ι) Λ rfl hg, meter_formal (ι := ι) Λ rfl hg']
  exact aux (Logic.dens_causal _ hm)

theorem bare_take {s : Studio} {t : s.Take σ} {X : K4}
    (hn : (t.g 0 X).det ≠ 0) (d) :
    t.bare d X = bare s.Λ t.g d X := by
  have eq : t.meter = t.g.map inert := rfl
  have aux (m : Logic.Meter (s.Tag σ) s.tune.key) :
      freeze (m d) 0 X = read d (Series.mat (Logic.pack m (0, X))) := rfl
  rewrite [Studio.Take.bare_apply, bare, meter_formal _ eq hn]
  exact aux _

theorem read_push (hc : EE.Spot.IsChartAt b.pocketChart u)
    (d : MI σ) {M N : Matrix (Fin 4) (Fin 4) (Series σ KC)}
    (eq : EE.Formal.jac σ KC b.pocketChart u * N * (EE.Formal.jac σ KC b.pocketChart u)ᵀ =
      Series.C (σ := σ) (volJac b u) • M) :
    den b u (read d (Series.mat M)) = read d (Series.mat N) := by
  have i := congrArg (fun A => Series.mat A d) eq
  rw [EE.Formal.jac, Coeff.map_transpose, Coeff.right, Coeff.left, Coeff.smul] at i
  exact (eq_of_push (hc.det_jac_ne KC).isUnit i).symm

theorem bare_series_pocket (Λ : KC) (g : Series σ MF) :
    Series.mat (bareMat Λ (g.map (pull b)) u) =
      Bare.density Λ (Raw.vol (pull b (g 0)) u) (series b u g) :=
  bare_series Λ _ u

end

theorem bare_pull (h : b.Regular w) (hu : u ∈ b.pocketBand)
    (Λ : KC) {g : Series σ MF} (hg : EE.Formal.IsMetricAt g (b.pocketChart u))
    (hd : (g 0 (b.pocketChart u)).det.re < 0) (d : MI σ) :
    den b u (bare Λ g d (b.pocketChart u)) = bare (cosm b Λ) (g.map (pull b)) d u := by
  have hc : IsChartAt b.pocketChart u :=
    ⟨niceV_zoom.mpr ((Spring.chart h).atZ hu), jac_ne h hu⟩
  let a := ((b.pocketUnit : KC) ^ 2)⁻¹
  have hn : a ≠ 0 := inv_ne_zero (pow_ne_zero _ (mt (KC.ofK_eq_zero _).mp h.pocketUnit_pos.ne'))
  have ca : cosm b Λ = a⁻¹ * Λ := by rw [cosm, inv_inv]
  let g' := EE.Formal.pull b.pocketChart g
  let g'' := g.map (pull b)
  let μ x := volJac b x * Raw.vol (g 0) (b.pocketChart x)
  let v := EE.Formal.vol g (Raw.vol (g 0))
  let v' := EE.Formal.vol g' μ
  let v'' := EE.Formal.vol g'' (Raw.vol (g'' 0))
  have e : pack v' u = Series.C (volJac b u) * pack v (b.pocketChart u) :=
    vol_pull _ hc _ rfl
  have va : Raw.vol (g'' 0) u = a ^ 2 * μ u := by
    rw [inv_pow, ← pow_mul]
    exact (volume h hu hd).2.trans (mul_assoc ..)
  have ev : pack v'' u = Series.C a ^ 2 * pack v' u := by
    rw [← map_pow]
    exact vol_smul μ hn _ va (g := g')
  have rescaled : bareMat (cosm b Λ) g'' u =
      packM (EE.Formal.density (Series.C Λ) v' g') u := by
    rw [bareMat, ca, map_mul]
    exact (hg.pull hc).density_smul hn _ _ ev
  apply read_push hc
  change _ * bareMat _ g'' u * _ = _
  rw [rescaled]
  exact EE.Formal.density_pull hc hg _ _ _ e

theorem bare_studio {s : Studio} {t : s.Take σ} (spec : s.Specs)
    (fine : t.Fine) (symm : s.Symm t.g) (h : b.Regular w) (hu : u ∈ b.pocketBand)
    {d : MI (s.Tag σ)} (hd : d.size ≤ s.cap) :
    pullDen b (t.bare d) u =
      Bare.density (cosm b s.Λ) (Raw.vol (pull b (t.g 0)) u) (series b u t.g) d := by
  let X := b.pocketChart u
  have hn : (t.g 0 X).det.re < 0 := by
    rw [fine.head]; exact (spec.venue_background ..).negative
  have ne {z : KC} (hz : z.re < 0) : z ≠ 0 := fun e => hz.ne (by rw [e, KC.zero_re])
  have hb : (t.bare d) X = bare s.Λ t.g d X :=
    bare_take (ne hn) d
  rewrite [← read_eq, ← bare_series_pocket]
  change den b u (t.bare d X) = bare (cosm b s.Λ) (t.g.map (pull b)) d u
  let g : Series (s.Tag σ) MF := ⟨fun e => if e.size ≤ s.cap then t.g e else 0⟩
  have ht : ∀ e ≤ d, t.g e = g e := fun e he => (ite_eq_left ((MI.size_mono he).trans hd)).symm
  have hp : ∀ e ≤ d, (t.g.map (pull b)) e = (g.map (pull b)) e :=
    fun e he => congrArg (pull b) (ht e he)
  have np : (((t.g.map (pull b)) 0) u).det ≠ 0 := ne (volume h hu hn).1
  rw [hb, bare_congr _ (ne hn) ht, bare_congr _ np hp]
  have ng : (g 0 X).det.re < 0 := by rwa [← ht 0 bot_le]
  have hsq (e) : niceM (g e) X ∧ ∀ x, (g e x).IsSymm := by
    change niceM (if e.size ≤ s.cap then t.g e else 0) X ∧
      ∀ x, ((if e.size ≤ s.cap then t.g e else 0) x).IsSymm
    split
    · rename_i he
      exact ⟨niceM_zoom.mpr ⟨_, (fine.g_uniform he).hol _⟩, symm he⟩
    · exact ⟨niceM.const 0, fun _ => Matrix.isSymm_zero⟩
  exact bare_pull h hu _ ⟨fun e => ⟨(hsq e).1, Eventually.of_forall (hsq e).2⟩, ne ng⟩ ng _

end

end

public section

variable [ArcTheory] [Cal.ZoomTheory] [PocketTheory] [EE.Theory]

theorem provide [FilterTheory] [TransferTheory] : PouchTheory where
  sound := all_sound
  rates := all_rates

theorem provideBare : BareTheory where
  pocket_bare := bare_studio

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.F.Pouch.provide
  SmoothBranching.ADS.Ext.D.F.Pouch.provideBare

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pouch
