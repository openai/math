module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.Press.Printing
import OAI.Analysis.AsymptoticField.OpenImage
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Extracting budgets and support for the printed layer

Col bounds become bounds on the smooth representatives through the
requested order. This includes time endpoints. Our `band` (the tube of
the packed layer) needn't be a product, but both it and every spatial
slice are sets of unique differentiability.

* Read derivative budgets on representatives (`read_charge`): spacetime,
  and separately the Lip control in time (spatial derivatives of the
  first temporal derivative).
* Tests on the tube: `cores`, `clear`, `sound`, `cold`. Here we move from
  points representing points in Col to actual label slabs. This uses
  (a) actual periodicity and (b) vertical margins. In particular we
  verify spacetime support **in terms of the second chart**, although
  vorticity was printed using the first.
-/

open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters
open SmoothRepresentative Stress
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Layer.Press

open Analysis.AsymptoticField Set Function Filter
open Transfer Event Slot
open scoped FastCol FastVector Topology ContDiff

open Metric Slab Tape Weather

/-- spatiotemporal differentiability domain -/
structure Wide [Scale] (S : Set (𝓡 × AsymptoticVector3)) : Prop where
  joint : UniqueDiffOn 𝓡 S
  slice (t : 𝓡) : IsOpen {x | (t, x) ∈ S}

section
wvariable Proper

private lemma wide_prod {U : Set AsymptoticVector3} (hu : IsOpen U) : Wide (spanC ×ˢ U) where
  joint := (col_uniqueDiffOn_Icc gap).prod hu.uniqueDiffOn
  slice _ :=
    isOpen_iff_mem_nhds.mpr fun _ hx => (hu.eventually_mem hx.2).mono fun _ hy => ⟨hx.1, hy⟩

lemma wide_belt : Wide belt := wide_prod isOpen_univ

wvariable SlabLaw ChartNote

lemma wide_band : Wide band where
  joint := by
    rintro ⟨t, x⟩ ⟨ht, q, hq, hx⟩
    change sheet t q = x at hx
    subst x
    have hu := (wide_prod (isOpen_cslab (h := 8.5))).joint (t, q) ⟨ht, hq⟩
    have hq' : q ∈ cslab 10 := cslab_mono (by norm_num) hq
    have hd := sheet_diff ht hq'
    have he := (differentiableAt_fst.prodMk hd).hasFDerivAt.hasFDerivWithinAt.uniqueDiffWithinAt
      hu (bijective_fderiv_fiber hd (sheet_bij ht hq')).surjective.denseRange
    refine he.mono ?_
    rintro _ ⟨⟨s, z⟩, ⟨hs, hz⟩, rfl⟩
    exact ⟨hs, z, hz, rfl⟩
  slice t := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨ht, hx⟩
    have up : cslab 8.5 ⊆ cslab 10 := cslab_mono (by norm_num)
    have reg : RegularOn (sheet t) (cslab 8.5) := SlabLaw.chart.regular.comp
      (f := fun z => (t, z)) (by fun_prop) (fun _ h => ⟨ChartNote.inside ht, up h⟩)
    have op := (OpenRep.image_of_reg open_cslab reg (fun _ h => sheet_bij ht (up h))).isOpen
    exact (op.eventually_mem hx).mono fun _ hy => ⟨ht, hy⟩

end

/-! ## Reading budgets -/

section
variable [Scale] {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [Model X (fun _ => E)] [ModelNorm X (fun _ => E)]
variable {g : ℕ → ℝ → R3 → E} {f : 𝓡 × CEu 3 → X} {S : Set (𝓡 × CEu 3)}

/-- First time derivative: on the actual side an ordinary derivative;
on the Col side here a joint directional derivative within the slab. -/
lemma time_dirDerivWithin (h : SMRepOn (fun i => uncurry (g i)) f S)
    (w : UniqueDiffOn 𝓡 S) :
    SMRepOn (fun i p => deriv (g i · p.2) p.1) (dirDerivWithin S (1, 0) f) S := by
  refine (h.cd w (Represents.one.prod Represents.zero)).congr_represents ?_
  intro y z hz hy
  refine ((h.tameOn hz hy).contDiffAt 1).mono fun i hi =>
    (hi.eventually (by simp)).mono fun p hp => ?_
  exact fderiv_left_eq (hp.differentiableAt (by simp)) 1

variable [p : Params]

abbrev barC : 𝓡 := cpowN (p.B 980)

private lemma bar_represents : Represents (fun i => cost (tempos i)) barC :=
  represents_P _

variable [FarApart]

private lemma cost_margin : fee < ‖barC‖ := by
  unfold fee barC
  trop []

private lemma spatial {y : ℕ → R3}
    (h : Ev i, ‖y i‖ ≤ (cost (tempos i))⁻¹) :
    Represents y (realiz (CEu 3) y) ∧ realiz (CEu 3) y ∈ closedBall 0 fee⁻¹ := by
  obtain ⟨hy, b⟩ := Represents.capture_norm (CEu 3) (bar_represents.inv (cpowN_pos _).ne') h
  rw [norm_inv] at b
  exact ⟨hy, mem_closedBall_zero_iff.mpr (b.trans (inv_anti₀ (Real.exp_pos _) cost_margin.le))⟩

private lemma temporal {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ Icc 0 last)
    {y : ℕ → ℝ} (h : Ev i, |y i| ≤ (tempos i).lag (s i) / cost (tempos i)) :
    Represents y (realiz 𝓡 y) ∧ realiz 𝓡 y ∈ closedBall 0 (spanWidth t / fee) := by
  obtain ⟨hy, b⟩ := Represents.capture_norm 𝓡
    ((lag_represents hs).div bar_represents (cpowN_pos _).ne') h
  rw [norm_div] at b
  refine ⟨hy, mem_closedBall_zero_iff.mpr <| b.trans
    ((div_le_div_iff₀ (norm_pos_iff.mpr (cpowN_pos _).ne') (Real.exp_pos _)).mpr ?_)⟩
  unfold spanWidth
  rw [le_inv_mul_iff₀ (lt_max_of_lt_left zero_lt_one), ← mul_assoc, mul_comm _ ‖lagC t‖]
  have e := lag_cost ht (A := 1) (by trop [])
  refine le_trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le) ?_
  trop []

private lemma read_charge [Spec] (w : Wide S) (h : SMRepOn (fun i => uncurry (g i)) f S)
    {s : ℕ → ℝ} {x : ℕ → R3} {t : 𝓡} {y : CEu 3} (hz : (t, y) ∈ S) (ht : t ∈ Icc 0 last)
    (hs : Represents s t) (hx : Represents x y) {A} (ha : A ∈ Icc 1 fee)
    (b : Material.Bill A (spanWidth t) f t y.toVc) :
    Ev i, Budget (tempos i) (g i) (s i) (x i) := by
  have sl := SMRepOn.slice_snd (g := fun i t x => deriv (g i · x) t)
    (f := curry (dirDerivWithin S (1, 0) f)) (time_dirDerivWithin h w.joint) hs
  have o : IsOpen {z : CEu 3 | (t, z) ∈ S} := w.slice t
  replace b := b.weaken (zero_lt_one.trans_le ha.1) (spanWidth_pos t).le ha.2

  -- Two tests: spacetime directions and purely spatial directions.
  refine (Eventually.and ?_ ?_).mono fun i h => Budget.mk h.1 h.2
  · refine test_range fun j _ =>
      SMRepOn.test_box h w.joint hz (hs.prod hx) bar_represents (cpowN_pos _).le
        (p := fun i w => |w.1| ≤ (tempos i).lag (s i) / cost (tempos i) ∧
          ‖w.2‖ ≤ (cost (tempos i))⁻¹)
        (· ∈ closedBall 0 (spanWidth t / fee) ×ˢ closedBall 0 fee⁻¹) ?_ ?_ j
    case refine_1 =>
      intro l hl
      erw [b.jet.reg.cdr.cds_of_subset w.joint (subset_univ S) hz l]
      exact (b.jet.bound l hl).trans_lt cost_margin
    intro u hu
    obtain ⟨a, ta⟩ := temporal hs ht (hu.mono fun _ hi => hi.1)
    obtain ⟨b, tb⟩ := spatial (hu.mono fun _ hi => hi.2)
    exact ⟨_, a.prod b, ta, tb⟩
  · refine test_range fun j _ =>
      SMRepOn.test_box sl o.uniqueDiffOn hz hx bar_represents (cpowN_pos _).le
        (p := fun i w => ‖w‖ ≤ (cost (tempos i))⁻¹)
        (· ∈ closedBall 0 fee⁻¹) ?_ (fun _ hu => ⟨_, spatial hu⟩) j
    -- Convert the time-derivative slice to the convention in `b.lip`.
    have eq : (fun z => dirDerivWithin S (1, 0) f (t, z)) =ᶠ[𝓝[{z | (t, z) ∈ S}] y]
        fun z => dirDerivWithin univ (1, 0) f (t, z) := by
      have h : Tendsto (Prod.mk t) (𝓝[{z | (t, z) ∈ S}] y) (𝓝 (t, y)) :=
        (continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
      filter_upwards [h.eventually b.jet.reg.eventually, self_mem_nhdsWithin] with z hy he
      exact hy.cdr.cds_of_subset w.joint (subset_univ S) he [(1, 0)]
    intro l hl
    erw [cds_congr_nhdsWithin eq hz,
      b.lip.reg.cdr.cds_of_subset (w.slice t).uniqueDiffOn (subset_univ _) hz l]
    exact (b.lip.bound l hl).trans_lt cost_margin

end

section
variable [Scale]
variable {X Y : Type} {E F : ℕ → Type} [Model X E] [Model Y F]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Budgets project to components of the raw layer. -/
private lemma split {f : 𝓡 × AsymptoticVector3 → X × Y} {A D t x}
    (h : Material.Bill A D f t x) :
    Material.Bill A D (fun p => (f p).1) t x ∧ Material.Bill A D (fun p => (f p).2) t x :=
  have ht : Tendsto (fun y => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he := ht.eventually h.jet.reg.eventually
  ⟨⟨h.jet.fst, h.lip.fst.congr (he.mono fun _ hr => hr.cdr.dirDerivWithin_fst _)⟩,
   ⟨h.jet.snd, h.lip.snd.congr (he.mono fun _ hr => hr.cdr.dirDerivWithin_snd _)⟩⟩

end

/-- Reread a bill with the Euclidean output model (same costs by definition). -/
private lemma eu [Scale] {f : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {A D t x}
    (h : Material.Bill A D f t x) :
    Material.Bill A D (CEu.ofVc ∘ f) t x := by
  have reg := (CEu.ofVc_smooth (d := 3)).regOn
  exact ⟨⟨reg.atPoint.comp h.jet.reg, h.jet.bound⟩,
    ⟨reg.atPoint.comp h.lip.reg, h.lip.bound⟩⟩

/-! ## Application -/

section
variable [p : Params]
wvariable FarApart Proper

omit [FarApart] in
lemma span_head {t} (ht : t ∈ spanC) : t ∈ Icc 0 last :=
  ⟨Proper.launch_pos.le.trans ht.1, ht.2⟩

wvariable Fields Foundation

omit [Proper] in
private lemma prices {t} (ht : t ∈ spanC) : ∃ A ∈ Icc 1 fee, Eulerian A t := by
  obtain ⟨A, hA, h⟩ := Fields.bills
  exact ⟨A, ⟨hA.1, hA.2.trans (by unfold fee; trop [])⟩, h t (Foundation.interval ht)⟩

variable [Spec]

section
wvariable VelRep

lemma induced_estimate {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC) :
    Ev i, ∀ x, ‖x‖ ≤ (tempos i).n →
      Budget (tempos i) (vels i).b (s i) x ∧ Budget (tempos i) (vels i).b1 (s i) x := by
  obtain ⟨A, hA, h⟩ := prices ht
  refine test_norm (CEu 3) represents_n fun _ y hx _ _ => ?_
  have w := wide_belt
  have m : (t, y.toVc) ∈ belt := ⟨ht, trivial⟩
  exact (read_charge w VelRep.b m (span_head ht) hs hx hA (eu (h.b _))).and
    (read_charge w VelRep.b1 m (span_head ht) hs hx hA (eu (h.b1 _)))

end

wvariable SlabLaw ChartNote WeatherLaw Primed Printed

structure Rate (i : ℕ) (s : ℝ) (x : R3) : Prop where
  base : Budget (tempos i) (vort i) s x
  variation : Budget (tempos i) (varied i) s x
  scale : Budget (tempos i) (weight i) s x
  tangent : Budget (tempos i) (Foil.tangent i) s x
  incident : Budget (tempos i) (v i) s x

lemma read_band {s : ℕ → ℝ} {t : 𝓡} {x : ℕ → R3} {y : CEu 3}
    (hz : (t, y) ∈ band) (hs : Represents s t) (hx : Represents x y) :
    Ev i, Rate i (s i) (x i) := by
  obtain ⟨A, hA, h⟩ := prices hz.1
  have w := wide_band
  have hd := span_head hz.1
  obtain ⟨c, rest⟩ := split (h.raw y.toVc)
  obtain ⟨B, b, hi⟩ := ChartNote.local_bill
  have e : Material.Bill B (spanWidth t) (uncurry ambient) t y.toVc := by
    obtain ⟨q, hq, he⟩ := hz.2
    rw [← show sheet t q = y.toVc from he]
    exact hi t hz.1 q (cslab_mono (by norm_num) hq)
  filter_upwards
    [read_charge w (Primed.base.mono band_sub) hz hd hs hx hA (eu c),
     read_charge w (Primed.variation.mono band_sub) hz hd hs hx hA (eu (h.omega1 _)),
     read_charge w (Printed.profile.mono band_sub) hz hd hs hx hA (split rest).2,
     read_charge w Printed.tension hz hd hs hx hA (eu (split rest).1),
     read_charge w band_incident hz hd hs hx b (eu e)]
    with i h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

end

section
wvariable Spec FarApart ChartNote Printed Proper

private lemma read_path {s : ℕ → ℝ} {t : 𝓡} {q : ℕ → R3} {p : CEu 3}
    (ht : t ∈ spanC) (hp : p ∈ cslab 9.5) (hs : Represents s t) (hq : Represents q p) :
    Ev i, Budget (tempos i) (path i) (s i) (q i) := by
  obtain ⟨B, b, h⟩ := ChartNote.bill
  have w := wide_prod (isOpen_cslab (h := 9.5))
  exact read_charge w Printed.envelope.rep ⟨ht, hp⟩ (span_head ht) hs hq
    b (eu (h t ht _ (cslab_mono (by norm_num) hp)))

end

/-! ## Working in the tube -/

/-- Smaller label slab, where we make claims including nondegeneracy
and bounds on the full structure. -/
abbrev rack := slab 8

/-- Extension for auxiliary transport and nonsingularity. -/
abbrev shelf := slab 9.25

section
variable [Scale]

wvariable Printed

omit [Params]

lemma test_rack_image {s : ℕ → ℝ} {t : 𝓡}
    (hs : Represents s t) (ht : t ∈ spanC)
    {P : ℕ → R3 → Prop}
    (h : ∀ (x : ℕ → R3) (y : CEu 3), Represents x y → (t, y) ∈ band → Ev i, P i (x i)) :
    Ev i, ∀ q ∈ rack, P i (path i (s i) q) := by
  apply test_slab (by norm_num) (Represents.ofNat 8) (show (8 : 𝓡) < 8.5 by norm_num)

  · intro q p hq hp
    exact h _ _ (Printed.envelope.rep.repOn
      ⟨ht, cslab_mono (by norm_num) hp⟩ (hs.prod hq)) ⟨ht, p, hp, rfl⟩
  · exact Printed.envelope.image.mono fun _ hi q z d => by rw [hi.per _ _ _ d]; exact id

/-! ## Spacetime supports

The two charts give the same image through a given height up to
arbitrarily small vertical margins.
-/

wvariable Primed

private lemma rearrange {s : ℕ → ℝ} {t : 𝓡}
    (hs : Represents s t) (ht : t ∈ spanC)
    {r R : ℝ} {b d : 𝓡} (hr : Represents (fun _ => r) b)
    (hR : Represents (fun _ => R) d) (bd : b < d) (hd : d ≤ 9.5)
    {w : ℕ → ℝ → R3 → R3} (h : Ev i, Print (stencil i) r (w i)) :
    Ev i, Core (pages i) (s i) R (w i) := by
  refine holds_all.mpr fun x => holds_imp.mpr fun hx => ?_
  obtain ⟨q, hq⟩ := holds_exists.mp ((h.and hx).mono fun _ hi => hi.1.support _ _ hi.2)
  obtain ⟨p, hp, rp⟩ := capture_box hr bd (hq.mono fun _ hi => ⟨hi.1, hi.2.1⟩)
  have hp' := cslab_mono hd hp
  obtain ⟨z, rz, hz⟩ := Printed.envelope.cover hs ht hp'
    (Primed.stencil.rep.repOn ⟨ht, hp'⟩ (hs.prod rp))
  filter_upwards [hq, hz, (Rep.ofEuclid rz 2).abs.lt hR hp] with i hi he l
  exact ⟨_, l, he.trans hi.2.2⟩

structure Cores (i : ℕ) (s : ℝ) : Prop where
  base : Core (pages i) s 3 (vort i)
  variation : Core (pages i) s 7 (varied i)
  profile : Core (pages i) s 7 (weight i)
  tangent : Core (pages i) s 9.25 (Foil.tangent i)

lemma cores {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC) :
    Ev i, Cores i (s i) := by
  filter_upwards
    [rearrange hs ht (Represents.ofScientific ..) (Represents.ofNat 3) (by norm_num) (by norm_num)
      (Primed.first.mono fun _ h => h.base.toPrint),
     rearrange hs ht (Represents.ofScientific ..) (Represents.ofNat 7) (by norm_num) (by norm_num)
      (Primed.first.mono fun _ h => h.variation.toPrint), Printed.second]
    with i b v h
  refine ⟨b, v, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨q, hq, _, e⟩ := h.profile.support _ x hx
    exact ⟨q, hq.trans_lt (by norm_num), e⟩
  · obtain ⟨q, hq, _, e⟩ := h.tension.support _ x hx
    exact ⟨q, hq.trans_lt (by norm_num), e⟩

end

/-! ## Physical workspace -/

lemma workspace [Params] {u : Regime} {s x} (h : region u s x) : u.workspace s x :=
  ⟨h.1.trans_lt (half_lt_self u.readRad_pos),
    fun ht => lt_of_lt_of_le
      (mul_lt_mul_of_pos_right (by norm_num) u.rStar_pos) (h.2 ht)⟩

section
wvariable ChartNote Foundation

private lemma region_at {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC)
    {p} (hp : p ∈ cslab 10) {x} (hx : Represents x (CEu.ofVc (sheet t p))) :
    Ev i, region (tempos i) (s i) (x i) := by
  obtain ⟨b, r⟩ := clearance ht hp
  refine holds_and.mpr ⟨?_, holds_imp.mpr fun h => ?_⟩
  · exact hx.ev_bound (represents_readRad.div (Represents.ofNat 2) two_ne_zero)
      (div_nonneg (cpowN_pos _).le zero_le_two)
      (b.trans_lt (by
        rw [norm_div, norm_ofNat_col, div_one, readRad, norm_cpowN]
        exact Real.one_lt_exp_iff.mpr
          (mul_pos (by norm_num [Ex.N]) (Params.S_pos _ _))))
  · have ht1 := Represents.one.le hs (h.mono fun i hi => (tempos i).one_lt_issue.le.trans hi)
    have l : 0.22 * rStar <
        cmag (CEu.ofVc (sheet t p) - CEu.ofVc (center t)) := by
      have hr : 0.22 * rStar < rStar / 4 := by linarith only [rStar_pos]
      exact lt_of_lt_of_le (hr.trans_le (r ht1)) (CEu.cmag_toVc_le _)
    exact (((Represents.ofScientific ..).mul represents_rStar).lt
      (hx.sub (sm_center.repOn trivial hs)).cmag l).mono fun _ hi => hi.le

wvariable Printed

abbrev Clear (i : ℕ) (s : ℝ) :=
  ∀ q ∈ shelf, region (tempos i) s (path i s q)

lemma clear {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC) :
    Ev i, Clear i (s i) := by
  apply test_slab (by norm_num) (Represents.ofScientific ..) (show (9.25 : 𝓡) < 9.5 by norm_num)
  · intro q p hq hp
    exact region_at hs ht (cslab_mono (by norm_num) hp)
      (Printed.envelope.rep.repOn ⟨ht, hp⟩ (hs.prod hq))
  · exact Printed.envelope.image.mono fun _ hi q z d => by rw [hi.per _ _ _ d]; exact id

end

/-! ## Bounds on the tube -/

section
variable [Params]

private lemma shift [Spec] {Y : ℝ → R3 → R3} (h : Image Y) {u s}
    {q z} (d : Deck (q - z)) (b : Budget u Y s z) :
    fderiv ℝ (Y s) q = fderiv ℝ (Y s) z ∧ Budget u Y s q := by
  let v := q - z
  have e : z + v = q := add_sub_cancel _ _
  have hz t x : Y t (x + v) = Y t x :=
    h.per _ _ _ (by rw [add_sub_cancel_left]; exact d)
  refine ⟨(h.per s).derivative _ _ d, ?_⟩
  constructor
  · intro j hj w hw
    have eqv : (s, z) + (0, v) = (s, q) := Prod.ext (add_zero _) e
    have eqY : (fun p => uncurry Y (p + (0, v))) = uncurry Y := by
      funext p
      change Y (p.1 + 0) (p.2 + v) = _
      rw [add_zero]
      exact hz _ _
    rw [← eqv, ← iteratedFDeriv_comp_add_right, eqY]
    exact b.joint j hj w hw
  · intro j hj w hw
    have eqY : (fun x => deriv (Y · (x + v)) s) = fun x => deriv (Y · x) s := by
      simp_rw [hz]
    rw [← e, ← iteratedFDeriv_comp_add_right, eqY]
    exact b.lip j hj w hw

wvariable FarApart

private lemma lower {Y : Type} {F : ℕ → Type}
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [Model Y F] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [ModelNorm Y F]
    {x} {y : Y} (h : Represents x y) (l : fee⁻¹ ≤ ‖y‖) :
    Ev i, (cost (tempos i))⁻¹ ≤ ‖x i‖ := by
  have hy : barC⁻¹ < cmag y := by
    by_contra! b
    have k := norm_mono_cmag b
    rw [norm_inv] at k
    exact (inv_strictAnti₀ (Real.exp_pos _) cost_margin).not_ge (l.trans k)
  exact ((bar_represents.inv (cpowN_pos _).ne').lt h.cmag hy).mono fun _ hi => hi.le

wvariable Printed Spec TapeLaw ChartNote Proper

structure Sound (i : ℕ) (s : ℝ) (q : R3) : Prop where
  chart : Budget (tempos i) (path i) s q
  det : (cost (tempos i))⁻¹ ≤ |(fderiv ℝ (path i s) q).det|
  speed : (cost (tempos i))⁻¹ ≤ ‖tangent i s (path i s q)‖
  ratio : 0 < clockRep i q / (fderiv ℝ (path i s) q).det

lemma sound {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC) :
    Ev i, ∀ q ∈ rack, Sound i (s i) q := by
  apply test_slab (by norm_num) (Represents.ofNat 8) (show (8 : 𝓡) < 8.5 by norm_num)

  · intro q p hq hp
    have hy := Printed.envelope
    have h9 : p ∈ cslab 9.5 := cslab_mono (by norm_num) hp
    have h10 : p ∈ cslab 10 := cslab_mono (by norm_num) hp
    have hd := (hy.det le_rfl).repOn ⟨ht, h9⟩ (hs.prod hq)
    have hx := hy.rep.repOn ⟨ht, h9⟩ (hs.prod hq)
    have hw := Printed.tension.repOn ⟨ht, p, hp, rfl⟩ (hs.prod hx)
    have ratio := (TapeLaw.clock.repOn hp hq).div hd (hy.portal.det t ht p h10)
    have l : 0 < clockDet p / (jacobianWithin univ (sheet t) p).det := by
      rw [ChartNote.direction t ht p h10]
      exact inv_pos.mpr (mul_pos zero_lt_two cpi_pos)
    filter_upwards
      [read_path ht h9 hs hq, lower hd (ChartNote.det t ht p h10),
        lower hw (ChartNote.lower t ht p h10), Represents.zero.lt ratio l]
      with i b d v r
    exact ⟨b, d, v, r⟩
  · filter_upwards [Printed.envelope.image, TapeLaw.ready] with i hi ri q z d h
    obtain ⟨e, b⟩ := shift hi d h.chart
    exact ⟨b,
      by rw [e]; exact h.det,
      by rw [hi.per _ _ _ d]; exact h.speed,
      by rw [e, ri.clock.per _ _ d]; exact h.ratio⟩

end

section
variable [p : Params]
wvariable Proper Fields Primed Printed PreludeRep FarApart

lemma cold : Ev i, ∀ x, ‖vort i (plans i).launch x‖ ≤ ((tempos i).P 248)⁻¹ := by
  have hs := PreludeRep.launch
  have ht : Nominal.launch ∈ spanC := left_mem_Icc.mpr gap.le
  have h : Ev i, ∀ q ∈ rack,
      ‖vort i (plans i).launch (path i (plans i).launch q)‖ ≤ ((tempos i).P 248)⁻¹ :=
    test_rack_image hs ht (P := fun i x => ‖vort i (plans i).launch x‖ ≤ ((tempos i).P 248)⁻¹)
      (fun x y hx _ => (Primed.base.repOn ⟨ht, trivial⟩ (hs.prod hx)).ev_bound
        ((represents_P _).inv (cpowN_pos _).ne') (inv_nonneg.mpr (cpowN_pos _).le)
        ((Fields.cold y).trans_lt (by trop [])))
  filter_upwards [h, cores hs ht] with i hi c x
  by_cases hx : vort i (plans i).launch x = 0
  · rw [hx, norm_zero]
    exact inv_nonneg.mpr ((tempos i).P_pos _).le
  obtain ⟨q, hq, rfl⟩ := c.base x (subset_tsupport _ hx)
  exact hi q (slab_le (by norm_num) hq)

end

/-! ## Work on the tube

Test at points representing labels in Col. The *history* along such a
label represents a full trajectory; profit then also represents. The
terminal weight threshold guarantees the represented packet is active
throughout, hence Col work is favorable. This transfers to the actual
parcel with the stated slack. -/

section
wvariable Lead Printed PreludeRep Tuning SlabLaw ChartNote Work

def Favorable (i : ℕ) (s : ℝ) (q : R3) : Prop :=
  (tempos i).fine ≤ weight i s (path i s q) →
    -(tempos i).fine ≤ profit (plans i) (pages i) q s ∧
      (0.40 ≤ s → (cost (tempos i))⁻¹ ≤ profit (plans i) (pages i) q s)

lemma work {s : ℕ → ℝ} {t : 𝓡} (hs : Represents s t) (ht : t ∈ spanC) :
    Ev i, ∀ q ∈ rack, Favorable i (s i) q := by
  refine test_slab (by norm_num) (Represents.ofNat 8) (show (8 : 𝓡) < 8.5 by norm_num) ?_ ?_
  case refine_2 =>
    filter_upwards [Printed.envelope.image] with i h q z d
    unfold Favorable profit
    simp_rw [h.per _ q z d]
    exact id

  intro q p hq hp
  let Y i r := path i r (q i)
  let y r := sheet r p
  have hp' := cslab_mono (show (8.5 : 𝓡) ≤ 10 by norm_num) hp
  have rep {a r} (hr : r ∈ spanC) (ha : Represents a r) :
      VRep (fun i => Y i (a i)) (y r) :=
    Printed.envelope.rep.repOn ⟨hr, cslab_mono (by norm_num) hp⟩ (ha.prod hq)
  have mot : CTraj (fun t => (body t).vel (ambient t) 1) y spanC := by
    refine ⟨⟨fun i a => (Y i a).ofLp, fun _ _ hr ha => rep hr ha⟩, fun r hr => ?_⟩
    rw [Raw.vel, one_smul]
    exact (sheet_deriv hr hp').hasDerivWithinAt
  have history : Represents (fun i => profit (plans i) (pages i) (q i) (s i))
    (Transfer.profit y t) := by
    refine RepOn.intervalIntegral ?_ PreludeRep.launch hs ?_
    · intro a r hr ha
      have span : r ∈ spanC := ordConnected_Icc.uIcc_subset
        (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hr
      have tan : VRep (fun i => tangent i (a i) (Y i (a i))) ((body r).W (y r)) :=
        Printed.tension.repOn ⟨span, p, hp, rfl⟩ (ha.prod (rep span ha))
      exact ((PreludeRep.dip.cd uniqueDiffOn_univ Represents.one).repOn trivial ha).mul tan.clen
    · filter_upwards [Tuning.tuned, Printed.second, Printed.envelope.image] with i h g f
      have c : Continuous (Y i) :=
        f.smooth.continuous.comp (continuous_id.prodMk continuous_const)
      exact ((h.dip.smooth.continuous_deriv (by simp)).mul
        (g.tension.smooth.continuous.comp (continuous_id.prodMk c)).norm).continuousOn

  refine holds_imp.mpr fun e => ?_
  have active : (body t).a (y t) ≠ 0 :=
    ((cpowN_pos _).trans_le (represents_fine.le
      (Printed.profile.repOn ⟨ht, trivial⟩ (hs.prod (rep ht hs))) e)).ne'
  obtain ⟨now, later⟩ := Work.work y mot
    (fun _ hr => ((ChartNote.weight _ hr _ hp').trans
      (ChartNote.weight _ ht _ hp').symm).trans_ne active) t ht
  rw [show (0.4 : 𝓡) = 0.40 by norm_num] at later
  exact holds_and.mpr ⟨(represents_fine.neg.lt history
    ((neg_neg_of_pos (cpowN_pos _)).trans_le now)).mono fun _ => le_of_lt,
    holds_imp.mpr fun h => ((bar_represents.inv (cpowN_pos _).ne').lt history
      (later ((Represents.ofScientific ..).le hs h))).mono fun _ => le_of_lt⟩

end

end HarmonicTransfer.PhysicalTransfer.Layer.Press

end

end OAI.MathematicalPhysics.NavierStokes
