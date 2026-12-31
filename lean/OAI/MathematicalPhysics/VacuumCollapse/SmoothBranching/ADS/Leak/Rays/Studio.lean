module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastLeakRaysDivide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair

/-!
# The actual dispersion and radial division

For ADS ysetup. The actual geometry is a small perturbation but
the radial ideal is **unchanged**. We have this on each of two
global completions.

* `Studio`: packages the geometry and costs.
* We apply the radial division of `Divide` and get also linear
  transport equations to be used for positivity.
* The derivation on shell: connection with ray flow.
* Incidence inequalities and the package of ray geometry (assuming
  exact preservation, which also follows from the transport and will
  come with our further ray estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Ultra RM Action Years _root_.Matrix WGeo.Ray
open _root_.Filter _root_.Set
open scoped Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {b : Budget} {A B : Hy ℝ} {m n : ℤ}

/-! ## Geometric setup -/

section
variable [StagePt]

def paint (s : Sense) (x : Spot) : ℝ :=
  dPi (splitMetric x.side x.p) s x.ζ

def whole (s : Sense) (x : Spot) : ℝ :=
  dPi (bothMetric x.p) s x.ζ

def drive (s : Sense) (x : Spot) : Deck :=
  (-s.val) • wind (paint s) x

def H (s : Sense) (f : Panel E) (x : Spot) : E :=
  (-s.val) • act (paint s) f x

structure Palette [Period] : Prop where
  per (u) : Per (splitMetric u)
  dispersion (u p) : Dispersion (splitMetric u p)
  root (u p) : RootReg (splitMetric u p)
  sheets (u) : WGeo.Yard.Sheets (splitMetric u)
  wall (p) : ESU.z p = 0 → splitMetric true p = splitMetric false p
  good : Good bothMetric

end

class Studio [Request] [Design] [Scene] [Stage] : Prop where
  loom : Ev Palette
  near (u : Hy Bool) (p : Hy ESU) : Near (𝓝 ESU.eta) (splitMetric u p)
  change (s : Sense) : Ink .base kitSize 1 (fun x => paint s x - chalk s x)

namespace Palette

variable [StagePt] [Period]

lemma seam [DispersionAPI] (c : Palette) (s : Sense) {x : Spot} (hx : x.seam) (u : Bool) :
    paint s (x.along u) = paint s x := by
  change dPi (splitMetric u x.p) _ x.ζ = dPi (splitMetric x.side x.p) _ _
  rcases hx with h|h
  · cases u <;> cases x.side <;> simp only [c.wall _ h]
  · have h' : |x.ζ 0| ≤ ‖x.ζ‖ / 50 := by rarith [h, norm_nonneg x.ζ]
    rw [dPi_flat _ _ _ h', dPi_flat _ _ _ h']

lemma law [DispersionAPI] (c : Palette) (s : Sense) : Law 1 (paint s) := by
  intro x y r _ h
  cases h with
  | dil r hr =>
    rw [zpow_one, smul_eq_mul]
    exact dPi_smul _ _ _ hr
  | shift =>
    rw [zpow_one, one_smul]
    simp only [paint, Spot.shift, c.per x.side x.p]
  | seam u hs => rw [zpow_one, one_smul]; exact c.seam s hs u

end Palette

def present (p : ESU) : Bool := decide (0 ≤ ESU.z p)

lemma present_on (p : ESU) : onSide (present p) p := by
  by_cases hp : 0 ≤ ESU.z p <;> simp [present, hp, onSide, not_le.mp]

lemma metric_present [StagePt] (p : ESU) : splitMetric (present p) p = bothMetric p :=
  splitMetric_eq (present_on p)

/-! ## Obtaining the geometric setup -/

lemma pin {α : Type} [Finite α] (x : Hy α) : ∃ y : α, Ev (x = y) := by
  by_contra! h
  have hh : Ev (∀ y : α, x ≠ y) := eventually_all.mpr fun y => Ultrafilter.eventually_not.mpr (h y)
  obtain ⟨_, h'⟩ := hh.exists
  exact h' _ rfl

lemma kit_bound [Request] [Design] [Scene] : kitSize ≲[.base] 1 :=
  Budget.bound_base.mpr kitSize_small.bound

lemma kit_tiny [Request] [Design] [Scene] {x : Hy ℝ}
    (h : x ≲[.base] kitSize) {ε : ℝ} (he : 0 < ε) : Ev (|x| < ε) := by
  simpa only [abs_one, mul_one] using
    ((Budget.bound_base.mp h).trans_strict kitSize_small).lt_mul he

section
open WGeo
variable [Request] [Design] [Scene] [Stage]

private lemma stage_near [StageCost] (u : Hy Bool) (p : Hy ESU) :
    Near (𝓝 ESU.eta) (splitMetric u p) := by
  obtain ⟨s,e⟩ := pin u
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [e, kit_tiny ((StageCost.metric s).bound [] p) he] with _ e h
  rw [e, dist_eq_norm_sub]
  exact lt_of_abs_lt h

lemma both_eq_dome [Yard] [Soft.Geo.Match] : Ev (bothMetric = Yard.dome) :=
  Soft.Geo.Match.both.mono fun h => funext h

private lemma stage_sheets [Yard] [YardOK] [Soft.Geo.Match] [StageCost] :
    Ev (∀ u, Yard.Sheets (splitMetric u)) := by
  filter_upwards [Soft.Geo.Match.metric, YardOK.setup, StageCost.metric_map] with _ h a m
  have h₁ : splitMetric true = framed Yard.circle := funext h
  have w : Yard.Sheets (splitMetric true) := h₁.symm ▸ a.circ.sheets
  intro u; cases u
  · intro t n q hq
    -- wall + inversion sends one completion to the other at the opposite point
    let p : ESU := (t,q⁻¹)
    have eq := (m .inversion false p).trans (m .wall false p).symm
    change splitMetric false (t,q⁻¹⁻¹) = splitMetric true (t,-q⁻¹⁻¹) at eq
    rw [inv_inv] at eq
    rw [eq]
    exact w _ _ _ (hq.elim (fun h => .inr (congrArg Neg.neg h))
      (fun h => .inl (by rw [h]; exact Subtype.ext (neg_neg (S3.polar t n).1))))
  · exact w

private lemma stage_setup [Pace] [Yard] [YardOK] [YardOptics]
    [Soft.Geo.Match] [StageCost] [DispersionAPI] :
    Ev Palette := by
  have hd : Ev (∀ u p, Dispersion (splitMetric u p)) :=
    ev_forall.mpr fun u => ev_forall.mpr fun p => (stage_near u p).ev DispersionAPI.dispersion
  have hr : Ev (∀ u p, RootOpen (splitMetric u p)) :=
    ev_forall.mpr fun u => ev_forall.mpr fun p => (stage_near u p).ev eta_reg.base.eventually
  have hp : Ev (∀ u, Per (fun p => splitMetric u p - ESU.eta)) :=
    eventually_all.mpr fun u => (StageCost.metric u).per
  filter_upwards [hd, hr, hp, stage_sheets, StageCost.metric_match,
    YardOptics.circ.close.good, both_eq_dome] with _ hd hr hp hs hw g he
  exact ⟨fun u p => sub_left_inj.mp (hp u p), hd, fun u p => (hr u p).reg (by
    rw [splitMetric, transpose_mul, transpose_mul, transpose_transpose, eta_reg.symm,
      Matrix.mul_assoc]), hs, hw [] (by decide), he.symm ▸ g⟩

end

lemma Ink.of_coeff [HPeriod] [LocalGeoAPI] [SymbolAlg]
    {f : Hy (ESU → E)} (hf : RM.Coeff b A f) :
    Ink b A 0 (fun x => f x.p) where
  law := by
    filter_upwards [hf.per] with _ h
    intro x y r hx hl
    rw [zpow_zero, one_smul]
    cases hl with
      | shift => exact h _
      | _ => rfl
  jet x hx := by
    have s : Symbol b A 0 (fun q _ => f q) :=
      .posOnly hf.per fun s _ h =>
        Patch.jet_of_coeff s hf (h.mono fun h => h.trans (by norm_num))
    unfold look readSpot
    simp only [unit_eq]
    exact s.ambient (.of_forall (by intro _ q p _ r _; rw [Real.rpow_zero, one_smul]))
      x.p x.ζ (hx.mono fun h => rad_eq_one.mp h)

section
open WGeo
variable [Request] [Design] [Scene] [Stage] [StageCost] [LocalGeoAPI] [SymbolAlg]

private lemma stage_pair {x : Hy Spot} (hx : Ev x.unit) (k : ℕ) :
    PairAt .base k kitSize
      (fun z => splitMetric x.side (readSpot x.side z).p)
      (fun _ => ESU.eta) (place x) (place x) := by
  obtain ⟨u,e⟩ := pin (fun [_] => x.side)
  refine .of_right (.const (.const _)) kit_bound ?_
  exact ((Ink.of_coeff (StageCost.metric u)).jet x hx k).congr
    (e.mono fun e => Eventually.of_forall (by intro z; rw [e]; rfl))

private lemma stage_change [DispersionAPI] (c : Ev Palette) (s : Sense) :
    Ink .base kitSize 1 (fun x => paint s x - chalk s x) where
  law := by
    filter_upwards [c, (ink_chalk (b := .base) s).law] with _ c h
    intro x y r hx hl
    dsimp only
    rw [c.law s hx hl, h hx hl, smul_sub]
  jet x hx k := by
    obtain ⟨K,hK,hn,h⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr DispersionAPI.dispersion)
    have m := (stage_pair hx k).prodMk (.refl (Ink.covector.jet x hx k))
    let d := fun q : Mat 4 4 × V 4 => dPi q.1 s q.2
    refine (m.map_compact (q := d) (hK.prod (isCompact_rad_eq 1)) ?_ ?_ ?_).sub_jet
    · intro y hy
      have hd : Dispersion y.1 := interior_subset (h hy.1)
      have hz : y.2 ≠ 0 :=
        rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (Eq.symm hy.2))
      exact (hd.smooth _ _ hz).of_le (by
        exact_mod_cast (show (↑(k+1) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    · have hk : Ev (splitMetric x.side x.p ∈ K) :=
        (stage_near _ _).ev (mem_interior_iff_mem_nhds.mp hn)
      filter_upwards [hk,hx] with _ hk hx
      rw [readSpot_place]
      exact ⟨hk, hx⟩
    · filter_upwards [hx] with _ hx
      exact ⟨interior_subset hn, hx⟩

theorem makeStudio [DispersionAPI] [Pace] [Yard] [YardOK] [YardOptics]
    [Soft.Geo.Match] : Studio :=
  ⟨stage_setup, stage_near, stage_change stage_setup⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeStudio

end

/-! ## The radial ideal -/

lemma polar_of_beta {n : S2} {p : ESU} (h : beta p n.1 = 0) :
    p.2 = S3.polar p.1 n ∨ p.2 = -S3.polar p.1 n := by
  have hn := rad_eq_one.mpr n.2
  obtain ⟨a, ha⟩ := (beta_zero hn p).mp h
  have he := rad_eq_one.mpr p.2.2
  rw [ha, rad_smul, rad_polar hn, mul_one] at he
  rcases abs_eq (show (0:ℝ) ≤ 1 by norm_num) |>.mp he with h'|h'
  · rw [h', one_smul] at ha
    exact .inl (Subtype.ext ha)
  · rw [h', neg_one_smul] at ha
    exact .inr (Subtype.ext ha)

namespace Palette

open WGeo
variable [DispersionAPI] [StagePt] [Period]

lemma on_radial (c : Palette) {s : Sense} {x : Spot}
    (hx : x.valid) (hd : chalk s x = 0) (hb : badge x = 0) :
    paint s x = 0 := by
  have hn := (lit_chalk hx hd).nz
  have he : tone s x • vecT (-1) (bearing s x) = x.ζ := by
    rw [empty_form, tone, ← (chalk_zero ..).mp hd, vecT_space]
  refine ((c.dispersion ..).zero ..).mpr ((c.root ..).rootCov_of_sign _ ?_ ?_)
  · rw [← he, mulVec_smul, dotProduct_smul, smul_dotProduct]
    let n : S2 := ⟨bearing s x, rad_eq_one.mp (rad_bearing s hn)⟩
    have h := c.sheets x.side x.p.1 n x.p.2 (polar_of_beta (beta_at_zero hx hd hb))
    rw [vecT_eq_tx]
    change _ • _ • bil (splitMetric x.side x.p)⁻¹ (tx (-1) n.1) (tx (-1) n.1) = 0
    rw [h, smul_zero, smul_zero]
  · rw [← he, Pi.smul_apply, smul_eq_mul, vecT_zero, tone,
      ← mul_assoc, ← mul_assoc, ← sq, val_sq, one_mul, mul_neg_one]
    exact neg_neg_of_pos (rad_pos_iff.mpr hn)

end Palette

section

variable [DispersionAPI] [Request] [Design] [Scene] [Stage] [Studio]

theorem blend (s : Sense) :
    ∃ (a : Hy (Panel (V 3))) (b : Hy (Panel ℝ)),
      Ink .base kitSize 0 a ∧ Ink .base kitSize 0 b ∧
      Ev (∀ x : Spot, x.valid →
        paint s x - chalk s x = a x ⬝ᵥ badge x + b x * chalk s x) :=
  (Studio.change s).by_joint s (Studio.loom.mono fun c _ hx hd hb =>
    sub_eq_zero.mpr ((c.on_radial hx hd hb).trans hd.symm))

theorem makeDivides [SymbolAlg] : Divides where
  divide s := by
    obtain ⟨a,b,ha,hb,e⟩ := blend s
    exact ⟨_, _, ha.twin, hb.twin, e.mono fun e u p _ ζ h => e ⟨u,p,ζ⟩ h⟩
  conformal := conformal

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Rays.makeDivides

theorem ink_paint (s : Sense) : Ink b 1 1 (paint s) := by
  apply Ink.larger _ (Budget.base_le b)
  simpa only [sub_add_cancel] using
    ((Studio.change s).mono kit_bound).add (ink_chalk s)

end

theorem Ink.tiny [Request] [Design] [Scene] {f : Hy (Panel E)} (hf : Ink .base kitSize 0 f)
    {ε : ℝ} (he : 0 < ε) : Ev (∀ x : Spot, x.valid → ‖f x‖ ≤ ε) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have tiny := kit_tiny (hf.val x.view (hx.mono fun h => Spot.view_unit h)) he
  filter_upwards [tiny, hf.law, hx] with _ h l hx
  exact (l.unit hx) ▸ (lt_of_abs_lt h).le

def Delicate [StagePt] (s : Sense) : Prop :=
  ∀ x : Spot, x.valid →
    |paint s x - chalk s x| ≤ (rad (badge x) + |chalk s x|) / 1000

section
variable [DispersionAPI] [Request] [Design] [Scene] [Stage] [Studio]

theorem delicate (s : Sense) : Ev (Delicate s) := by
  obtain ⟨a,b,ha,hb,e⟩ := blend s
  have pos : 0 < (1/2000 : ℝ) := by norm_num
  filter_upwards [e, ha.tiny pos, hb.tiny pos] with _ e ha hb
  intro x hx
  rw [e _ hx, add_div]
  refine (abs_add_le ..).trans (add_le_add ((abs_dotProduct_le ..).trans ?_) ?_)
  · rw [← one_div_mul_eq_div]
    apply mul_le_mul_of_nonneg_right _ (rad_nonneg _)
    rarith [rad_three (a x), ha x hx]
  · rw [abs_mul, ← one_div_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((hb x hx).trans (by norm_num)) (abs_nonneg _)

/-- Radial division with actual dispersion. -/
theorem Ink.by_paint (s : Sense) {f : Hy (Panel ℝ)}
    (hf : Ink .base 1 1 f)
    (van : Ev (∀ x : Spot, x.valid → chalk s x = 0 → badge x = 0 → f x = 0)) :
    ∃ (a : Hy (Panel (V 3))) (b : Hy (Panel ℝ)),
      Ink .base 1 0 a ∧ Ink .base 1 0 b ∧
      Ev (∀ x : Spot, x.valid → f x = a x ⬝ᵥ badge x + b x * paint s x) := by
  obtain ⟨a,b,ha,hb,e⟩ := hf.by_joint s van
  obtain ⟨c,d,hc,hd,r⟩ := blend s
  have p : Ev (∀ x : Spot, x.valid → 1 ≤ 2 * (1+d x)) := by
    filter_upwards [hd.tiny (show (0:ℝ) < 1/2 by norm_num)] with _ h
    intro x hx
    rarith [(abs_le.mp (h x hx)).1]
  have u : Ink .base 1 0 (fun x => (1+d x)⁻¹) := by
    refine ((fixed 1).add (hd.mono kit_bound)).inv fun x hx => Budget.bound_base.mpr ?_
    refine ⟨2, by norm_num, ?_⟩
    filter_upwards [hx,p] with _ hx p
    rw [abs_one]
    exact (p x hx.valid).trans (by gcongr; exact le_abs_self _)
  have g : Ink .base 1 0 (fun x => b x * (1+d x)⁻¹) := hb.mul u
  refine ⟨_, _, ha.sub (g.smul (hc.mono kit_bound)), g, ?_⟩
  filter_upwards [e,r,p] with _ e r p
  intro x hx
  have hp : 0 < 1+d x := by rarith [p x hx]
  rw [e x hx, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rarith [r x hx * (b x * (1+d x)⁻¹),
    mul_inv_cancel₀ hp.ne' * (b x * chalk s x)]

end

/-! ## First differential of the dispersion

At the wall, we compare each side with the actual global dispersion,
which has a first derivative too. Since values agree on the corresponding
half, derivatives must agree including in the transverse direction.
-/

def Spot.admits (x : Spot) : Prop := x.lives ∨ ESU.z x.p = 0

lemma Spot.place_ne (x : Spot) : (place x).1.2 ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one (rad_eq_one.mpr x.p.2.2).symm)

namespace Seam

def last (z : Deck) := z.1.2 3

def half (u : Bool) : Set Deck :=
  if u then {z | 0 ≤ last z} else {z | last z ≤ 0}

lemma unique (u : Bool) : UniqueDiffOn ℝ (half u) := by
  have h : IsLinearMap ℝ last := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hc : Continuous last := by unfold last; fun_prop
  cases u
  · refine uniqueDiffOn_convex (convex_halfSpace_le h 0)
      ⟨((0,fun _ => -1),0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hc.continuousAt.preimage_mem_nhds (Iic_mem_nhds (neg_one_lt_zero))
  · refine uniqueDiffOn_convex (convex_halfSpace_ge h 0)
      ⟨((0,fun _ => 1),0), mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hc.continuousAt.preimage_mem_nhds (Ici_mem_nhds zero_lt_one)

lemma read_admits {z : Deck} (hn : z.1.2 ≠ 0) (u : Bool) :
    (readSpot u z).admits ↔ z ∈ half u := by
  have e : ESU.z (readSpot u z).p = (rad z.1.2)⁻¹ * last z := by
    change reQ (unit z.1.2).1 = _
    rw [unit_val hn]; rfl
  have h := inv_pos.mpr (rad_pos_iff.mpr hn)
  unfold Spot.admits Spot.lives onSide
  rw [e]
  cases u
  · change (_ < 0 ∨ _) ↔ last z ≤ 0
    rw [← le_iff_lt_or_eq, ← not_lt, mul_pos_iff_of_pos_left h, not_lt]
  · change (0 ≤ _ ∨ _) ↔ 0 ≤ last z
    rw [or_iff_left_iff_imp.mpr (fun h => h.ge), mul_nonneg_iff_of_pos_left h]

end Seam

namespace Palette

variable [StagePt] [Period]

lemma eqn (c : Palette) (s : Sense) {x : Spot} (hx : x.admits) :
    paint s x = whole s x := by
  unfold paint whole
  rcases hx with hx|hx
  · rw [splitMetric_eq hx]
  have he := splitMetric_eq (show onSide true x.p from hx.ge)
  cases x.side
  · rw [← c.wall _ hx, he]
  · rw [he]

lemma dispersion_both (c : Palette) (p : ESU) : Dispersion (bothMetric p) :=
  metric_present p ▸ c.dispersion _ p

lemma whole_reg (c : Palette) (s : Sense) : Regular (whole s) := by
  intro x hx
  unfold C1 look whole
  have g : ContDiffAt ℝ 1 (fun z => bothMetric (readSpot x.side z).p) (place x) := by
    change ContDiffAt ℝ 1 ((lift bothMetric) ∘ Prod.fst) (place x)
    exact ((c.good.cd _ x.place_ne).of_le (show 1 ≤ _ by decide)).comp _ contDiffAt_fst
  change ContDiffAt ℝ 1 (fun z => dPi (bothMetric (readSpot x.side z).p) s z.2) (place x)
  exact ContDiffAt.comp (g := fun q : Mat 4 4 × V 4 => dPi q.1 s q.2)
    _ (f := fun z => (bothMetric (readSpot x.side z).p, z.2))
    (((c.dispersion_both _).smooth s _ hx).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp))
    (g.prodMk contDiffAt_snd)

lemma slope_eq (c : Palette) {s : Sense} {x : Spot}
    (hx : x.valid) (hs : x.admits) (hp : C1 (paint s) x) :
    slope (paint s) x = slope (whole s) x := by
  have hm := (Seam.read_admits x.place_ne x.side).mp (by rw [readSpot_place]; exact hs)
  refine (Seam.unique _ _ hm).eq hp.has.hasFDerivWithinAt ?_
  refine (c.whole_reg s x hx).has.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [continuousAt_fst.snd.eventually_ne x.place_ne] with z hz hs
    exact c.eqn s ((Seam.read_admits hz x.side).mpr hs)
  · rw [look_place, look_place, c.eqn s hs]

lemma lined [DispersionAPI] (c : Palette) {s : Sense} (hp : Regular (paint s)) :
    Lined (paint s) := by
  intro x hx hs u
  rcases hs with h|h
  · rw [c.slope_eq hx (.inr h) (hp x hx),
      c.slope_eq (x := x.along u) hx (.inr h) (hp _ hx)]
    rfl
  suffices e : look u (paint s) =ᶠ[𝓝 (place x)] look x.side (paint s) from e.fderiv_eq
  have lt : |x.ζ 0| < ‖x.ζ‖ / 50 := by rarith [h, norm_pos_iff.mpr hx]
  have ev : ∀ᶠ z in 𝓝 (place x), |z.2 0| < ‖z.2‖ / 50 :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds lt
  filter_upwards [ev] with z hz
  change dPi _ s z.2 = dPi _ s z.2
  rw [dPi_flat _ _ _ hz.le, dPi_flat _ _ _ hz.le]

end Palette

section
variable [Request] [Design] [Scene] [Stage] [Studio] [DispersionAPI]

lemma paint_reg (s : Sense) : Ev (Regular (paint s)) := (ink_paint (b := .base) s).reg

lemma paint_lined (s : Sense) : Ev (Lined (paint s)) := by
  filter_upwards [Studio.loom, paint_reg s] with _ c h
  exact c.lined h

lemma Ink.transport {f : Hy (Panel E)} (hf : Ink b A m f) (s : Sense)
    (h : Ev (Lined f)) : Ink b A m (H s f) := by
  unfold H
  simpa only [zero_add] using
    (fixed (-s.val)).scale ((ink_paint s).action hf (paint_lined s) h)

lemma Ink.trans {f : Hy (Panel E)} (hf : Ink b A m f) (s : Sense)
    (h : Ev (∀ (x : Spot) (u : Bool), f (x.along u) = f x)) : Ink b A m (H s f) :=
  hf.transport s (h.mono fun h => .of_indep h)

end

/-! ## Involutivity of the radial ideal -/

def Vanishes (s : Sense) (f : Panel ℝ) : Prop :=
  ∀ x, x.valid → chalk s x = 0 → badge x = 0 → f x = 0

lemma Vanishes.swap {s : Sense} {f g : Panel ℝ} (h : Vanishes s (act f g)) :
    Vanishes s (act g f) := by
  intro x hx hd hb
  rw [act_swap, h x hx hd hb, neg_zero]

structure Constraint [HPeriod] (s : Sense) (f : Hy (Panel ℝ)) : Prop where
  ink : Ink .base 1 1 f
  van : Ev (Vanishes s f)

def Kills (s : Sense) (a : Panel ℝ) : Prop :=
  Vanishes s (act a (chalk s)) ∧ ∀ i, Vanishes s (act a (sigil (.boost i)))

lemma Kills.chalk [DispersionAPI] (s : Sense) : Kills s (chalk s) :=
  ⟨fun _ _ _ _ => act_self .., fun i _ hx hd _ => chalk_boost_zero hx hd i⟩

lemma Kills.boost [DispersionAPI] (s : Sense) (i) : Kills s (sigil (.boost i)) :=
  ⟨(Kills.chalk s).2 i |>.swap, fun _ _ hx hd hb => act_sigils_zero hx hd hb _ _⟩

namespace Constraint

variable [Request] [Design] [Scene] [DispersionAPI]
variable {s : Sense} {f g : Hy (Panel ℝ)}

lemma killed (hf : Constraint s f) (h : Ev (Kills s g)) :
    Ev (Vanishes s (act g f)) := by
  obtain ⟨a,c,ha,hc,e⟩ := hf.ink.by_joint s hf.van
  filter_upwards [e, h, hf.ink.reg, ha.reg, hc.reg] with _ e h rf ra rc
  intro x hx hd hb
  let v := wind g x
  have hv : slope (chalk s) x v = 0 := h.1 x hx hd hb
  have hw : slope badge x v = 0 :=
    funext fun i => (act_badge g x i).trans (h.2 i x hx hd hb)
  have j := (((ra x hx).line v).dotProduct ((badge_c1 x).line v)).add
    (((rc x hx).line v).mul ((chalk_c1 s hx).line v))
  rw [hv, hw, run_zero, hb, hd, dotProduct_zero, dotProduct_zero,
    zero_add, mul_zero, mul_zero, zero_add, zero_add] at j
  exact ((rf x hx).line v).unique
    (j.congr_of_eventuallyEq ((valid_run hx v).mono fun _ ht => e _ ht))

lemma kills (hf : Constraint s f) : Ev (Kills s f) := by
  unfold Kills
  exact ((hf.killed (g := chalk s) (.of_forall fun [_] => Kills.chalk s)).mono
    fun h => h.swap).and
      (eventually_all.mpr fun i =>
        (hf.killed (g := sigil (.boost i)) (.of_forall fun [_] => Kills.boost s i)).mono
          fun h => h.swap)

lemma involutive (hf : Constraint s f) (hg : Constraint s g) :
    Ev (Vanishes s (act f g)) := hg.killed hf.kills

end Constraint

section
variable [DispersionAPI] [Request] [Design] [Scene]

lemma constraint_sigil (k : ZIdx) (s : Sense) : Constraint s (sigil k) :=
  ⟨ink_sigil k, .of_forall (fun _ hx hd hb => sigil_zero hx hd hb k)⟩

variable [Stage] [Studio]

lemma constraint_paint (s : Sense) : Constraint s (paint s) :=
  ⟨ink_paint s, Studio.loom.mono fun c _ hx hd hb => c.on_radial hx hd hb⟩

lemma constraint_H_sigil (s : Sense) (k : ZIdx) : Constraint s (H s (sigil k)) where
  ink := (ink_sigil k).trans s (.of_forall fun _ _ => rfl)
  van := ((constraint_paint s).involutive (constraint_sigil k s)).mono fun h x hx hd hb => by
    rw [H, h x hx hd hb, smul_zero]

end

theorem C1.H_map [StagePt] {f : Panel E} {x : Spot} (hf : C1 f x)
    (L : E →L[ℝ] F) (s : Sense) :
    H s (fun x => L (f x)) x = L (H s f x) := by
  rw [H, hf.act_map, H, map_smul]

/-! ## The boost transport matrix -/

def Leads [StagePt] (s : Sense) (R : Panel (Mat 3 3)) : Prop :=
  ∀ x : Spot, x.valid → paint s x = 0 →
    H s badge x = R x *ᵥ badge x

section
variable [DispersionAPI] [Request] [Design] [Scene] [Stage] [Studio]

theorem Constraint.vector {ι : Type} [Fintype ι] {s : Sense} {f : Hy (Panel (ι → ℝ))}
    (h : ∀ i, Constraint s (fun x => f x i)) :
    ∃ (R : Hy (Panel (Matrix ι (Fin 3) ℝ))) (L : Hy (Panel (ι → ℝ))),
      Ink .base 1 0 R ∧ Ink .base 1 0 L ∧ Ev (∀ x : Spot, x.valid →
        f x = R x *ᵥ badge x + paint s x • L x) := by
  choose a b ha hb e using fun i => (h i).ink.by_paint s (h i).van
  refine ⟨fun x => Matrix.of fun i => a i x, fun x i => b i x,
    .matrix (fun i j => (ha i).apply j), .pi hb, ?_⟩
  have he : Ev (∀ i, ∀ x : Spot, x.valid →
      f x i = a i x ⬝ᵥ badge x + b i x * paint s x) := eventually_all.mpr e
  filter_upwards [he] with _ h
  intro x hx
  exact funext fun i => (h i x hx).trans (congrArg (_ + ·) (mul_comm ..))

theorem lead_vector (s : Sense) :
    ∃ (R : Hy (Panel (Mat 3 3))) (L : Hy (Panel (V 3))),
      Ink .base 1 0 R ∧ Ink .base 1 0 L ∧ Ev (∀ x : Spot, x.valid →
        H s badge x = R x *ᵥ badge x + paint s x • L x) := by
  apply Constraint.vector
  intro i
  have e [StagePt] (x : Spot) : H s badge x i = H s (sigil (.boost i)) x :=
    ((badge_c1 x).H_map (.proj i) s).symm
  simp_rw [e]
  exact constraint_H_sigil ..

lemma lead_exists (s : Sense) :
    ∃ R : Hy (Panel (Mat 3 3)), Ink .base 1 0 R ∧ Ev (Leads s R) := by
  obtain ⟨R,L,hr,_,e⟩ := lead_vector s
  exact ⟨R,hr,e.mono fun e x hx h => by rw [e x hx, h, zero_smul, add_zero]⟩

end

/-!
## The derivation on shell

We relate the characteristics of the actual dispersion to the section
ray flow. The map from section phase points into the shell will let us
differentiate smooth symbols along the ray. Although we use symbols in two
completions, for a symbol independent of the side the two resulting
derivatives agree at crossings.
-/

/-- Section variables including time; ambient version. -/
abbrev Loft := ℝ × Space

def projectL : Deck →L[ℝ] Loft :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (z.1.1, z.1.2, space z.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def stamp : Deck →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (.snd ..)

def mergeL : (Loft × ℝ) →L[ℝ] Deck :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => ((z.1.1,z.1.2.1), vecT z.2 z.1.2.2)
      map_add' := fun _ _ => Prod.ext rfl (vecT_add ..)
      map_smul' := fun _ _ => Prod.ext rfl (vecT_smul ..) }

lemma merge_proj (z : Deck) : mergeL (projectL z, stamp z) = z :=
  Prod.ext rfl (vecT_space ..)

section

variable [StagePt]

def roof (s : Sense) (t : ℝ) (y : Point) : Spot where
  side := present (t, y.1)
  p := (t, y.1)
  ζ := rootCov (bothMetric (t,y.1)) s y.2

def flight (s : Sense) (a t : ℝ) : Point → Point :=
  flow bothMetric s a t

def height (s : Sense) (w : Loft) : ℝ := symbol bothMetric s w.1 w.2

def loftDeck (s : Sense) (w : Loft) : Deck :=
  mergeL (w, -(height s w))

lemma loft_pack (s : Sense) (t : ℝ) (y : Point) :
    loftDeck s (t,pack y) = place (roof s t y) := by
  unfold loftDeck height
  simp only [symbol, Function.comp_apply, unpack_pack]
  rfl

lemma roof_μ (s : Sense) (t : ℝ) (y : Point) :
    space (roof s t y).ζ = y.2 :=
  space_rootCov ..

lemma roof_proj (s : Sense) (t : ℝ) (y : Point) :
    projectL (place (roof s t y)) = (t, pack y) :=
  Prod.ext rfl (Prod.ext rfl (roof_μ s t y))

lemma roof_alive (s : Sense) (t : ℝ) (y : Point) : (roof s t y).lives :=
  present_on _

lemma roof_valid (s : Sense) (t : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    (roof s t y).valid :=
  fun e => hy ((roof_μ ..).symm.trans (congrArg space e))

structure World [Period] (s : Sense) : Prop extends Palette where
  regular : Regular (paint s)
  delicate : Delicate s

end

lemma world [DispersionAPI] [Request] [Design] [Scene] [Stage] [Studio] (s : Sense) :
    Ev (World s) := by
  filter_upwards [Studio.loom, paint_reg s, delicate s] with _ c r d
  exact ⟨c,r,d⟩

lemma lit_root {g : Mat 4 4} (h : Dispersion g) (s : Sense) {ξ : V 3} (hx : ξ ≠ 0) :
    Lit s (rootCov g s ξ) := by
  rw [Lit, space_rootCov, rootCov, vecT_zero, neg_neg, ← mul_assoc, ← sq, val_sq, one_mul]
  exact (h.root_close s ξ).trans_lt (by linarith only [rad_pos_iff.mpr hx])

namespace World

variable [StagePt] [Period] {s : Sense} (w : World s)
include w

lemma roof_lit (t : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    Lit s (roof s t y).ζ :=
  lit_root (w.dispersion_both _) s hy

lemma roof_shell (t : ℝ) (y : Point) : paint s (roof s t y) = 0 := by
  rw [w.eqn _ (.inl (roof_alive ..))]
  exact ((w.dispersion_both _).zero ..).mpr (by rw [roof_μ]; rfl)

lemma height_cd {z : Loft} (hz : z.2 ∈ valid) : ContDiffAt ℝ 2 (height s) z :=
  w.good.cd_symbol_at s contDiffAt_fst contDiffAt_snd hz

variable [DispersionAPI]

lemma slope_roof (t : ℝ) {y : Point} (hy : y.2 ≠ 0) (v : Deck) :
    (-s.val) * slope (paint s) (roof s t y) v =
      stamp v + fderiv ℝ (height s) (t, pack y) (projectL v) := by
  let x := roof s t y
  have hx := roof_valid s t hy
  rw [w.slope_eq hx (.inl (roof_alive ..)) (w.regular _ hx)]
  have hh : HasFDerivAt (height s) (fderiv ℝ (height s) (t, pack y))
      (projectL (place x)) := by
    rw [roof_proj]
    exact ((w.height_cd (pack_valid hy)).differentiableAt (by decide)).hasFDerivAt
  have hd := stamp.hasFDerivAt.add (hh.comp (place x) projectL.hasFDerivAt)
  have he := (w.whole_reg s x hx).has.const_smul (-s.val)
  have eq : (fun z => (-s.val) • look x.side (whole s) z)
      =ᶠ[𝓝 (place x)] (fun z => stamp z + height s (projectL z)) := by
    have ev : ∀ᶠ z in 𝓝 (place x), Lit s z.2 :=
      continuousAt_snd.eventually (lit_nhds (w.roof_lit t hy))
    filter_upwards [ev] with z hz
    let g := bothMetric (readSpot x.side z).p
    change (-s.val) * dPi g s z.2 = z.2 0 + s.val * hroot g s (space z.2)
    rw [hz.eqn]
    rarith [val_sq s * z.2 0]
  exact DFunLike.congr_fun (he.unique (hd.congr_of_eventuallyEq eq)) v

lemma drive_proj (t : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    projectL (drive s (roof s t y)) = (1, field bothMetric s t (pack y)) := by
  let x := roof s t y
  let p := pack y
  let f := symbol bothMetric s t
  let v := vert (paint s) x
  let h := horiz (paint s) x
  have D (a : Deck) (b : Space) (e : projectL a = (0,b)) :
      (-s.val) * slope (paint s) x a = stamp a + fderiv ℝ f p b := by
    have hm := ((w.height_cd (z := (t,p)) (pack_valid hy)).differentiableAt (by decide))
    have h' := hm.hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk (hasFDerivAt_id p))
    rw [w.slope_roof t hy, e]
    exact congrArg (_ + ·) (DFunLike.congr_fun h'.fderiv.symm b)
  have em (i : Fin 3) : space (Pi.single i.succ 1) = (Pi.single i 1 : V 3) :=
    funext fun j => by simp [space, Pi.single_apply]
  have et (i : Fin 3) : (Pi.single i.succ 1 : V 4) 0 = 0 :=
    Pi.single_eq_of_ne i.succ_ne_zero.symm _
  have t0 : (-s.val) * v 0 = 1 := by
    have d := D (0, Pi.single 0 1) 0 (Prod.ext rfl (Prod.ext rfl (funext fun i =>
      Pi.single_eq_of_ne i.succ_ne_zero (1:ℝ))))
    exact d.trans (by rw [map_zero, add_zero]; rfl)
  have tv : (-s.val) • space v = gradP f p := by
    funext i
    refine (D (0, Pi.single i.succ 1) (0, Pi.single i 1)
      (Prod.ext rfl (Prod.ext rfl (em i)))).trans ?_
    rw [show stamp _ = 0 from et i, zero_add]; rfl
  have th : (-s.val) • space h = gradQ f p := by
    funext i
    refine (D (move x (Pi.single i.succ 1) 0) (frame p.1 (Pi.single i 1),0)
      (Prod.ext (et i) (Prod.ext (congrArg (frame p.1) (em i)) rfl))).trans ?_
    rw [show stamp _ = 0 from rfl, zero_add]; rfl
  refine Prod.ext t0 (Prod.ext ?_ ?_)
  · change (-s.val) • frame p.1 (space v) = frame p.1 (gradP f p)
    rw [← tv, frame_smul]
  · change (-s.val) • (space (swirl v x.ζ) - space h) =
      (2:ℝ) • cross3 (gradP f p) p.2 - gradQ f p
    rw [smul_sub, swirl, space_vecT, roof_μ, smul_comm (-s.val) (2:ℝ), ← smul_cross3, tv, th]
    rfl

lemma drive_merge (t : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    drive s (roof s t y) = mergeL ((1,field bothMetric s t (pack y)),
      -(fderiv ℝ (height s) (t,pack y) (1,field bothMetric s t (pack y)))) := by
  have e := w.slope_roof t hy (drive s (roof s t y))
  have h (x : Spot) : slope (paint s) x (drive s x) = 0 := by
    rw [drive, map_smul, ← act, act_self, smul_zero]
  rw [h, mul_zero] at e
  rw [← w.drive_proj t hy, ← eq_neg_of_add_eq_zero_left e.symm, merge_proj]

variable [FlowTheory]

lemma roof_deriv (a t : ℝ) {y : Point} (hy : y.2 ≠ 0) :
    HasDerivAt (fun u => place (roof s u (flight s a u y)))
      (drive s (roof s t (flight s a t y))) t := by
  let p := pack (flight s a t y)
  have hp : p.2 ≠ 0 := w.good.flow_ne s a t hy
  have hd : HasDerivAt (fun u => (u, pack (flight s a u y)))
      (1, field bothMetric s t p) t :=
    (hasDerivAt_id t).prodMk (w.good.flow_deriv s a t hy)
  rw [w.drive_merge t hp]
  have hh := (w.height_cd (z := (t,p)) (pack_valid hp)).differentiableAt (by decide)
  simp_rw [← loft_pack]
  exact mergeL.hasFDerivAt.comp_hasDerivAt t
    (hd.prodMk (hh.hasFDerivAt.comp_hasDerivAt t hd).neg)

end World

/-- Not depending on the auxiliary side. -/
def Clear {α : Type} (f : Panel α) : Prop := ∀ x : Spot, ∀ u, f (x.along u) = f x

lemma Clear.read {α : Type} {f : Panel α} (hf : Clear f) (x : Spot) (u : Bool) :
    look u f (place x) = f x := by
  convert hf x u using 1
  exact look_place (x.along u) f

lemma H_eq_slope [StagePt] (s : Sense) (f : Panel E) (x : Spot) :
    H s f x = slope f x (drive s x) := by
  rw [drive, map_smul]; rfl

lemma World.transport [StagePt] [Period] [DispersionAPI] [FlowTheory]
    {s : Sense} (w : World s) {f : Panel E} (hc : Clear f)
    (a t : ℝ) {y : Point} (hy : y.2 ≠ 0)
    (hf : C1 f (roof s t (flight s a t y))) :
    HasDerivAt (fun u => f (roof s u (flight s a u y)))
      (H s f (roof s t (flight s a t y))) t := by
  rw [H_eq_slope]
  exact (hf.has.comp_hasDerivAt t (w.roof_deriv a t hy)).congr_of_eventuallyEq
    (.of_forall fun _ => (hc.read _ _).symm)

/-!
## Incidence and stripes

Some consequences of radial division, using also the empty stripe geometry
and ordinary strict convexity of the cone. See ADS on edge patches.
-/

/-- Strict convexity of the null cone, in quantitative form. -/
def Sharp (g : Mat 4 4) (s : Sense) : Prop :=
  ∀ y : V 3, rad y = 1 → ∀ ξ : V 3, ξ ≠ 0 →
    rad (s.val • dir ξ - y) ^ 2 / 10 ≤
      hroot g s (s.val • y) - y ⬝ᵥ space (rootRay g s ξ)

namespace Sharp

def penalty (p q : V 3) (v w ζ : V 4) :=
  ζ ⬝ᵥ v + ζ ⬝ᵥ w - (space ζ ⬝ᵥ p + space ζ ⬝ᵥ q)

def condition (s : Sense) (p q : V 3) (g : Mat 4 4) (ζ : V 4) : Prop :=
  s.val * (rootVec g s p) 0 / 5 * rad (space ζ) ^ 2 ≤
    ζ ⬝ᵥ (g⁻¹ *ᵥ ζ) + penalty p q (rootVec g s p) (rootVec g s q) ζ ^ 2

lemma scale {s : Sense} {p q : V 3} {g : Mat 4 4}
    (h : ∀ ζ, rad ζ = 1 → condition s p q g ζ) (ζ) :
    condition s p q g ζ := by
  by_cases e : ζ = 0
  · simp [condition, penalty, e, show space (0 : V 4) = 0 from rfl, rad_zero]
  have hd := mul_le_mul_of_nonneg_left (h _ (rad_dir e)) (sq_nonneg (rad ζ))
  rw [← rad_smul_dir ζ, condition, space_smul, rad_smul,
    abs_of_nonneg (rad_nonneg _), mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [penalty, space_smul, smul_dotProduct, smul_eq_mul,
    ← mul_add, ← mul_sub]
  unfold penalty at hd
  rarith [hd]

private lemma cont_le {X : Type} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (a : ContinuousAt f x) (b : ContinuousAt g x) (h : f x < g x) :
    ∀ᶠ y in 𝓝 x, f y ≤ g y :=
  ((b.sub a).eventually (lt_mem_nhds (sub_pos.mpr h))).mono fun _ k => (sub_pos.mp k).le

lemma neighborhood (s : Sense) :
    ∀ᶠ g in 𝓝 ESU.eta, ∀ p q, rad p = 1 → rad q = 1 → ∀ ζ, condition s p q g ζ := by
  have hc := ((isCompact_rad_eq (n := 3) 1).prod (isCompact_rad_eq (n := 3) 1)).prod
    (isCompact_rad_eq (n := 4) 1)
  refine (hc.eventually_forall_of_forall_eventually
    (P := fun g z => condition s z.1.1 z.1.2 g z.2) ?_).mono ?_
  swap
  · intro g h p q hp hq
    exact scale fun ζ hz => h ((p,q),ζ) ⟨⟨hp,hq⟩,hz⟩
  · rintro ⟨⟨p,q⟩,ζ⟩ ⟨⟨hp,hq⟩,hz⟩
    change rad p = 1 at hp
    change rad q = 1 at hq
    let z := (ESU.eta,(p,q),ζ)
    have a : ContinuousAt (fun y => rootVec y.1 s y.2.1.1) z :=
      (RootOpen.cd_rootVec (k := 0) (x := z) (A := Prod.fst) eta_reg.base s
         contDiffAt_fst contDiffAt_snd.fst.fst
        (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one hp.symm))).continuousAt
    have b : ContinuousAt (fun y => rootVec y.1 s y.2.1.2) z :=
      (RootOpen.cd_rootVec (k := 0) (x := z) (A := Prod.fst) eta_reg.base s
         contDiffAt_fst contDiffAt_snd.fst.snd
        (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one hq.symm))).continuousAt
    have i : ContinuousAt (fun y => y.1⁻¹) z :=
      ((show ContDiffAt ℝ 0 Prod.fst z from contDiffAt_fst).matrix_inv eta_reg.det_ne).continuousAt
    have u : ContinuousAt (fun y => space y.2.2) z := by unfold space; fun_prop
    unfold condition penalty
    simp only [rad_sq]
    refine cont_le (x := z) ?_ ?_ ?_
    · apply ContinuousAt.mul
      · exact ((continuousAt_const.mul (continuousAt_pi.mp a 0)).div_const _)
      · fun_prop
    · fun_prop
    · dsimp only [z]
      change rad ζ = 1 at hz
      have ht := rad_eq_one.mp hz
      rw [← vecT_space ζ, dot_vecT, space_vecT, vecT_zero, ← rad_sq] at ht
      rw [rootVec_eta, rootVec_eta, hp, hq, mul_one, vecT_zero, ← vecT_space ζ, eta_inv,
        eta_vecT]
      simp only [dot_vecT, space_vecT, vecT_zero, ← rad_sq]
      rarith [ht, sq_nonneg (ζ 0), val_sq s * (ζ 0)^2, val_sq s * rad (space ζ)^2]

lemma eventually (s : Sense) : ∀ᶠ g in 𝓝 ESU.eta, RootReg g → Sharp g s := by
  filter_upwards [neighborhood s] with g hg
  intro h y hy ξ hx
  let p := dir ξ
  let q := s.val • y
  have hp : rad p = 1 := rad_dir hx
  have hp' : p ≠ 0 := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have hq : rad q = 1 := by rw [rad_smul, Sense.abs_val, hy, one_mul]
  have er : rootRay g s ξ = rootRay g s p := by
    nth_rw 1 [← rad_smul_dir ξ]
    exact rootRay_smul g s (rad_pos_iff.mpr hx) _
  let a := rootCov g s p
  let b := rootCov g s q
  have sym : a ⬝ᵥ rootVec g s q = b ⬝ᵥ rootVec g s p :=
    swap_pair h.inv_symm _ _
  have h' := hg p q hp hq (a - b)
  rw [condition, penalty, space_sub, space_rootCov, space_rootCov, mulVec_sub] at h'
  change _ ≤ (a-b) ⬝ᵥ (rootVec g s p - rootVec g s q) + _ at h'
  have ap : a ⬝ᵥ rootVec g s p = 0 := h.null ..
  have bq : b ⬝ᵥ rootVec g s q = 0 := h.null ..
  simp only [dotProduct_sub, sub_dotProduct, ap, bq, sym,
    rad_eq_one.mp hp, rad_eq_one.mp hq, dotProduct_comm q p] at h'
  have e : b ⬝ᵥ rootVec g s p =
      -(s.val * rootVec g s p 0) * (hroot g s q - y ⬝ᵥ space (rootRay g s p)) := by
    unfold b
    conv_lhs => rhs; rw [← smul_inv_smul₀ (h.base.time_ne s hp') (rootVec g s p)]
    rw [← rootRay_eq, dotProduct_smul, smul_eq_mul, rootCov,
      WGeo.Ray.dot_vecT, h.base.time_rootRay s hp']
    unfold q
    rw [smul_dotProduct, smul_eq_mul]; rarith
  have e' : s.val • dir ξ - y = s.val • (p-q) := by
    unfold p q
    rw [smul_sub, smul_smul, ← sq, val_sq, one_smul]
  rw [e] at h'
  rw [e', rad_smul, Sense.abs_val, one_mul, er]
  apply le_of_mul_le_mul_left _ (h.base.time_mul_pos s hp')
  change _ ≤ _ * (hroot g s q - _)
  rarith [h']

end Sharp

open Real

lemma rad_four (v : V 4) : rad v ≤ 2 * ‖v‖ :=
  (rad_le v).trans (mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (norm_nonneg _))

lemma beta_small (p : ESU) {n : V 3} (hn : rad n = 1) :
    rad (beta p n) ≤ 8 * width p := by
  have h : rad (vecT (-1) n) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [rad_sq, dot_vecT, space_vecT, vecT_zero, ← rad_sq, hn]; norm_num
  have e : ‖beta p n‖ ≤ 4 * width p := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (width_nonneg p))).mpr
    intro i
    refine (abs_dotProduct_le _ (boost p i)).trans ?_
    have hb := mul_le_mul_of_nonneg_right h (rad_nonneg (boost p i))
    rarith [hb, rad_four (boost p i), boost_le p i]
  rarith [e, rad_three (beta p n)]

lemma corner_formula (p : ESU) (n : V 3) :
    corner p n = cos p.1 * ESU.z p + sin p.1 * (n ⬝ᵥ x p) := by
  rw [corner, foot, polar, mulQ_re, imQ_packQ, reQ_packQ,
    cos_neg, sin_neg, smul_dotProduct, smul_eq_mul, neg_mul, sub_neg_eq_add]
  rfl

lemma dir_dot {k : ℕ} (v : V k) : dir v ⬝ᵥ v = rad v := by
  by_cases h : v = 0
  · rw [h, dotProduct_zero, rad_zero]
  rw [dir, smul_dotProduct, smul_eq_mul, ← rad_sq, sq, inv_mul_cancel_left₀ (rad_pos_iff.mpr h).ne']

lemma beta_nun (a : Sense) {p : ESU} (hp : 0 < axis p) :
    rad (beta p (nun a p)) = |su a p| := by
  have he : corner p (nun a p) = cu a p := by
    rw [corner_formula, nun, smul_dotProduct]
    change _ + _ * (_ • (dir (x p) ⬝ᵥ x p)) = _
    rw [dir_dot, smul_eq_mul, cu, mul_left_comm, mul_assoc]; rfl
  apply (sq_eq_sq₀ (rad_nonneg _) (abs_nonneg _)).mp
  have h := corner_eq (nun_rad a hp) p
  rw [he] at h
  rw [sq_abs]
  rarith [h, su_sq a p]

private lemma sign_sum (X Y : ℝ) : ∃ a : Sense, |X| + |Y| ≤ |X + a.val * Y| := by
  have h : (|X| + |Y|)^2 = X^2+Y^2+2*|X*Y| := by rw [abs_mul]; rarith [sq_abs X, sq_abs Y]
  rcases le_total 0 (X*Y) with hxy|hxy
  · refine ⟨.pos, le_of_sq_le_sq ?_ (abs_nonneg _)⟩
    change _ ≤ |X + 1 * Y| ^ 2
    rw [sq_abs, h, abs_of_nonneg hxy]; rarith
  · refine ⟨.neg, le_of_sq_le_sq ?_ (abs_nonneg _)⟩
    change _ ≤ |X + (-1) * Y| ^ 2
    rw [sq_abs, h, abs_of_nonpos hxy]; rarith

lemma beta_stripe {n : V 3} (hn : rad n = 1) (p : ESU) :
    ∃ a, |su a p| ≤ rad (beta p n) := by
  obtain ⟨a,h⟩ := sign_sum (cos p.1 * ESU.z p) (sin p.1 * axis p)
  have e : corner p n ^ 2 ≤ cu a p ^ 2 := by
    rw [sq_le_sq, cu, mul_assoc, corner_formula]
    refine (abs_add_le ..).trans ((add_le_add_right ?_ _).trans h)
    rw [abs_mul, abs_mul, abs_of_nonneg (axis_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (abs_dotProduct_le _ _).trans_eq (by rw [hn, one_mul]; rfl)
  refine ⟨a, le_of_sq_le_sq ?_ (rad_nonneg _)⟩
  rw [sq_abs]
  rarith [corner_eq hn p, su_sq a p, e]

def tpart (p : ESU) : V 3 := fun i => boost p i 0

lemma rad_tpart (p : ESU) : rad (tpart p) ≤ 1 := by
  have e : tpart p = cos p.1 • x p := rfl
  rw [e, rad_smul]
  exact (mul_le_of_le_one_left (rad_nonneg _) (abs_cos_le_one _)).trans (axis_le p)

lemma beta_slide [DispersionAPI] {s : Sense} {x : Spot} (h : Lit s x.ζ) :
    tone s x • beta x.p (bearing s x) = badge x + (s.val * chalk s x) • tpart x.p := by
  funext i
  rw [Pi.smul_apply, beta, ← smul_dotProduct, empty_form, Pi.add_apply, Pi.smul_apply]
  rw [WGeo.Ray.dot_vecT, tone, h.chalk]
  change _ = (x.ζ ⬝ᵥ boost x.p i) + _ * boost x.p i 0
  nth_rw 3 [← vecT_space x.ζ]
  rw [WGeo.Ray.dot_vecT]
  rarith [val_sq s * (x.ζ 0 * boost x.p i 0)]

namespace World

variable [StagePt] [Period] [DispersionAPI] {s : Sense}
variable (w : World s)
include w

lemma on_shell {x : Spot} (hx : x.valid) (hl : Lit s x.ζ) (h : paint s x = 0) :
    |chalk s x| ≤ rad (badge x) / 900 ∧
    rad (space x.ζ) * rad (beta x.p (bearing s x)) ≤ 2 * rad (badge x) ∧
    rad (badge x) ≤ 2 * (rad (space x.ζ) * rad (beta x.p (bearing s x))) := by
  have e := w.delicate x hx
  rw [h, zero_sub, abs_neg] at e
  have f := abs_rad_sub_rad_le _ _ |>.trans (show
      rad (tone s x • beta x.p (bearing s x) - badge x) ≤ |chalk s x| by
        rw [beta_slide hl, add_sub_cancel_left, rad_smul, abs_mul, Sense.abs_val, one_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (rad_tpart _))
  rw [rad_smul, tone, abs_mul, Sense.abs_val, one_mul,
    abs_of_nonneg (rad_nonneg _), abs_le] at f
  constructor
  · rarith [e, abs_nonneg (chalk s x)]
  constructor <;> rarith [f.1,f.2,e]

lemma roof_est (t : ℝ) (y : Point) (hy : y.2 ≠ 0) :
    let a := rad (badge (roof s t y))
    let b := rad y.2 * rad (beta (t,y.1) (s.val • dir y.2))
    |hroot (bothMetric (t,y.1)) s y.2 - rad y.2| ≤ a / 900 ∧ b ≤ 2 * a ∧ a ≤ 2 * b := by
  have hl := w.roof_lit t hy
  have h := w.on_shell (roof_valid s t hy) hl (w.roof_shell t y)
  rw [hl.chalk, bearing, roof_μ] at h
  have e : s.val * (-(roof s t y).ζ 0) = hroot (bothMetric (t,y.1)) s y.2 := by
    dsimp only [roof, rootCov]
    rw [vecT_zero, neg_neg, ← mul_assoc, ← sq, val_sq, one_mul]
  rw [e] at h
  exact h

lemma root_gap (p : ESU) {n : V 3} (hn : rad n = 1) :
    |hroot (bothMetric p) s (s.val • n) - 1| ≤ rad (beta p n) / 450 := by
  have h₁ : rad (s.val • n) = 1 := by rw [rad_smul, Sense.abs_val, hn, one_mul]
  obtain ⟨h,_,ha⟩ := w.roof_est p.1 (p.2,s.val • n)
    (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one h₁.symm))
  dsimp only at h ha
  rw [h₁] at h
  rw [dir_eq h₁, smul_smul, ← sq, val_sq, one_smul, h₁, one_mul] at ha
  exact h.trans (by rarith [ha])

lemma speed (p : ESU) (h : Sharp (bothMetric p) s) {ξ : V 3} (hx : ξ ≠ 0) :
    rad (space (rootRay (bothMetric p) s ξ)) ≤ 1 + width p := by
  by_cases he : space (rootRay (bothMetric p) s ξ) = 0
  · rw [he, rad_zero]; exact add_nonneg zero_le_one (width_nonneg _)
  let y := dir (space (rootRay (bothMetric p) s ξ))
  have hy : rad y = 1 := rad_dir he
  have hh := (div_nonneg (sq_nonneg _) (by norm_num)).trans (h y hy _ hx)
  unfold y at hh
  rw [dir_dot] at hh
  apply le_trans (sub_nonneg.mp hh)
  change hroot _ _ (_ • y) ≤ _
  rarith [(abs_le.mp (w.root_gap p hy)).2, beta_small p hy, width_nonneg p]

lemma sheet {p : ESU} (hp : 0 < axis p) (a : Sense) :
    |hroot (bothMetric p) s (s.val • nun a p) - 1| ≤ |su a p| := by
  refine (w.root_gap p (nun_rad a hp)).trans ?_
  rw [beta_nun a hp]; rarith [abs_nonneg (su a p)]

lemma cross {p : ESU} (hp : 0 < axis p) (a : Sense) (h : Sharp (bothMetric p) s)
    {ξ : V 3} (hx : ξ ≠ 0) :
    ‖s.val • dir ξ - nun a p‖ ^ 2 / 10 ≤
      (vecT 1 (-nun a p) ⬝ᵥ rootRay (bothMetric p) s ξ) + |su a p| := by
  rw [WGeo.Ray.dot_vecT, (w.good.reg _).base.time_rootRay s hx, neg_dotProduct]
  refine le_trans ?_ ((h _ (nun_rad a hp) _ hx).trans ?_)
  · gcongr; exact norm_le_rad _
  · rarith [(abs_le.mp (w.sheet hp a)).2]

lemma vertex_badge (t : ℝ) (y : Point) (hy : y.2 ≠ 0) (hp : Mark (t,y.1)) :
    badge (roof s t y) = 0 ∧ hroot (bothMetric (t,y.1)) s y.2 = rad y.2 := by
  obtain ⟨h,_,ha⟩ := w.roof_est t y hy
  have hb := beta_small (t,y.1) (rad_s_dir s hy)
  rw [(width_zero _).mpr hp, mul_zero] at hb
  rw [le_antisymm hb (rad_nonneg _), mul_zero, mul_zero] at ha
  have hz := le_antisymm ha (rad_nonneg _)
  rw [hz, zero_div] at h
  exact ⟨rad_eq_zero.mp hz, sub_eq_zero.mp (abs_nonpos_iff.mp h)⟩

lemma stripe (p : ESU) (ξ : V 3) :
    ∃ a : Sense, |su a p| * rad ξ ≤
      100 * ‖boosts p (rootCov (bothMetric p) s ξ)‖ := by
  by_cases hx : ξ = 0
  · exact ⟨s, by rw [hx, rad_zero, mul_zero]; positivity⟩
  obtain ⟨a,h⟩ := beta_stripe (rad_s_dir s hx) p
  refine ⟨a, ?_⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left h (rad_nonneg _)).trans
    ((w.roof_est p.1 (p.2,ξ) hx).2.1.trans ?_)
  change 2 * rad (boosts p (rootCov (bothMetric p) s ξ)) ≤ _
  generalize boosts p _ = v
  rarith [rad_three v, norm_nonneg v]

end World

section
variable [StagePt]

def Focused (s : Sense) (t : ℝ) (y : Point) : Prop := badge (roof s t y) = 0

def Preserves (s : Sense) : Prop :=
  ∀ a t y, y.2 ≠ 0 → Focused s a y → Focused s t (flight s a t y)

lemma World.focus [Period] [DispersionAPI]
    {s : Sense} (w : World s) (t : ℝ) (y : Point) (hy : y.2 ≠ 0)
    (h : Focused s t y) :
    ∃ n : S2, s.val • dir y.2 = n.1 ∧ (y.1 = S3.polar t n ∨ y.1 = -S3.polar t n) := by
  have hb := (w.roof_est t y hy).2.1
  rw [h, rad_zero, mul_zero] at hb
  refine ⟨⟨_,rad_eq_one.mp (rad_s_dir s hy)⟩, rfl, polar_of_beta (p := (t,y.1)) ?_⟩
  exact rad_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hb (rad_pos_iff.mpr hy)) (rad_nonneg _))

end

section
open WGeo
variable [Request] [Design] [Scene] [Stage] [Studio]

lemma shape [Pace] [Yard] [YardOptics] [Soft.Geo.Match]
    [DispersionAPI] [FlowTheory] (pres : ∀ s, Ev (Preserves s)) :
    RayShape where
  align := by
    have hs : Ev (∀ s p, RootReg (bothMetric p) → Sharp (bothMetric p) s) := by
      refine eventually_all.mpr fun s => ev_forall.mpr fun p => ?_
      simp_rw [← metric_present]
      exact (Studio.near _ _).ev (Sharp.eventually s)
    filter_upwards [hs, eventually_all.mpr world, eventually_all.mpr pres,
      YardOptics.circ.returns, both_eq_dome] with _ hs w pres hr hg
    rw [← hg] at hr
    refine ⟨?_, ?_, fun p s _ h => (w s).speed p (hs s p ((w s).good.reg p)) h,
      ?_, fun _ hp a s => (w s).sheet hp a,
      fun p hp a s _ h => (w s).cross hp a (hs s p ((w s).good.reg p)) h,
      fun p s => (w s).stripe p⟩
    · rintro ⟨t,q⟩ ⟨hp,hq⟩ ht
      obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hp
      change Yard.time k = t at hk
      subst t
      exact hr.vertex ht q hq
    · intro p hp s ξ
      by_cases hx : ξ = 0
      · rw [hx,hroot_zero,rad_zero]
      exact ((w s).vertex_badge p.1 (p.2,ξ) hx hp).2
    · intro p hp s ξ hx t
      exact (w s).focus t _ ((w s).good.flow_ne s p.1 t hx)
        (pres s p.1 t _ hx ((w s).vertex_badge p.1 _ hx hp).1)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays
