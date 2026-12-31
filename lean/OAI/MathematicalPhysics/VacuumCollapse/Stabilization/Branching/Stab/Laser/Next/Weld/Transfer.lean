module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld.Weld
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBConvert
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Transport
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld

open scoped Names

open_stabilization_methods

/-!
# Welding the exterior continuations: switching and asymptotics

We transport WKB certificates from shrinking (west) to expanding (east)
decks along an overlap. Theorems packaged in `Next.Weld.API`; see
`Next.Weld` for setup and specification. This file focuses on

* switch geometry (compact mod time periodicity in the background) and jet bounds,
* `turn`, the change of WKB dependent variable,
* columns and leading asymptotics under this change,
* the discrepancy between evaluated field and actual trace,
  including for tiny increments encoding variations,
* covariance of the residuals used in the certificates,
* assembling the API.

A few conventions: proofs often use `lap`, the overlap in west
coordinates. Transformation estimates use smooth bounds directly
on finite-dimensional input tuples, e.g. for the change of field
variable (`chart`) and of amplitude (`modulate`), or the multipliers
(`factor`, `matrix`) acting on residuals. The arguments to `modulate`
are east spatial location, slow field,
inverse frequency, amplitude. In estimates on two representatives
the increment runs from unprimed to primed; the small parameter for
this difference is `δ`. Sides of joints: unconditionally we have
matching blanks, and we want to match actual stamps (with residuals)
used to certify representatives.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open scoped SmoothBranching.Ultra.Grow

open SmoothBranching.World

variable {w e : Deck} {m j : ℕ}

theorem into_pull {A : Set Sp} {y} (hy : y ∈ A) (hb : OnBelt (radF (sp y))) :
    switchF y ∈ pullZone A :=
  ⟨by simpa only [mem_ofPred_eq, rad_switchF hb],
    by simpa only [mem_preimage, switchI_switchF hb]⟩

theorem switch_jump (d : Deck) (x) : switchF (x + d.jump) + d.jump = switchF x := by
  rw [switchF_add (sp_tx ..), sub_add_cancel]

def flipPad (z : Pad) : Pad := (switchI z.1, z.2)

def flipPadF (z : Pad) : Pad := (switchF z.1, z.2)

theorem flipPad_flipPadF {z : Pad} (hb : OnBelt (radF (sp z.1))) :
    flipPad (flipPadF z) = z := Prod.ext (switchI_switchF hb) rfl

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem belt {y} (hy : y ∈ e.collar) : OnBelt (radF (sp y)) :=
  Ioo_subset_Ioo (by norm_num) (by norm_num) (H.radius _ hy)

theorem swap {y} (hy : y ∈ e.collar) : switchF y ∈ lap e := into_pull hy (H.belt hy)

theorem sub : lap e ⊆ w.active := fun _ hx =>
  switchF_switchI hx.1 ▸ H.goes hx.2

theorem open_lap : IsOpen (lap e) :=
  let ⟨_, _, he⟩ := H.east
  (isOpen_Ioo.preimage (continuous_rad.comp (txCLE 3).symm.continuous.snd)).inter
    (he.open_collar.preimage continuous_switchI)

theorem folds : Deck.Folds (closure (lap e)) w.jump := by
  obtain ⟨_, _, he⟩ := H.east
  have hp (x) : x + w.jump ∈ lap e ↔ x ∈ lap e := by
    simp only [lap, pullZone, mem_inter_iff, mem_ofPred_eq, mem_preimage, Deck.sp_jump]
    rw [← he.jump_collar (switchI (x + w.jump)),
      show e.jump = w.jump by unfold Deck.jump; rw [H.period],
      switchI_add (sp_tx ..), sub_add_cancel]
  obtain ⟨_, _, hw, _⟩ := H.west
  refine hw.folds (closure_mono H.sub) isClosed_closure fun x => ?_
  let k := Homeomorph.addRight w.jump
  change x ∈ k ⁻¹' closure _ ↔ _
  rw [k.preimage_closure, show k ⁻¹' lap e = _ from Set.ext hp]

theorem j_le : j ≤ m := by have := H.levels; omega

end Crossing

/-! ## Pushing bounds eastward

Switch has uniform control of derivatives, but not of values:
we use centered jet bounds. -/

section
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {x : Hy D}

private theorem centered : AtCost n 1 (fun y => y - x) x := by
  refine (JetAt.comp_add_left (-x) (JetAt.id ?_)).congr ?_
  · simp only [neg_add_cancel]; exact .const _
  · exact .of_forall (Eventually.of_forall fun _ => by dsimp; rw [sub_eq_add_neg, add_comm])

namespace Crossing

variable (H : Crossing w e m j)
include H

private theorem switch_cost {x : Hy Sp} (hx : Ev (x ∈ e.collar)) :
    AtCost n 1 (fun y => switchF y - switchF x) x := by
  obtain ⟨_, _, he⟩ := H.east
  have per : Function.Periodic (fun y => switchF y + y) e.jump := fun y => by
    dsimp
    rw [add_comm y, ← add_assoc, add_comm e.jump y, switch_jump]
  have hb := he.folds_active.bound per
    (fun _ _ => ((contDiff_switchF.of_le (show (n : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top (α := ℕ∞))).add
      contDiff_id).contDiffAt) x (hx.mono fun h => subset_closure h.1)
  refine ((hb.sub (JetAt.const hb.val)).sub centered).congr
    (.of_forall (Eventually.of_forall fun y => ?_))
  dsimp
  abel

private theorem flip_cost {z : Hy Pad} (hz : Ev (z.1 ∈ e.collar)) :
    AtCost n 1 (fun y => flipPadF y - flipPadF z) z :=
  ((H.switch_cost hz).comp_centered (f := Prod.fst) (centered (x := z)).fst (.const _)).prodMk
    (centered (x := z)).snd

variable {a : Hy ℝ} {A : Set Sp}

theorem push_on (hs : A ⊆ e.collar) {f : Hy (Sp → E)}
    (hb : JB (pullZone A) n a (f ∘ switchI)) : JB A n a f := by
  intro x hx
  refine ((hb (switchF x) (hx.mono fun h => into_pull h (H.belt (hs h)))).comp_centered
    (H.switch_cost (hx.mono fun h => hs h)) (.const _)).congr ?_
  filter_upwards [hx] with _ hx
  filter_upwards [eventually_beltF (H.belt (hs hx))] with y hy
  simp only [Function.comp_apply, switchI_switchF hy]

theorem push {f : Hy (Sp → E)} (hb : JB (lap e) n a (f ∘ switchI)) :
    JB e.collar n a f :=
  H.push_on Subset.rfl hb

theorem push_pad {f : Hy (Pad → E)} (hb : JB (padded (lap e)) n a (f ∘ flipPad)) :
    JB (padded e.collar) n a f := by
  intro z hz
  refine ((hb (flipPadF z) (hz.mono fun h => H.swap h)).comp_centered
    (H.flip_cost hz) (.const _)).congr ?_
  filter_upwards [hz] with _ hz
  filter_upwards [continuousAt_fst.eventually (eventually_beltF (H.belt hz))] with y hy
  simp only [Function.comp_apply, flipPad_flipPadF hy]

end Crossing
end

theorem finite_order (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (α := ℕ∞)

/-! ## Turning and matching -/

abbrev G := Ten ℝ
abbrev Input := V 3 × G

/-- The change of field variable is regular at this input. -/
def Clear (p : Input) := Portal (tx 0 p.1) p.2

def feed (u : TenField) (x : Sp) : Input := (sp (switchI x), u x)

private theorem wire_cd :
    ContDiff ℝ ∞ (fun p : Input => (tx 0 p.1, p.2)) :=
  ((txCLE 3).contDiff.comp (contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd

theorem Clear.cd {p} (h : Clear p) : ContDiffAt ℝ ∞ chart p :=
  by
    have hh := (Portal.pass_cd h).comp p wire_cd.contDiffAt
    exact hh

theorem Clear.nhd {p} (h : Clear p) : ∀ᶠ q in 𝓝 p, Clear q :=
  wire_cd.continuous.continuousAt.eventually (Portal.eventually h)

theorem clear_feed (u : TenField) (x : Sp) :
    Clear (feed u x) ↔ Portal (switchI x) (u x) := by
  have e := switchMat_congr (sp_tx 0 (sp (switchI x)))
  constructor <;> rintro ⟨g, s⟩ <;> exact ⟨g, by simpa only [feed, e] using s⟩

theorem chart_feed (u : State) (x) (hx : OnBelt (rad (sp x))) :
    chart (feed u.uncurry x) = (across u).uncurry (switchI x) := by
  rw [uncurry_apply, across, tx_sp, switchF_switchI hx,
    ← pass_congr (sp_tx 0 (sp (switchI x)))]
  rfl

theorem dchart_feed (u v : State) (x) (hx : OnBelt (rad (sp x)))
    (h : Clear (feed u.uncurry x)) :
    fderiv ℝ chart (feed u.uncurry x) (0, v.uncurry x) =
      (dAcross u v).uncurry (switchI x) := by
  simp only [uncurry_apply, dAcross, tx_sp, switchF_switchI hx,
    ← pass_congr (sp_tx 0 (sp (switchI x)))]
  exact congrArg (fun L => L (v.uncurry x)) (h.cd.differentiableAt (by decide)
    |>.hasFDerivAt.comp (u.uncurry x) (f := fun q => (sp (switchI x), q))
      ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))
    |>.fderiv.symm)

/-- Inputs to transform the amplitude. -/
abbrev Full := Input × ℝ × G
def feeds (K : ℝ) (r : Rep) (z : Pad) : Full :=
  (feed r.g z.1, K⁻¹, r.amp z)

def modulate (p : Full) := stepDiff chart p.1 p.2.1 (0, p.2.2)

theorem Clear.cd_full {p} (h : Clear p) : ContDiffAt ℝ ∞ modulate (p, 0, 0) :=
  cd_stepDiff contDiffAt_fst contDiffAt_snd.fst
    (contDiffAt_const.prodMk contDiffAt_snd.snd) h.cd (by simpa using h.cd)

/-- Chart inputs from evaluating with amplitude. -/
def beat (p : Full) : Input := (p.1.1, p.1.2 + p.2.1 • p.2.2)

theorem cd_beat : ContDiff ℝ ∞ beat :=
  contDiff_fst.fst.prodMk (contDiff_fst.snd.add (contDiff_snd.fst.smul contDiff_snd.snd))

theorem beat_zero (p : Input) : beat (p, 0, 0) = p := by simp [beat]

theorem modulates (p : Full) :
    chart p.1 + p.2.1 • modulate p = chart (beat p) := by
  rcases p with ⟨⟨x, q⟩, t, a⟩
  by_cases ht : t = 0
  · simp [ht, beat]
  simp [modulate, stepDiff, ht, beat, smul_inv_smul₀]

theorem turn_eval (r : Rep) (K : ℝ) :
    (turn K r).eval K = chart ∘ feed (r.eval K) :=
  funext fun x => modulates (feeds K r (angle r.φ K⁻¹ x))

theorem turn_zero {r : Rep} {K : ℝ} {z} (h : r.amp z = 0) : (turn K r).amp z = 0 := by
  show stepDiff _ _ _ _ = _
  rw [h]
  exact stepDiff_self ..

theorem turn_shape {r : Rep} {b : Beam} {A : Set Sp} (K : ℝ)
    (h : Next.Shape b A r.amp) : Next.Shape b A (turn K r).amp where
  periodic x hx t := congrArg (fun a => modulate ⟨feed r.g x, K⁻¹, a⟩) (h.periodic x hx t)
  support x hx hw t := turn_zero (h.support x hx hw t)

/-- Representatives matching across the overlap. -/
structure Match (e : Deck) (K : ℝ) (r s : Rep) : Prop where
  g : EqOn (turn K r).g (s.g ∘ switchI) (lap e)
  amp : EqOn (turn K r).amp (s.amp ∘ flipPad) (padded (lap e))
  φ : EqOn r.φ (s.φ ∘ switchI) (lap e)

theorem warp_match {K : ℝ} {r : Rep} : Match e K r (warp K r) where
  g _ hx := congrArg (turn K r).g (switchF_switchI hx.1).symm
  amp _ hx := congrArg (turn K r).amp (Prod.ext (switchF_switchI hx.1).symm rfl)
  φ _ hx := congrArg r.φ (switchF_switchI hx.1).symm

theorem Match.eval {r s : Rep} {K : ℝ} (h : Match e K r s) :
    EqOn (chart ∘ feed (r.eval K)) (s.eval K ∘ switchI) (lap e) := by
  rw [← turn_eval]
  intro x hx
  show (turn K r).g x + K⁻¹ • (turn K r).amp (angle r.φ K⁻¹ x) = _
  have hz : angle r.φ K⁻¹ x ∈ padded (lap e) := hx
  rw [h.g hx, h.amp hz, angle, h.φ hx]
  rfl

namespace Crossing
open SmoothBranching.Ultra.Extensions

variable (H : Crossing w e m j)
include H

theorem match_blank {K : ℝ} : Match e K w.blank.1 e.blank.1 where
  g x hx := (chart_feed w.u x hx.1).trans (H.reference hx.2).symm
  amp z _ := turn_zero (r := w.blank.1) (z := z) (K := K) rfl
  φ x hx := by
    show w.beam.φ x = e.beam.φ (switchI x)
    rw [H.phase hx.2, Function.comp_apply, switchF_switchI hx.1]

theorem rested {r : Rep} (h : w.Rested w.active r) (K : ℝ) :
    e.Rested e.collar (warp K r) := by
  refine ⟨fun x hx => ?_, fun z hz =>
    turn_zero (r := r) (K := K) (z := flipPadF z) (h.2.1 (H.goes hz)), fun x hx => ?_⟩
  · show chart (sp (switchI (switchF x)), r.g (switchF x)) = _
    rw [h.1 (H.goes hx), H.reference hx]
    exact (chart_feed w.u _ (H.swap hx).1).trans (by rw [switchI_switchF (H.belt hx)])
  · rw [H.phase hx]; exact h.2.2 (H.goes hx)

theorem shape {r s : Rep} {K : ℝ} (h : Next.Shape w.beam w.active r.amp)
    (M : Match e K r s) : Next.Shape e.beam e.collar s.amp := by
  refine Shape.congr (u := (turn K r).amp ∘ flipPadF)
    ⟨fun x hx => (turn_shape K h).periodic (switchF x) (H.goes hx), fun x hx => ?_⟩ ?_
  · rw [H.width hx]
    exact (turn_shape K h).support (switchF x) (H.goes hx)
  · intro z hz
    rw [Function.comp_apply, M.amp (show flipPadF z ∈ padded (lap e) from H.swap hz),
      Function.comp_apply, flipPad_flipPadF (H.belt hz)]

theorem echo {r : Rep} (h : Rep.Periodic w.active w.P r) (K : ℝ) :
    Rep.Periodic e.collar e.P (warp K r) := by
  obtain ⟨_, _, he⟩ := H.east
  have gs (x) (hx : x ∈ e.collar) :
      feed r.g (switchF (x + e.jump)) = feed r.g (switchF x) := by
    have hz := h.g _ (H.goes ((he.jump_collar x).mpr hx))
    rw [← H.period, switch_jump] at hz
    simp only [feed, hz, sp_switchI, sp_switchF, Deck.sp_jump]
  constructor
  · exact fun x hx => congrArg chart (gs x hx)
  · rintro ⟨x, t⟩ hx
    have hz := h.amp (switchF (x + e.jump), t) (H.goes ((he.jump_collar x).mpr hx))
    rw [← H.period, Prod.mk_add_mk, switch_jump, add_zero] at hz
    rw [Prod.mk_add_mk, add_zero]
    show modulate (feeds K r (switchF (x + e.jump), t)) = modulate (feeds K r (switchF x, t))
    simp only [feeds, hz, gs x hx]
  · intro x hx
    have hz := h.φ _ (H.goes ((he.jump_collar x).mpr hx))
    rw [← H.period, switch_jump] at hz
    exact hz.symm

/-! ## Reference regime

Inputs from the reference and from representatives close in jets
all approach the same ordinary input, which is clear for chart
change (`Crossing.appears`, `Light.see`, `Light.full`). -/

theorem clear {x} (hx : x ∈ closure (lap e)) : Clear (feed w.u.uncurry x) := by
  obtain ⟨_, _, hw, _⟩ := H.west
  refine (clear_feed _ _).mpr ⟨hw.good (closure_mono H.sub hx), ?_⟩
  have eq : switchF (switchI x) = x :=
    closure_minimal (s := lap e) (fun _ hy => switchF_switchI hy.1)
      (isClosed_eq (continuous_switchF.comp continuous_switchI) continuous_id) hx
  simpa only [switched, eq] using H.sliced _
    ((show MapsTo switchI (lap e) e.collar from fun _ h => h.2).closure continuous_switchI hx)

theorem nonpos : w.rate ≤ 0 := by rw [H.shrinking]; norm_num

theorem blank_cost : RepCost w.active m 1 w.blank.1 := by
  obtain ⟨q, _, hw, hq⟩ := H.west
  have h : m < q := by unfold W at hq; omega
  exact ⟨(hw.folds_active.bound (Deck.jump_periodic hw.base_per)
    (fun x _ => hw.cd_base h x)).restrict subset_closure, .zero,
    (hw.folds_active.bound (hw.west_valid H.nonpos).per_φ (fun x hx =>
      ((hw.west_valid H.nonpos).cd_φ x hx).of_le (by exact_mod_cast h.le))).restrict subset_closure⟩

theorem appears {x : Hy Sp} (hx : Ev (x ∈ lap e)) :
    ∃ p, Clear p ∧ Appears m (feed w.u.uncurry) x p := by
  obtain ⟨q, _, hw, hq⟩ := H.west
  have hp : Function.Periodic (feed w.u.uncurry) w.jump := fun x => by
    simp only [feed, sp_switchI, Deck.sp_jump]
    rw [Deck.jump_periodic hw.base_per]
  have hd : ContDiff ℝ m (feed w.u.uncurry) :=
    ((txCLE 3).symm.contDiff.snd.comp (contDiff_switchI.of_le (finite_order _))).prodMk
      (contDiff_iff_contDiffAt.mpr (hw.cd_base (by unfold W at hq; omega)))
  have hx := hx.mono fun h => subset_closure h
  obtain ⟨_, ⟨y, hy, rfl⟩, hn⟩ := (H.folds.image hp hd.continuous.continuousOn).exists_near
    (hx.mono fun h => mem_image_of_mem _ h)
  exact ⟨_, H.clear hy, H.folds.bound hp (fun _ _ => hd.contDiffAt) x hx, hn⟩

end Crossing

variable {Ω : Scale} {δ a : Hy ℝ} {r r' s s' : Hy Rep}
  {p q c d : Hy Request}

/-- Rough cost (sufficient for the nonlinear estimates). -/
def Light (w : Deck) (m : ℕ) (Ω : Scale) (r : Hy Rep) :=
  RepCost w.active m (β Ω) (r - w.blank.1)

theorem light_blank : Light w m Ω w.blank.1 := by
  unfold Light
  simp only [sub_self]
  exact .zero

theorem light_of_cert (h : Cert w Ω w.active m p r c) (hc : JB w.active m 1 c.2.uncurry) :
    Light w m Ω r :=
  (h.leads.cost hc).mono (by ugrow [])

theorem Light.next (h : Light w m Ω r)
    (hd : RepCost w.active m a (r' - r)) (ha : a ≲ β Ω) : Light w m Ω r' := by
  simpa only [Light, sub_add_sub_cancel] using (hd.mono ha).add h

theorem Light.slow (h : Light w m Ω r) :
    JB w.active m (β Ω) (r.g - w.u.uncurry) :=
  RepCost.g h

theorem Light.amp (h : Light w m Ω r) : JB (padded w.active) m (β Ω) r.amp :=
  RepCost.amp_rest h

section
variable {n : ℕ} {x : Hy Sp} {z : Hy Pad}

theorem appears_pad {v : Hy TenField} {base}
    (h : Appears n (feed v) z.1 base) :
    Appears n (fun y => feed v y.1) z base :=
  ⟨h.jet.comp_centered (f := Prod.fst) (centered (x := z)).fst (.const _), h.near⟩

private theorem feed_diff_aux {f g : Hy TenField} {Z : Hy (Sp → Sp)}
    (h : AtCost n a ((f - g) ∘ Z) x) :
    AtCost n a (feed f ∘ Z - feed g ∘ Z) x := by
  have hh : AtCost n a (fun _ => (0 : V 3)) x := JetAt.zero
  exact (hh.prodMk h).congr (.of_forall (Eventually.of_forall fun _ => by simp [feed]))

theorem feed_diff {f g : Hy TenField} (h : AtCost n a (f - g) x) :
    AtCost n a (feed f - feed g) x :=
  feed_diff_aux (Z := id) h

theorem feeds_diff (h : RepCost w.active n a (r' - r)) (hz : Ev (z.1 ∈ w.active)) :
    AtCost n a (feeds Ω.K r' - feeds Ω.K r) z := by
  have hf := (feed_diff (f := r'.g) (g := r.g) (h.g _ hz)).comp_centered
    (f := Prod.fst) (centered (x := z)).fst (.const _)
  have hk : AtCost n a (fun _ => Ω.K⁻¹ - Ω.K⁻¹) z := by
    simp only [sub_self]
    exact JetAt.zero
  exact hf.prodMk (hk.prodMk (h.amp z hz))

private theorem appears_small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Pad → E)} (h : AtCost n a f z) (ha : a ≺ 1) :
    Appears n f z 0 :=
  ⟨h.relax ha.bound, near_nhds_iff.mpr (by
    simpa only [dist_zero_right] using h.cost.trans_strict ha)⟩

theorem Light.see {p} (h : Light w m Ω r) (hx : Ev (x ∈ w.active))
    (hp : Appears m (feed w.u.uncurry) x p) : Appears m (feed r.g) x p :=
  hp.shift (feed_diff (h.slow _ hx)) (β_tiny Ω)

theorem Light.full {p} (h : Light w m Ω r) (hz : Ev (z.1 ∈ w.active))
    (hp : Appears m (feed w.u.uncurry) z.1 p) :
    Appears m (feeds Ω.K r) z (p, 0, 0) := by
  have hk : AtCost m (β Ω) (fun _ => Ω.K⁻¹) z :=
    JetAt.const (Budget.bound_base.mpr (by simp only [Real.norm_eq_abs]; ugrow [Kinv_β Ω]))
  exact (appears_pad (h.see hz hp)).prod
    (appears_small (hk.prodMk (h.amp _ hz)) (β_tiny Ω))

end

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem on {x : Hy Sp} (hx : Ev (x ∈ lap e)) : Ev (x ∈ w.active) :=
  hx.mono fun h => H.sub h

theorem cost (h : Light w m Ω r) : RepCost w.active m 1 r :=
  RepCost.of_diff h H.blank_cost (β_tiny Ω).bound

theorem turn_cost (h : Light w m Ω r) : RepCost (lap e) m 1 (turn Ω.K r) where
  g _ hx :=
    let ⟨_, hc, hp⟩ := H.appears hx
    ((h.see (H.on hx) hp).comp (hc.cd.of_le (finite_order _))).jet
  amp _ hz :=
    let ⟨_, hc, hp⟩ := H.appears hz
    ((h.full (H.on hz) hp).comp (hc.cd_full.of_le (finite_order _))).jet
  φ := (H.cost h).φ.restrict H.sub

theorem turn_diff (h : Light w m Ω r) (h' : Light w m Ω r')
    (hd : RepCost w.active m a (r' - r)) :
    RepCost (lap e) m a (turn Ω.K r' - turn Ω.K r) where
  g _ hx :=
    let ⟨_, hc, hp⟩ := H.appears hx
    let hx := H.on hx
    (h'.see hx hp).lip (h.see hx hp) (feed_diff (hd.g _ hx)) (hc.cd.of_le (finite_order _))
  amp _ hz :=
    let ⟨_, hc, hp⟩ := H.appears hz
    let hz := H.on hz
    (h'.full hz hp).lip (h.full hz hp) (feeds_diff hd hz) (hc.cd_full.of_le (finite_order _))
  φ := hd.φ.restrict H.sub

theorem match_diff (h : Light w m Ω r) (h' : Light w m Ω r')
    (M : Ev (Match e Ω.K r s)) (M' : Ev (Match e Ω.K r' s'))
    (hd : RepCost w.active m a (r' - r)) :
    RepCost e.collar m a (s' - s) :=
  let ht := H.turn_diff h h' hd
  ⟨H.push (ht.g.eqOn H.open_lap ((M'.and M).mono
     fun l _ hx => congrArg₂ (· - ·) (l.1.g hx) (l.2.g hx))),
   H.push_pad (ht.amp.eqOn (padded_open H.open_lap) ((M'.and M).mono
     fun l _ hx => congrArg₂ (· - ·) (l.1.amp hx) (l.2.amp hx))),
   H.push (ht.φ.eqOn H.open_lap ((M'.and M).mono
     fun l _ hx => congrArg₂ (· - ·) (l.1.φ hx) (l.2.φ hx)))⟩

theorem pair (hc : Cert w Ω w.active m p r c)
    (hb : JB w.active m 1 c.2.uncurry) (hd : RepNegl Ω w.active m (r' - r)) :
    RepNegl Ω e.collar j (warp Ω.K r' - warp Ω.K r) := by
  obtain ⟨_, ha, hd⟩ := ((allowance_small _).and hd.allow).exists
  have h := light_of_cert hc hb
  have h' := h.next hd (by ugrow [ha, β_poly Ω])
  exact ((H.match_diff h h' (.of_forall warp_match) (.of_forall warp_match) hd).negl ha).lower H.j_le

end Crossing

/-- Taylor estimate comparing two inputs at distance `b`, based at a
third input `u` within `a`, with a proposed increment `t • v` already
accurate to `a*b`. We allow precomposition by `Z` for scaled bounds. -/
theorem taylor {n : ℕ} {b t : Hy ℝ} {x : Hy Sp} {f f' : Hy TenField} {u v : Hy State}
    {Z : Hy (Sp → Sp)} {base}
    (belt : Ev (∀ᶠ y in 𝓝 x, OnBelt (rad (sp (Z y)))))
    (hc : Clear base) (hu : Appears n (feed u.uncurry ∘ Z) x base)
    (ha : a ≺ 1) (hb : b ≲ a)
    (hf : AtCost n a ((f - u.uncurry) ∘ Z) x)
    (hd : AtCost n b ((f' - f) ∘ Z) x)
    (herr : AtCost n (a * b) ((f' - f - t • v.uncurry) ∘ Z) x) :
    AtCost n (a * b)
      ((chart ∘ feed f' - chart ∘ feed f - t • ((dAcross u v).uncurry ∘ switchI)) ∘ Z) x := by
  have hf := feed_diff_aux hf
  have hd := feed_diff_aux hd
  have hf' := (hd.relax hb).add hf
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hf'
  have h := (hu.shift hf' ha).linear (hu.shift hf ha) hu hd hf' hf (hc.cd.of_le (finite_order _))
  have hv : AtCost n (a * b)
      (fun y => feed f' (Z y) - feed f (Z y) - t • (0, v.uncurry (Z y))) x := by
    simp only [feed, Prod.mk_sub_mk, Prod.smul_mk, smul_zero, sub_self]
    exact JetAt.zero.prodMk herr
  have hl := (hu.comp (hc.cd.fderiv_right (by rw [← Nat.cast_succ]; exact finite_order _))).jet.clm_apply
    hv (.const _)
  simp only [one_mul] at hl
  refine (h.add hl).congr ?_
  filter_upwards [hu.germ hc.nhd,belt] with _ hn hb
  filter_upwards [hn,hb] with y hy hb
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply]
  rw [← dchart_feed u v _ hb hy, ← map_smul,
      map_sub _ (_ - _) (t • _), sub_add_sub_cancel]

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem leads (h : Light w m Ω r) (M : Ev (Match e Ω.K r s))
    (M' : Ev (Match e Ω.K r' s')) (hδ : δ ≲ 1)
    (link : Link w e m c d) (hl : Leads Ω w.active m δ c.2.uncurry (r' - r)) :
    Leads Ω e.collar j δ d.2.uncurry (s' - s) := by
  obtain ⟨a, _, ha, hd, herr⟩ := hl.pay link.bound
  have hb : a ≲ β Ω := by ugrow [ha, hδ]
  refine (Leads.paid ha (H.match_diff h (h.next hd hb) M M' hd) (H.push ?_)).lower H.j_le
  have ht : JB (lap e) m (β Ω * a)
      (chart ∘ feed r'.g - chart ∘ feed r.g -
        (δ * Ω.σ) • ((dAcross w.u c.2).uncurry ∘ switchI)) := by
    intro x hx
    obtain ⟨_, hc, hp⟩ := H.appears hx
    have hx' := H.on hx
    exact taylor (Z := id) (f := r.g) (f' := r'.g) (hx.mono fun h => eventually_beltI h.1)
      hc hp (β_tiny Ω) hb
      (h.slow x hx') (hd.g x hx') (herr x hx')
  refine ht.eqOn H.open_lap ?_
  filter_upwards [M, M', link.col] with _ M M' col x hx
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (M'.g hx) (M.g hx)) (congrArg ((δ * Ω.σ) • ·) (col hx.2).symm)

end Crossing

/-! ## Errors for evaluated fields

Here we use scaled jets, exclusively on the west side, before
transferring to the east by switch with unscaled bounds. -/

abbrev ε (Ω : Scale) (m : ℕ) : Hy ℝ := (Ω.K ^ m)⁻¹

theorem ε_pos (Ω : Scale) (m) : Ev (0 < ε Ω m) :=
  Ω.K_pos.mono fun h => inv_pos.mpr (pow_pos h _)

theorem ε_negl {f : Hy TenField} (h : Negl Ω (lap e) m f) : JB (lap e) m (ε Ω m) f :=
  let ⟨_, ha, h⟩ := h.choose_bound
  h.mono (by unfold ε; ugrow [ha, Ω.Kpow_poly m])

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem tiny (Ω : Scale) : ε Ω m ≺ 1 := by
  have h := Kpow_inv_le Ω (show 1 ≤ m by have := H.levels; omega)
  simp only [pow_one] at h
  unfold ε; ugrow [h, Ω.K_sub]

theorem lose (Ω : Scale) {i} (hi : i ≤ j + 3) : Ω.K ^ i * ε Ω m ≲ ε Ω j := by
  have hi : j + i ≤ m := by have := H.levels; omega
  refine (Bound.mul .rfl (Kpow_inv_le Ω hi)).trans ?_
  exact Bound.of_abs_le (Ω.K_pos.mono fun h => by
    rw [pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_pos h _).ne', one_mul])

variable {x : Hy Sp}

theorem eval_close (h : Light w m Ω r) (hx : Ev (x ∈ lap e)) :
    SharpAt Ω.K j (β Ω) (r.eval Ω.K - w.u.uncurry) x := by
  have hx := H.on hx
  have hf := (((H.cost h).fast (one_le_K Ω) h.amp hx).relax
    (by ugrow [one_le_K Ω])).add (SharpAt.of_jet (h.slow _ hx) (one_le_K Ω))
  simp only [Pi.sub_apply, sub_add_sub_cancel] at hf
  exact hf.less H.j_le

theorem eval_diff (h : Light w m Ω r) (h' : Light w m Ω r')
    (hd : RepCost w.active m δ (r' - r)) (hx : Ev (x ∈ lap e)) :
    SharpAt Ω.K j δ (r'.eval Ω.K - r.eval Ω.K) x := by
  have hx := H.on hx
  have hs : j + 1 ≤ m := by have := H.levels; omega
  have hf := ((H.cost h').lower H.j_le).diff_fast (c := δ) (one_le_K Ω)
    ((H.cost h).lower H.j_le) ((H.cost h).amp.lower hs) (hd.lower H.j_le)
    (by ugrow [one_le_K Ω]) (by ugrow []) hx
  have hg : SharpAt Ω.K j δ (r'.g - r.g) x := SharpAt.of_jet (hd.g.lower H.j_le _ hx) (one_le_K Ω)
  have hg := hf.add hg
  simp only [Pi.sub_apply, sub_add_cancel] at hg
  exact hg

variable {u v : Hy State}

theorem sent_close (h : Sends w e m Ω p r c u q d) :
    JB (lap e) m (ε Ω m) (u.uncurry - r.eval Ω.K) := by
  have hp : JB (lap e) m (1 * ε Ω m) (p.2.uncurry - r.eval Ω.K - 0) :=
    h.cert.eval.restrict H.sub
  have hu : JB (lap e) m (ε Ω m) (u.uncurry - p.2.uncurry) := ε_negl h.small
  simp only [one_mul, sub_zero] at hp
  simpa only [sub_add_sub_cancel] using hu.add hp

/-- The sent field and evaluated field approach a common good base
in scaled jets, differing to accuracy `ε`. -/
theorem sent_base (h : Sends w e m Ω p r c u q d) (hx : Ev (x ∈ lap e)) :
    ∃ b, Clear b ∧
      Appears j (fun y => feed u.uncurry (x + Ω.K⁻¹ • y)) 0 b ∧
      Appears j (fun y => feed (r.eval Ω.K) (x + Ω.K⁻¹ • y)) 0 b := by
  obtain ⟨b, hc, hp⟩ := H.appears hx
  let Z : Hy (Sp → Sp) := fun y => x + Ω.K⁻¹ • y
  have hw : Appears j (feed w.u.uncurry ∘ Z) 0 b :=
    ⟨SharpAt.of_jet (hp.jet.less H.j_le) (one_le_K Ω), by simpa [Z] using hp.near⟩
  have hr := hw.shift (feed_diff_aux (Z := Z)
    (H.eval_close (light_of_cert h.cert h.link.bound) hx)) (β_tiny Ω)
  exact ⟨b, hc, hr.shift (feed_diff_aux (Z := Z)
    (SharpAt.of_jet ((H.sent_close h x hx).less H.j_le) (one_le_K Ω))) (H.tiny Ω), hr⟩

theorem eval_nominal (h : Sends w e m Ω p r c u q d) (M : Ev (Match e Ω.K r s)) :
    JB e.collar j (1 * ε Ω j) (q.2.uncurry - s.eval Ω.K - 0) := by
  have hb : JB (lap e) j (ε Ω j) (chart ∘ feed u.uncurry - chart ∘ feed (r.eval Ω.K)) := by
    intro x hx
    obtain ⟨_, hc, hu, hr⟩ := H.sent_base h hx
    refine (SharpAt.to_jet ?_ (one_le_K Ω)).relax (H.lose Ω (by omega))
    exact hu.lip hr (feed_diff_aux
      (SharpAt.of_jet ((H.sent_close h x hx).less H.j_le) (one_le_K Ω))) (hc.cd.of_le (finite_order _))
  simp only [sub_zero, one_mul]
  refine H.push (hb.eqOn H.open_lap ?_)
  filter_upwards [M, h.trace] with _ M ht x hx
  exact congrArg₂ (· - ·) ((chart_feed u x hx.1).trans (ht hx.2).symm) (M.eval hx)

theorem eval_increment {z z' : Hy Request}
    (h : Sends w e m Ω p r c u q d) (M : Ev (Match e Ω.K r s))
    (M' : Ev (Match e Ω.K r' s'))
    (h' : Light w m Ω r') (hd : RepCost w.active m δ (r' - r))
    (hδ : δ ≲ ε Ω m)
    (hw : JB w.active m (δ * ε Ω m) ((p.2.uncurry + δ • z.2.uncurry - r'.eval Ω.K)
      - (p.2.uncurry - r.eval Ω.K)))
    (sm : Negl Ω (lap e) m (v - z.2).uncurry)
    (ht : Ev (EqOn z'.2.uncurry (dAcross u v).uncurry e.collar)) :
    JB e.collar j (δ * ε Ω j) ((q.2.uncurry + δ • z'.2.uncurry - s'.eval Ω.K)
      - (q.2.uncurry - s.eval Ω.K)) := by
  have herr : JB (lap e) m (ε Ω m * δ) (r'.eval Ω.K - r.eval Ω.K - δ • v.uncurry) := by
    have hv : JB (lap e) m (ε Ω m) (v.uncurry - z.2.uncurry) := ε_negl sm
    refine (((hw.restrict H.sub).neg.sub (hv.const_smul (Bound.refl δ))).congr
      (.of_forall ?_)).mono (by ugrow [])
    intro i
    rw [smul_sub]
    abel
  have he : JB (lap e) m (ε Ω m) (r.eval Ω.K - u.uncurry) := by
    simpa only [neg_sub] using (H.sent_close h).neg
  have hb : JB (lap e) j (δ * ε Ω j)
      (chart ∘ feed (r'.eval Ω.K) - chart ∘ feed (r.eval Ω.K)
        - δ • ((dAcross u v).uncurry ∘ switchI)) := by
    intro x hx
    obtain ⟨_, hc, hu, _⟩ := H.sent_base h hx
    have loss : Ω.K ^ j * (ε Ω m * δ) ≲ δ * ε Ω j := by
      ugrow [H.lose Ω (show j ≤ j + 3 by omega)]
    refine (SharpAt.to_jet ?_ (one_le_K Ω)).relax loss
    refine taylor (Z := fun y => x + Ω.K⁻¹ • y) ?_ hc hu (H.tiny Ω) hδ
      (SharpAt.of_jet ((he x hx).less H.j_le) (one_le_K Ω))
      (H.eval_diff (light_of_cert h.cert h.link.bound) h' hd hx)
      (SharpAt.of_jet ((herr x hx).less H.j_le) (one_le_K Ω))
    filter_upwards [hx] with _ hx
    have ht : Tendsto (fun y : Sp => x + Ω.K⁻¹ • y) (𝓝 0) (𝓝 x) := by
      simpa only [Pi.add_apply, smul_zero, add_zero] using!
        ((continuous_const (y := x)).add (continuous_const_smul Ω.K⁻¹)).tendsto (0 : Sp)
    exact ht.eventually (eventually_beltI hx.1)
  refine H.push (hb.neg.eqOn H.open_lap ?_)
  filter_upwards [M, M', ht] with _ M M' ht x hx
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply]
  rw [M.eval hx, M'.eval hx]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ht hx.2]
  abel

end Crossing

/-! ## Covariance of residuals

In the overlap the local equations match. For eikonal residuals
this is immediate on the slow field. For deleted waves we restore
the leading eikonal term and use actual field equations on a
phase-shifted evaluation. -/

/-- Scalar multiplier in eikonal transfer. -/
def factor (p : Input) :=
  Real.exp (Reduced.theta 0 (chart p) - Reduced.theta (-2 * radClockF p.1) p.2) *
    (Reduced.den p.2 / Reduced.den (chart p))

theorem Clear.factor_cd {p} (h : Clear p) : ContDiffAt ℝ ∞ factor p :=
  let g : Reduced.Good (chart p) := Portal.good_pass h
  ((Reduced.theta_cd contDiffAt_const h.cd).sub
    (Reduced.theta_cd (contDiffAt_const.mul
      (contDiff_radClockF.contDiffAt.comp _ contDiffAt_fst)) contDiffAt_snd)).exp.mul
    ((Reduced.den_cd contDiffAt_snd (Portal.good h)).div
      (Reduced.den_cd h.cd g) g.den_pos.ne')

section
open EAlg.Reduced Matrix

private theorem symb_pull (g S : Mat 4 4) (ξ : Sp) :
    symb g (Sᵀ *ᵥ ξ) = symb (S * g * Sᵀ) ξ := by
  have h (a : Mat 4 4) (v) : symb a v = v ⬝ᵥ a *ᵥ v := by
    simp [symb, boxJet, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  rw [h, h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec ξ, mulVec_transpose]

private theorem eik {p} (h : Clear p) {φ : Scalar} {y : Sp}
    (hy : sp y = p.1) (hd : DifferentiableAt ℝ φ (switchF y)) :
    symb (psym (chart p)) (grad (φ ∘ switchF) y) = factor p * symb (psym p.2) (grad φ (switchF y)) := by
  have hg : grad (φ ∘ switchF) y = (jacmat switchF y)ᵀ *ᵥ grad φ (switchF y) := by
    funext i
    rw [← dotProduct_single_one (grad _ _) i, ← dotProduct_single_one (_ *ᵥ _) i,
      mulVec_transpose, ← dotProduct_mulVec, grad_dot, grad_dot, jacmat_mulVec,
      fderiv_comp _ hd (contDiff_switchF.differentiable (by decide) _)]
    rfl
  have hm : mat (phys 0 (chart p)) = pull (mat (phys (-2 * radClockF p.1) p.2)) (jacmat switchF y) := by
    rw [mat_phys, Real.exp_zero, one_smul, chart, Portal.decode_pass h, mat_phys, pull,
      Matrix.mul_smul, Matrix.smul_mul,
      switchMat, sp_tx, same_jac ((sp_tx ..).trans hy.symm)]
  have nz := Portal.det_jac h
  rw [same_jac ((sp_tx ..).trans hy.symm)] at nz
  rw [hg, symb_pull, psym_pull nz (Portal.good h) hm, symb_smul, factor]

end

def multiply : Mat 10 10 →L[ℝ] (G →L[ℝ] G) :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (Matrix.mulVecBilin ℝ ℝ)).toContinuousLinearMap

/-- Matrix multiplier in restored residual transfer. -/
def matrix (z : Full) : G →L[ℝ] G :=
  multiply (passMat (tx 0 (beat z).1) (beat z).2)

theorem Clear.matrix_cd {p} (h : Clear p) :
    ContDiffAt ℝ ∞ matrix (p, 0, 0) := by
  have h := (Portal.passMat_cd h).comp p wire_cd.contDiffAt
  have h := multiply.contDiff.contDiffAt.comp p h
  rw [← beat_zero p] at h
  exact h.comp _ cd_beat.contDiffAt

/-! ### Shifted evaluation -/

def offset (φ : Scalar) (b : ℝ) : Scalar := fun x => φ x + b

def shifted (r : Rep) (K b : ℝ) : State :=
  Ground.curry (r.g + K⁻¹ • (r.amp ∘ angle (offset r.φ b) K⁻¹))

theorem shifted_warp (r : Rep) (K b : ℝ) {x} (hb : OnBelt (radF (sp x))) :
    (shifted (warp K r) K b).uncurry =ᶠ[𝓝 x] (across (shifted r K b)).uncurry := by
  filter_upwards [eventually_beltF hb] with y hy
  rw [shifted, uncurry_curry, uncurry_apply, across, tx_sp, shifted, uncurry_curry,
    ← pass_congr ((sp_tx 0 _).trans (congrArg sp (switchI_switchF hy)))]
  exact modulates (feeds K r (angle (offset r.φ b) K⁻¹ (switchF y)))

structure CD (r : Rep) (x : Sp) : Prop where
  g : ContDiffAt ℝ 3 r.g x
  φ : ContDiffAt ℝ 3 r.φ x
  amp (t : ℝ) : ContDiffAt ℝ 3 r.amp (x, t)

section
variable {R : Rep} {K b : ℝ} {x : Sp}

theorem CD.shifted_cd (h : CD R x) : ContDiffAt ℝ 3 (shifted R K b).uncurry x := by
  rw [shifted, uncurry_curry]
  have ha : ContDiffAt ℝ 3 (angle (offset R.φ b) K⁻¹) x :=
    cd_angle (h.φ.add contDiffAt_const) _
  exact h.g.add (contDiffAt_const.smul ((h.amp _).comp x ha))

theorem CD.flip_cd (h : CD R (switchF x)) : CD (flip R) x :=
  let hs := contDiff_switchF.of_le (m := 3) (by decide)
  ⟨h.g.comp x hs.contDiffAt, h.φ.comp x hs.contDiffAt,
   fun t => (h.amp t).comp (f := flipPadF) (g := R.amp) (x, t)
     ((hs.comp contDiff_fst).prodMk contDiff_snd).contDiffAt⟩

def curv (u : Carrier) : Carrier := dTheta (dTheta u)

private theorem via_slice {u : Carrier} (h : ∀ t, ContDiffAt ℝ 3 u (x, t)) (t) :
    curv u (x, t) = deriv (deriv (fun s => u (x, s))) t := by
  have h₁ (s) := (dTheta_slice ((h s).differentiableAt (by decide))).deriv
  have h₂ := cd_dTheta (h t) (m := 2) (by decide)
  rw [show deriv (fun s => u (x, s)) = _ from funext h₁]
  exact (dTheta_slice (h₂.differentiableAt (by decide))).deriv.symm

theorem CD.curv_flip (h : CD R (switchF x)) (t) :
    curv (flip R).amp (x, t) = curv R.amp (switchF x, t) := by
  rw [via_slice h.flip_cd.amp, via_slice h.amp]
  rfl

private theorem offset_jet (φ : Scalar) :
    grad (offset φ b) x = grad φ x ∧ jCov (offset φ b) x = jCov φ x := by
  have h (i) : pd i (offset φ b) = pd i φ := by
    funext y; unfold pd offset; rw [fderiv_add_const]
  have g : grad (offset φ b) x = grad φ x := funext fun i => congrFun (h i) x
  exact ⟨g, Prod.ext g (funext fun i => funext fun j => congrArg (fun f => pd i f x) (h j))⟩

abbrev residual (D : Deck) (K : ℝ) (P : Request) (R : Rep) :=
  (D.label K P R).2.1

theorem CD.restore [Reduced.ReducedAPI] {t : ℝ} (h : CD R x) (hk : K ≠ 0)
    (D : Deck) (P : Request) {v : Reduced.Param}
    (hv : (D.env P.1 (Ground.curry (R.eval K))).uncurry x = v)
    (ha : angle (offset R.φ b) K⁻¹ x = (x, t)) :
    (residual D K P R).1 (x, t) =
      Reduced.form.resid (v, (shifted R K b).j2.uncurry x) +
      (K * (residual D K P R).2 x) • curv R.amp (x, t) := by
  subst v
  have hh := Reduced.qform.del_eval 1 (inv_ne_zero hk) ((D.env P.1 (Ground.curry (R.eval K))).uncurry x)
    (h.g.of_le (by decide)) (φ := offset R.φ b)
    ((h.φ.of_le (by decide)).add contDiffAt_const) (v := R.amp)
    (by rw [ha]; exact (h.amp t).of_le (by decide))
  rw [ha, Reduced.qform_one, (offset_jet _).1, (offset_jet _).2, inv_inv] at hh
  rw [uncurry_j2, shifted, uncurry_curry]
  exact hh

end

def weight (R : Rep) : Scalar := factor ∘ feed R.g

def action (K : ℝ) (R : Rep) := matrix ∘ feeds K R

def bracket (K : ℝ) (R : Rep) : Carrier := fun z =>
  weight R z.1 • curv (turn K R).amp z - action K R z (curv R.amp z)

def carryDel (K : ℝ) (R : Rep) (f : Defect) : Carrier := fun z =>
  action K R z (f.1 z) + K • f.2 z.1 • bracket K R z

/-- Change of residuals across overlap (including the correction
from eikonal terms in the deleted residual). -/
structure Connector (e : Deck) (K : ℝ) (R : Rep) (f g : Defect) : Prop where
  eik : EqOn (weight R * f.2) (g.2 ∘ switchI) (lap e)
  del : EqOn (carryDel K R f) (g.1 ∘ flipPad) (padded (lap e))

theorem Connector.zero {K : ℝ} {R : Rep} : Connector e K R 0 0 where
  eik _ _ := mul_zero _
  del _ _ := by simp [carryDel]

namespace Crossing

variable (H : Crossing w e m j) {y : Sp}
include H

theorem in_cube (hy : y ∈ e.collar) : sp y ∈ cube := by
  rw [cube, Metric.mem_closedBall, dist_zero_right]
  obtain ⟨_, _, he⟩ := H.east
  exact (norm_le_rad _).trans (hy.1.1.le.trans (he.radius.2.trans (by norm_num)))

theorem local_west (hy : y ∈ e.collar) (ξ : Dial) (u : State) :
    (w.env ξ u).uncurry (switchF y) = w.setup.shrink.envBase.uncurry (switchF y) := by
  rw [Deck.env, (Doctrine.env_outside _ _ _ _).eq_of_nhds, Deck.scene, H.shrinking]
  · rfl
  · rw [cube, Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_rad _).trans ?_
    rw [rad_switchF (H.belt hy)]
    exact (H.radius _ hy).2.le.trans (by norm_num)
  · rw [Deck.scene, H.shrinking]
    change switchF y ∉ w.setup.shrink.senders
    rw [w.setup.shrink_senders]
    exact fun h => H.quiet.subset (w.setup.senders_subset h)

theorem local_east (hy : y ∈ e.collar) (ξ : Dial) (u : State) :
    (e.env ξ u).uncurry y = (e.setup.expand 0).envBase.uncurry y := by
  rw [Deck.env, (Doctrine.env_outside _ _ (H.in_cube hy) _).eq_of_nhds, Deck.scene, H.expanding]
  · rfl
  · obtain ⟨_, _, he⟩ := H.east
    rw [Deck.scene, H.expanding]
    change y ∉ (e.setup.expand ξ).senders
    rw [e.setup.expand_senders]
    exact fun h => hy.2.not_ge (he.locus (e.setup.senders_subset h)).2

private theorem covariance [ConvertAPI] {R : Rep} {K t b : ℝ}
    (hy : y ∈ e.collar) (h : CD R (switchF y))
    (hc : Clear (beat (feeds K R (switchF y, t))))
    (ha : angle (offset R.φ b) K⁻¹ (switchF y) = (switchF y, t)) :
    Reduced.form.resid ((e.setup.expand 0).envBase.uncurry y,
      (shifted (warp K R) K b).j2.uncurry y) =
    action K R (switchF y, t) (Reduced.form.resid (w.setup.shrink.envBase.uncurry (switchF y),
      (shifted R K b).j2.uncurry (switchF y))) := by
  have hb : beat (feeds K R (switchF y, t)) = feed (shifted R K b).uncurry (switchF y) := by
    simp only [feed, shifted, uncurry_curry, Pi.add_apply, Pi.smul_apply, Function.comp_apply, ha]
    rfl
  have eq := switchI_switchF (H.belt hy)
  have jet : (shifted (warp K R) K b).j2.uncurry y =
      (across (shifted R K b)).j2.uncurry y := by
    rw [uncurry_j2, uncurry_j2]
    exact j2_congr (shifted_warp R K b (H.belt hy))
  rw [hb, clear_feed, eq] at hc
  rw [jet, hc.pass_resid h.shifted_cd, action, Function.comp_apply, matrix, hb, feed]
  · dsimp only
    rw [passMat_congr ((sp_tx 0 _).trans (congrArg sp eq))]
    rfl
  · obtain ⟨_, _, hw, _⟩ := H.west
    exact hw.smooth.localS.cd.contDiffAt.of_le (by
      rw [WithTop.coe_natCast]
      exact_mod_cast (le_trans (by decide : 2 ≤ 100 * W) (hw.large.trans hw.levels)))
  · obtain ⟨_, _, he⟩ := H.east
    obtain ⟨_, hp, h⟩ := H.compatible
    filter_upwards [he.open_collar.mem_nhds hy] with z hz
    exact h z ⟨(sub_le_self _ hp.le).trans (H.radius _ hz).1.le,
      (H.radius _ hz).2.le.trans (le_add_of_nonneg_right hp.le)⟩

theorem pointwise [ConvertAPI] [Reduced.ReducedAPI] {K : ℝ} {R : Rep}
    (hy : y ∈ e.collar) (hk : K ≠ 0) (h : CD R (switchF y))
    (ht : CD (turn K R) (switchF y))
    (hc : Clear (feed R.g (switchF y)))
    (hc' : ∀ t, Clear (beat (feeds K R (switchF y, t))))
    (P Q : Request) :
    (residual e K Q (warp K R)).2 y = (weight R * (residual w K P R).2) (switchF y) ∧
      ∀ t, (residual e K Q (warp K R)).1 (y, t) = carryDel K R (residual w K P R) (switchF y, t) := by
  have heik : (residual e K Q (warp K R)).2 y = weight R (switchF y) * (residual w K P R).2 (switchF y) :=
    eik hc (congrArg sp (switchI_switchF (H.belt hy)).symm) (h.φ.differentiableAt (by decide))
  refine ⟨heik, fun t => ?_⟩
  let b := K⁻¹ * t - R.φ (switchF y)
  have ha : K⁻¹⁻¹ * (R.φ (switchF y) + b) = t := by
    rw [inv_inv, show _ + b = _ from add_sub_cancel .., mul_inv_cancel_left₀ hk]
  have hw : angle (offset R.φ b) K⁻¹ (switchF y) = (switchF y, t) := Prod.ext rfl ha
  have he : angle (offset (warp K R).φ b) K⁻¹ y = (y, t) := Prod.ext rfl ha
  have hr : CD (warp K R) y := ht.flip_cd
  have hh : curv (warp K R).amp (y, t) = _ := ht.curv_flip t
  rw [hr.restore hk _ _ (H.local_east hy ..) he, H.covariance hy h (hc' t) hw,
    heik, hh, carryDel, bracket, h.restore hk _ _ (H.local_west hy ..) hw, map_add, map_smul]
  dsimp only
  rw [smul_smul, smul_sub, smul_smul, mul_right_comm _ _ (weight R _), mul_assoc]
  abel

theorem cd {R : Hy Rep} (h : RepCost (lap e) m 1 R) :
    Ev (∀ x ∈ lap e, CD R x) := by
  have h := h.lower (show 3 ≤ m by have := H.levels; omega)
  filter_upwards [h.g.cd, h.φ.cd, h.amp.cd] with _ hg hp ha x hx
  exact ⟨hg _ hx, hp _ hx, fun _ => ha _ hx⟩

theorem connector [ConvertAPI] [Reduced.ReducedAPI] (h : Light w m Ω r)
    (P Q : Hy Request) :
    Ev (Connector e Ω.K r (residual w Ω.K P r) (residual e Ω.K Q (warp Ω.K r))) := by
  have hc : Ev (∀ x ∈ lap e, Clear (feed r.g x) ∧
      ∀ t, Clear (beat (feeds Ω.K r (x, t)))) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, hc, hp⟩ := H.appears hx
    have hx := H.on hx
    refine ((h.see hx hp).near.ev hc.nhd).and (ev_forall.mpr fun t => ?_)
    have hn := (h.full (z := (x, t)) hx hp).near.map_nhds cd_beat.continuous.continuousAt
    rw [beat_zero] at hn
    exact hn.ev hc.nhd
  filter_upwards [Ω.K_pos, H.cd ((H.cost h).restrict H.sub), H.cd (H.turn_cost h), hc] with _ hk hr ht hc
  have h (x) (hx : x ∈ lap e) :=
    let hm := H.swap hx.2
    H.pointwise (y := switchI x) hx.2 hk.ne'
      (hr _ hm) (ht _ hm) (hc _ hm).1 (hc _ hm).2 P Q
  constructor
  · intro x hx
    simpa only [switchF_switchI hx.1] using! (h x hx).1.symm
  · rintro ⟨x,t⟩ hx
    change x ∈ lap e at hx
    simpa only [switchF_switchI hx.1] using! ((h x hx).2 t).symm

end Crossing

/-! ## Estimates on connectors

Through order `j`, on pairs of representatives; residuals cost
`ε Ω m` initially and the deletion correction can lose one K.
The eikonal estimate is available only on the core, but the correction
is identically zero off a smaller core. -/

section
variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cost of a pair (either field), with additional cost `δ` factor
for the increment. -/
structure Hinge (A : Set D) (n : ℕ) (δ a : Hy ℝ) (f g : Hy (D → E)) : Prop where
  left : JB A n a f
  right : JB A n a g
  diff : JB A n (δ * a) (g - f)

namespace Hinge

variable {A : Set D} {n : ℕ} {b : Hy ℝ} {f g : Hy (D → E)}

theorem unit (hf : JB A n 1 f) (hg : JB A n 1 g) (hd : JB A n δ (g - f)) :
    Hinge A n δ 1 f g :=
  ⟨hf, hg, by simpa only [mul_one]⟩

theorem of_left (hf : JB A n a f) (hd : JB A n (δ * a) (g - f)) (hδ : δ ≲ 1) :
    Hinge A n δ a f g :=
  ⟨hf, by simpa only [sub_add_cancel] using (hd.mono (by ugrow [hδ])).add hf, hd⟩

theorem restrict {A' : Set D} (h : Hinge A n δ a f g) (hs : A' ⊆ A) :
    Hinge A' n δ a f g :=
  ⟨h.left.restrict hs, h.right.restrict hs, h.diff.restrict hs⟩

theorem sub {f' g' : Hy (D → E)} (h : Hinge A n δ a f g) (h' : Hinge A n δ a f' g') :
    Hinge A n δ a (f - f') (g - g') :=
  ⟨h.left.sub h'.left, h.right.sub h'.right,
   (h.diff.sub h'.diff).congr (.of_forall (sub_sub_sub_comm ..))⟩

theorem smul {u v : Hy (D → ℝ)} (k : Hinge A n δ a u v) (h : Hinge A n δ b f g) :
    Hinge A n δ (a * b) (u • f) (v • g) := by
  refine ⟨k.left.smul h.left, k.right.smul h.right, ?_⟩
  exact (((k.right.smul h.diff).mono (by ugrow [])).add
    ((k.diff.smul h.left).mono (by ugrow []))).congr
    (.of_forall (by intro _; rw [smul_sub, sub_smul, sub_add_sub_cancel]))

theorem apply {u v : Hy (D → E →L[ℝ] F)} (k : Hinge A n δ a u v) (h : Hinge A n δ b f g) :
    Hinge A n δ (a * b) (fun z => u z (f z)) (fun z => v z (g z)) := by
  refine ⟨k.left.clm_apply h.left, k.right.clm_apply h.right, ?_⟩
  exact (((k.right.clm_apply h.diff).mono (by ugrow [])).add
    ((k.diff.clm_apply h.left).mono (by ugrow []))).congr
    (.of_forall (funext fun _ => by simp))

theorem pad {A : Set Sp} {f g : Hy (Sp → E)} (h : Hinge A n δ a f g) :
    Hinge (padded A) n δ a (f ∘ Prod.fst) (g ∘ Prod.fst) :=
  ⟨h.left.pad, h.right.pad, h.diff.pad⟩

theorem read {op : (D → E) → D → F} (h : Hinge A m δ a f g)
    (hs : ReadsJet op) (ho : IsOpen A) (le : n + 2 ≤ m) :
    Hinge A n δ a (op f) (op g) := by
  refine ⟨(h.left.lower le).read hs, (h.right.lower le).read hs,
    ((h.diff.lower le).read hs).eqOn ho ?_⟩
  have le : 2 ≤ m := by omega
  filter_upwards [(h.left.lower le).cd, (h.right.lower le).cd] with _ hf hg z hz
  exact hs.sub (hg _ hz) (hf _ hz)

end Hinge
end

theorem reads_curv : ReadsJet curv :=
  ReadsJet.second (0, 1) (0, 1)

/-- Cost of a pair of defect fields on one side. -/
structure Cost (D : Deck) (A : Set Sp) (n : ℕ) (a : Hy ℝ) (f : Hy Defect) : Prop where
  del : JB (padded A) n a f.1
  eik : JB (D.beam.core A) n a f.2

/-- Two nearby representatives. -/
structure Duo (w : Deck) (m : ℕ) (Ω : Scale) (δ : Hy ℝ) (r r' : Hy Rep) : Prop where
  small : δ ≲ 1
  left : Light w m Ω r
  right : Light w m Ω r'
  diff : RepCost w.active m δ (r'-r)
  shape : Ev (Next.Shape w.beam w.active r.amp)
  shape' : Ev (Next.Shape w.beam w.active r'.amp)

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem weight_cost (h : Duo w m Ω δ r r') :
    Hinge (lap e) j δ 1 (weight r) (weight r') := by
  have side {r : Hy Rep} (hr : Light w m Ω r) : JB (lap e) j 1 (weight r) := fun _ hx =>
    let ⟨_, hc, hp⟩ := H.appears hx
    ((hr.see (H.on hx) hp).comp (hc.factor_cd.of_le (finite_order _))).jet.less H.j_le
  refine Hinge.unit (side h.left) (side h.right) fun x hx => ?_
  obtain ⟨_, hc, hp⟩ := H.appears hx
  have hx := H.on hx
  exact ((h.right.see hx hp).lip (h.left.see hx hp) (feed_diff (h.diff.g _ hx))
    (hc.factor_cd.of_le (finite_order _))).less H.j_le

theorem action_cost (h : Duo w m Ω δ r r') :
    Hinge (padded (lap e)) j δ 1 (action Ω.K r) (action Ω.K r') := by
  have side {r : Hy Rep} (hr : Light w m Ω r) : JB (padded (lap e)) j 1 (action Ω.K r) := fun _ hz =>
    let ⟨_, hc, hp⟩ := H.appears hz
    ((hr.full (H.on hz) hp).comp (hc.matrix_cd.of_le (finite_order _))).jet.less H.j_le
  refine Hinge.unit (side h.left) (side h.right) fun z hz => ?_
  obtain ⟨_, hc, hp⟩ := H.appears hz
  have hz := H.on hz
  exact ((h.right.full hz hp).lip (h.left.full hz hp) (feeds_diff h.diff hz)
    (hc.matrix_cd.of_le (finite_order _))).less H.j_le

theorem bracket_cost (h : Duo w m Ω δ r r') :
    Hinge (padded (lap e)) j δ 1 (bracket Ω.K r) (bracket Ω.K r') := by
  have hj : j + 2 ≤ m := by have := H.levels; omega
  have ho := padded_open H.open_lap
  have hw := (((Hinge.unit (H.cost h.left).amp (H.cost h.right).amp h.diff.amp).restrict
    (padded_mono H.sub))).read reads_curv ho hj
  have ht := (Hinge.unit (H.turn_cost h.left).amp (H.turn_cost h.right).amp
    (H.turn_diff h.left h.right h.diff).amp).read reads_curv ho hj
  have hb := ((H.weight_cost h).pad.smul ht).sub ((H.action_cost h).apply hw)
  simp only [one_mul] at hb
  exact hb

omit H in
def high (w e : Deck) := {x | x ∈ lap e ∧ 1 < w.beam.ρ x}

theorem bracket_zero (h : Light w m Ω r) (hs : Ev (Next.Shape w.beam w.active r.amp)) :
    Ev (EqOn (bracket Ω.K r) 0 (padded (high w e))) := by
  filter_upwards [H.cd ((H.cost h).restrict H.sub), H.cd (H.turn_cost h), hs] with _ hw ht hs
  rintro ⟨x, t⟩ ⟨hx, hr⟩
  have zero {R : Rep} (hs : Next.Shape w.beam w.active R.amp) (hd : CD R x) :
      curv R.amp (x, t) = 0 := by
    rw [via_slice hd.amp, funext (hs.support x (H.sub hx) hr)]
    simp
  rw [bracket, zero hs (hw x hx), zero (turn_shape _ hs) (ht x hx), smul_zero, map_zero, sub_self]
  rfl

private theorem open_sub {U : Set ℝ} (ho : IsOpen U) :
    IsOpen {x | x ∈ lap e ∧ w.beam.ρ x ∈ U} := by
  obtain ⟨_, _, hw, _⟩ := H.west
  exact isOpen_iff_mem_nhds.mpr fun _ hx => inter_mem (H.open_lap.mem_nhds hx.1)
    (((hw.west_valid H.nonpos).cd_ρ _ (subset_closure (H.sub hx.1))).continuousAt (ho.mem_nhds hx.2))

private theorem core_pull :
    pullZone (e.beam.core e.collar) = w.beam.core (lap e) := by
  ext x
  simp only [pullZone, lap, Beam.core, mem_inter_iff, mem_ofPred_eq, mem_preimage, ← and_assoc]
  refine and_congr_right fun hx => ?_
  rw [H.width hx.2, Function.comp_apply, switchF_switchI hx.1]

theorem term_cost (h : Duo w m Ω δ r r') {f g : Hy Scalar}
    (he : Hinge (w.beam.core (lap e)) j δ a f g) :
    JB (padded (lap e)) j (δ * a) ((g ∘ Prod.fst : Pad → ℝ) • bracket Ω.K r' -
      (f ∘ Prod.fst : Pad → ℝ) • bracket Ω.K r) := by
  have hs : w.beam.core (lap e) ⊆ lap e := fun _ h => h.1
  have hc := (he.pad.smul ((H.bracket_cost h).restrict (padded_mono hs))).diff
  simp only [mul_one] at hc
  intro z hz
  have hz' : Ev (z.1 ∈ w.beam.core (lap e) ∨ z.1 ∈ high w e) :=
    hz.mono fun hz =>
      (lt_or_ge (w.beam.ρ z.1) 6).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, lt_of_lt_of_le (by norm_num) h⟩)
  rcases ev_or.mp hz' with hz' | hz'
  · exact hc z hz'
  refine (JB.zero.eqOn (padded_open (show IsOpen (high w e) from H.open_sub isOpen_Ioi)) ?_) z hz'
  filter_upwards [H.bracket_zero h.left h.shape, H.bracket_zero h.right h.shape'] with _ h h' z hz
  change 0 = g z.1 • bracket _ _ z - f z.1 • bracket _ _ z
  simp [h hz, h' hz]

theorem del_cost (h : Duo w m Ω δ r r') {f f' : Hy Defect}
    (hd : Hinge (padded (lap e)) j δ (ε Ω m) f.1 f'.1)
    (he : Hinge (w.beam.core (lap e)) j δ (ε Ω m) f.2 f'.2) :
    JB (padded (lap e)) j (δ * ε Ω j) (carryDel Ω.K r' f' - carryDel Ω.K r f) := by
  refine ((((H.action_cost h).apply hd).diff.mono ?_).add
    (((H.term_cost h he).const_smul (Bound.refl Ω.K)).mono ?_)).congr ?_
  · simp only [one_mul]
    exact Bound.mul .rfl (Kpow_inv_le Ω H.j_le)
  · have hl := H.lose Ω (show 1 ≤ j + 3 by omega)
    simp only [pow_one] at hl
    ugrow [hl]
  · refine .of_forall (funext fun z => ?_)
    rw [smul_sub]
    exact sub_add_sub_comm ..

theorem transport_cost (h : Duo w m Ω δ r r') {f f' g g' : Hy Defect}
    (hc : Ev (Connector e Ω.K r f g)) (hc' : Ev (Connector e Ω.K r' f' g'))
    (hl : Cost w w.active m (ε Ω m) f)
    (hd : Cost w w.active m (δ * ε Ω m) (f'-f)) :
    Cost e e.collar j (δ * ε Ω j) (g'-g) := by
  have he : Hinge (w.beam.core (lap e)) j δ (ε Ω m) f.2 f'.2 :=
    (Hinge.of_left (hl.eik.lower H.j_le) (hd.eik.lower H.j_le) h.small).restrict
      (fun _ h => ⟨H.sub h.1, h.2⟩)
  have hd : Hinge (padded (lap e)) j δ (ε Ω m) f.1 f'.1 :=
    (Hinge.of_left (hl.del.lower H.j_le) (hd.del.lower H.j_le) h.small).restrict
      (padded_mono H.sub)
  refine ⟨H.push_pad ((H.del_cost h hd he).eqOn (padded_open H.open_lap)
    ((hc.and hc').mono fun hh _ hx => congrArg₂ (· - ·) (hh.2.del hx) (hh.1.del hx))),
    H.push_on (fun _ h => h.1) ?_⟩
  rw [H.core_pull]
  have hb := (((H.weight_cost h).restrict (fun _ h => h.1)).smul he).diff
  simp only [one_mul] at hb
  exact (hb.mono (Bound.mul .rfl (Kpow_inv_le Ω H.j_le))).eqOn (H.open_sub isOpen_Iio)
    ((hc.and hc').mono fun hh _ hx => congrArg₂ (· - ·) (hh.2.eik hx.1) (hh.1.eik hx.1))

end Crossing

/-! ## Certified stamps -/

/-- A matching pair with cost control. -/
structure Joint (w e : Deck) (m : ℕ) (Ω : Scale) (S T : Hy Stamp) : Prop where
  light : Light w m Ω S.1
  shape : Ev (Next.Shape w.beam w.active S.1.amp)
  cost : Cost w w.active m (ε Ω m) S.2.1
  aligns : Ev (Match e Ω.K S.1 T.1)
  conn : Ev (Connector e Ω.K S.1 S.2.1 T.2.1)

namespace Crossing

variable (H : Crossing w e m j)
include H

theorem blank : Joint w e m Ω w.blank e.blank :=
  ⟨light_blank, .of_forall Shape.zero, ⟨.zero, .zero⟩, .of_forall H.match_blank, .of_forall Connector.zero⟩

variable [ConvertAPI] [Reduced.ReducedAPI]

/-- Extend a joint by an accurately certified west increment,
using only a separate hypothesis on east evaluation error. -/
theorem extend {S T : Hy Stamp} (h : Joint w e m Ω S T)
    (hw : Accurate Ω w.beam w.active m δ c.2.uncurry (w.label Ω.K p r - S))
    (link : Link w e m c d) (hδ : δ ≲ 1)
    (eval : Duo w m Ω δ S.1 r →
      JB e.collar j (δ * ε Ω j) (e.label Ω.K q (warp Ω.K r) - T).2.2) :
    Joint w e m Ω (w.label Ω.K p r) (e.label Ω.K q (warp Ω.K r)) ∧
      Accurate Ω e.beam e.collar j δ d.2.uncurry
        (e.label Ω.K q (warp Ω.K r) - T) := by
  have hd : RepCost w.active m (δ * β Ω) (r - S.1) := hw.leads.cost link.bound
  have hl := h.light.next hd (by ugrow [hδ])
  have hs : Ev (Next.Shape w.beam w.active r.amp) := by
    have he : Ev (Next.Shape w.beam w.active (r.amp - S.1.amp)) := hw.shape
    filter_upwards [he, h.shape] with _ he hs
    simpa only [sub_add_cancel] using he.add hs
  have duo : Duo w m Ω δ S.1 r :=
    ⟨hδ, h.light, hl, hd.mono (by ugrow [β_tiny Ω]), h.shape, hs⟩
  have hc := H.connector hl p q
  have hm : Ev (Match e Ω.K r (warp Ω.K r)) := .of_forall warp_match
  have ht := H.transport_cost duo h.conn hc h.cost ⟨hw.del, hw.eik⟩
  constructor
  · refine ⟨hl, hs, ⟨?_, ?_⟩, hm, hc⟩
    · exact (Hinge.of_left h.cost.del hw.del hδ).right
    · exact (Hinge.of_left h.cost.eik hw.eik hδ).right
  · refine ⟨H.leads h.light h.aligns hm hδ link hw.leads, ?_, ht.del, ht.eik, eval duo⟩
    filter_upwards [h.shape, h.aligns, hs, hm] with _ h1 h2 h3 h4
    exact (H.shape h3 h4).sub (H.shape h1 h2)

theorem nominal {u : Hy State} (h : Sends w e m Ω p r c u q d) :
    Joint w e m Ω (w.label Ω.K p r) (e.label Ω.K q (warp Ω.K r)) ∧
      Cert e Ω e.collar j q (warp Ω.K r) d :=
  H.extend H.blank h.cert h.link .rfl fun _ => H.eval_nominal h (.of_forall warp_match)

theorem crafted : Crafted w e m j where
  echo := H.echo
  rested := H.rested
  cert h := (H.nominal h).2
  pair := H.pair
  twin {Ω p r a u q b z z' c d v} h hw link sm ht tol hp := by
    obtain ⟨δ, r', hp, hacc⟩ := hw (min tol (ε Ω m))
      ((hp.and (ε_pos Ω m)).mono fun h => lt_min h.1 h.2)
    have hd : δ ≲ ε Ω m :=
      Bound.of_abs_le (hp.mono fun h => by
        rw [abs_of_pos h.1]
        exact h.2.le.trans ((min_le_right ..).trans (le_abs_self _)))
    refine ⟨δ, warp Ω.K r', hp.mono fun h => ⟨h.1, h.2.trans_le (min_le_left ..)⟩,
      (H.extend (H.nominal h).1 hacc link (hd.trans (H.tiny Ω).bound) ?_).2⟩
    exact fun duo => H.eval_increment (z := z) (z' := z') h
      (.of_forall warp_match) (.of_forall warp_match) duo.right duo.diff hd hacc.eval sm ht

end Crossing

public section

theorem transfer [ConvertAPI] [Reduced.ReducedAPI] : API :=
  ⟨fun h => h.crafted⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Weld.transfer

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld
