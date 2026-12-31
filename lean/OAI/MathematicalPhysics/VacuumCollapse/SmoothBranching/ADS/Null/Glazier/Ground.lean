module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier.Operation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Salt.Kernel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIWideRing

/-!
# Uniform ray kernel estimates

Final steps for `GlazeAPI` (ADS Xray).

* `AtRoot`: estimates near a standard configuration of the cone.
* `ground`: deduce background estimates as used in `Operation`.
* `High`: test at arbitrary oversized cost, to get uniform estimates
  by underspill.
* Choose the solo and duo tests; supply the profiles and scales to
  conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra RM Years Action Matrix
open scoped Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open WGeo.Ray Glaze

open scoped Topology

/-! ## Root bounds by compactness -/

section
variable {E F : Type} [NormedAddCommGroup E]

private lemma tiny {x : Hy E} {p : E} :
    Near (𝓝 p) x ↔ ‖x - p‖ ≺ 1 := by
  simpa only [dist_eq_norm] using (near_nhds_iff (x := x) (a := p))

private lemma limited {x : Hy E} {p : E} (h : Near (𝓝 p) x) : ‖x‖ ≲ 1 := by
  obtain ⟨_,_,he⟩ := h.bounded
  ugrow [he]

private lemma appreciable {x : Hy E} {p : E} (h : Near (𝓝 p) x) (hp : p ≠ 0) : ‖x‖ ≐ 1 := by
  have hl := (Near.const (‖p‖/2)).ev_lt h.norm (half_lt_self (norm_pos_iff.mpr hp))
  ugrow [limited h, hl, norm_pos_iff.mpr hp]

variable [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma chord_bound {x y : Hy E} {p q : E} (hx : Near (𝓝 p) x) (hy : Near (𝓝 q) y)
    {f : E → F} (hf : ContDiffAt ℝ 1 f p) (hg : ContDiffAt ℝ 1 f q) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  by_cases hp : p = q
  · subst q
    obtain ⟨K,S,hS,hl⟩ := hf.exists_lipschitzOnWith
    have h : Ev (‖f x - f y‖ ≤ K * ‖x - y‖) := by
      simp only [← dist_eq_norm]
      exact ((hx.mem hS).and (hy.mem hS)).mono fun h => hl.dist_le_mul _ h.1 _ h.2
    ugrow [h]
  have l := limited ((hx.map_nhds hf.continuousAt).sub (hy.map_nhds hg.continuousAt))
  ugrow [l, appreciable (hx.sub hy) (sub_ne_zero.mpr hp)]

end

/-- Raising a covector and normalizing by time. -/
def turn (x : Mat 4 4 × V 4) : V 4 := let v := raised x.1 x.2; (v 0)⁻¹ • v

/-- Regular standard configuration. -/
structure Clear (p : V 4) : Prop where
  time_ne : raised 1 p 0 ≠ 0
  space_ne : space p ≠ 0

/-- Near a regular configuration. -/
structure AtRoot (w : Hy Tip) : Prop where
  solder : Near (𝓝 1) w.e
  clear : ∃ p, Clear p ∧ Near (𝓝 p) w.π
  tangent : Ev (w.n = turn (w.e, w.π))

lemma metric_one : solderMetric 1 = ESU.eta := by simp [solderMetric]

lemma metric_root : RootOpen (solderMetric 1) := metric_one.symm ▸ eta_reg.base

lemma metric_cd : ContDiff ℝ 1 solderMetric :=
  (contDiff_id.matrix_transpose.matrix_mul contDiff_const).matrix_mul contDiff_id

lemma raised_cd (p : V 4) :
    ContDiffAt ℝ 1 (fun x : Mat 4 4 × V 4 => raised x.1 x.2) (1,p) := by
  unfold raised
  apply ContDiffAt.matrix_mulVec _ contDiffAt_snd
  apply ContDiffAt.matrix_inv
  · exact (metric_cd.comp contDiff_fst).contDiffAt
  · exact metric_root.det_ne

lemma Clear.turn_cd {p : V 4} (h : Clear p) : ContDiffAt ℝ 1 turn (1,p) :=
  ((contDiffAt_pi.mp (raised_cd p) 0).inv h.time_ne).smul (raised_cd p)

lemma Clear.space_turn {p : V 4} (h : Clear p) :
    space (solderMetric 1 *ᵥ turn (1,p)) ≠ 0 := by
  have eq : solderMetric 1 *ᵥ raised 1 p = p := by
    rw [raised, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr metric_root.det_ne),
      one_mulVec]
  unfold turn
  dsimp only
  rw [mulVec_smul, eq]
  exact smul_ne_zero (inv_ne_zero h.time_ne) h.space_ne

lemma probe_cd :
    ContDiff ℝ 1 (fun x : Mat 4 4 × V 4 => probe x.1 x.2 x.2) := by
  unfold probe CEFE.mdot CEFE.dot CEFE.tail
  apply contDiff_pi.mpr
  intro i
  apply Complex.ofRealCLM.contDiff.comp

  have h (j) : ContDiff ℝ 1 (fun x : Mat 4 4 × V 4 => (x.1 *ᵥ x.2) j * (legDir i *ᵥ x.2) j) :=
    (contDiff_pi.mp (contDiff_fst.matrix_mulVec contDiff_snd) j).mul
      (contDiff_pi.mp (contDiff_const.matrix_mulVec contDiff_snd) j)
  exact (h 0).neg.add (((h (Fin.succ 0)).add (h (Fin.succ 1))).add (h (Fin.succ 2)))

lemma Clear.j_cd [KitSym] [TieSym] [TieSymOK] {p : V 4} (h : Clear p) :
    ContDiffAt ℝ 1 (fun x : Mat 4 4 × V 4 => jLow x.1 x.2) (1, turn (1,p)) := by
  simp only [TieSymOK.jLow_eq]
  let M (x : Mat 4 4 × V 4) := space (solderMetric x.1 *ᵥ x.2)
  have hm : ContDiffAt ℝ 1 M (1, turn (1,p)) :=
    cd_space ((metric_cd.comp contDiff_fst).contDiffAt.matrix_mulVec contDiffAt_snd)
  have hn : M (1, turn (1,p)) ≠ 0 := h.space_turn
  exact (((contDiffAt_rad hn).comp _ hm).inv (rad_pos_iff.mpr hn).ne').smul probe_cd.contDiffAt

lemma atRoot {w : Hy Tip} {σ : Hy (ESU → Mat 4 4)}
    (he : Near (𝓝 1) w.e) (hw : Ev (On σ w)) :
    AtRoot w := by
  obtain ⟨s, h⟩ := ev_exists.mp (hw.mono fun h => h.2)
  obtain ⟨u, h⟩ := ev_exists.mp h
  have hu := h.mono fun h => h.1
  have hs : ∃ d : Sense, Ev (s = d) := by
    have ho : Ev (s = .pos ∨ s = .neg) := .of_forall (by intro; cases s <;> simp)
    exact (ev_or.mp ho).elim (fun e => ⟨_,e⟩) (fun e => ⟨_,e⟩)
  obtain ⟨d,hs⟩ := hs
  obtain ⟨q,hq⟩ := exists_near_of_norm_le (hu.mono fun h => (norm_le_rad _).trans h.le)
  have one := (hq.map_nhds continuous_rad.continuousAt).eq_of_const hu
  have hn : q ≠ 0 := rad_pos_iff.mp (zero_lt_one.trans_eq one.symm)
  let cov (x : Mat 4 4 × V 3) := rootCov (solderMetric x.1) d x.2
  have hc : ContDiffAt ℝ 1 cov (1,q) :=
    RootOpen.cd_rootCov (by exact metric_root) d (metric_cd.comp contDiff_fst).contDiffAt contDiffAt_snd hn
  have hp : Clear (cov (1,q)) :=
    ⟨metric_root.time_ne d hn, by unfold cov; rw [space_rootCov]; exact hn⟩
  refine ⟨he, ⟨_,hp, ((he.prodMk hq).map_nhds hc.continuousAt).congr ?_⟩, ?_⟩
  · filter_upwards [h, hs] with m h hs
    rw [h.2.1, hs]
    rfl
  · filter_upwards [h] with m h
    rw [h.2.1,h.2.2]; rfl

namespace AtRoot
variable {v w : Hy Tip}

lemma unit (hw : AtRoot w) : ‖w.π‖ ≐ 1 := by
  obtain ⟨p,hp,h⟩ := hw.clear
  apply appreciable h
  rintro rfl; exact hp.space_ne rfl

lemma n_near (hw : AtRoot w) :
    ∃ p, Clear p ∧ Near (𝓝 (turn (1,p))) w.n := by
  obtain ⟨p,hp,h⟩ := hw.clear
  refine ⟨p,hp,?_⟩
  exact ((hw.solder.prodMk h).map_nhds hp.turn_cd.continuousAt).congr
    (hw.tangent.mono fun e => e.symm)

lemma n_bound (hw : AtRoot w) : ‖w.n‖ ≲ 1 := by
  obtain ⟨_,_,h⟩ := hw.n_near
  exact limited h

lemma time (hw : AtRoot w) : Ev (w.n 0 = 1) := by
  obtain ⟨p,hp,h⟩ := hw.clear
  have ht := ((hw.solder.prodMk h).map_nhds (raised_cd p).continuousAt).apply 0
  filter_upwards [ht.ev_ne (Near.const _) hp.time_ne, hw.tangent] with m hm hw
  rw [hw]
  exact inv_mul_cancel₀ hm

private lemma max_norm {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x : Hy E} {y : Hy F} : max ‖x‖ ‖y‖ ≲ ‖x‖ + ‖y‖ :=
  .of_le (.of_forall ((norm_nonneg _).trans (le_max_left _ _)))
    (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))))

lemma tangent_gap (hv : AtRoot v) (hw : AtRoot w) :
    ‖v.n - w.n‖ ≲ ‖v.e - w.e‖ + ‖v.π - w.π‖ := by
  obtain ⟨_,hp,h⟩ := hv.clear
  obtain ⟨_,hq,g⟩ := hw.clear
  have c := chord_bound (hv.solder.prodMk h) (hw.solder.prodMk g) hp.turn_cd hq.turn_cd
  have e := (hv.tangent.and hw.tangent).mono fun h => congrArg₂ (· - ·) h.1 h.2
  simp only [Prod.mk_sub_mk, Prod.norm_mk] at c
  exact (c.trans max_norm).congr (e.mono fun h => congrArg norm h.symm) (.of_forall rfl)

variable [KitSym] [TieSym] [TieSymOK]

lemma charge_bound (hw : AtRoot w) : ‖charge w‖ ≲ 1 := by
  obtain ⟨_,hp,h⟩ := hw.n_near
  exact limited ((hw.solder.prodMk h).map_nhds hp.j_cd.continuousAt)

lemma charge_gap (hv : AtRoot v) (hw : AtRoot w) :
    ‖charge v - charge w‖ ≲ ‖v.e - w.e‖ + ‖v.n - w.n‖ := by
  obtain ⟨_,hp,h⟩ := hv.n_near
  obtain ⟨_,hq,g⟩ := hw.n_near
  have c := chord_bound (hv.solder.prodMk h) (hw.solder.prodMk g) hp.j_cd hq.j_cd
  simp only [Prod.mk_sub_mk, Prod.norm_mk] at c
  exact c.trans max_norm

end AtRoot

/-! ## The background -/

lemma per_lip [Period] {E : Type} [PseudoMetricSpace E] {f : ESU → E} {C : ℝ}
    (h : Per f) (hl : ∀ x y, dist (f x) (f y) ≤ C * dist x y) (x y : ESU) :
    dist (f x) (f y) ≤ C * cdist x y := by
  have hp : Function.Periodic (fun t => f (y.1+t,x.2)) Period.len := by
    intro t
    beta_reduce
    rw [← add_assoc]
    exact h (y.1+t,x.2)
  simpa only [periodic_fold hp, add_sub_cancel, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left,
    cdist, arc]
    using hl (y.1 + fold (x.1-y.1), x.2) y

section
variable [Request] [Design] [Scene] [Stage]

lemma per_solder [StageCost] (b : Bool) : Ev (Per (solder b)) := by
  cases b
  · exact .of_forall (fun _ => rfl)
  filter_upwards [(StageCost.solder true).per, (StageCost.solder false).per] with m hp hn
  intro x
  suffices t : ∀ side, onSide side x → Per (fun p => splitSolder side p - 1) →
      solder true (ESU.shift Period.len x) = solder true x by
    rcases lt_or_ge (ESU.z x) 0 with h | h
    · exact t false h hn
    · exact t true h hp
  intro side h per
  have hs : onSide side (ESU.shift Period.len x) := h
  have e := per x
  simp only [splitSolder_eq h, splitSolder_eq hs, sub_left_inj] at e
  exact e

lemma cone_solder [StageDuo] {w : Hy Tip} {b : Bool} (h : Ev (On (solder b) w)) :
    ‖w.e - 1‖ ≲ kitSize := by
  cases b
  · have e : Ev (w.e - 1 = 0) := h.mono fun h => sub_eq_zero.mpr h.1
    vgrow [e]
  have e : Ev (‖w.e - 1‖ ≤ kitSize) := by
    filter_upwards [h, StageDuo.bound] with m h ub
    rw [h.1]
    simpa only [Ederivs_nil] using! ub [] (by decide) w.y
  ugrow [e]

lemma cone_solder_gap [StageCost] [StageDuo] {v w : Hy Tip} {b : Bool}
    (hv : Ev (On (solder b) v)) (hw : Ev (On (solder b) w)) :
    ‖v.e - w.e‖ ≲ kitSize * cdist v.y w.y := by
  cases b
  · have e : Ev (v.e - w.e = 0) :=
      (hv.and hw).mono fun h => sub_eq_zero.mpr (h.1.1.trans h.2.1.symm)
    vgrow [e]
  apply Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [hv, hw, per_solder true, StageDuo.lip] with m hv hw per lip
  rw [hv.1, hw.1, ← dist_eq_norm]
  exact per_lip per (by simpa only [Ederivs_nil] using! lip [] (by decide)) _ _

lemma ground [KitSym] [TieSym] [TieSymOK] [StageCost] [StageDuo] [LocalGeoAPI]
    (hs : Ev (0 < kitSize)) (hk : kitSize ≺ 1) : GroundLaw := by
  have root {b : Bool} {w : Hy Tip} (h : Ev (On (solder b) w)) : AtRoot w :=
    atRoot (tiny.mpr (by ugrow [cone_solder h, hk])) h
  exact {
    size := hs
    per := per_solder
    ray h := ⟨tiny.mp (root h).solder, loss.of_bound (cone_solder h), (root h).unit⟩
    time h := (root h).time
    tangent h := loss.of_bound (root h).n_bound
    charge_bound h := loss.of_bound (root h).charge_bound
    move {b v w} hv hw := by
      have nn : Ev (0 ≤ cdist v.y w.y) := .of_forall (cdist_nonneg ..)
      ugrow [(root hv).charge_gap (root hw), cone_solder_gap hv hw, nn, hk]
    common {a b v w} hv hw e := by
      have z : Ev (‖v.π - w.π‖ = 0) := e.mono fun e => by rw [e, sub_self, norm_zero]
      have c : ‖v.e - w.e‖ ≲ kitSize := by
        suffices ‖(v.e - 1) - (w.e - 1)‖ ≲ kitSize by simpa using this
        vgrow [cone_solder hv, cone_solder hw]
      constructor
      · ugrow [(root hv).tangent_gap (root hw), z, c]
      · ugrow [(root hv).tangent_gap (root hw), z, c, (root hv).charge_gap (root hw)]
  }

end

/-! ## Uniformity -/

/-- Arbitrary cost strictly outside budget. -/
structure High (b : Budget) (C : Hy ℝ) : Prop where
  pos : Ev (0 < C)
  big : 1 ≺[b] C

lemma High.uniform {b : Budget} {p : Hy (ℝ → Prop)}
    (h : ∀ C : Hy ℝ, High b C → Ev (p C)) :
    ∃ C : Hy ℝ, Ev (0 < C) ∧ (C ≲[b] 1) ∧ Ev (p C) := by
  obtain ⟨C,c,hc,bound⟩ := b.uniform (fun r => 0 < r ∧ ¬p r) id (fun _ => 1) (by
    intro x hx
    by_contra hn
    rw [ev_and, ev_not] at hx
    exact hx.2 (h x ⟨hx.1,hn⟩))
  refine ⟨2*C, hc.mono fun hc => by positivity, b.bound_one.mpr (b.mul (b.const _) c), ?_⟩
  filter_upwards [hc, bound] with m hc bound
  by_contra hn
  have t := bound _ ⟨by positivity,hn⟩
  simp only [id, abs_of_pos (show 0 < 2*C by positivity), abs_one, mul_one] at t
  linarith only [hc,t]

lemma High.cover {b : Budget} {C x y : Hy ℝ} (c : High b C) (h : x ≲[b] y)
    (nn : Ev (0 < y)) : Ev (x ≤ C*y) := by
  ugrow [c.big,c.pos,h,nn]

lemma High.tail {b : Budget} {C x y z : Hy ℝ} (c : High b C)
    (h : x ≲[b] z*y) (hy : Ev (0 < y)) (hz : Ev (0 < z)) :
    Ev (x ≤ C*y*z) := by ugrow [c.big,c.pos,h,hy,hz]

/-! ## Choosing the test -/

variable [Request] [Design] [Scene] [Stage] [TieSym]

namespace Tick
variable (t : Tick) (g : GroundLaw)

def solo {b : Bool} {w : Hy Tip} (hw : Ev (On (solder b) w))
    (hs : Ev (source t.s w)) : Test where
  toTick := t
  y := w.y
  π := w.π
  in_cube := hs
  unit := (g.ray hw).2.2
  δ := kitSize
  e := fun _ => w.e
  nearOne _ := (g.ray hw).1
  ctrl := .const (by vgrow! [(g.ray hw).1])
  n := fun _ => w.n
  time _ := g.time hw
  nctrl := .const (g.tangent hw)
  cfg := fun _ => b
  order := .inr ⟨_,rfl⟩
  onCone _ := hw
  fee := .refl _
  law := g

lemma solo_pass {b : Bool} {u : Hy (ℝ → Tip)} {r : Hy ℝ}
    (ha : Ev (Advances u r)) (hw : Ev (On (solder b) (u r))) (hs : Ev (source t.s (u r))) :
    Pass (t.solo g hw hs).toStroke (fun _ => u) r (1 + ‖rate u r‖) :=
  ⟨fun _ => ha, fun _ => .of_forall rfl, by ugrow [], .const (by ugrow [])⟩

section

variable {v w : Hy Tip} (hw : Ev (CommonTip v w)) (hs : Ev (source t.s v))
    {δ : Hy ℝ} (fee : kitSize ≲[loss] δ)

omit [Request] [Design] [Scene] [TieSym] in
private lemma copy_false (h : Ev (CommonTip v w)) :
    Ev ((⟨v.y,w.e,v.π,w.n⟩ : Tip) = w) := by
  filter_upwards [h] with m hm
  rw [hm.2.2.1, hm.2.2.2]

def duo : Test :=
  have hv : Ev (On (solder true) v) := hw.mono fun h => h.1
  have hw' : Ev (On (solder false) w) := hw.mono fun h => h.2.1
  { toTick := t
    y := v.y
    π := v.π
    in_cube := hs
    unit := (g.ray hv).2.2
    δ := δ
    e := fun i => cond i v.e w.e
    nearOne i := by
      cases i
      · exact (g.ray hw').1
      · exact (g.ray hv).1
    ctrl := by
      constructor
      · intro i
        cases i <;> simp only [Bool.cond_false, Bool.cond_true]
        · vgrow! [(g.ray hw').1]
        · vgrow! [(g.ray hv).1]
      · have hm := (g.ray hv).2.1
        have hn := (g.ray hw').2.1
        suffices ‖(v.e - 1) - (w.e - 1)‖ ≲[loss] δ * 1 by simpa using this
        vgrow [hm, hn, fee]
    n := fun i => cond i v.n w.n
    time i := by
      cases i
      · exact g.time hw'
      · exact g.time hv
    nctrl := by
      constructor
      · intro i
        cases i
        · exact g.tangent hw'
        · exact g.tangent hv
      · exact (g.common hv hw' (hw.mono fun h => h.2.2.2)).1.trans (by ugrow [fee])
    cfg := id
    order := .inl rfl
    onCone i := by
      cases i
      · change Ev (On (solder false) ⟨v.y,w.e,v.π,w.n⟩)
        filter_upwards [copy_false hw, hw'] with m hm hw
        rwa [hm]
      · exact hv
    fee := fee
    law := g }

lemma duo_false : Ev ((t.duo g hw hs fee).w false = w) := copy_false hw

end
end Tick

/-! ## The internal inequalities -/

namespace Tick

variable [KitSym] [RawKit] [LocalGeoAPI] [BaseAPI] [KernelAPI] [SnapAPI]
    [StirAPI] [BandsAPI] [ExtractionBandsAPI] [CutAPI]
    [KitSymOK] [TieSymOK] [ResidualSym] [ResidualSymOK]
    (t : Tick) (law : GroundLaw) (j : ℕ) {C : Hy ℝ} (c : High loss C)
include law c

section
variable [Kit] [StationAPI] [RawStation] [RawBasic] [ThroughAPI]

lemma single (b : Bool) :
    Ev (Single j C t.s t.k (solder b) (op b) (art t.s (singlePrim t.s t.k))) := by
  refine ev_imp.mp (ev_imp.mp (ev_imp.mp (.of_forall Single.mk) ?_) ?_) ?_
  · simp only [ev_forall, ev_imp, ev_and, mul_div_assoc]
    intro x w hw hs
    let p := t.solo law hw hs
    refine ⟨c.cover ((p.current j x).side true) (p.Hpos j x),
      c.cover ((p.tie j x).side true) (p.Hpos j x),
      c.cover ((p.combo j x).side true) (p.Hpos j x), ?_⟩
    have h : ‖art p.s (singlePrim p.s p.k) x (p.w true)‖ ≲[loss] p.H j x / p.k :=
      ((p.art_size p.singlePrim_coat j x).side true).trans (by ugrow [])
    have t := c.cover h (by ugrow [p.Hpos j x, p.pos])
    exact t
  · simp only [ev_forall, ev_imp]
    intro x w hw hs
    let p := t.solo law hw hs
    exact p.nice p.singlePrim_coat x true
  · simp only [ev_forall, ev_imp, ev_and]
    intro x u r ha hw hs
    let p := t.solo law hw hs
    obtain ⟨d,h⟩ := p.single_along j x (t.solo_pass law ha hw hs)
    refine ⟨d true, ?_⟩
    have f := c.cover (h.side true) (by ugrow [p.Hpos j x, p.Dpos x, p.Rpos])
    exact f.mono fun f => by simpa only [mul_assoc] using! f

lemma diff :
    Ev (SingleDiff j C t.s t.k (art t.s (singlePrim t.s t.k))) := by
  refine ev_imp.mp (ev_imp.mp (.of_forall SingleDiff.mk) ?_) ?_
  · simp only [ev_forall, ev_imp, mul_div_assoc]
    intro x v w hw hs
    let p := t.duo law hw hs (.refl _)
    have h₁ := c.tail (p.current j x).diff (p.Hpos j x) law.size
    have h₂ := c.tail (p.tie j x).diff (p.Hpos j x) law.size
    have h₃ := c.tail (p.combo j x).diff (p.Hpos j x) law.size
    have h₄ := c.tail
      ((p.art_size p.singlePrim_coat j x).mono (S := p.H j x / p.k) (by ugrow [])).diff
      (by ugrow [p.Hpos j x, p.pos]) law.size
    filter_upwards [h₁,h₂,h₃,h₄,t.duo_false law hw hs (.refl _)] with m h1 h2 h3 h4 he
    rw [← he]
    exact ⟨h1,h2,h3,h4⟩
  · simp only [ev_forall, ev_imp]
    intro x u v r hu hv hw hs
    let L : Hy ℝ := 1 + ‖rate u r‖ + ‖rate v r‖
    have hL : Ev (0 < L) := .of_forall (by intro; unfold L; positivity)
    let F : Hy ℝ := kitSize * L + ‖rate u r - rate v r‖
    have hF : Ev (0 < F) := by unfold F; ugrow [law.size,hL]
    have fee : kitSize ≲[loss] F/L := by unfold F; ugrow [law.size,hL]
    let p := t.duo law hw hs fee
    have hp : Pass p.toStroke (fun i => cond i u v) r L := by
      constructor
      · intro i
        cases i
        · exact hv
        · exact hu
      · intro i
        cases i
        · exact (t.duo_false law hw hs fee).mono fun e => e.symm
        · exact .of_forall rfl
      · unfold L; ugrow []
      · constructor
        · intro i
          cases i <;> simp only [Bool.cond_false, Bool.cond_true, L] <;> ugrow []
        · change ‖rate u r - rate v r‖ ≲[loss] (F/L) * L
          unfold F; ugrow [law.size,hL]
    have e : p.δ * (p.H j x * (p.D x / p.s.R) * L) ≲[loss]
        F * (p.H j x * (p.D x / p.s.R)) := by
      change (F/L) * _ ≲[loss] _
      ugrow []
    have h := c.tail ((p.single_along j x hp).2.diff.trans e)
      (by ugrow [p.Hpos j x, p.Dpos x, p.Rpos]) hF
    filter_upwards [h,t.duo_false law hw hs fee] with m h he
    rw [← he, mul_assoc C]
    exact h

end

lemma pair (b : Bool) {o : Hy (Option ℝ)} (ho : Ev (testable t.k o)) :
    Ev (PairedReply j C t.s t.k (solder b) o (art t.s (pairPrim t.s t.k o))) := by
  refine ev_imp.mp (ev_imp.mp (ev_imp.mp (ev_imp.mp (.of_forall PairedReply.mk) ?_) ?_) ?_) ?_
  · simp only [ev_forall, ev_imp, ev_and, mul_div_assoc]
    intro v w hv hw hs
    let p := t.solo law hw hs
    have h := c.cover (p.pair j true ho hv) (by ugrow [p.Hpos j v.y, p.pos])
    have f := c.cover
      (((p.art_size (p.pairPrim_coat ho) j v.y).side true).trans (z := p.H j v.y / p.k^2)
        (by ugrow []))
      (by ugrow [p.Hpos j v.y, p.pos])
    exact ⟨h,f⟩
  · simp only [ev_forall, ev_imp]
    intro x w hw hs
    let p := t.solo law hw hs
    exact p.nice (p.pairPrim_coat ho) x true
  · simp only [ev_forall, ev_imp, ev_and, mul_div_assoc]
    intro w u r ha hv hw hs
    let p := t.solo law hw hs
    obtain ⟨d,h⟩ := p.pair_first j true ho ha hv
    have f := c.cover h (by
      unfold Test.shade
      ugrow [p.Hpos j (u r).y, p.Dpos (u r).y, p.Rpos, p.pos])
    exact ⟨d,f⟩
  · simp only [ev_forall, ev_imp, ev_and, mul_div_assoc, mul_assoc]
    intro v u r ha hv hw hs
    let p := t.solo law hw hs
    obtain ⟨d,h⟩ := p.pair_second j true ho hv (t.solo_pass law ha hw hs)
    have f := c.cover h (by
      unfold Test.shade
      ugrow [p.Hpos j v.y, p.Dpos v.y, p.Rpos, p.pos])
    exact ⟨d,f⟩

end Tick

/-! ## Tick scales -/

variable [CutAPI]
section
omit [Stage] [TieSym]

lemma tick_log {k : Hy ℝ} (h : Ev (k ∈ dyads)) :
    Real.log (2+k) ≲[loss] 1 := by
  have hs := h.mono fun h => dyads_size h
  rw [ev_and] at hs
  unfold loss
  have hM : Huge 0 M⁻¹ := by
    intro x hx
    obtain ⟨a,ha⟩ := std_zero_iff.mp hx
    price [ha]
  rw [Budget.bound_one,hM.subpow_ok_iff]
  intro ε he hp
  obtain ⟨a,ha⟩ := std_zero_iff.mp he
  price [ha,hp,hs]

def tick (pr : Profiles) {k : Hy ℝ} {s : Hy Tile} (hk : Ev (k ∈ dyads))
    (hs : Ev (s.Shape k)) : Tick :=
  let h := hk.mono fun h => (dyads_size h).1
  ⟨s, k, pr, hs, hk, h, Salt.aperture h (.of_forall le_rfl)
    (hs.mono fun h => ⟨h.pos,h.hi⟩), tick_log hk⟩

section
omit [Request] [Design] [Scene]

private lemma band_support {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : band k ξ ≠ 0) :
    rad ξ ∈ Set.Icc (k/2) (2*k) := by
  have e := Set.Ioo_subset_Icc_self (CutAPI.bumpBand_support hk h)
  rwa [abs_of_nonneg (rad_nonneg _)] at e

private lemma band_cd : ContDiff ℝ ∞ (fun ξ : V 4 => bumpBand (rad ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hz : ξ = 0
  · subst ξ
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    have h := continuous_rad.continuousAt (x := (0:V 4))
    filter_upwards [h.eventually (gt_mem_nhds (show _ < 1/2 by norm_num [rad_zero]))] with ξ hξ
    by_contra hn
    exact hξ.not_ge (band_support one_pos (ξ := ξ) (by simpa [band])).1
  exact CutAPI.bumpBand_smooth.contDiffAt.comp _ (contDiffAt_rad hz)

private lemma vent_one {k : ℝ} (hk : 0 < k) {ξ : V 4} (h : band k ξ ≠ 0) :
    ventProfile (rad ξ / k) = 1 := by
  obtain ⟨l,r⟩ := band_support hk h
  apply CutAPI.ventProfile_one
  exact ⟨(le_div_iff₀ hk).mpr (by linarith), (div_le_iff₀ hk).mpr (by linarith)⟩

lemma profiles : Profiles where
  band_cd := band_cd
  broad_cd := wideRing_contDiff
  band_support := band_support
  broad_support hk _ h := Set.Ioo_subset_Icc_self (wideRing_support_scale hk h)
  broad_one hk _ h := by
    obtain ⟨l,r⟩ := band_support hk h
    exact wideRing_one_scale hk ⟨by linarith, by linarith⟩
  vent_one := vent_one

end

/-! ## The uniform constant -/

end

theorem provideGlaze
    [Kit] [KitSym] [RawKit] [ResidualSym]
    [StageCost] [StageDuo]
    [LocalGeoAPI] [BaseAPI] [KernelAPI] [SnapAPI]
    [StationAPI] [RawStation] [RawBasic]
    [StirAPI] [BandsAPI] [ExtractionBandsAPI] [ThroughAPI]
    [KitSymOK] [TieSymOK] [ResidualSymOK] :
    GlazeAPI where
  uniform j := by
    have law := ground (.of_forall kitSize_pos) kitSize_small
    refine High.uniform (p := fun C => ∀ (s : Tile) (k : ℝ), k ∈ dyads → s.Shape k →
      (∃ g, Single j C s k (bothSolder pump) opK g ∧
        Single j C s k (fun _ => 1) opEmpty g ∧ SingleDiff j C s k g) ∧
      (∀ o, testable k o → ∃ f, PairedReply j C s k (bothSolder pump) o f)) ?_
    intro C c
    simp only [ev_forall, ev_imp, ev_and]
    intro s k hk hs
    let t := tick profiles hk hs
    constructor
    · filter_upwards [t.single law j c true, t.single law j c false, t.diff law j c] with m h f d
      exact ⟨_,h,f,d⟩
    intro o ho
    filter_upwards [t.pair law j c true ho] with m h
    exact ⟨_,h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Glazier.provideGlaze

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Glazier
