module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Close
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieGlazierDeck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VPrice

/-!
# Lipschitz estimates at the exchange scale

Here we prove `CloseAPI` (ADS Xray). For the kernel estimate we prove
the frequency-jet variant needed later for the tie kernel replacement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix FilterAll Ultra.Auction

open Ultra Micro RM Years Action
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

/-! ## Low leg

For fields in the exchange band, recover them by a bounded number
of LP selectors (the tray). This works just as well at small `k`,
without a separate low-frequency case. Use the mixed-norm calculus
of Slots on these selectors and variants with projection or frame
derivative. `PS` packages the relevant estimates/summation.
-/

namespace Exchange

variable [Request] [Design] [Scene]
variable {I : Type} [Fintype I]

structure PS (S P : Hy ℝ) (x : Hy (CField I)) : Prop where
  slice (t : Hy ℝ) : OBall faint 1 (atTime x t) S
  point (y : Hy ESU) : ‖toFn x y‖ ≲[faint] P

namespace PS

variable {S P S' P' : Hy ℝ} {x x' : Hy (CField I)}

lemma of_lit [BaseAPI] [TimeAPI] (hl : Ev (Lit x))
    (hs : ∀ t : Hy ℝ, wnorm 1 (atTime x t) ≲[faint] S)
    (hp : ∀ y : Hy ESU, ‖toFn x y‖ ≲[faint] P) : PS S P x :=
  ⟨fun t => RBall.iff.mpr ⟨filter_all _ => ((¡hl).slice t).fits, hs t⟩, hp⟩

lemma mono (h : PS S P x) (hs : S ≲[faint] S') (hp : P ≲[faint] P') : PS S' P' x :=
  ⟨fun t => (h.slice t).trans hs, fun y => (h.point y).trans hp⟩

lemma congr (h : PS S P x) (he : Ev (x = x')) : PS S P x' where
  slice t := (h.slice t).congr (filter_all _ => by rw [¡he])
  point y := .trans (.of_ev_eq (filter_all _ => by rw [¡he])) (h.point y)

lemma rsmul (h : PS S P x) (a : Hy ℝ) : PS (a * S) (a * P) (a • x) where
  slice t := ((h.slice t).rsmul (.refl a)).congr
    (.of_forall (congrFun (atTime.map_smul_of_tower a x) t).symm)
  point y := by
    simp only [LinearMap.map_smul_of_tower, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact .mul (by aprice []) (h.point y)

lemma sum {J : Type} [Fintype J] {x : Hy (J → CField I)} (h : ∀ j, PS S P (x j)) :
    PS S P (∑ j, x j) where
  slice t := by
    simp only [map_sum, Finset.sum_apply]
    exact RBall.sum fun j _ => (h j).slice t
  point y := by
    simp only [map_sum, Finset.sum_apply]
    classical
    induction Finset.univ (α := J) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, norm_zero]; exact .zero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
        (((h j).point y).add ih)

end PS

variable {k A : Hy ℝ} {v : Hy RawField}

/-- Sufficient selector tests. -/
structure Test (k A : Hy ℝ) (v : Hy RawField) : Prop where
  one : Ev (1 ≤ k)
  finite : Ev (FinSupp v)
  support : Ev (traySupport k v)
  test {p : Hy ℝ} {J : Type} [Fintype J] {O : Hy (COp RawIx J)} {a : Hy (FSym RawIx J)}
    (hp : p ≐ k) (h : Selector p O a) :
    PS (Real.sqrt k * A) (k ^ 2 * A) (O v)

namespace Test

variable [CutAPI]

lemma tray_lift (hv : Test k A v) (F : Hy (RawField →ₗ[ℂ] CField I)) {S P : Hy ℝ}
    (hh : ∀ {p : Hy ℝ}, Ev (1 ≤ p) → p ≐ k → PS S P (F (cut p v))) :
    PS S P (F v) := by
  have lift (j : Fin 81) : PS S P (F (cut (tray k j) v)) := by
    refine hh (filter_all _ => (tray_size (¡hv.one) j).1) ⟨?_, ?_⟩
    · refine Bound.of_at (2^80) ?_
      filter_upwards [hv.one] with _ hk
      obtain ⟨hp, -, h⟩ := tray_size hk j
      rwa [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    · refine Bound.of_at (2^40) ?_
      filter_upwards [hv.one] with _ hk
      obtain ⟨hp, h, -⟩ := tray_size hk j
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact (div_le_iff₀' (by positivity)).mp h
  refine (PS.sum lift).congr ?_
  filter_upwards [hv.one, hv.support] with _ hk hs
  rw [← map_sum, tray_sum hk hs]

variable [BandsAPI]

lemma raw (hv : Test k A v) : PS (Real.sqrt k * A) (k ^ 2 * A) v :=
  hv.tray_lift LinearMap.id fun hp eqp => hv.test eqp (BandsAPI.cut hp)

variable [KitSym] [RawKit] [ExtractionBandsAPI]

lemma phase (hv : Test k A v) :
    PS (Real.sqrt k * A) (k ^ 2 * A) (projectPhase v) := by
  apply hv.tray_lift projectPhase.run
  intro p hp eqp
  exact (hv.test eqp (BandsAPI.cut hp).phase).congr
    (filter_all _ => MatOp.mul_ap_finSupp (¡hv.finite) ..)

lemma conn (hv : Test k A v) :
    PS (A / Real.sqrt k) (k * A) (projectConn v) := by
  apply hv.tray_lift projectConn.run
  intro p hp eqp
  have h := (hv.test eqp (BandsAPI.cut hp).conn).rsmul p⁻¹
  refine (h.mono ?_ ?_).congr ?_
  · aprice [eqp, hv.one]
  · aprice [eqp, hv.one]
  filter_upwards [hp, hv.finite] with _ hp hf
  rw [MatOp.smul_ap, MatOp.mul_ap_finSupp hf, inv_smul_smul₀ (by positivity)]

lemma frame_conn (hv : Test k A v) (j : Fin 4) :
    PS (Real.sqrt k * A) (k ^ 2 * A) (frameOp j (projectConn v)) := by
  apply hv.tray_lift ((frameOp j).run.comp projectConn.run)
  intro p hp eqp
  refine (hv.test eqp ((BandsAPI.cut hp).conn.frame j)).congr ?_
  filter_upwards [hp, hv.finite] with _ hp hf
  rw [MatOp.smul_ap, MatOp.mul_ap_finSupp hf, MatOp.smul_ap, MatOp.mul_ap_finSupp hf,
    LinearMap.map_smul_of_tower, inv_smul_smul₀ (by positivity)]
  rfl

end Test
end Exchange

lemma nearest_period [Period] (y z : ESU) :
    ∃ n : ℤ, dist y (ESU.shift (n • Period.len) z) = cdist y z := by
  obtain ⟨n, hn⟩ := exists_fold (y.1 - z.1)
  refine ⟨-n, ?_⟩
  change max |y.1 - (z.1 + (-n) • Period.len)| (dist y.2 z.2) = _
  rw [neg_smul, ← sub_eq_add_neg, sub_sub_eq_add_sub]
  rw [cdist, arc, hn, add_sub_right_comm]

lemma constancy {I : Type} [Finite I] (i : Hy I) : ∃ j : I, Ev (i = j) :=
  Ultrafilter.eventually_exists_iff.mp (Ev.of_forall ⟨_, rfl⟩)

lemma periodic_lip [HPeriod] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : Budget} {A : Hy ℝ} {f : Hy (ESU → E)} (hd : Ev (Cm ESU 1 f)) (hp : Ev (Per f))
    (h : ∀ (j : Fin 4) (x : Hy ESU), ‖Ederiv j f x‖ ≲[b] A) (y z : Hy ESU) :
    ‖f y - f z‖ ≲[b] A * cdist y z := by
  obtain ⟨C, hC, -, hu⟩ := b.uniform (fun _ => True)
    (fun p : Fin 4 × ESU => ‖Ederiv p.1 f p.2‖) (fun _ => A) (by
      intro p _
      obtain ⟨j, hj⟩ := constancy p.1
      exact .trans (.of_ev_eq (filter_all _ => by rw [¡hj])) (h j p.2))
  have bound : Ev (‖f y - f z‖ ≤ 9 * (C * |A|) * cdist y z) := by
    filter_upwards [hu, hd, hp] with _ hu hd hp
    obtain ⟨n, hn⟩ := nearest_period y z
    rw [← dist_eq_norm_sub, ← hn, ← hp.zshift n z]
    exact ESU.dist_le_of_Ederiv hd (fun j x => le_trans (le_abs_self _) (hu (j, x) trivial)) _ _
  aprice [bound, hC]

namespace Exchange

section
variable [HPeriod] {I J : Type}

lemma smooth_bound {X : Hy (COp I J)} {m : ℝ} (h : Smooth .base 1 m X) (s : ℝ) :
    OMB .base (full (s + m)) (full s) X 1 := by
  simpa only [gainWord, List.map_nil, List.sum_nil, sub_zero, adWord_nil, Lane.wt] using
    (h.test le_rfl [] (by simp)).bound s

lemma smooth_output {x : Hy (CField I)} (hx : Ev (FinSupp x))
    {X : Hy (COp I J)} {m : ℝ} (h : Smooth .base 1 m X) (s : ℝ) :
    Ev (Fits (full s) (X x)) := by
  filter_upwards [RBd.maps (smooth_bound h s), hx] with _ hh hf
  exact hh.ap (hf.fits _)

variable [BaseAPI] [Fintype I]

lemma lit_fits {x : Hy (CField I)} (h : ∀ s : ℝ, Ev (Fits (full s) x)) : Ev (Lit x) := by
  filter_upwards [h 0, h 3] with _ h g
  exact ⟨by simpa using h, continuous_toFn g⟩

lemma lit_fin {x : Hy (CField I)} (h : Ev (FinSupp x)) : Ev (Lit x) :=
  lit_fits (fun _ => filter_all _ => (¡h).fits _)

end

variable [Request] [Design] [Scene] [CutAPI] [BaseAPI]
variable {k A : Hy ℝ} {v : Hy RawField}

lemma Test.short [BandsAPI] [KitSym] [RawKit] [ExtractionBandsAPI] [ExtractionCost]
    (h : Test k A v) : Short k A v where
  lit := lit_fin h.finite
  phase_lit := lit_fits (smooth_output h.finite ExtractionCost.phase_smooth)
  conn_lit := lit_fits (smooth_output h.finite ExtractionCost.conn_smooth)
  point := h.raw.point
  slice t := (h.raw.slice t).norm
  phase_point := h.phase.point
  phase_slice t := (h.phase.slice t).norm
  conn_point := h.conn.point
  conn_slice t := (h.conn.slice t).norm
  conn_lip := by
    have hf := smooth_output h.finite ExtractionCost.conn_smooth
    apply periodic_lip _ (.of_forall (toFn_per _))
    · intro j x
      refine .trans (.of_ev_eq ?_) ((h.frame_conn j).point x)
      filter_upwards [hf 4] with _ h4
      rw [Ederiv_toFn h4]
    · filter_upwards [hf ((1 : ℕ) + 3)] with _ h4
      exact cm_toFn h4

omit [BaseAPI] in
lemma cut_support (hk : Ev (1 ≤ k)) (hv : Ev (∃ w, cut k w = v)) :
    Ev (FinSupp v) ∧ Ev (traySupport k v) := by
  constructor <;> filter_upwards [hv, hk] with _ hv hk <;> obtain ⟨w, he⟩ := hv <;> rw [← he]
  · exact (cut_laws hk).finite.ap w
  · intro i hi
    obtain ⟨_, h, -⟩ := exists_of_ap_ne hi
    have hi := (cut_laws hk).symm h
    exact ⟨le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num))
        ((cut_laws hk).lower hi),
      ((cut_laws hk).upper hi).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

variable [LampAPI] [TimeAPI]

omit [CutAPI] [BaseAPI] [TimeAPI] in
lemma selector_lamp {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp RawIx I)}
    {a : Hy (FSym RawIx I)} (h : Selector p O a) : Lamp faint 1 p O := by
  have hs := (h.snap 8 0).swift
  exact LampAPI.swift ⟨hs.reg, fun x y => (hs.bound x y).mono (by aprice [])⟩ h.one_le le_rfl

lemma test_slice (hk : Ev (1 ≤ k)) (hv : Ev (∃ w, cut k w = v))
    (hs : ∀ t : Hy ℝ, wnorm 1 (atTime v t) ≲[faint] Real.sqrt k * A) : Test k A v := by
  obtain ⟨hf, ht⟩ := cut_support hk hv
  refine ⟨hk, hf, ht, ?_⟩
  intro p J _ O a hp h
  have l := selector_lamp h
  have hh := lit_fin hf
  exact (PS.of_lit (l.lit (hh.mono (fun h => h.fits))) (l.slice hh hs)
    (l.point_of_slice hh hs)).mono (by aprice []) (by aprice [hk, hp, h.one_le])

lemma test_l2 (hk : Ev (1 ≤ k)) (hv : Ev (∃ w, cut k w = v))
    (hs : wnorm 1 v ≲[faint] A) : Test k A v := by
  obtain ⟨hf, ht⟩ := cut_support hk hv
  refine ⟨hk, hf, ht, ?_⟩
  intro p J _ O a hp h
  have m := (selector_lamp h).of_l2 (hf.mono (fun h => h.fits _)) hs
  refine (PS.of_lit m.lit m.slice m.point).mono ?_ ?_ <;> aprice [hk, hp, h.one_le]

lemma test_plain [BandsAPI] [Stage] [KitSym] [Kit] [SlotAPI] (hk : Ev (1 ≤ k)) (hp : k ≲[coarse] 1)
    {x : Hy RunField} (hx : Modest x) : Test k 1 (cut k (injectPair x)) :=
  test_slice hk (.of_forall ⟨_, rfl⟩) fun t =>
    ((hx.price (BandsAPI.cut hk) hp .plain).slice t).trans (by aprice [hk])

end Exchange

/-! ## Kernel Lipschitz and its jet form

Use joint coordinates in source point (unit `1/k`), solder (unit one)
and frequency parameter (unit `1/(k R)`). Near admissible centers
we have a single germ estimate in these coordinates, so the
difference estimate will follow by a chord.
-/

namespace Joint
open scoped Ultra.Grow Ultra.JGrow

open Matrix

abbrev Ambient := ℝ × V 4
abbrev Space := Ambient × Mat 4 4 × V 4
local notation "Smooth" => SmoothJetAt Budget.base
local notation "Jet" => CapJet Budget.base

def emb (y : ESU) : Ambient := (y.1, y.2.1)

lemma emb_sub (y z : ESU) : ‖emb y - emb z‖ = dist y z := (dist_eq_norm_sub _ _).symm

def normalize (q : V 4) : V 4 := (sph.toSph q).1

lemma unit_snd (y : Hy ESU) : ‖y.2.1‖ ≐ 1 := by
  have hr : Ev (rad y.2.1 = 1) := .of_forall (sph.rad_incl _)
  aprice [hr, Deck.rad_equiv y.2.1]

lemma normalize_smooth {q : Hy (V 4)} (hq : ‖q‖ ≐ 1) : Smooth 1 normalize q := by
  obtain ⟨C, hC⟩ := bound_one_iff.mp hq.1
  obtain ⟨D, -, hD⟩ := hq.2
  refine JAt.of_compact ((isCompact_closedBall (0 : V 4) C).inter_right
    (isClosed_le (continuous_const (y := 1)) (continuous_norm.const_mul D))) ?_ ?_
  · rintro v ⟨-, hv : 1 ≤ D * ‖v‖⟩
    have hn : v ≠ 0 := by rintro rfl; norm_num at hv
    exact cmAt_flat_iff.mp <| CmAt.comp _ sph.cm_incl.cmAt (sph.cdAt_toSph hn)
  · filter_upwards [hC, hD] with _ hc hd
    exact ⟨mem_closedBall_zero_iff.mpr (le_trans (le_abs_self _) hc), by simpa using hd⟩

/-- Beam path in ambient coordinates through a general near-sphere point. -/
lemma path {y : Hy Ambient} (hy : ‖y.2‖ ≐ 1) :
    BeamPath .base (fun v => Deck.back (y + v)) := by
  change Jet 1 (fun v : Ambient =>
    (y.1 + v.1 - (y.1 + 0), normalize (y.2 + v.2)))
  simp only [add_zero, add_sub_cancel_left]
  have n : Smooth 1 normalize (y.2 + (0 : Ambient).2) := by
    simpa using normalize_smooth hy
  jgrow [n, hy.1]

/-- Small displacement in source coordinates. -/
lemma back_near (y : Hy ESU) {v : Hy Ambient} (hv : ‖v‖ ≺ 1) :
    dist (Deck.back (emb y + v)) y ≲ ‖v‖ := by
  have hn : ‖normalize (y.2.1 + v.2) - normalize y.2.1‖ ≲[Budget.base] 1 * ‖y.2.1 + v.2 - y.2.1‖ := by
    refine Deck.jet_lip fun z hz => (normalize_smooth ?_).jet
    have h := Deck.on_segment hz y.2.1
    simp only [add_sub_cancel_left, sub_self, norm_zero] at h
    vgrow! [unit_snd y, h, hv]
  simp only [add_sub_cancel_left, one_mul, Budget.bound_base] at hn
  have he : Ev (dist (Deck.back (emb y + v)) y =
      ‖(v.1, normalize (y.2.1 + v.2) - normalize y.2.1)‖) := by
    refine .of_forall ?_
    intro
    have hy : normalize y.2.1 = y.2.1 := congrArg Subtype.val (sph.toSph_incl y.2)
    rw [← emb_sub, hy]
    simp only [emb, Deck.back, Prod.fst_add, Prod.snd_add, Prod.mk_sub_mk, add_sub_cancel_left]
    rfl
  vgrow [hn, he]

variable {k : Hy ℝ} {s : Hy Tile} {e : Hy (Mat 4 4)} {π : Hy (V 4)}

/-- Observe a unit-scale jet after the smaller displacement. -/
lemma small {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Hy (Ambient → F)} (hf : Jet 1 f) (hk : k⁻¹ ≲ 1) :
    Jet k⁻¹ (fun v : Space => f (k⁻¹ • v.1) - f 0) := by
  refine (Deck.jet_comp_sub (B := 1) (A := k⁻¹) (f := fun v : Space => k⁻¹ • v.1)
    (g := fun _ => 0) (h := f) ?_ ?_ .zero ?_).mono (by aprice [])
  · simp only [sub_zero]; jgrow []
  · jgrow [hk]
  · intro z hz
    apply hf.congr_point
    filter_upwards [hz] with _ hz
    exact Eq.symm (by simpa using hz)

def source (k : ℝ) (y : Ambient) (v : Space) : ESU :=
  Deck.back (y + k⁻¹ • v.1)

lemma source_zero (k : ℝ) (y : Ambient) : source k y 0 = Deck.back y := by simp [source]

lemma beam {y : Hy Ambient} (hy : ‖y.2‖ ≐ 1) (hk : k⁻¹ ≲ 1) : BeamPath .base (source k y) := by
  unfold source BeamPath
  have g := path hy
  unfold BeamPath at g
  simpa using JAt.comp_left (show Jet 1 (fun v : Space => k⁻¹ • v.1) by jgrow [hk])
    (g.congr_point (.of_forall (by simp)))

def angle (s : Tile) (k : ℝ) (π : V 4) (v : Space) : V 4 :=
  π + (k * s.R)⁻¹ • v.2.2

lemma angle_zero (s : Tile) (k : ℝ) (π : V 4) : angle s k π 0 = π := by simp [angle]

structure Shape (s : Hy Tile) (k : Hy ℝ) : Prop where
  k_one : Ev (1 ≤ k)
  kR : Ev (1 ≤ k * s.R)
  radius : Ev (s.R ≤ 1)

namespace Shape

lemma near (h : Shape s k) : k⁻¹ ≲ (k * s.R)⁻¹ := by aprice [h.k_one, h.kR, h.radius]
lemma scale (h : Shape s k) : (k * s.R)⁻¹ ≲ 1 := by aprice [h.kR]
lemma low (h : Shape s k) : k⁻¹ ≲ 1 := h.near.trans h.scale

lemma aperture (h : Shape s k) : (k * s.R)⁻¹ ≲ s.aperture k := by
  unfold Tile.aperture
  aprice [h.kR]

lemma cap (h : Shape s k) : CapScales k (s.aperture k) := by
  unfold Tile.aperture
  constructor <;> aprice [h.k_one, h.kR, h.radius]

section
variable [HPeriod] [LocalGeoAPI] {y : Hy Ambient} (h : Shape s k)
include h

lemma tight (hy : ‖y.2‖ ≐ 1) (hOn : Ev (OnDeck s.chart (Deck.back y))) {x : Hy ESU}
    (hx : Ev (OnDeck s.chart x)) :
    Tight .base k (fun _ => 1) (fun v => s.chart.focus x - s.chart.focus (source k y v)) where
  starts := .of_forall rfl
  linear := by jgrow []
  small := by
    filter_upwards [hx, hOn] with _ hx hy
    rw [source_zero]
    exact (norm_sub_le ..).trans ((add_le_add hx.norm_le hy.norm_le).trans (by norm_num))
  residual := by
    have hz : Ev (OnDeck s.chart (Deck.back (y + 0))) := by simpa using hOn
    have hg := small ((path hy).focus hz) h.low
    simp only [transpose_one, one_mulVec, sub_sub_sub_cancel_left, source_zero]
    simpa only [neg_sub, add_zero] using! (hg.neg.mono
      (show k⁻¹ ≲[Budget.base] k⁻¹ + ‖s.chart.focus x - s.chart.focus (Deck.back y)‖ ^ 2 by
        aprice [h.k_one]))

/-- The frequency deformation tracks with identity `L`: both
the frequency increment and the error from changing the frame
definition have jet cost at most the aperture. -/
lemma tracks (hy : ‖y.2‖ ≐ 1) (hOn : Ev (OnDeck s.chart (Deck.back y))) (hp : ‖π‖ ≐ 1) :
    TracksAxis .base (s.aperture k) (fun _ => 1)
      (fun v => s.chart.freq (s.chart.focus (source k y v))) (angle s k π) := by
  refine ⟨?_, fun _ => 1, .of_forall rfl, by jgrow [], ?_⟩
  · have hn : Ev (‖π‖ ≠ 0) := by aprice [hp]
    simpa [angle_zero] using hn
  simp only [angle_zero, one_smul, mul_one, source_zero]
  have hz : Ev (OnDeck s.chart (Deck.back (y + 0))) := by simpa using hOn
  have hF := ((path hy).focus hz).comp_left
    (Deck.freq_jet .base s.chart (deck_bound hz))
  have hC := (Deck.cot_equiv s.chart (deck_bound hOn) π).1.trans hp.1
  have hD := (hF.map mulVecB).clm_apply (.const (Budget.bound_base.mpr hC))
  simp only [mul_one] at hD
  have hsmall := small hD h.low
  have ha : Jet (k * s.R)⁻¹ (fun v : Space => (k * s.R)⁻¹ • v.2.2) := by jgrow []
  refine ((ha.sub (hsmall.mono (Budget.bound_base.mpr h.near))).mono
    (show (k * s.R)⁻¹ ≲[Budget.base] s.aperture k * ‖π‖ by aprice [hp, h.aperture])).congr
    (.of_forall (.of_eq ?_))
  funext v
  simp only [mulVecB_apply, mulVec_mulVec, add_zero, Patch.freq_cot, one_mulVec]
  rw [angle, source, inv_eq_right_inv (Patch.freq_cot ..), sub_sub_eq_add_sub, add_comm π]

end

lemma radius_pos (h : Shape s k) : Ev (0 < s.R) := by aprice [h.kR, h.k_one]

lemma dye_cost [HPeriod] [LocalGeoAPI] (h : Shape s k) (n : ℕ) (x y : Hy ESU) :
    k ^ 3 / (1 + k * s.aperture k * cdist x y)^n ≲ k ^ 3 * dye n s.R x y := by
  have hn : Ev (0 ≤ cdist x y) := .of_forall (cdist_nonneg ..)
  unfold dye
  aprice [hn, h.radius_pos, h.k_one, h.aperture, h.cap.a_pos]

end Shape

section
variable [HPeriod] [LocalGeoAPI] {y z : Hy ESU} {R : Hy ℝ}

lemma dye_transport (n : ℕ) (hr : Ev (0 < R)) (x : Hy ESU) (h : cdist y z ≲ R) :
    dye n R x y ≲ dye n R x z := by
  have ht : Ev (cdist x z ≤ cdist x y + cdist y z) := .of_forall (cdist_triangle ..)
  have hn (w : Hy ESU) : Ev (0 ≤ cdist x w) := .of_forall (cdist_nonneg ..)
  unfold dye
  aprice [ht, hn y, hn z, hr, h]

end

/-- Kernel in joint coordinates. -/
def chart [Period] [TieSym] (s : Tile) (k : ℝ) (e : Mat 4 4) (x : ESU)
    (y : Ambient) (π : V 4) (v : Space) :=
  bridge s k (e + v.2.1) x (source k y v) (angle s k π v)

lemma per_bridge [Period] [TieSym] [LocalGeoAPI] (s : Tile) (k : ℝ)
    (e : Mat 4 4) (x : ESU) : Per (bridge s k e x) := by
  intro y
  funext π
  simp only [bridge, Tile.covector, s.per_curtain y, s.chart.per_focus y]
  rfl

variable [Request] [Design] [Scene] [Stage] [TieSym] [PhysicalBeamAPI] [LocalGeoAPI]

namespace Shape
open scoped Ultra.VPrice

lemma chart_jet (h : Shape s k) (n : ℕ) (he : ‖e - 1‖ ≺ 1)
    (hp : ‖π‖ ≐ 1) (x : Hy ESU) {y : Hy Ambient} (hy : ‖y.2‖ ≐ 1) :
    Jet (k ^ 3 * dye n s.R x (Deck.back y)) (chart s k e x y π) := by
  refine (PhysicalBeamAPI.bridge_jet s h.cap ?_ (beam hy h.low) ?_ ?_ ?_ n).mono ?_
  · simp only [BeamPath, sub_self]
    refine JAt.prodMk .zero (.const (Budget.bound_base.mpr (unit_snd x).1))
  · simpa using he
  · have h₀ : ‖e‖ ≲ 1 := by vgrow! [he]
    jgrow [h₀]
  · simp only [source_zero]
    intro hon
    exact ⟨fun _ => 1, h.tight hy (hon.mono (·.2)) (hon.mono (·.1)),
      h.tracks hy (hon.mono (·.2)) hp⟩
  · simpa only [source_zero, Budget.bound_base] using h.dye_cost n x (Deck.back y)

lemma chart_near (h : Shape s k) (n : ℕ) (he : ‖e - 1‖ ≺ 1)
    (hp : ‖π‖ ≐ 1) (x y : Hy ESU) {v : Hy Space} (hv : ‖v‖ ≺ 1) :
    Smooth (k ^ 3 * dye n s.R x y) (chart s k e x (emb y) π) v := by
  have he' : ‖e + v.2.1 - 1‖ ≺ 1 := by
    simp only [add_sub_right_comm]
    vgrow [he, hv]
  have hp' : ‖angle s k π v‖ ≐ 1 := by
    unfold angle
    vgrow! [hp, h.scale, hv]
  have hy' : ‖(emb y + k⁻¹ • v.1).2‖ ≐ 1 := by
    change ‖y.2.1 + k⁻¹ • v.1.2‖ ≐ 1
    vgrow! [unit_snd y, hv, h.low]
  have hm : cdist (Deck.back (emb y + k⁻¹ • v.1)) y ≲ s.R := by
    refine .trans (.of_le (.of_forall (cdist_nonneg ..)) (.of_forall (cdist_le_dist ..))) ?_
    refine (back_near y (by vgrow [hv, h.low])).trans ?_
    avprice [hv, h.kR, h.k_one]
  have hg := (h.chart_jet n he' hp' x hy').mono (.mul (.refl _)
    (Budget.bound_base.mpr (dye_transport n h.radius_pos x hm)))
  have hd : Smooth 1 (fun w => w - v) v := by jgrow [hv]
  refine (hd.comp_left (hg.congr_point (.of_forall (by simp)))).congr (.of_forall (.of_eq ?_))
  funext w
  simp [chart, angle, source, smul_sub, add_assoc]

end Shape

/-- Kernel in frequency coordinates, unit `1/(k R)`. -/
def spray [Period] (s : Tile) (k : ℝ) (e : Mat 4 4) (x y : ESU) (π u : V 4) :=
  bridge s k e x y (π + (k * s.R)⁻¹ • u)

namespace Shape

lemma spray_jet (h : Shape s k) (n : ℕ) (he : ‖e - 1‖ ≺ 1)
    (hp : ‖π‖ ≐ 1) (x y : Hy ESU) :
    Jet (k ^ 3 * dye n s.R x y) (spray s k e x y π) := by
  have hi : Jet 1 (fun u => ((0, 0, u) : Space)) :=
    .prodMk .zero (.prodMk .zero (by jgrow []))
  refine (hi.comp_left (h.chart_near n he hp x y ?_)).congr (.of_forall (.of_eq ?_))
  · change ‖(0 : Space)‖ ≺ 1
    simp only [norm_zero]; aprice []
  · funext u; simp [chart, spray, angle, source, emb, Deck.back_val]

variable {e' : Hy (Mat 4 4)} {π' : Hy (V 4)}

lemma spray_diff (h : Shape s k) (n : ℕ) (he : ‖e - 1‖ ≺ 1) (he' : ‖e' - 1‖ ≺ 1)
    (hp : ‖π‖ ≐ 1) (hp' : ‖π'‖ ≐ 1) (x y y' : Hy ESU) :
    Jet (k ^ 3 * (dye n s.R x y + dye n s.R x y') *
        (k * cdist y y' + ‖e - e'‖ + k * s.R * ‖π - π'‖))
      (fun u => spray s k e x y π u - spray s k e' x y' π' u) := by
  let χ : Hy ℝ := k * cdist y y' + ‖e - e'‖ + k * s.R * ‖π - π'‖
  change Jet (k ^ 3 * (dye n s.R x y + dye n s.R x y') * χ) _
  have pos (w : Hy ESU) : Ev (0 ≤ dye n s.R x w) := by
    filter_upwards [h.radius_pos] with _ hr
    have := cdist_nonneg x w
    unfold dye
    positivity
  by_cases hb : 1 ≲ χ
  · refine JAt.sub ((h.spray_jet n he hp x y).mono ?_) ((h.spray_jet n he' hp' x y').mono ?_)
      <;> aprice [hb, pos y, pos y']
  let m : Hy ℤ := (nearest_period y y').choose
  let z : Hy ESU := ESU.shift (m • Period.len) y'
  let d : Hy Space := (k • (emb y - emb z), e - e', (k * s.R) • (π - π'))
  have hd : ‖d‖ ≲ χ := by
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [h.k_one, h.kR] with _ hk hkr
    have heq : dist y z = cdist y y' := (nearest_period y y').choose_spec
    have hn := cdist_nonneg y y'
    change max ‖k • (emb y - emb z)‖ (max ‖e - e'‖ ‖(k * s.R) • (π - π')‖)
        ≤ k * cdist y y' + ‖e - e'‖ + k * s.R * ‖π - π'‖
    rw [norm_smul, norm_smul, emb_sub, heq, Real.norm_of_nonneg (zero_le_one.trans hk),
      Real.norm_of_nonneg (zero_le_one.trans hkr)]
    exact max_le ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right
      (by positivity))) (max_le ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left (by positivity)))
  have ht : ‖d‖ ≺ 1 := by aprice [hd, hb]
  have hi : Jet 1 (fun u => ((0, 0, u) : Space)) := .prodMk .zero (.prodMk .zero (by jgrow []))
  refine ((Deck.jet_comp_sub (A := χ) (B := k ^ 3 * dye n s.R x y)
    (h := chart s k e x (emb y) π) ?_ hi (hi.sub (.const ?_ : Jet 1 (fun _ => d))) ?_).mono
    ?_).congr ?_
  · simp only [sub_sub_cancel]
    exact .const (Budget.bound_base.mpr hd)
  · aprice [ht]
  · intro v hv
    apply h.chart_near n he hp
    change Ev (v ∈ segment ℝ 0 (0 - d)) at hv
    have hv' := Deck.on_segment hv 0
    simp only [sub_zero, norm_zero, zero_sub, norm_neg, zero_add] at hv'
    aprice [hv', ht]
  · aprice [pos y, pos y']
  filter_upwards [h.k_one, h.kR] with _ hk hkr
  apply Filter.EventuallyEq.of_eq
  funext u
  simp only [spray, chart, angle, source, d, smul_zero, add_zero, Prod.fst_sub, Prod.snd_sub]
  have eq {F : Type} [AddCommGroup F] (a b c : F) : a + (b - (a - c)) = c + b := by
    rw [sub_sub_eq_add_sub, add_comm a, sub_add_cancel, add_comm]
  have back (q : ESU) : Deck.back (emb q) = q := Deck.back_val q
  rw [eq, smul_sub, smul_zero, inv_smul_smul₀ (by positivity), eq, add_zero, add_zero, back, back,
    smul_sub, inv_smul_smul₀ (by positivity), eq,
    show bridge s k e' x z = _ from (per_bridge s k e' x).zshift m y']

end Shape
end Joint

lemma closeAPI [Request] [Design] [Scene] [Stage] [KitSym] [RawKit] [Kit] [TieSym]
    [BaseAPI] [TimeAPI] [LocalGeoAPI] [ExtractionCost] [CutAPI] [BandsAPI] [ExtractionBandsAPI]
    [SlotAPI] [LampAPI] [PhysicalBeamAPI] : CloseAPI where
  short hx _ hk hp := (Exchange.test_plain hk hp hx).short
  of_slice hk _ hv hs := (Exchange.test_slice hk hv hs).short
  of_l2 hk _ hv hs := (Exchange.test_l2 hk hv hs).short
  bridge_price hk hkr hr n _ he _ hp x y := by
    simpa only [Joint.spray, smul_zero, add_zero, Budget.bound_base] using
      (Joint.Shape.spray_jet ⟨hk, hkr, hr⟩ n he hp x y).val
  bridge_lip hk hkr hr n _ _ he he' _ _ hp hp' x y y' := by
    simpa only [Joint.spray, smul_zero, add_zero, Budget.bound_base] using
      (Joint.Shape.spray_diff ⟨hk, hkr, hr⟩ n he he' hp hp' x y y').val

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Diag.closeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag
