module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPhaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicProof

/-!
# Palette transformations on tiles

Geometric proofs for `PaletteTheory` (ADS qecho).

* Center and rectangle rules
* Refining palettes
* Passage from single charges to fields
* Comoving tests through boxes; motion of families
* Restriction to wall; general pullback
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Plan

open ZoomCalc Wave Rays

/-! ## Rectangle geometry

Outside the center our rectangle criterion uses larger boxes to
simplify checking sufficient conditions. In the center we verify
that the rectangles correspond exactly to the core discs.
-/

section

variable [Zoom] {x y : KESU} {a : ℝ}

theorem angular_strict {L : K → K} {a : ℝ} (hL : Width L)
    (hc : χ y = χ x) (ht : y.1 = x.1) (hn : High a (n y - n x)) :
    y ∈ Box.strict L a x := by
  by_cases h : Core L x
  · obtain ⟨b, hw⟩ := hL.exactAt x.1
    rw [Box.strict_core_iff h, hw.div_high_iff, hw.inv_smul_high_iff, ht, sub_self]
    obtain ⟨p, hp, he⟩ := hn
    refine ⟨.zero, _, add_lt_add_left hp b, price_val_sub (by rw [hc, sub_self]; exact .zero) ?_⟩
    rw [add_comm]
    exact (h.high_s hw).price.smul he
  · rw [Box.strict_polar_iff h]
    refine ⟨fun σ => ?_, hn⟩
    rw [co, co, ht, hc, sub_self, zero_div]
    exact .zero

theorem polar_arc (r : K) {n : K → KS2} (hn : Arc n) :
    Arc (fun t => KS3.polar r (n t)) := by
  have he := (Arc.const (K.sin r)).smul (KSph.arc_iff.mp hn)
  apply KSph.arc_iff.mpr
  simp only [KS3.val_polar]
  rw [arc_pi_iff]
  intro i
  fin_cases i
  · exact he.apply 0
  · exact he.apply 1
  · exact he.apply 2
  · exact Arc.const _

theorem strict_polar_ball {L : K → K} {p : ℝ} (hL : Width L)
    (hc : ¬ Core L x) (hs : ExactPrice a (Rays.s x)) :
    Box.strict L p x ⊆ kBall (p+a) x := by
  rintro _ ⟨_, hq, g⟩
  exact ⟨_, add_lt_add_left hq a, g.price_time hL (polar_co hc hL hs),
    g.price_val hL hs.price ((not_core_iff hL hs).mp hc)⟩

theorem high_stereo (hx : x ∈ KESU.half) :
    High a (ksp (KESU.stereo x)) ↔ High a (Rays.s x) :=
  exists_congr fun _ => and_congr_right fun _ => Box.stereo_price hx

theorem exact_stereo (hx : x ∈ KESU.half) :
    ExactPrice a (ksp (KESU.stereo x)) ↔ ExactPrice a (Rays.s x) :=
  ⟨fun h => ⟨(Box.stereo_price hx).mp h.price, (not_congr (high_stereo hx)).mp h.low⟩,
    fun h => ⟨(Box.stereo_price hx).mpr h.price, (not_congr (high_stereo hx)).mpr h.low⟩⟩

theorem stereo_left (hx : x ∈ KESU.half) :
    KESU.unstereo (KESU.stereo x) = x :=
  KESU.unstereo_stereo x (Box.stereo_unit hx).ne_zero

theorem mem_tubeBall {x y : KV 4} :
    y ∈ kBall a x ↔ y 0 ∈ disc a (x 0) ∧ ksp y ∈ disc a (ksp x) := by
  change High _ (y-x) ↔ _
  rw [← ktx_ksp (y-x), high_ktx, ksp_sub]
  rfl

variable [KGeom]

theorem stereo_ball (ha : 0 ≤ a) (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    KESU.stereo y ∈ kBall a (KESU.stereo x) ↔ y ∈ kBall a x :=
  ⟨fun he => by
    simpa only [stereo_left hx, stereo_left hy] using
      tightZ_kesu_unstereo.mapsTo ha _ (KESU.mapsTo_stereo hx) he,
    fun he => tightZ_kesu_stereo.mapsTo ha x hx he⟩

theorem stereo_ball_space (ha : 0 ≤ a) (hx : x ∈ KESU.half) (hy : y ∈ KESU.half) :
    ksp (KESU.stereo y) ∈ disc a (ksp (KESU.stereo x)) ↔
    y.2.1 ∈ disc a x.2.1 := by
  have e := stereo_ball ha hx (y := (x.1, y.2)) hy
  rw [mem_tubeBall, kBall_prod, Set.mem_prod] at e
  rw [Box.stereo_space y]
  rw [Box.stereo_space (x.1, y.2)] at e
  exact ⟨fun h => (e.mp ⟨mem_kBall, h⟩).2, fun h => (e.mpr ⟨mem_kBall, h⟩).2⟩

end

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k a b : ℝ}

theorem central_iff {x : KV 4} (ht : ExactPrice a (P.s.L (x 0))) :
    P.Central x ↔ High a (ksp x) := by
  rw [Central, ht.div_high_zero_iff, high_krad_iff]

theorem rect_iff {x y : KV 4} (ht : ExactPrice a (P.timeWidth x))
    (hr : ExactPrice b (P.spaceWidth x)) :
    y ∈ P.rect x ↔ y 0 ∈ disc a (x 0) ∧ ksp y ∈ disc b (ksp x) := by
  rw [rect, Set.mem_ofPred_eq, ht.div_high_zero_iff, hr.inv_smul_high_zero_iff]
  rfl

namespace Valid

variable (h : P.Valid k)
include h

theorem width_budget {t} (ht : ExactPrice a (P.s.L t)) : a ≤ k :=
  neg_le_neg_iff.mp ((h.strip.floor t).le ht.inv.low)

theorem central_stereo {x} (hx : x ∈ KESU.half) :
    P.Central (KESU.stereo x) ↔ Core P.s.L x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  rw [core_iff ht, ← high_stereo hx]
  exact central_iff ht

theorem central_tube {x} (hx : x ∈ kTube) :
    P.Central x ↔ Core P.s.L (KESU.unstereo x) := by
  rw [← h.central_stereo (KESU.mapsTo_unstereo hx), KESU.stereo_unstereo]

theorem center_core {x} (hc : P.Central x) : Core P.s.L (KESU.unstereo x) :=
  (h.central_tube (hc.tube h)).mp hc

section

variable {x y : KV 4} (hc : P.Central x)
include hc

theorem center_rect (ht : ExactPrice a (P.s.L (x 0))) :
    y ∈ P.rect x ↔ y 0 ∈ disc (P.p+a) (x 0) ∧
      ksp y ∈ disc (P.rate (KESU.unstereo x) + a) (ksp x) := by
  have hx := KESU.mapsTo_unstereo (hc.tube h)
  have hcr := h.center_core hc
  have htw : ExactPrice (P.p+a) (P.timeWidth x) :=
    (ExactPrice.mon _).mul (ht.add (high_krad_iff.mpr ((central_iff ht).mp hc)))
  apply rect_iff htw
  cases hj : P.heat with
  | none =>
    rw [h.rate_cold hcr hj, P.spaceWidth_none hj]
    exact htw
  | some j =>
    have hjw := (ExactPrice.mon j).mul ht
    rw [P.spaceWidth_some hj]
    have hi := hjw.div_high_zero_iff (x := krad (ksp x))
    rw [high_krad_iff, ← KESU.stereo_unstereo x, high_stereo hx, KESU.stereo_unstereo] at hi
    split_ifs with hs
    · rw [h.rate_inner hcr hj ht (hi.mp hs)]
      exact hjw
    · have hs := (not_congr hi).mp hs
      obtain ⟨_, hb⟩ := exists_exact (Low.ne_zero hs)
      rw [h.rate_outer hcr hj ht hs hb]
      refine (ExactPrice.mon _).mul (exactPrice_krad_iff.mpr ?_)
      simpa only [KESU.stereo_unstereo] using (exact_stereo hx).mpr hb

theorem central_rect' (hy : y ∈ P.rect x) : P.Central y := by
  obtain ⟨a, ht⟩ := h.width.exactAt (x 0)
  obtain ⟨hu, hv⟩ := (h.center_rect hc ht).mp hy
  have hp := h.pos.le.trans (h.core_range (h.center_core hc)).1
  exact (central_iff (h.width.exact_of_sub ht
    (High.mono hu (le_add_of_nonneg_left h.pos.le)))).mpr
    (((central_iff ht).mp hc).also (High.mono hv (le_add_of_nonneg_left hp)))

theorem center_ball (ht : ExactPrice a (P.s.L (x 0))) :
    kBall (P.rate (KESU.unstereo x) + a) x ⊆ P.rect x ∧
    P.rect x ⊆ kBall (P.p+a) x :=
  have hp := add_le_add (h.core_range (h.center_core hc)).1 (le_refl a)
  ⟨fun _ hy =>
    let ⟨hu, hv⟩ := mem_tubeBall.mp hy
    (h.center_rect hc ht).mpr ⟨High.mono hu hp, hv⟩,
   fun _ hy =>
    let ⟨hu, hv⟩ := (h.center_rect hc ht).mp hy
    mem_tubeBall.mpr ⟨hu, High.mono hv hp⟩⟩

end

section

variable {x : KV 4}

theorem not_center (hb : ExactPrice b (ksp x)) :
    ¬ P.Central x ↔ Price b (P.s.L (x 0)) := by
  obtain ⟨a, ht⟩ := h.width.exactAt (x 0)
  rw [central_iff ht, hb.high_iff, not_lt, ht.price_iff]

theorem not_center_exact (hc : ¬ P.Central x) : ∃ b, ExactPrice b (ksp x) :=
  let ⟨_, ht⟩ := h.width.exactAt (x 0)
  exists_exact (Low.ne_zero ((not_congr (central_iff ht)).mp hc))

theorem outer_rect (hc : ¬ P.Central x) (hb : ExactPrice b (ksp x)) :
    P.rect x = kBall (P.p+b) x := by
  let r := krad (ksp x)
  have hr : ExactPrice b r := exactPrice_krad_iff.mpr hb
  have hlu := (h.not_center hb).mp hc
  have ht : ExactPrice (P.p+b) (P.timeWidth x) :=
    (ExactPrice.mon _).mul ⟨hlu.add hr.price,
      hr.low.of_abs_le ((abs_of_nonneg (show 0 ≤ r from krad_nonneg _)).le.trans
        ((le_add_of_nonneg_left (h.width.pos _).le).trans (le_abs_self _)))⟩
  have hs : ExactPrice (P.p+b) (P.spaceWidth x) := by
    cases hj : P.heat with
    | none =>
      rw [P.spaceWidth_none hj]
      exact ht
    | some j =>
      obtain ⟨a, hw⟩ := h.width.exactAt (x 0)
      have hj0 := h.pos.le.trans (h.heat _ hj).1
      have hn : Low (j+a) r :=
        hr.low_iff.mpr ((hlu.le hw.low).trans (le_add_of_nonneg_left hj0))
      rw [P.spaceWidth_some hj, ite_eq_right (((ExactPrice.mon j).mul hw).div_low_zero_iff.mpr hn)]
      exact (ExactPrice.mon _).mul hr
  exact Set.ext fun _ => (rect_iff ht hs).trans mem_tubeBall.symm

theorem radial_ball_rect' (hb : ExactPrice b (ksp x)) :
    kBall (b+P.p) x ⊆ P.rect x := by
  by_cases hc : P.Central x
  · obtain ⟨_, ht⟩ := h.width.exactAt (x 0)
    have hs := h.price_s_rate (h.center_core hc) ht
    rw [← Box.stereo_price (KESU.mapsTo_unstereo (hc.tube h)), KESU.stereo_unstereo] at hs
    exact (kBall_anti (sub_le_iff_le_add.mp (hs.le hb.low))).trans (h.center_ball hc ht).1
  · rw [h.outer_rect hc hb, add_comm]

theorem radial_ball_rect₁₇ (hb : ExactPrice b (ksp x)) :
    kBall (b+17) x ⊆ P.rect x :=
  (kBall_anti (add_le_add le_rfl (h.tier.2.trans (by norm_num)))).trans
    (h.radial_ball_rect' hb)

theorem ball_rect' : kBall (2*k) x ⊆ P.rect x := by
  obtain ⟨a, ht⟩ := h.width.exactAt (x 0)
  rw [two_mul]
  by_cases hc : P.Central x
  · refine (kBall_anti (add_le_add ?_ (h.width_budget ht))).trans (h.center_ball hc ht).1
    exact (h.core_range (h.center_core hc)).2.trans (le_trans (by norm_num) h.budget)
  · obtain ⟨_, hb⟩ := h.not_center_exact hc
    rw [h.outer_rect hc hb]
    exact kBall_anti (add_le_add
      (h.tier.2.trans (le_trans (by norm_num) h.budget))
      ((((h.not_center hb).mp hc).le ht.low).trans (h.width_budget ht)))

end

variable [KGeom]

theorem center_box_iff {x y : KESU} (hx : x ∈ KESU.half) (hc : Core P.s.L x)
    (hy : y ∈ KESU.half) :
    KESU.stereo y ∈ P.rect (KESU.stereo x) ↔ y ∈ P.coreDisc x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  have hp := add_nonneg (h.pos.le.trans (h.core_range hc).1)
    ((h.width.price _).le ht.low)
  rw [h.mem_coreDisc_iff hc ht, and_iff_right hy,
    h.center_rect ((h.central_stereo hx).mpr hc) ht, stereo_left hx,
    stereo_ball_space hp hx hy]
  rfl

theorem center_disc_iff {x y} (hc : P.Central x) :
    y ∈ P.rect x ↔ KESU.unstereo y ∈ P.coreDisc (KESU.unstereo x) := by
  have hx := KESU.mapsTo_unstereo (hc.tube h)
  have e : KESU.unstereo y ∈ KESU.half → _ :=
    fun hy => h.center_box_iff hx (h.center_core hc) hy
  simp only [KESU.stereo_unstereo] at e
  exact ⟨fun hy => (e (KESU.mapsTo_unstereo ((h.central_rect' hc hy).tube h))).mp hy,
    fun hy => (e hy.1).mpr hy⟩

theorem rect_eq' {x y} (hy : y ∈ P.rect x) : P.rect y = P.rect x := by
  by_cases hc : P.Central x
  · refine Set.ext fun z => ?_
    rw [h.center_disc_iff hc, h.center_disc_iff (h.central_rect' hc hy),
      h.coreDisc_eq' (h.center_core hc) ((h.center_disc_iff hc).mp hy)]
  obtain ⟨_, hb⟩ := h.not_center_exact hc
  rw [h.outer_rect hc hb] at hy ⊢
  obtain ⟨hu, hv⟩ := mem_tubeBall.mp (kBall_anti (le_add_of_nonneg_left h.pos.le) hy)
  have hb' := hb.also hv
  have hc' := (h.not_center hb').mpr
    (((h.not_center hb).mp hc).also (h.width.high_sub hu).price)
  rw [h.outer_rect hc' hb', kBall_eq hy]

theorem strict_polar_rect {x} (hx : x ∈ KESU.half) (hc : ¬ Core P.s.L x) :
    Set.MapsTo KESU.stereo (Box.strict P.s.L P.p x ∩ KESU.half)
      (P.rect (KESU.stereo x)) := by
  obtain ⟨b, hs⟩ := exists_exact (s_ne hc)
  rw [h.outer_rect ((not_congr (h.central_stereo hx)).mpr hc) ((exact_stereo hx).mpr hs)]
  exact fun _ hy => (stereo_ball (add_nonneg h.pos.le ((price_s _).le hs.low)) hx hy.2).mpr
    (strict_polar_ball h.width hc hs hy.1)

end Valid

/-!
## Refinement

Narrowing strips can entail changes of regime. In particular, after
refinement we can find ourselves in a polar box that wasn't polar
before (it may have been core or rim). The through-discs in the
palette permit these switches without losing control.
-/

open Box

variable {Q : Plan} {k' : ℝ} {x : KESU} {ν : Phase} {u : KESU → KC}

namespace Refines

variable (f : Q.Refines P) (h : P.Valid k) (g : Q.Valid k')
include f h g

theorem coreDisc_subset (hc : Core Q.s.L x) : Q.coreDisc x ⊆ P.coreDisc x := by
  obtain ⟨a, ht⟩ := h.width.exactAt x.1
  obtain ⟨b, hu⟩ := g.width.exactAt x.1
  have hab := ((f.finer h g).price ht.price).le hu.low
  have hp := (f.finer h g).core hc
  intro y hy
  obtain ⟨hy, hd, hv⟩ := (g.mem_coreDisc_iff hc hu).mp hy
  refine (h.mem_coreDisc_iff hp ht).mpr
    ⟨hy, High.mono hd (add_le_add f.tier.ge hab), High.mono hv ?_⟩
  cases hj : P.heat with
  | none =>
    rw [h.rate_cold hp hj, ← f.tier]
    exact add_le_add (g.core_range hc).1 hab
  | some j =>
    obtain ⟨l, hl, ej⟩ := f.heat _ hj
    by_cases hs : High (l+b) (Rays.s x)
    · rw [g.rate_inner hc hl hu hs, h.rate_inner hp hj ht (hs.mono (add_le_add ej hab))]
      exact add_le_add ej hab
    · obtain ⟨_, he⟩ := exists_exact (Low.ne_zero hs)
      rw [g.rate_outer hc hl hu hs he, f.tier]
      exact sub_le_iff_le_add'.mp ((h.price_s_rate hp ht).le he.low)

theorem strict_from_core (hp : Core P.s.L x) (hq : ¬ Core Q.s.L x) :
    strict Q.s.L Q.p x ∩ KESU.half ⊆ P.coreDisc x := by
  obtain ⟨_, ht⟩ := h.width.exactAt x.1
  obtain ⟨_, hs⟩ := exists_exact (s_ne hq)
  rintro y ⟨hy, hhalf⟩
  have hz := strict_polar_ball g.width hq hs hy
  rw [kBall_prod, f.tier] at hz
  exact (h.mem_coreDisc_iff hp ht).mpr ⟨hhalf,
    kBall_anti (add_le_add le_rfl ((hp.high_s ht).price.le hs.low)) hz.1,
    kBall_anti (sub_le_iff_le_add'.mp ((h.price_s_rate hp ht).le hs.low)) hz.2⟩

theorem rimDisc_subset (hx : x ∈ KESU.half) (hr : Rim Q.s.L Q.p x) :
    Q.rimDisc x ⊆ P.rimDisc x := by
  obtain ⟨a, ht⟩ := h.width.exactAt (mid x)
  obtain ⟨b, hu⟩ := g.width.exactAt (mid x)
  have hab := ((f.finer h g).price ht.price).le hu.low
  have hp := (f.finer h g).rim hr
  have e : P.rimWidth x ≤ Q.rimWidth x ∧ P.rate x + a ≤ Q.rate x + b := by
    by_cases hi : ∃ i, Hit Q x i
    · rw [g.rate_hit hx hr hi, rimWidth_hit hi, f.tier]
      exact ⟨h.rimWidth_upper _, add_le_add (h.rim_range hx hp).2 hab⟩
    · have hn : ¬ ∃ i, Hit P x i := fun ⟨_, hi'⟩ => hi ⟨_, f.hit hi'⟩
      have hw := (h.rate_miss hx hp hn ht).mp le_rfl
      rw [rimWidth_miss hi, rimWidth_miss hn]
      exact ⟨f.tier.ge,
        (g.rate_miss hx hr hi hu).mpr ⟨hw.1, hw.2.trans (add_le_add le_rfl hab)⟩⟩
  intro y hy
  obtain ⟨hy, hd, hn, hv⟩ := (g.mem_rimDisc_iff hx hr hu).mp hy
  exact (h.mem_rimDisc_iff hx hp ht).mpr
    ⟨hy, High.mono hd (add_le_add e.1 hab), High.mono hn e.1, High.mono hv e.2⟩

theorem strict_mono : strict Q.s.L Q.p x ⊆ strict P.s.L P.p x := by
  rintro y ⟨p, hp, hy⟩
  have e : Finer Q.s.L p P.s.L p := ⟨h.width, g.width, le_rfl, f.strip⟩
  exact ⟨_, f.tier.ge.trans_lt hp, e.adj hy⟩

variable [Rays.Theory]

theorem strict_from_rim (hx : x ∈ KESU.half)
    (hp : Rim P.s.L P.p x) (hq : ¬ Rim Q.s.L Q.p x) :
    strict Q.s.L Q.p x ∩ KESU.half ⊆ P.rimDisc x := by
  have hi : ¬ ∃ i, Hit P x i := fun ⟨_, e⟩ => hq (e.refine_rim h g f hp)
  obtain ⟨_, ht⟩ := h.width.exactAt (mid x)
  obtain ⟨_, hz⟩ := exists_exact (z_ne hq)
  rintro y ⟨hy, hh⟩
  have he := (strict_rim_iff h.width h.pos hp).mp (f.strict_mono h g hy)
  rw [h.mem_rimDisc_iff hx hp ht, rimWidth_miss hi]
  exact ⟨hh, ht.div_high_iff.mp he.1, he.2.2, ((strict_adj hy).high_χ g.width g.pos hq hz).mono
    (((h.rate_miss hx hp hi ht).mp le_rfl).1.le hz.low)⟩

end Refines

section

variable [ChartTheory]

theorem Sample.refine (hu : P.Sample x ν u) (h : P.Valid k) (g : Q.Valid k')
    (hl : LiftsOn u (tileSlice P.s.L P.p x))
    (f : Q.Refines P) (hc : ¬ Core P.s.L x)
    (hr : Rim P.s.L P.p x → Rim Q.s.L Q.p x) :
    Q.Sample x ν u := by
  intro η hy
  have hf := f.finer h g
  have hr' := hr
  rw [f.tier] at hf hr' hy
  obtain ⟨ξ, ht, he, hd⟩ := saw_finer hf h.pos hc hr' hl hy
  have ha := hu _ he
  rw [dual_mute h.width h.pos, dual_pull h.width h.pos ht] at ha
  rw [← f.tier] at hd
  have e := price_dual g.width g.pos x hd
  rw [dual_sub, dual_mute g.width g.pos, dual_pull g.width g.pos ht, zero_sub] at e
  exact (ha.refine ht h g f hr).offset e

theorem Brush.refine' [KGeom] {w} (hw : P.Brush ν w) (h : P.Valid k) (g : Q.Valid k')
    (hl : Lifts w) (f : Q.Refines P) :
    Q.Brush ν w :=
  fun _ hx => (hw.sample hx).refine h g (hl.comp (tile_trace hx) (Set.mapsTo_univ ..)) f
    ((rim_of_zero hx).not_core h.width h.pos) (fun _ => rim_of_zero hx)

variable [LocalTheory] [Rays.Theory]

theorem Paint.refine' (hu : P.Paint ν u) (h : P.Valid k) (g : Q.Valid k')
    (hl : LiftsOn u KESU.half) (f : Q.Refines P) :
    Q.Paint ν u where
  neutral x hx hc := hu.neutral x hx ((f.finer h g).core hc)
  core x hx hc :=
    (hu.core x hx ((f.finer h g).core hc)).mono (f.coreDisc_subset h g hc)
  rim x hx hr :=
    (hu.rim x hx ((f.finer h g).rim hr)).mono (f.rimDisc_subset h g hx hr)
  allow x hx hc η he := by
    obtain ⟨y, hy, hn⟩ := TileSlice.exists_ne g.width g.pos he
    obtain ⟨_, ha⟩ := hu.hue.value h hl (g.tile_half hx hy) hn
    have ha := ha.adj h (((f.finer h g).adj hy.1).symm h.width h.pos)
    by_cases hp : Core P.s.L x
    · rw [((Allow.iff_core h hp).mp ha).1]
      refine Sample.of_strict g hx hl ?_ η he
      intro z e hz
      have hp' := ((f.finer h g).adj e).core_right h.width h.pos hp
      exact (hu.core z hz hp').mono
        (f.strict_from_core h g hp' (e.polar_right g.width g.pos hc))
    by_cases hr : Rim P.s.L P.p x → Rim Q.s.L Q.p x
    · exact (hu.hue.sample hx hp).refine h g (hl.mono (h.tile_half hx)) f hp hr η he
    obtain ⟨hr, hnr⟩ := Classical.not_imp.mp hr
    rw [((Allow.iff_of_no_hit (fun _ hi => hnr (hi.refine_rim h g f hr))).mp ha).1]
    refine Sample.of_strict g hx hl ?_ η he
    intro z e hz
    have hr' := ((f.finer h g).adj e).rim_right h.width h.pos hr
    exact (hu.rim z hz hr').mono
      (f.strict_from_rim h g hz hr' (mt (e.rim_iff g.width g.pos).mpr hnr))

end

end Plan
end

/-!
## Phase fields and motions

Here we upgrade these geometric results to the full palettes.
We set up neutral/unit criteria and the motion tests near boxes first.
-/

section

open ZoomCalc Wave Wave.Lab Rays Box

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {k : ℝ}
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

namespace Plan

section

variable [PhasePaletteTheory] {u : TField A} {v : WField A}

theorem Bulk.to_singleton' (hu : P.Bulk k u) (_h : P.Valid k) :
    ∃ w, (Family.singleton P k).Bulk w (fun _ => u) :=
  let ⟨_, hw⟩ := hu.exists_price
  ⟨_, Family.bulk_singleton.mpr ⟨hu, hw⟩⟩

theorem Face.to_singleton' (hv : P.Face k v) (_h : P.Valid k) :
    ∃ w, (Family.singleton P k).Face w (fun _ => v) :=
  let ⟨_, hw⟩ := hv.exists_price
  ⟨_, Family.face_singleton.mpr ⟨hv, hw⟩⟩

theorem Face.lifts_coeff' (hv : P.Face k v) (i ν) :
    Lifts (fun y => Phase.coeff (fun θ => (Cart.coord (v θ y) i : KC)) ν) :=
  (hv.coeff_regularZ i ν).liftsOn

variable [KGeom]

theorem Bulk.lifts_coeff_half (hu : P.Bulk k u) (i ν) :
    LiftsOn (fun y => Phase.coeff (fun θ => (Cart.coord (u θ (KESU.stereo y)) i : KC)) ν)
      KESU.half :=
  (hu.coeff_regularZ i ν).liftsOn.comp (tightZ_kesu_stereo.lifts.mono subset_kThick)
    KESU.mapsTo_stereo

theorem Face.refine' [ChartTheory] (hv : P.Face k v)
    (h : P.Valid k) {Q : Plan} (g : Q.Valid k) (f : Q.Refines P) : Q.Face k v :=
  fun i => {hv i with
    brush := fun ν hν => (hv.brush i ν hν).refine' h g (hv.lifts_coeff' i ν) f}

theorem Bulk.refine' [ChartTheory] [LocalTheory] [Rays.Theory] (hu : P.Bulk k u)
    (h : P.Valid k) {Q : Plan} (g : Q.Valid k) (f : Q.Refines P) : Q.Bulk k u :=
  fun i => {hu i with
    paint := fun ν hν => (hu.paint i ν hν).refine' h g (hu.lifts_coeff_half i ν) f}

theorem Bulk.hol_isoDisc' [BasicPaletteTheory] (hu : P.Bulk k u) (h : P.Valid k)
    {x} (hx : x ∈ KESU.half) (θ) :
    Hol (fun y => u θ (KESU.stereo y)) (P.isoDisc x) :=
  fun _ ha hm => (arc_iff (fun _ _ => hu) (fun _ _ => h)
    (fun _ ht => KESU.mapsTo_stereo (hm ht).2)).mpr (fun i ν hν =>
      (hu.paint i ν hν).hol_isoDisc h (hu.lifts_coeff_half i ν) hx ha hm) θ

omit [KGeom] in
theorem Bulk.neutral_core' [Rays.Theory] (hu : P.Bulk k u) (h : P.Valid k)
    {x} (hx : P.Central x) (θ) : u θ x = u 0 x :=
  hu.depends h (hx.tube h) fun _ hi => (hi.not_core h (h.center_core hx)).elim

theorem Bulk.hol_rect' (hu : P.Bulk k u) (h : P.Valid k)
    {x} (hx : P.Central x) (θ) : Hol (u θ) (P.rect x) := by
  intro a ha hm
  have he := tightZ_kesu_unstereo.hol ha
    (fun _ ht => subset_kThick ((h.central_rect' hx (hm ht)).tube h))
  simpa only [KESU.stereo_unstereo] using
    hu.core h (KESU.mapsTo_unstereo (hx.tube h)) (h.center_core hx) θ he
      (fun _ ht => (h.center_disc_iff hx).mp (hm ht))

end

/-! ### Neutral fields -/

theorem Valid.thick_nonneg (h : P.Valid k) : 0 ≤ 2*k := by
  linarith only [h.budget]

variable [TorusTheory] [PhasePaletteTheory]
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable {u : KV 4 → A} {v : KCyl → A}

theorem Bulk.of_neutral (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hr : RegularZ (2*k) u kTube)
    (hh : ∀ i, P.Paint 0 (fun x => (Cart.coord (u (KESU.stereo x)) i : KC))) :
    P.Bulk k (fun _ => u) := by
  refine of_spectral h hp (hr.pre TightZ.id.snd h.thick_nonneg (fun _ hx => hx.2))
    (fun _ _ => ⟨0, .const _ _⟩) ?_
  intro i ν hν
  by_cases e : ν = 0
  · subst ν
    simpa only [Phase.coeff_const _ hν, ite_eq_left] using hh i
  · simp only [Phase.coeff_const _ hν, ite_eq_right e]
    exact .zero

theorem Face.of_neutral (h : P.Valid k) (hp : PerW (fun _ => v))
    (hr : RegularZ (2*k) v Set.univ)
    (hh : ∀ i, P.Brush 0 (fun x => (Cart.coord (v x) i : KC))) :
    P.Face k (fun _ => v) := by
  refine of_spectral h hp (hr.pre TightZ.id.snd h.thick_nonneg (Set.mapsTo_univ ..))
    (fun _ => ⟨0, .const _ _⟩) ?_
  intro i ν hν
  by_cases e : ν = 0
  · subst ν
    simpa only [Phase.coeff_const _ hν, ite_eq_left] using hh i
  · simp only [Phase.coeff_const _ hν, ite_eq_right e]
    exact .zero

variable [KGeom] [ChartTheory] [LocalTheory]

/-- Neutral criterion: at non-core points strict width suffices,
at the core the actual (anisotropic) core width suffices. -/
theorem Bulk.of_boxes (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hr : RegularZ (2*k) u kTube)
    (hcore : ∀ x ∈ KESU.half, Core P.s.L x →
      Hol (fun y => u (KESU.stereo y)) (P.coreDisc x))
    (hn : ∀ x ∈ KESU.half, ¬ Core P.s.L x →
      Hol (fun y => u (KESU.stereo y)) (strict P.s.L P.p x ∩ KESU.half)) :
    P.Bulk k (fun _ => u) :=
  of_neutral h hp hr fun i =>
    have hl := hr.liftsOn.comp (tightZ_kesu_stereo.lifts.mono subset_kThick)
      KESU.mapsTo_stereo
    { neutral := fun _ _ _ _ => rfl
      core := fun x hx hc _ ha hm =>
        (Cart.arc_iff.mp (hcore x hx hc ha hm) i).ofK
      allow := fun _ hx hc =>
        Sample.of_strict h hx ((LiftsOn.coord_iff.mp hl i).ofK) (fun y g hy _ ha hm =>
          (Cart.arc_iff.mp (hn y hy (g.polar_right h.width h.pos hc) ha hm) i).ofK)
      rim := fun x hx he _ ha hm =>
        (Cart.arc_iff.mp (hn x hx (he.not_core h.width h.pos) ha fun _ ht =>
          ⟨strict_mono (h.rimWidth_lower _) (h.rimDisc_strict' hx he (hm ht)), (hm ht).1⟩) i).ofK }

theorem Bulk.of_rect_tube (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hr : RegularZ (2*k) u kTube) (hh : ∀ x ∈ kTube, Hol u (P.rect x ∩ kTube)) :
    P.Bulk k (fun _ => u) :=
  of_boxes h hp hr
    (fun _ hx hc _ ha hm => hh _ (KESU.mapsTo_stereo hx)
      (tightZ_kesu_stereo.hol ha (fun _ ht => subset_kThick (hm ht).1))
      (fun _ ht => ⟨(h.center_box_iff hx hc (hm ht).1).mpr (hm ht),
        KESU.mapsTo_stereo (hm ht).1⟩))
    (fun _ hx hc _ ha hm => hh _ (KESU.mapsTo_stereo hx)
      (tightZ_kesu_stereo.hol ha (fun _ ht => subset_kThick (hm ht).2))
      (fun _ ht => ⟨h.strict_polar_rect hx hc (hm ht), KESU.mapsTo_stereo (hm ht).2⟩))

theorem Bulk.of_rect' (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hl : LiftsOn u (kThick (2*k) kTube)) (hh : ∀ x ∈ kTube, Hol u (P.rect x)) :
    P.Bulk k (fun _ => u) :=
  of_rect_tube h hp ⟨hl, fun x hx => (hh x hx).mono h.ball_rect'⟩
    (fun x hx => (hh x hx).mono Set.inter_subset_left)

theorem Bulk.of_core' (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hr : RegularZ (2*k) u kTube)
    (hz : ∀ x ∈ kTube, ¬ P.Central x → u x = 0)
    (hh : ∀ x, P.Central x → Hol u (P.rect x)) :
    P.Bulk k (fun _ => u) := by
  refine of_rect_tube h hp hr ?_
  intro x _
  by_cases hc : P.Central x
  · exact (hh x hc).mono Set.inter_subset_left
  refine (Hol.const 0).congr fun y hy => (hz y hy.2 fun he => hc (h.central_rect' he ?_)).symm
  rw [h.rect_eq' hy.1]
  exact mem_rect ..

theorem Bulk.unit_scale' (h : P.Valid k) (hp : PerT (fun _ => u) kTube)
    (hr : RegularZ 0 u kTube) : P.Bulk k (fun _ => u) :=
  have he := (hr.pre tightZ_kesu_stereo le_rfl KESU.mapsTo_stereo).hol
  of_boxes h hp (hr.weaken h.thick_nonneg)
    (fun x hx hc => (he x hx).mono (fun _ hy => kBall_anti h.pos.le
      (strict_ball h.width (h.coreDisc_strict' hc hy))))
    (fun x hx _ => (he x hx).mono (fun _ hy => kBall_anti h.pos.le (strict_ball h.width hy.1)))

theorem Face.unit_scale' (h : P.Valid k) (hp : PerW (fun _ => v))
    (hr : RegularZ 0 v Set.univ) : P.Face k (fun _ => v) := by
  refine of_neutral h hp (hr.weaken h.thick_nonneg) (fun i x hx => ?_)
  have he := hr.pre tightZ_traceAt le_rfl (Set.mapsTo_univ ..)
  have hs : tileSlice P.s.L P.p x ⊆ {y | ExactPrice 0 (Rays.s y)} :=
    fun _ hy => (hy.1.rim_right h.width h.pos (rim_of_zero hx)).exact_s h.width h.pos
  refine Sample.of_through h ((LiftsOn.coord_iff.mp (he.liftsOn.mono hs) i).ofK) ?_
  intro y hy a ha hm
  exact (Cart.arc_iff.mp (he.hol y (hs hy) ha fun _ ht =>
    kBall_anti h.pos.le (strict_ball h.width (hm ht).1)) i).ofK

end Plan

/-! ### Testing the motion through discs -/

variable [StepTheory] [ArcTheory]

namespace Box.StepArc

omit [Loom]
variable {f : K → K → K} (h : StepArc f) {t : K}
include h

omit [StepTheory] in
theorem loose_change (ht : t ∈ delta) {q : ℝ} (hp : Price q t) (x) :
    Price q (f t x - f 0 x) := by
  simpa only [sub_sub_sub_cancel_right, zero_add] using
    ((h.arc x).sub (.const x)).price_sub (fun _ hu => (h.ok hu).loose x) ht
      zero_mem_delta (by rwa [sub_zero] : Price q (t - 0))

theorem turnT_small (ht : t ∈ delta) {x} (hx : x ∈ kTube) :
    turnT (f t) x ∈ kBall 0 x := by
  obtain ⟨q, hq, hp⟩ := ht
  have ht : t ∈ delta := ⟨_, hq, hp⟩
  have e := (h.ok ht).turnT_nearby (h.ok zero_mem_delta)
    (h.loose_change ht hp) (subset_kThick hx)
  rw [h.init, turnT_id] at e
  exact ⟨_, hq, e⟩

omit [StepTheory] in
theorem turnW_small (ht : t ∈ delta) (x) : turnW (f t) x ∈ kBall 0 x := by
  have h0 : turnW (f 0) x = x := by rw [h.init, turnW_id]
  suffices turnW (f t) x ∈ kBall 0 (turnW (f 0) x) by rwa [h0] at this
  rw [kBall_prod]
  refine ⟨?_, mem_kBall⟩
  change High _ ((_ + K.pi/2) - (_ + K.pi/2))
  rw [add_sub_add_right_eq_sub]
  obtain ⟨_, hq, hp⟩ := show High 0 t from ht
  exact ⟨_, hq, h.loose_change ht hp _⟩

end Box.StepArc

omit [StepTheory] [ArcTheory] in
theorem Plan.Bulk.hol_thickness {u : TField A} (hu : P.Bulk k u)
    {x} (hx : x ∈ kTube) (θ) : Hol (u θ) (kBall (2*k) x) :=
  fun _ ha hm => Cart.arc_iff.mpr fun i =>
    (hu i).regular.hol (θ, x) ⟨Set.mem_univ _, hx⟩ ((Arc.const θ).pair ha)
      (by rw [kBall_prod]; exact fun _ ht => ⟨mem_kBall, hm ht⟩)

namespace Family

variable {X R : Type} [Reps X R] {F : Family X} {μ : K → X} {f : K → K → K}
variable {w : ℝ} {u : X → TField A}

omit [StepTheory] [ArcTheory] in
theorem Valid.plan_path (h : F.Valid) (hp : F.paths μ f) {t} (ht : t ∈ delta) :
    (F.plan (μ t)).Valid F.k :=
  h.plan _ (h.mapsTo hp ht)

omit [StepTheory] [ArcTheory] in
theorem Valid.thick_nonneg (h : F.Valid) : 0 ≤ 2 * F.k := by
  linarith only [h.lower, Plan.twenty_le_Jj]

/-- Comoving test through width, extending even outside the wall. -/
theorem Bulk.arc_thick' [KSee] (hu : F.Bulk w u) (h : F.Valid) (hp : F.paths μ f)
    {x y} (hx : x ∈ kTube) (ha : Arc y)
    (hm : ∀ t ∈ delta, y t ∈ kBall (2*F.k) (turnT (f t) x)) (θ) :
    Arc (fun t => u (μ t) θ (y t)) := by
  have hs := (h.slide hp).step
  have hq : 3 * Jj ≤ 2 * F.k := by linarith only [h.lower, Plan.twenty_le_Jj]
  have hh (t) (ht : t ∈ delta) : Hol (u (μ t) θ) (kBall (2*F.k) (turnT (f t) x)) :=
    (hu.bulk _ (h.mapsTo hp ht)).hol_thickness ((hs.ok ht).turnT_maps hx) θ
  refine hs.walk.arc_from_turnT hx hq hh ?_ hm ha
  refine ((KSee.throughSet_tube h.thick_nonneg).through x hx).arc_of ?_
    (fun z hz => hu.arc hp θ z hz.2)
  intro t ht
  have e := hs.ok ht
  exact (hh t ht).comp ((e.regularZ_turnT.hol x (subset_kThick hx)).mono (kBall_anti hq))
    (e.maps_turnT_ball h.thick_nonneg hx)

omit [ArcTheory] in
theorem Valid.strict_turn_iff (h : F.Valid) (hp : F.paths μ f) {t} (ht : t ∈ delta)
    {q} (hq : 0 ≤ q) {x y} :
    turn (f t) y ∈ strict (F.strip (μ t)).L q (turn (f t) x) ↔
      y ∈ strict (F.strip (μ 0)).L q x :=
  exists_congr fun _ => and_congr_right fun hp' =>
    ((h.slide hp).step.ok ht).adj_turn (h.plan_path hp zero_mem_delta).width
      (h.plan_path hp ht).width ((h.slide hp).width_exact ht) (hq.trans_lt hp')

/-- A general motion test via pullback to the initial box. -/
theorem Valid.arc_at (h : F.Valid) (hp : F.paths μ f) {D : Set KESU}
    (hd : ∀ t ∈ delta, ∀ x, turn (f t) x ∈ D ↔ x ∈ D)
    {x q} (hq : 0 ≤ q) {v : K → KESU → A}
    (hh : ∀ t ∈ delta, Hol (v t) (strict (F.strip (μ t)).L q (turn (f t) x) ∩ D))
    (hv : ∀ z ∈ D, Arc (fun t => v t (turn (f t) z)))
    {y} (ha : Arc y)
    (hm : ∀ t ∈ delta, y t ∈ strict (F.strip (μ t)).L q (turn (f t) x) ∩ D) :
    Arc (fun t => v t (y t)) := by
  have hw := (h.slide hp).step.walk
  let z t := turn (Function.invFun (f t)) (y t)
  have e (t) (ht : t ∈ delta) : turn (f t) (z t) = y t := (hw.ok ht).turn_inv _
  have hz : Set.MapsTo z delta (strict (F.strip (μ 0)).L q x ∩ D) := by
    intro t ht
    rw [Set.mem_inter_iff, ← h.strict_turn_iff hp ht hq, ← hd t ht, e t ht]
    exact hm t ht
  have hn : Set.MapsTo z delta (near (F.strip (μ 0)).L x) :=
    fun _ ht => strict_near hq (hz ht).1
  have h₀ := h.plan_path hp zero_mem_delta
  have az := (hw.arc_near_iff h₀.width h₀.strip.price hn).mp
    (ha.congr (fun t ht => (e t ht).symm))
  refine (arc_diag (fun t s => v t (turn (f t) (z s))) ?_
    (fun _ hs => hv _ (hz hs).2)).congr (fun t ht => congrArg _ (e t ht))
  exact fun t ht => hh t ht ((hw.ok ht).hol_near h₀.width h₀.strip.price az hn)
    (fun _ hs => ⟨(h.strict_turn_iff hp ht hq).mpr (hz hs).1, (hd t ht _).mpr (hz hs).2⟩)

variable [PhasePaletteTheory]

section

variable [BasicPaletteTheory]

theorem Face.arc_wall {v : X → WField A} (hv : F.Face w v) (h : F.Valid)
    (hp : F.paths μ f) {x y} (hx : KESU.z x = 0) (ha : Arc y)
    (hm : ∀ t ∈ delta, y t ∈ strict (F.strip (μ t)).L 17 (turn (f t) x) ∩
      {z | KESU.z z = 0}) (θ) :
    Arc (fun t => v (μ t) θ (Plan.traceAt (y t))) := by
  have hs := (h.slide hp).step
  have hd (t) (ht : t ∈ delta) (z) :
      KESU.z (turn (f t) z) = 0 ↔ KESU.z z = 0 := by
    rw [le_antisymm_iff, ← not_lt, (hs.ok ht).z_turn_nonneg,
      (hs.ok ht).z_turn_pos, not_lt, ← le_antisymm_iff]
  refine h.arc_at hp (D := {z | KESU.z z = 0}) hd (by norm_num)
    (v := fun t z => v (μ t) θ (Plan.traceAt z)) ?_ ?_ ha hm
  · intro t ht b hb hmb
    have ht' := h.plan_path hp ht
    have hv' := hv.face _ (h.mapsTo hp ht)
    have he := (ht'.rimWidth_upper (turn (f t) x)).trans ht'.tier_aux.2.2.le
    exact (Plan.Face.arc_iff (fun _ _ => hv') (fun _ _ => ht')).mpr
      (fun i ν hν => (hv'.brush i ν hν).hol_wall ht' (hv'.lifts_coeff' i ν)
        ((hd t ht _).mpr hx) hb (fun _ hs => ⟨strict_mono he (hmb hs).1, (hmb hs).2⟩)) θ
  intro z hz
  refine (hv.arc hp θ (Plan.traceAt z)).congr ?_
  intro t ht
  refine congrArg _ ?_
  rw [← Plan.trace_embed (turnW _ _)]
  refine congrArg Plan.traceAt ?_
  rw [← Plan.unstereo_cyl, ← (hs.ok ht).turnT_kCylMap, (hs.ok ht).un_turnT,
    Plan.unstereo_cyl, Plan.embed_trace hz]

variable [KGeom]

theorem Bulk.arc_near' (hu : F.Bulk w u) (h : F.Valid) (hp : F.paths μ f)
    {x y} (hx : x ∈ KESU.half) (ha : Arc y)
    (hm : ∀ t ∈ delta, y t ∈ strict (F.strip (μ t)).L 17 (turn (f t) x) ∩ KESU.half)
    (θ) : Arc (fun t => u (μ t) θ (KESU.stereo (y t))) := by
  have hd (t) (ht : t ∈ delta) := ((h.slide hp).step.ok ht).z_turn_nonneg
  refine h.arc_at hp (D := KESU.half) hd (by norm_num)
    (v := fun t z => u (μ t) θ (KESU.stereo z)) ?_ ?_ ha hm
  · intro t ht
    have ht' := h.plan_path hp ht
    have hx' := (hd t ht _).mpr hx
    exact ((hu.bulk _ (h.mapsTo hp ht)).hol_isoDisc' ht' hx' θ).mono
      (Set.inter_subset_inter_left _ (strict_mono (ht'.rate_upper' hx')))
  · intro z hz
    have ha := hu.arc hp θ _ (KESU.mapsTo_stereo hz)
    simpa only [turnT, Plan.stereo_left hz] using ha

theorem Bulk.arc_near_before' (hu : F.Bulk w u) (h : F.Valid) (hp : F.paths μ f)
    {x y} (hx : x ∈ KESU.half) (ha : Arc y)
    (hm : Set.MapsTo y delta (strict (F.strip (μ 0)).L 17 x ∩ KESU.half))
    (θ) : Arc (fun t => u (μ t) θ (KESU.stereo (turn (f t) (y t)))) :=
  have hw := (h.slide hp).step.walk
  have h₀ := h.plan_path hp zero_mem_delta
  have hd : 0 ≤ (17 : ℝ) := by norm_num
  hu.arc_near' h hp hx
    ((hw.arc_near_iff h₀.width h₀.strip.price
      (fun _ ht => strict_near hd (hm ht).1)).mpr ha)
    (fun _ ht => ⟨(h.strict_turn_iff hp ht hd).mpr (hm ht).1,
      ((hw.ok ht).z_turn_nonneg _).mpr (hm ht).2⟩) θ

theorem Bulk.arc_angular' (hu : F.Bulk w u) (h : F.Valid) (hp : F.paths μ f)
    (θ) (t₀ r : K) (hr : r ∈ Set.Icc 0 (K.pi / 2)) (n : K → KS2)
    (ha : Arc n) (hm : ∀ t ∈ delta, n t ∈ kBall 18 (n 0)) :
    Arc (fun t => u (μ t) θ (KESU.stereo (turn (f t) (t₀, KS3.polar r (n t))))) := by
  have hπ := half_lt_self K.pi_pos
  have hlt := hr.2.trans_lt hπ
  have hh (t) : (t₀, KS3.polar r (n t)) ∈ KESU.half := by
    change 0 ≤ KS3.z _
    rw [KS3.z_polar, ← K.sin_pi_div_two_sub]
    exact K.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hr.2)
      ((sub_le_self _ hr.1).trans hπ.le)
  refine hu.arc_near_before' h hp (hh 0)
    ((Arc.const t₀).pair (Plan.polar_arc r ha)) (fun t ht => ⟨?_, hh t⟩) θ
  dsimp only
  rcases hr.1.eq_or_lt with hr0|hr0
  · rw [← hr0, KS3.polar_zero, KS3.polar_zero]
    exact mem_strict
  exact Plan.angular_strict (h.plan_path hp zero_mem_delta).width
    ((KS3.chi_polar _ hr.1 hlt.le).trans (KS3.chi_polar _ hr.1 hlt.le).symm) rfl
    (by rw [n_polar _ _ _ hr0 hlt, n_polar _ _ _ hr0 hlt]
        exact kBall_anti (by norm_num) (hm t ht))

end

/-! ### Center criteria -/

omit [ArcTheory] [StepTheory] [PhasePaletteTheory] in
theorem Valid.central_center (h : F.Valid) (hp : F.paths μ f)
    {x} (hx : (F.plan (μ 0)).Central x) {t} (ht : t ∈ delta) :
    (F.plan (μ t)).Central (center (f t) x) := by
  obtain ⟨a, hw⟩ := (h.plan_path hp zero_mem_delta).width.exactAt (x 0)
  have he : ExactPrice a ((F.plan (μ t)).s.L (center (f t) x 0)) :=
    hw.div_exact_zero_iff.mp ((h.slide hp).width_exact ht _)
  rw [Plan.central_iff he, ksp_center]
  exact (Plan.central_iff hw).mp hx

omit [ArcTheory] [PhasePaletteTheory] in
theorem Valid.central_turn (h : F.Valid) (hp : F.paths μ f) {x} (hx : x ∈ kTube)
    {t} (ht : t ∈ delta) :
    (F.plan (μ t)).Central (turnT (f t) x) ↔ (F.plan (μ 0)).Central x := by
  have h₀ := h.plan_path hp zero_mem_delta
  have h₁ := h.plan_path hp ht
  have hf := (h.slide hp).step.ok ht
  rw [h₀.central_tube hx, h₁.central_tube (hf.turnT_maps hx), hf.un_turnT]
  exact hf.core_turn h₀.width h₁.width ((h.slide hp).width_exact ht) _

variable [KGeom]

theorem Valid.arc_core_iff' (h : F.Valid) (hp : F.paths μ f)
    (hu : ∀ a ∈ F.dom, (F.plan a).Bulk F.k (u a)) (θ) :
    (∀ x, (F.plan (μ 0)).Central x → Arc (fun t => u (μ t) θ (turnT (f t) x))) ↔
    (∀ x, (F.plan (μ 0)).Central x → Arc (fun t => u (μ t) θ (center (f t) x))) := by
  refine ((h.slide hp).step.walk.arc_center_on_iff (D := {x | (F.plan (μ 0)).Central x}) ?_).symm
  have h₀ := h.plan_path hp zero_mem_delta
  intro x hx r hr
  change (F.plan (μ 0)).Central x at hx
  have le := (hx.high h₀).price.le hr.low
  refine ⟨hx.tube h₀, r+17, le.trans (le_add_of_nonneg_right (by norm_num)),
    add_lt_add_right (by norm_num) _,
    fun _ hy => h₀.central_rect' hx (h₀.radial_ball_rect₁₇ hr hy), ?_⟩
  intro t ht
  have h₁ := h.plan_path hp ht
  exact ((hu _ (h.mapsTo hp ht)).hol_rect' h₁ (h.central_center hp hx ht) θ).mono
    (h₁.radial_ball_rect₁₇ (by rwa [ksp_center]))

variable [ChartTheory] [LocalTheory] [TorusTheory]
variable {T : Type} [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T]
variable {v : X → KV 4 → A}

theorem Bulk.of_core' (h : F.Valid)
    (hp : ∀ a ∈ F.dom, PerT (fun _ => v a) kTube)
    (hr : ∀ a ∈ F.dom, RegularZ (2*F.k) (v a) kTube)
    (hz : ∀ a ∈ F.dom, ∀ x ∈ kTube, ¬ (F.plan a).Central x → v a x = 0)
    (hh : ∀ a ∈ F.dom, ∀ x, (F.plan a).Central x → Hol (v a) ((F.plan a).rect x))
    (hw : ∀ a ∈ F.dom, ∀ x ∈ kTube, Price w (v a x))
    (hl : LiftsOn (Function.uncurry v) (F.dom ×ˢ kTube))
    (ha : ∀ {μ f}, F.paths μ f → ∀ x, (F.plan (μ 0)).Central x →
      Arc (fun t => v (μ t) (center (f t) x))) :
    F.Bulk w (fun a _ => v a) := by
  have hb (a) (he : a ∈ F.dom) :=
    Plan.Bulk.of_core' (h.plan a he) (hp a he) (hr a he) (hz a he) (hh a he)
  refine mk hb (fun a he _ => hw a he)
    (hl.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd) (fun _ he => ⟨he.1, he.2.2⟩)) ?_
  intro μ f hs θ x hx
  by_cases hc : (F.plan (μ 0)).Central x
  · exact (h.arc_core_iff' hs hb θ).mpr (ha hs) x hc
  · exact (Arc.const 0).congr (fun _ ht => (hz _ (h.mapsTo hs ht) _
      (((h.slide hs).step.ok ht).turnT_maps hx)
      (mt (h.central_turn hs hx ht).mp hc)).symm)

theorem Bulk.of_rect' (h : F.Valid)
    (hp : ∀ a ∈ F.dom, PerT (fun _ => v a) kTube)
    (hl : LiftsOn (Function.uncurry v) (F.dom ×ˢ kThick (2*F.k) kTube))
    (hh : ∀ a ∈ F.dom, ∀ x ∈ kTube, Hol (v a) ((F.plan a).rect x))
    (hw : ∀ a ∈ F.dom, ∀ x ∈ kTube, Price w (v a x))
    (hz : ∀ a ∈ F.dom, ∀ x ∈ kTube, v a x ≠ 0 → Price (3 * Jj) (ksp x))
    (ha : ∀ {μ f}, F.paths μ f → ∀ x, Price (3 * Jj) (ksp x) →
      Arc (fun t => v (μ t) (center (f t) x))) :
    F.Bulk w (fun a _ => v a) := by
  refine mk ?_ (fun a he _ => hw a he)
    (hl.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd)
      (fun _ he => ⟨he.1, subset_kThick he.2.2⟩)) ?_
  · exact fun a he => Plan.Bulk.of_rect' (h.plan a he) (hp a he)
      (hl.comp ((LiftsOn.const a).pair .id) (fun _ hx => ⟨he, hx⟩)) (hh a he)
  intro μ f hs _
  refine (h.slide hs).step.walk.arc_tube_of_cap
    (fun _ ht => hz _ (h.mapsTo hs ht)) ?_ (ha hs)
  intro t ht x r hle hr
  have hr' : ExactPrice r (ksp (center (f t) x)) := by rwa [ksp_center]
  exact (hh _ (h.mapsTo hs ht) _
    (tube_of_high (hr'.high_iff.mpr (by linarith only [Plan.twenty_le_Jj, hle])))).mono
      ((h.plan_path hs ht).radial_ball_rect₁₇ hr')

theorem Valid.unit_scale' (h : F.Valid) {u : KV 4 → A}
    (hp : PerT (fun _ => u) kTube) (hr : RegularZ 0 u kTube)
    (hw : ∀ x ∈ kTube, Price w (u x)) :
    F.Bulk w (fun _ _ => u) :=
  .mk (fun a he => Plan.Bulk.unit_scale' (h.plan a he) hp hr)
    (fun _ _ _ => hw)
    (hr.liftsOn.comp LiftsOn.id.snd.snd (fun _ he => he.2.2))
    (fun hs _ x hx =>
      have hf := (h.slide hs).step
      hr.hol x hx (hf.walk.arc_turnT (subset_kThick hx))
        (fun _ ht => hf.turnT_small ht hx))

theorem Valid.face_unit_scale' (h : F.Valid) {u : KCyl → A}
    (hp : PerW (fun _ => u)) (hr : RegularZ 0 u Set.univ)
    (hw : ∀ x, Price w (u x)) :
    F.Face w (fun _ _ => u) :=
  .mk (fun a he => Plan.Face.unit_scale' (h.plan a he) hp hr)
    (fun _ _ _ => hw)
    (hr.liftsOn.comp LiftsOn.id.snd.snd (Set.mapsTo_univ ..))
    (fun hs _ x =>
      have hf := (h.slide hs).step
      hr.hol x (Set.mem_univ _) (hf.walk.arc_turnW x)
        (fun _ ht => hf.turnW_small ht x))

end Family

end

open ZoomCalc Wave Wave.Lab Box

/-! ### Changing the lab argument -/

namespace PaletteMap

variable [Zoom]

theorem wall_tube (x) : kCylMap x ∈ kTube :=
  Plan.stereo_embed x ▸ KESU.mapsTo_stereo (Plan.half_embed x)

theorem wall_ksp (x) : ksp (kCylMap x) = x.2.1 := space_vecT _ _

theorem wall_ktx (x) : kCylMap x = ktx x.1 x.2.1 := by
  rw [← ktx_ksp (kCylMap x), wall_ksp]; rfl

def tick (d : K) (x : KV 4) : KV 4 := ktx (x 0 + d) (ksp x)

theorem tick_ktx (d t y) : tick d (ktx t y) = ktx (t+d) y := by
  rw [tick, ksp_ktx, ktx_zero]

theorem tick_zero (d x) : tick d x 0 = x 0 + d := rfl

theorem tick_ksp (d x) : ksp (tick d x) = ksp x := ksp_ktx _ _

theorem tick_tube (d x) : tick d x ∈ kTube ↔ x ∈ kTube := by
  change ksp _ ⬝ᵥ ksp _ ≤ _ ↔ _
  rw [tick_ksp]
  rfl

/-- Lift a lab map of the tube to a map of the physical half. -/
def lift (b : KV 4 → KV 4) (x : KESU) := KESU.unstereo (b (KESU.stereo x))

end PaletteMap

open PaletteMap

variable [Request] [Design] [Block] [Loom]
variable {A : Type}

theorem PaletteMap.per_tick {u : TField A} {D} (h : PerT u D) (θ) {x} (hx : x ∈ D)
    {j} (hj : IntK j) :
    u θ (tick (2*K.pi*j) x) = u θ x := by
  simpa only [tick, ktx_ksp] using h.time θ (x 0) (ksp x) (by rwa [ktx_ksp]) j hj

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

namespace Plan

variable {P : Plan} {k} {u : TField A} [KGeom]

theorem Bulk.wall' [BasicPaletteTheory] (hu : P.Bulk k u) (h : P.Valid k) :
    P.Face k (fun θ x => u θ (kCylMap x)) :=
  fun i =>
  { perW := {
      phase := fun _ => (hu i).perT.phase _ (wall_tube _)
      time := by
        intro θ t x j hj
        dsimp only
        rw [wall_ktx, wall_ktx]
        exact (hu i).perT.time θ t x.1 (wall_ktx (t, x) ▸ wall_tube _) j hj
    }
    regular := (hu i).regular.pre
      (TightZ.id.fst.pair (tightZ_kCylMap.comp TightZ.id.snd (Set.mapsTo_univ ..)))
      h.thick_nonneg (fun _ _ => ⟨Set.mem_univ _, wall_tube _⟩)
    order := fun _ => (hu i).order _ (wall_tube _)
    brush := fun ν hν => by
      simpa only [KESU.stereo_unstereo] using (hu.paint i ν hν).brush h }

theorem Bulk.pull_lab [PhasePaletteTheory] (hu : P.Bulk k u) (h : P.Valid k)
    {b} (hb : TightZ b kTube) (hm : Set.MapsTo b kTube kTube)
    (he : ∀ d x, b (tick d x) = tick d (b x))
    (hp : ∀ ν v, P.Paint ν v → LiftsOn v KESU.half →
      P.Paint ν (fun y => v (PaletteMap.lift b y))) :
    P.Bulk k (fun θ x => u θ (b x)) :=
  fun i =>
  { perT := {
      phase := fun _ hx => (hu i).perT.phase _ (hm hx)
      time := by
        intro θ t x hx j hj
        dsimp only
        rw [← tick_ktx, he]
        exact per_tick (hu i).perT θ (hm hx) hj
    }
    regular := (hu i).regular.pre
      (TightZ.id.fst.pair (hb.comp TightZ.id.snd (fun _ hx => hx.2)))
      h.thick_nonneg (fun _ hx => ⟨hx.1, hm hx.2⟩)
    order := fun _ hx => (hu i).order _ (hm hx)
    paint := fun ν hν => by
      simpa only [PaletteMap.lift, KESU.stereo_unstereo] using
        hp ν _ (hu.paint i ν hν) (hu.lifts_coeff_half i ν) }

end Plan

namespace Family

variable [KGeom] {X R : Type} [Reps X R] {F : Family X} {w : ℝ} {u : X → TField A}

theorem Bulk.wall' [BasicPaletteTheory] [StepTheory] (hu : F.Bulk w u) (h : F.Valid) :
    F.Face w (fun a θ x => u a θ (kCylMap x)) :=
  fun i =>
  { face := fun a ha => (hu.bulk a ha).wall' (h.plan a ha) i
    price := fun a ha θ _ => (hu i).price a ha θ _ (wall_tube _)
    joint := LiftsOn.comp (hu i).joint
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (tightZ_kCylMap.lifts.comp LiftsOn.id.snd.snd
          (fun _ _ => subset_kThick (Set.mem_univ _)))))
      (fun _ hx => ⟨hx.1, Set.mem_univ _, wall_tube _⟩)
    arc := fun hp θ x =>
      ((hu i).arc hp θ _ (wall_tube x)).congr
        (fun _ ht => by dsimp only; rw [((h.slide hp).step.ok ht).turnT_kCylMap]) }

theorem Bulk.pull_lab [PhasePaletteTheory] (hu : F.Bulk w u) (h : F.Valid)
    {b} (hb : TightZ b kTube) (hm : Set.MapsTo b kTube kTube)
    (he : ∀ d x, b (tick d x) = tick d (b x))
    (hp : ∀ a ∈ F.dom, ∀ ν v, (F.plan a).Paint ν v → LiftsOn v KESU.half →
      (F.plan a).Paint ν (fun y => v (PaletteMap.lift b y)))
    (ha : ∀ {μ f}, F.paths μ f → ∀ θ x, x ∈ kTube →
      Arc (fun t => u (μ t) θ (b (turnT (f t) x)))) :
    F.Bulk w (fun a θ x => u a θ (b x)) :=
  fun i =>
  { bulk := fun a he' => (hu.bulk a he').pull_lab (h.plan a he') hb hm he (hp a he') i
    price := fun a he' θ _ hx => (hu i).price a he' θ _ (hm hx)
    joint := LiftsOn.comp (hu i).joint
      (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (hb.lifts.comp LiftsOn.id.snd.snd (fun _ hx => subset_kThick hx.2.2))))
      (fun _ hx => ⟨hx.1, hx.2.1, hm hx.2.2⟩)
    arc := fun hs θ x hx => Cart.arc_iff.mp (ha hs θ x hx) i }

end Family

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo
