module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra.Collision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Cap estimates and verification of the beat response

ADS Xflat, Single-ray response.

This concludes the single-ray algebra: the specifications from
`Null.API.Tie.Response` are verified. See `Algebra.Basis` for
the construction and explanation of the continuation.

* `Cap.estimates`: normalized estimates on the symbols.
  `Halo` tracks compact-parameter dependence at standard scale;
  jets can have additional budget losses.
  Projection off a direction gives a gain (`Cap.gap_vec`,
  `High.angle`) using alignment in the cap hypotheses.
  Cases according to cutoffs; inside the interaction zone, use
  `Collision.second`, blowing up a collision to get the quadratic
  gain on *all* jets.
* `physical`: return to physical scale for the cap estimates.
* `Good.balance`: exact identity for the residuals, also at physical
  scale; at a root the off-sheet term disappears.
* To finish, pointwise estimates via tests constant in the cap
  parameters.

Main results: `response_ok`, `residual_ok`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open Ultra RM Action Matrix Filter
open scoped Matrix.Norms.Elementwise Topology ContDiff ComplexConjugate
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

open WGeo.Ray

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {b : Budget}

/-! ## Normalized tests -/

theorem rescale_halo [FiniteDimensional ℝ F] {x : Hy (E → F)} {g : Hy ℝ}
    (hx : CapJet b g x) (hx0 : ‖x 0‖ ≲ g) :
    ∃ u : F, Halo b (fun v => g⁻¹ • x v) u := by
  obtain ⟨u, hu⟩ := To.of_bound (x := g⁻¹ • x 0) (by vgrow [hx0])
  exact ⟨u, by jgrow [hx], hu⟩

namespace Halo

variable {n : ℕ} {x y : Hy (E → V n)} {x₀ y₀ : V n}

theorem congr {u v : Hy (E → F)} {u₀ : F} (h : Halo b u u₀)
    (he : Ev (v =ᶠ[𝓝 0] u)) : Halo b v u₀ :=
  ⟨h.jet.congr he, h.lim.of_ev (he.mono fun h => h.eq_of_nhds)⟩

theorem inv {u : Hy (E → ℝ)} {u₀ : ℝ} (h : Halo b u u₀) (hu : u₀ ≠ 0) :
    Halo b (fun v => (u v)⁻¹) u₀⁻¹ :=
  h.smooth (.inv .id hu)

theorem coeff (hx : Halo b x x₀) (hy : Halo b y y₀) (hne : y₀ ≠ 0) :
    Halo b (fun v => coeff (x v) (y v)) (coeff x₀ y₀) := by
  simp only [TieAlgebra.coeff, div_eq_mul_inv]
  exact (hx.bil hy bil_dot).bil ((hy.bil hy bil_dot).inv (self_dot_ne hne)) bil_smul

theorem coeff_jet {g : Hy ℝ} (hy : Halo b y y₀) (hne : y₀ ≠ 0)
    (hx : CapJet b g x) : CapJet b g (fun v => TieAlgebra.coeff (x v) (y v)) := by
  simp only [TieAlgebra.coeff, div_eq_mul_inv]
  jgrow [bil_dot.jet hx hy.jet, ((hy.bil hy bil_dot).inv (self_dot_ne hne)).jet]

end Halo

/-- Normalized tests; `g` is any comparable gap scale. -/
structure Cap (b : Budget) (a g : Hy ℝ) (w : Hy (E → Query)) (q : S3)
    (ξ π : V 4) : Prop where
  hq : Halo b (fun v => (w v).q.1) q.1
  he : Halo b (fun v => (w v).e) 1
  hx : Halo b (fun v => (w v).ξ) ξ
  hp : Halo b (fun v => (w v).π) π
  ux : rad ξ = 1
  up : rad π = 1
  ha : Ev (a ∈ Set.Ioc (0 : ℝ) 1)
  eq_a : Ev (∀ v, (w v).a = a)
  cost : g ≐ (w 0).gap
  align : ∃ c : Hy (E → ℝ), CapJet b g (fun v => (w v).ξ - c v • (w v).π)

variable {a g : Hy ℝ} {w : Hy (E → Query)} {q : S3} {ξ π : V 4}

namespace Cap
variable (h : Cap b a g w q ξ π)
include h

theorem nx : ξ ≠ 0 := by rintro rfl; simpa using h.ux
theorem np : π ≠ 0 := by rintro rfl; simpa using h.up

theorem pa : Ev (0 < a) := h.ha.mono fun h => h.1

theorem pa0 : Ev (0 < (w 0).a) := by
  filter_upwards [h.pa, h.eq_a] with i h e using e 0 ▸ h

theorem size : g ≐ a + ‖gapVec (w 0).ξ (w 0).π‖ := by
  have : Ev ((w 0).gap = a + ‖gapVec (w 0).ξ (w 0).π‖) :=
    h.eq_a.mono fun e => by rw [Query.gap, e]; rfl
  ugrow [h.cost, this]

theorem ga : a ≲ g := by ugrow [h.pa, h.size]
theorem gv : ‖gapVec (w 0).ξ (w 0).π‖ ≲ g := by ugrow [h.pa, h.size]

theorem gne : Ev (g ≠ 0) := by ugrow [h.pa, h.ga]

theorem g_bound : g ≲ 1 := by
  have : ‖gapVec (w 0).ξ (w 0).π‖ ≲ ‖(w 0).ξ‖ := orth_bound _ h.hp.lim h.np
  ugrow [this, h.hx.lim.norm_bound, h.size, h.pa, h.ha.mono (fun h => h.2)]

theorem gap_vec : CapJet b g (fun v => gapVec (w v).ξ (w v).π) := by
  obtain ⟨c, hc⟩ := h.align
  have : CapJet b g (fun v => orth ((w v).ξ - c v • (w v).π) (w v).π) := by
    unfold orth
    jgrow [hc, h.hp.coeff_jet h.np hc, h.hp.jet]
  simp only [orth_sub] at this
  exact this

theorem seed_jet : CapJet b (a ^ 3 / g) (fun v => (w v).h) := by
  unfold Query.h
  suffices hh : CapJet b (a ^ 3 / g) (fun v => seed a (w v).ξ (w v).π) from
    hh.congr (h.eq_a.mono fun e => Eventually.of_forall fun v => by simp only [e])
  by_cases hf : Ev (2 * a < ‖gapVec (w 0).ξ (w 0).π‖)
  · apply JAt.zero.congr
    filter_upwards [hf, h.pa, h.gap_vec.sm] with i hf ha hs
    filter_upwards [hs.continuousAt.norm.eventually (lt_mem_nhds hf)] with v hv
    exact seed_zero ha hv.le
  · have ha : Ev (‖gapVec (w 0).ξ (w 0).π‖ ≤ 2 * a) := (ev_not.mpr hf).mono not_lt.mp
    have hg : g ≲ a := by ugrow [ha, h.size]
    obtain ⟨u, hu⟩ := rescale_halo (g := a) (h.gap_vec.mono (by ugrow [hg]))
      (by ugrow [h.gv, hg])
    have f : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition (2 - x)) :=
      Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    simp only [seed]
    jgrow [((hu.bil hu bil_dot).smooth (.of_global f)).jet, hg, h.gne]

theorem high_jet : CapJet b 1 (fun v => high (w v).π) :=
  (h.hp.smooth (.of_global high_smooth)).jet

end Cap

structure High (b : Budget) (a g : Hy ℝ) (w : Hy (E → Query))
    (q : S3) (ξ π : V 4) : Prop extends Cap b a g w q ξ π where
  ht : π 0 ≠ 0
  ns : space π ≠ 0

abbrev normal (π : V 4) := pole (sheet π) 1 (space π)

namespace High

variable (h : High b a g w q ξ π)
include h

theorem sp : Halo b (fun v => space (w v).π) (space π) := h.hp.lin lin_space

theorem sense : Ev (∀ᶠ v in 𝓝 0, sheet (w v).π = sheet π) :=
  h.hp.pulls (sheet_near h.ht)

theorem n : Halo b (fun v => (w v).n) (normal π) := by
  have hn := (h.he.pair h.sp).smooth (.ray (s := sheet π) (.fst .id) (.snd .id) rfl h.ns)
  exact hn.congr (h.sense.mono fun e => e.mono fun _ he => by simp only [Query.n, he])

theorem nondeg : Nondeg 1 (normal π) := TieAlgebra.nondeg reg.self_of_nhds _ h.ns

theorem l : Halo b (fun v => (w v).l) (ξ ⬝ᵥ normal π) := h.hx.bil h.n bil_dot

theorem low_jet : CapJet b 1 (fun v => low (w v).l) :=
  (h.l.smooth (.of_global low_smooth)).jet

theorem time : normal π 0 = 1 := reg.self_of_nhds.base.time_rootRay _ h.ns

theorem region : Query.Region (w 0) (sheet π) π :=
  ⟨h.he.lim, h.pa0, h.hp.lim, h.ns, h.sense.mono fun e => e.self_of_nhds⟩

theorem c : Halo b (fun v => spCoeff (w v).ξ (w v).π) (spCoeff ξ π) :=
  (h.hx.lin lin_space).coeff h.sp h.ns

theorem angle : CapJet b g (fun v => angleVec (w v).ξ (w v).π) := by
  obtain ⟨c, hc⟩ := h.align
  have hcc : CapJet b g (fun v => spCoeff ((w v).ξ - c v • (w v).π) (w v).π) :=
    h.sp.coeff_jet h.ns (lin_space.jet hc)
  have : CapJet b g (fun v => angleVec ((w v).ξ - c v • (w v).π) (w v).π) := by
    unfold angleVec; jgrow [hc, hcc, h.hp.jet]
  exact this.congr ((h.sp.pulls (eventually_ne_nhds h.ns)).mono fun e =>
    e.mono fun _ hv => (angle_sub _ _ hv _).symm)

theorem r : CapJet b g (fun v => (w v).r) :=
  (bil_dot.jet h.angle h.n.jet).mono (by ugrow [])

theorem angle_cost : ‖angleVec (w 0).ξ (w 0).π‖ ≲ g := by
  have : axisGap (w 0).ξ (w 0).π ≲ g := h.gv
  ugrow [this, angle_size (w 0).ξ h.hp.lim h.ns]

theorem nc (hg : g ≺ 1) : spCoeff ξ π ≠ 0 := by
  have hlim := h.hx.lim.sub (h.c.lim.smul h.hp.lim)
  have hz : To (angleVec (w 0).ξ (w 0).π) 0 := To.of_strict (by ugrow [hg, h.angle_cost])
  have e : ξ - spCoeff ξ π • π = 0 := tendsto_nhds_unique hlim hz
  exact fun hn => h.nx (by simpa [hn] using e)

theorem beat : Halo b (fun v => (w v).b) (beatLift (normal π) (space ξ)) :=
  (h.n.pair (h.hx.lin lin_space)).smooth (.lift (.fst .id) (.snd .id))

variable [Pencil.API]

theorem read : Halo b (fun v => readLow (w v).e (w v).n) (readLow 1 (normal π)) :=
  (h.he.pair h.n).smooth (.reading (.fst .id) (.snd .id) h.nondeg)

variable [KitSym] [KitSymOK]

theorem current {z : Hy (E → V 4)} {z₀ : V 4} (hz : Halo b z z₀) (hne : z₀ ≠ 0) :
    CapJet b 1 (fun v => J (w v).q (w v).e (z v) (w v).n) :=
  (((Halo.symbol KitSymOK.conn hne h.hq h.he hz).lin lin_dag).bil h.read bil_mv).jet

theorem edge : CapJet b 1 (fun v => outside (w v).l •
    ((J (w v).q (w v).e (w v).ξ (w v).n, 0) : Reply)) := by
  have ho := (h.l.smooth (.of_global outside_smooth)).jet
  exact (ho.smul ((h.current h.hx h.nx).prodMk .zero)).mono (by ugrow [])

end High

/-! ### Inside both cutoffs -/

structure Both (b : Budget) (a g : Hy ℝ) (w : Hy (E → Query))
    (q : S3) (ξ π : V 4) : Prop extends High b a g w q ξ π where
  si : space ξ ≠ 0

namespace Both

variable (h : Both b a g w q ξ π)
include h

theorem nb : beatLift (normal π) (space ξ) ≠ 0 := lift_ne _ h.si

theorem nb' : beatLift (normal π) (space ξ) + (ξ ⬝ᵥ normal π) • clock ≠ 0 :=
  (beatLift_add h.time ξ).symm ▸ h.nx

theorem complement : CapJet b 1 (fun v => C (w v).e (w v).b) :=
  ((h.he.pair h.beat).smooth (.coeff (.fst .id) (.snd .id) rfl
    (by simpa only [beatLift_space] using h.si))).jet

variable [KitSym] [KitSymOK] [Pencil.API]

theorem jDiff : CapJet b 1 (fun v => (w v).jDiff) :=
  (((Halo.slope KitSymOK.conn h.nb h.nb' h.hq h.he h.beat h.l).lin lin_dag).bil h.read bil_mv).jet

variable [Primitive] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]

theorem second : CapJet b (g ^ 2) (fun v => triple (w v).q (w v).e (w v).b (w v).n) := by
  by_cases hg : 1 ≲ g
  · have hj := h.hq.pair (h.he.pair h.beat)
    simpa only [payload, sph_id] using
      ((hj.pair h.n).smooth (payload_soft q h.nb h.nondeg)).jet.mono
        (show 1 ≲[b] g ^ 2 by ugrow [hg])
  change g ≺ 1 at hg
  have hz : To g 0 := .of_strict (by ugrow [hg])
  obtain ⟨u, hu⟩ := rescale_halo (lin_space.jet h.angle)
    (by ugrow [lin_space.bound (angleVec (w 0).ξ (w 0).π), h.angle_cost])
  have hv := h.hq.pair (h.he.pair (h.sp.pair h.c))
  apply ((Collision.second (sheet π) q h.ns (h.nc hg) u).jet (hv.pair hu) hz).congr
  filter_upwards [h.gne, h.sense] with i hn hs
  filter_upwards [hs] with v hv
  simp only [Collision.zoom, Collision.family, sph_id, smul_inv_smul₀ hn,
    angleVec, space_sub, space_smul, add_sub_cancel, Query.b, Query.n, hv, pole]

theorem inverse : CapJet b (g ^ 2)⁻¹ (fun v => (w v).D⁻¹) := by
  have hB : CapJet b (g ^ 2) (fun v => (w v).B) := h.second.fst
  have hd : CapJet b (g ^ 2) (fun v => (w v).D) := by
    unfold Query.D; jgrow [hB, h.r, h.seed_jet, h.ga]
  jgrow [hd, h.region.denom, h.cost, h.gne]

theorem wave : CapJet b 1 (fun v => (w v).wavePart) :=
  (h.inverse.smul h.second.snd.fst).mono (by ugrow [])

theorem rem : CapJet b 1 (fun v => (w v).rem) := by
  have hv := (Halo.symbol KitSymOK.v h.nb h.hq h.he h.beat).jet
  exact ((bil_mv.jet hv h.wave).mono (by ugrow [])).prodMk
    ((h.inverse.smul h.second.snd.snd).neg.mono (by ugrow []))

theorem inner : CapJet b 1 (fun v => (w v).inner) := by
  have hu := (Halo.symbol KitSymOK.u h.nb h.hq h.he h.beat).jet
  have he := (Halo.symbol KitSymOK.e h.nb h.hq h.he h.beat).jet
  unfold Query.inner
  jgrow [bil_mv.jet hu (bil_mv.jet h.complement h.wave),
    bil_mv.jet he (h.current h.beat h.nb)]

theorem diff : CapJet b 1 (fun v => (w v).diff) := by
  have hk := (Halo.slope KitSymOK.k h.nb h.nb' h.hq h.he h.beat h.l).jet
  unfold Query.diff
  jgrow [bil_mv.jet hk h.inner, h.jDiff, bil_dot.jet (lin_star.jet h.jDiff) h.inner]

end Both

/-! ### Conclusion at normalized scale -/

structure Estimates [KitSym] (b : Budget) (a g : Hy ℝ) (w : Hy (E → Query)) : Prop where
  ans : CapJet b 1 (fun v => (w v).ans)
  ray : CapJet b 1 (fun v => (w v).rayTerm)
  off : CapJet b 1 (fun v => (w v).offTerm)
  error : CapJet b (a ^ 3 / g) (fun v => (w v).error)

section

variable [KitSym] [KitSymOK] [Pencil.API]
  [Primitive] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]

theorem Both.estimates (h : Both b a g w q ξ π) : Estimates b a g w := by
  have hr := h.r.mono (show g ≲[b] 1 by ugrow [h.g_bound])
  constructor
  · unfold Query.ans; jgrow [h.high_jet, h.low_jet, h.inner]
  · unfold Query.rayTerm; jgrow [h.high_jet, h.low_jet, h.diff, hr, h.rem, h.edge]
  · unfold Query.offTerm; jgrow [h.high_jet, h.low_jet, h.c.jet, hr, h.rem]
  · unfold Query.error; jgrow [h.high_jet, h.low_jet, h.seed_jet, h.rem]

theorem High.estimates (h : High b a g w q ξ π) : Estimates b a g w := by
  by_cases hb : space ξ = 0
  · have hl := h.l.pulls (low_zero h.time h.ux hb)
    refine ⟨JAt.zero.congr ?_, ((h.high_jet.smul h.edge).mono (by ugrow [])).congr ?_,
      JAt.zero.congr ?_, JAt.zero.congr ?_⟩ <;>
      filter_upwards [hl] with i hl <;>
      filter_upwards [hl] with v hv <;>
      simp [Query.ans, Query.rayTerm, Query.offTerm, Query.error, hv]
  · exact (Both.mk h hb).estimates

theorem Cap.estimates (h : Cap b a g w q ξ π) : Estimates b a g w := by
  by_cases hb : π 0 = 0 ∨ space π = 0
  · constructor <;>
      apply JAt.zero.congr <;>
      filter_upwards [h.hp.pulls (high_zero h.up hb)] with i hh <;>
      filter_upwards [hh] with v hv <;>
      simp [Query.ans, Query.rayTerm, Query.offTerm, Query.error, hv]
  · exact (High.mk h (not_or.mp hb).1 (not_or.mp hb).2).estimates

end

/-! ## Return to physical scale -/

theorem gap_scale (ξ π : V 4) (r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    axisGap (r • ξ) (s • π) = |r| * axisGap ξ π := by
  have e (x y : ℝ) : r * (s * x) / (s * (s * y)) * s = r * (x / y) := by
    by_cases hy : y = 0
    · simp [hy]
    · field_simp
  unfold axisGap
  rw [smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    e, ← smul_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

theorem gap_dir (ξ π : V 4) (hp : π ≠ 0) :
    axisGap (dir ξ) (dir π) = (rad ξ)⁻¹ * axisGap ξ π := by
  rw [dir, dir, gap_scale _ _ _ (inv_ne_zero (rad_pos_iff.mpr hp).ne'),
    abs_of_nonneg (inv_nonneg.mpr (rad_nonneg _))]

structure Frequency (b : Budget) (k : Hy ℝ) (x : Hy (E → V 4)) : Prop where
  pos : Ev (0 < k)
  size : ‖x 0‖ ≐ k
  jet : CapJet b k x

namespace Frequency

variable {k : Hy ℝ} {x : Hy (E → V 4)} (h : Frequency b k x)
include h

theorem radius : rad (x 0) ≐ k := by ugrow [rad_size (x 0), h.size]

theorem ne : Ev (x 0 ≠ 0) := by
  have : Ev (‖x 0‖ ≠ 0) := by ugrow [h.size, h.pos]
  exact this.mono fun h => norm_ne_zero_iff.mp h

theorem radial : CapJet b k (fun v => rad (x v)) := by
  obtain ⟨u, hu⟩ := rescale_halo h.jet (by ugrow [h.size])
  have ne : u ≠ 0 := by
    rintro rfl
    have : 1 ≲ ‖k⁻¹ • x 0‖ := by vgrow [h.size, h.pos]
    exact hu.lim.norm_strict this
  have hz := (hu.smooth (.radius .id ne)).jet
  have : CapJet b k (fun v => k * rad (k⁻¹ • x v)) := by jgrow [hz]
  apply this.congr
  filter_upwards [h.pos] with i hp
  exact Eventually.of_forall fun v => by
    simp [rad_smul, abs_of_pos hp, mul_inv_cancel_left₀ hp.ne']

theorem inverse : CapJet b k⁻¹ (fun v => (rad (x v))⁻¹) := by
  jgrow [h.radial, h.radius, h.pos]

theorem direction : ∃ ξ, Halo b (fun v => dir (x v)) ξ ∧ rad ξ = 1 := by
  have e : Ev (rad (dir (x 0)) = 1) := h.ne.mono fun h => rad_dir h
  obtain ⟨ξ, _, ht⟩ := unit_limit e
  exact ⟨ξ, ⟨(h.inverse.smul h.jet).mono (by ugrow []), ht⟩,
    tendsto_nhds_unique (ht.post continuous_rad.continuousAt) ((To.const 1).of_ev e)⟩

theorem cost {y : Hy (V 4)} (hy : Ev (y ≠ 0)) :
    axisGap (k⁻¹ • x 0) y ≐ axisGap (dir (x 0)) (dir y) := by
  have h₁ : Ev (axisGap (k⁻¹ • x 0) y = k⁻¹ * axisGap (x 0) y) :=
    h.pos.mono fun h => by simpa [abs_of_pos h] using gap_scale (x 0) y k⁻¹ one_ne_zero
  ugrow [h₁, hy.mono (fun hy => gap_dir (x 0) y hy), h.radius]

theorem aligned {y : Hy (E → V 4)}
    (hc : ∃ c : Hy (E → ℝ), CapJet b (k * g) (fun v => x v - c v • y v)) :
    ∃ c : Hy (E → ℝ), CapJet b g (fun v => dir (x v) - c v • dir (y v)) := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun v => (rad (x v))⁻¹ * (c v * rad (y v)), ?_⟩
  apply ((h.inverse.smul hc).mono (by ugrow [])).congr
  exact .of_forall (Eventually.of_forall fun v => by
    simp only [← smul_smul, rad_smul_dir, smul_sub]; rfl)

end Frequency

/-! ### Cap estimates -/

attribute [local instance] makeTieSym makeResidualSym

section Physical

variable [KitSym] [KitSymOK] [Pencil.API] [Primitive] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]
variable {k p : Hy ℝ} {z : Hy (E → S3)} {e : Hy (E → Mat 4 4)}
  {x y : Hy (E → V 4)} (h : CapTest b k p a z e x y)
include h

theorem physical :
    Estimates b a (a + axisGap (k⁻¹ • x 0) (y 0))
      (fun v => (Query.mk (z v) (e v) a (x v) (y v)).normalize) ∧
    CapJet b k⁻¹ (fun v => (rad (x v))⁻¹) := by
  have hx : Frequency b k x := ⟨h.k_pos, h.xi_size, h.xi_jet⟩
  have hp : Frequency b p y := ⟨h.p_pos, h.pi_size, h.pi_jet⟩
  obtain ⟨ξ, hξ, ux⟩ := hx.direction
  obtain ⟨π, hπ, up⟩ := hp.direction
  obtain ⟨q, hq⟩ := s3_limit (z 0)
  refine ⟨Cap.estimates (q := q)
    ⟨⟨h.q_jet, hq⟩, ⟨h.e_jet, .of_small h.near_id⟩, hξ, hπ, ux, up, h.a_mem,
      .of_forall (fun _ => rfl), ?_, hx.aligned h.aligned⟩, hx.inverse⟩
  change _ ≐ a + axisGap (dir (x 0)) (dir (y 0))
  have hv (x y : Hy (V 4)) : Ev (0 ≤ axisGap x y) := .of_forall (norm_nonneg _)
  ugrow [hx.cost hp.ne, hv (k⁻¹ • x 0) (y 0), hv (dir (x 0)) (dir (y 0)), h.a_mem.mono (fun h => h.1)]

theorem caps : CapJet b k⁻¹ (fun v => response (z v) (e v) a (x v) (y v)) := by
  obtain ⟨hh, hi⟩ := physical h
  exact (hi.smul hh.ans).mono (by ugrow [])

theorem caps_residual :
    let g : Hy ℝ := a + axisGap (k⁻¹ • x 0) (y 0)
    CapJet b (k⁻¹ ^ 2) (fun v => rColumn (z v) (e v) a (x v) (y v)) ∧
    CapJet b (k⁻¹ ^ 3) (fun v => rScalar (z v) (e v) a (x v) (y v)) ∧
    CapJet b (k⁻¹ * a ^ 3 / g) (fun v => eColumn (z v) (e v) a (x v) (y v)) ∧
    CapJet b (k⁻¹ ^ 2 * a ^ 3 / g) (fun v => eScalar (z v) (e v) a (x v) (y v)) := by
  obtain ⟨hh, hi⟩ := physical h
  have h₂ : CapJet b (k⁻¹ ^ 2) (fun v => (rad (x v))⁻¹ ^ 2) := by jgrow [hi]
  have h₃ : CapJet b (k⁻¹ ^ 3) (fun v => (rad (x v))⁻¹ ^ 3) := by jgrow [hi]
  exact ⟨(h₂.smul hh.ray.fst).mono (by ugrow []), (h₃.smul hh.ray.snd).mono (by ugrow []),
    (hi.smul hh.error.fst).mono (by ugrow []), (h₂.smul hh.error.snd).mono (by ugrow [])⟩

end Physical

/-! ## The residual identities, with scale restored -/

namespace Query

variable [KitSym]

def defect (w : Query) (n : V 4) : Reply :=
  let j := J w.q w.e w.ξ n
  let t := response w.q w.e w.a w.ξ w.π
  (symK w.q w.e w.ξ *ᵥ t + j, star j ⬝ᵥ t)

def weighted (w : Query) (n : V 4) : Reply :=
  (rad w.ξ • (w.defect n).1, rad w.ξ ^ 2 • (w.defect n).2)

def Balance (w : Query) (n : V 4) : Prop :=
  w.weighted n =
    ((w.ξ ⬝ᵥ n) / rad w.ξ) • w.normalize.rayTerm +
    ((w.π ⬝ᵥ n) / rad w.π) • w.normalize.offTerm +
    w.normalize.error

theorem weighted_eq (w : Query) (he : Scaling w.e) (hx : w.ξ ≠ 0) :
    w.weighted w.normalize.n =
    w.normalize.mismatch w.normalize.ξ w.normalize.ans := by
  have hp := inv_pos.mpr (rad_pos_iff.mpr hx)
  have hk : symK w.normalize.q w.normalize.e w.normalize.ξ = _ := he.k w.q hx hp
  have hj : J w.normalize.q w.normalize.e w.normalize.ξ w.normalize.n =
      rad w.ξ • J w.q w.e w.ξ w.normalize.n := by
    change (symConn w.q w.e (dir w.ξ))ᴴ *ᵥ _ = _
    rw [dir, he.conn w.q hx hp, inv_inv, conjTranspose_smul, star_trivial, smul_mulVec]
    rfl
  simp only [weighted, defect, mismatch, hk, hj, response_eq, smul_add,
    mulVec_smul, dotProduct_smul, star_smul, star_trivial, smul_dotProduct, smul_smul]
  rw [sq, mul_assoc, mul_inv_cancel₀ (rad_pos_iff.mpr hx).ne', one_smul, mul_one]
  rfl

theorem Balance.decomp {w : Query} {n : V 4} (h : w.Balance n)
    (hx : w.ξ ≠ 0) (hp : w.π ⬝ᵥ n = 0) :
    (w.defect n).1 = (w.ξ ⬝ᵥ n) • ((rad w.ξ)⁻¹ ^ 2 • w.normalize.rayTerm.1) +
      (rad w.ξ)⁻¹ • w.normalize.error.1 ∧
    (w.defect n).2 = (w.ξ ⬝ᵥ n) • ((rad w.ξ)⁻¹ ^ 3 • w.normalize.rayTerm.2) +
      (rad w.ξ)⁻¹ ^ 2 • w.normalize.error.2 := by
  have hn := (rad_pos_iff.mpr hx).ne'
  rw [Balance, hp, zero_div, zero_smul, add_zero] at h
  constructor
  · rw [← inv_smul_smul₀ hn (w.defect n).1]
    change _ • (w.weighted n).1 = _
    rw [h, Prod.fst_add, Prod.smul_fst, smul_add, smul_smul, smul_smul]
    rw [div_eq_mul_inv, mul_left_comm, sq]
  · rw [← inv_smul_smul₀ (pow_ne_zero 2 hn) (w.defect n).2]
    change _ • (w.weighted n).2 = _
    rw [h, Prod.snd_add, Prod.smul_snd, smul_add, smul_smul, smul_smul, ← inv_pow]
    rw [div_eq_mul_inv, mul_left_comm, pow_succ _ 2]

omit [KitSym] in
theorem norm_ray (w : Query) {s : Sense} (hp : w.π ≠ 0) (hc : OnCone w.π s) :
    w.normalize.n = pole s w.e (space w.π) := by
  change rootRay _ (sheet (dir w.π)) (space (dir w.π)) = _
  rw [((hc.dir hp).full (rad_dir hp)).2, dir, space_smul,
    rootRay_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hp))]
  rfl

end Query

/-- Pointwise hypotheses. -/
structure Good (w : Hy Query) : Prop where
  he : To w.e 1
  ha : Ev (w.a ∈ Set.Ioc (0 : ℝ) 1)
  hx : Ev (w.ξ ≠ 0)
  hp : Ev (w.π ≠ 0)

namespace Good

variable {w : Hy Query} (h : Good w)
include h

theorem ux : Ev (rad w.normalize.ξ = 1) := h.hx.mono fun h => rad_dir h
theorem up : Ev (rad w.normalize.π = 1) := h.hp.mono fun h => rad_dir h
theorem pa : Ev (0 < w.a) := h.ha.mono fun h => h.1

variable [KitSym] [KitSymOK] [Pencil.API] [Primitive] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]

theorem balance {s : Hy Sense} (hc : Ev (OnCone w.π s)) :
    Ev (w.Balance (pole s w.e (space w.π))) := by
  have hcn : Ev (OnCone w.normalize.π s) := by
    filter_upwards [hc, h.hp] with i hc hp using hc.dir hp
  have hb := Query.exact_cone (w := w.normalize) h.he h.pa h.ux h.up hcn
  filter_upwards [hb, hc, h.he.ev scaling, h.hx, h.hp] with i hb hc hs hx hp
  rw [← w.norm_ray hp hc, Query.Balance, w.weighted_eq hs hx, hb]
  simp only [Query.l, Query.u, Query.normalize, dir, smul_dotProduct,
    smul_eq_mul, div_eq_inv_mul]

end Good

/-! ## Pointwise estimates -/

private theorem price {u x y z : Hy E} {r t f : Hy ℝ}
    (hu : Ev (u = r • x + t • y + z))
    (hx : ‖x‖ ≲[Budget.base] 1) (hy : ‖y‖ ≲[Budget.base] 1) (hz : ‖z‖ ≲ f)
    (hf : Ev (0 ≤ f)) : ‖u‖ ≲ |r| + |t| + f := by
  vgrow [hu, hx, hy, hz, hf]

namespace Good

variable {w : Hy Query} (h : Good w)
include h

theorem gap_le : w.a ≲ w.normalize.gap := by
  have : Ev (w.a ≤ w.normalize.gap) := .of_forall
    (le_add_of_nonneg_right (norm_nonneg (gapVec w.normalize.ξ w.normalize.π)))
  ugrow [this, h.pa]

theorem constant :
    ∃ q ξ π, Cap Budget.base w.a w.normalize.gap (fun _ : ℝ => w.normalize) q ξ π := by
  obtain ⟨q, hq⟩ := s3_limit w.normalize.q
  obtain ⟨ξ, ux, hx⟩ := To.of_compact (isCompact_rad_eq _) h.ux
  obtain ⟨π, up, hp⟩ := To.of_compact (isCompact_rad_eq _) h.up
  refine ⟨q, ξ, π, .const hq, .const h.he, .const hx, .const hp, ux, up, h.ha,
    .of_forall (fun _ => rfl), by ugrow [], fun _ => coeff w.normalize.ξ w.normalize.π,
    JAt.const ?_⟩
  have : Ev (‖gapVec w.normalize.ξ w.normalize.π‖ ≤ w.normalize.gap) :=
    h.pa.mono fun h => le_add_of_nonneg_left h.le
  change ‖gapVec w.normalize.ξ w.normalize.π‖ ≲[_] _
  ugrow [this]

def fee (w : Query) := if axisGap w.ξ w.π ≤ 2 * w.a * rad w.ξ then w.a ^ 2 else 0

variable [KitSym] [KitSymOK] [Pencil.API] [Primitive] [PencilCompact] [KitPencil]
  [DispersionAPI] [Pencil.KernelAPI] [KitFlux]

theorem size : ‖response w.q w.e w.a w.ξ w.π‖ ≲ (rad w.ξ)⁻¹ := by
  obtain ⟨_, _, _, hc⟩ := h.constant
  have : ‖w.normalize.ans‖ ≲ 1 := Budget.bound_base.mp hc.estimates.ans.val
  change ‖(rad w.ξ)⁻¹ • w.normalize.ans‖ ≲ _
  vgrow [this]

theorem error : ‖w.normalize.error‖ ≲ fee w := by
  by_cases hc : Ev (axisGap w.ξ w.π ≤ 2 * w.a * rad w.ξ)
  · obtain ⟨_, _, _, ht⟩ := h.constant
    have he : ‖w.normalize.error‖ ≲ w.a ^ 3 / w.normalize.gap :=
      Budget.bound_base.mp ht.estimates.error.val
    have : Ev (fee w = w.a ^ 2) := hc.mono fun hc => ite_eq_left hc
    ugrow [he, h.gap_le, this]
  · have hz : Ev (w.normalize.error = 0) := by
      filter_upwards [ev_not.mpr hc, h.pa, h.hx, h.hp] with i hc ha hx hp
      have : w.normalize.h = 0 := by
        apply seed_zero ha
        change _ ≤ axisGap (dir w.ξ) (dir w.π)
        rw [gap_dir _ _ hp, ← div_eq_inv_mul, le_div_iff₀ (rad_pos_iff.mpr hx)]
        exact le_of_not_ge hc
      rw [Query.error, this, zero_smul, smul_zero, smul_zero]
    vgrow [hz]

theorem beat (s : Hy Sense) (hc : Ev (OnCone w.π s)) :
    let n : Hy (V 4) := pole s w.e (space w.π)
    rad w.ξ * ‖(w.defect n).1‖ + rad w.ξ ^ 2 * ‖(w.defect n).2‖ ≲
      |w.ξ ⬝ᵥ n| / rad w.ξ + |w.π ⬝ᵥ n| / rad w.π + fee w := by
  intro n
  obtain ⟨_, _, _, ht⟩ := h.constant
  have hf : Ev (0 ≤ fee w) := .of_forall (by intro; unfold fee; split <;> positivity)
  have he : Ev (w.Balance n) := h.balance hc
  unfold Query.Balance at he
  let bill : Hy ℝ := |(w.ξ ⬝ᵥ n) / rad w.ξ| + |(w.π ⬝ᵥ n) / rad w.π| + fee w
  have hb : ‖w.weighted n‖ ≲ bill :=
    price he ht.estimates.ray.val ht.estimates.off.val h.error hf
  unfold Query.weighted at hb
  have : rad w.ξ * ‖(w.defect n).1‖ + rad w.ξ ^ 2 * ‖(w.defect n).2‖ ≲ bill := by vgrow [hb]
  simpa only [bill, abs_div, abs_of_nonneg (rad_nonneg _)] using this

end Good

/-! ## Assembly -/

theorem residual_ok [KitSym] [KitSymOK] [Pencil.API] [Primitive] [PencilCompact]
    [KitPencil] [DispersionAPI] [Pencil.KernelAPI] [KitFlux] : ResidualSymOK where
  caps h := caps_residual h
  decomp {e} he := by
    refine ev_forall.mpr fun q => ev_forall.mpr fun a => ev_imp.mpr fun ha =>
      ev_forall.mpr fun ξ => ev_imp.mpr fun hx => ev_forall.mpr fun s =>
      ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
    have ht : To e 1 := .of_small he
    let w : Hy Query := ⟨q, e, a, ξ, rootCov (solderMetric e) s u⟩
    have hg : Good w := ⟨ht, ha, hx, hu.mono (fun hu => cov_ne _ _ hu)⟩
    have hc : Ev (OnCone w.π s) := (ht.ev sane).mono fun hs => root_onCone hs _ _
    filter_upwards [hx, hg.balance hc, ht.ev reg] with i hx hb hr
    have : w.Balance (pole s e u) := by
      change w.Balance (pole s e (space (rootCov (solderMetric e) s u))) at hb
      rwa [space_rootCov] at hb
    exact this.decomp hx (ray_annihilate hr s u)

theorem response_ok [KitSym] [KitSymOK] [Primitive] [PrimitiveSymbol]
    [Pencil.API] [PencilCompact] [KitPencil] [DispersionAPI] [Pencil.KernelAPI]
    [KitFlux] [ReflectionAPI] [CovarianceAPI] [SpectralAPI] : TieSymOK where
  jLow_eq _ _ := rfl
  jLow_real := readLow_real
  jLow_turn := readLow_turn
  gram_eq := gram_eq
  gram := gram_compact
  fiber he := ((To.of_small he).ev sane).mono fun h => h.tieFiber
  collinear := Collinear.full
  size q {e} he {a} ha {ξ π} hx hp :=
    Good.size (w := ⟨q, e, a, ξ, π⟩) ⟨.of_small he, ha, hx, hp⟩
  beat q {e} he {a} ha {ξ π} hx hp s hc :=
    Good.beat (w := ⟨q, e, a, ξ, π⟩) ⟨.of_small he, ha, hx, hp⟩ s hc
  caps h := caps h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Null.TieAlgebra.response_ok
  SmoothBranching.ADS.Null.TieAlgebra.residual_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.TieAlgebra
