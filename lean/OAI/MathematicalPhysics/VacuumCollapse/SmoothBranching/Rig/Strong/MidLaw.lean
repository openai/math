module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.MidOrbit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# What is seen mid-leg

We use the midpoint comparison laws on short legs. In essence, on the
contact plane, transverse midpoint position is the *average* of endpoint
positions, up to identification and small errors. This is a law just for
the differentials, on the pulse spatial scale.

* Nonfocality on very narrow cones. Used for address reading on links.
* On a bridge orbit, the law identifies each invariant bank as a graph
  over position. For example for the stable direction, in the leg
  coordinates we vary initial transverse position; final transverse
  position barely varies, so the midpoint projection is half the identity
  to leading order.
* For the gap of slopes, we only need the angle law on variations that
  fix midpoint position exactly to first order, because we can apply it
  on differences of the bank vectors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open Ultra Hinge

section
variable {E : Type*} [NormedAddCommGroup E]

private theorem shadow {x : Hy E} [ProperSpace E] (hx : ‖x‖ ≲ 1) :
    ∃ y, Near (𝓝 y) x := by
  obtain ⟨_, h⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le (h.mono fun h => (le_abs_self _).trans h)

private theorem limited {x : Hy E} {y : E} (hx : Near (𝓝 y) x) : ‖x‖ ≲ 1 := by
  obtain ⟨_, _, h⟩ := hx.bounded
  ugrow [h]

end

private theorem probe (F : Hy Endom) :
    ∃ x : Hy (V 2), ‖x‖ ≲ 1 ∧ ‖F‖ ≲ ‖F x‖ := by
  have h : Ev (∃ x, ‖x‖ ≤ 1 ∧ ‖F‖ / 2 ≤ ‖F x‖) := by
    refine .of_forall ?_
    intro i
    by_cases h : F = (0 : Endom)
    · exact ⟨0, by simp, by simp [h]⟩
    obtain ⟨x, hx, he⟩ := F.exists_lt_apply_of_lt_opNorm (half_lt_self (norm_pos_iff.mpr h))
    exact ⟨x, hx.le, he.le⟩
  obtain ⟨x, hx⟩ := ev_exists.mp h
  exact ⟨x, by ugrow [hx]⟩

private theorem regular {F : Hy Endom}
    (h : ∀ x : Hy (V 2), ‖x‖ ≲ 1 → ‖F x‖ ≲ 1 ∧ (‖F x‖ ≺ 1 → ‖x‖ ≺ 1)) :
    ‖F‖ ≲ 1 ∧ Ev F.IsInvertible ∧ ‖F.inverse‖ ≲ 1 := by
  obtain ⟨x, hx, he⟩ := probe F
  have hb := he.trans (h x hx).1
  obtain ⟨G, hG⟩ := shadow hb
  have hi : Function.Injective G := by
    refine (injective_iff_map_eq_zero G).mpr ?_
    intro y hy
    have hv : ‖F y‖ ≺ 1 := by
      have hc := hG.map (f := fun H : Endom => H y)
        ((continuous_id.clm_apply continuous_const).tendsto G)
      simpa [hy] using near_nhds_iff.mp hc
    by_contra hn
    ugrow [(h y (Bound.const _)).2 hv, norm_pos_iff.mpr hn]
  have hi' : G.IsInvertible :=
    ⟨(LinearEquiv.ofBijective G.toLinearMap ⟨hi,
      LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, rfl⟩
  exact ⟨hb, hG.ev (ContinuousLinearEquiv.isOpen.mem_nhds hi'),
    limited (hG.map (hi'.contDiffAt_map_inverse (n := 0)).continuousAt)⟩

private theorem turn {R : Hy (Mat 2 2)} (hb : ‖R‖ ≲ 1) (hd : R.det ≐ 1)
    (x : Hy (V 2)) : ‖R *ᵥ x‖ ≐ ‖x‖ := by
  obtain ⟨S, hS⟩ := shadow hb
  have hs : S.det ≠ 0 := by
    intro he
    have hn := hS.map ((contDiff_det (k := 0)).continuous.tendsto S)
    rw [he, near_zero_iff] at hn
    exact hn hd.2
  have hi := limited (hS.map (contDiffAt_matrix_inv (k := 0) hs).continuousAt)
  have he : Ev (mulVecB R⁻¹ (mulVecB R x) = x) := by
    have hd : Ev (R.det ≠ 0) := by ugrow [hd]
    filter_upwards [hd] with _ h
    rw [mulVecB_apply, mulVecB_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]
  change ‖mulVecB R x‖ ≐ ‖x‖
  vgrow [he, hb, hi]

/-- Reformulation of the near-midpoint comparison on bounded displacements.
Here `A` takes leg variations in their natural coordinates (longitudinal
coordinate in the stretched variable) and reads phase variations at the
frame, divided by the pulse width. -/
structure MidLaw (A : Hy (Ends →L[ℝ] Hb.Phase)) (L D : Hy ℝ)
    (R : Hy (Mat 2 2)) (c : Hy ℝ) : Prop where
  large : 1 ≺ L
  turn (x : Hy (V 2)) : ‖R *ᵥ x‖ ≐ ‖x‖
  factor : c ≐ 1
  positive : Ev (0 < c)
  law (d : Hy Ends) :
    L * d.1.1 ≲ 1 → ‖d.1.2‖ ≲ 1 → ‖d.2‖ ≲ 1 →
    (A d).1.1 - L * d.1.1 ≺ 1 ∧
    ‖(2 : ℝ) • (A d).1.2 - (d.1.2 + R *ᵥ d.2)‖ ≺ 1 ∧
    (Ev ((A d).1 = 0) → ‖D • (A d).2 + c • d.1.2‖ ≺ 1)

namespace MidLaw

variable {A : Hy (Ends →L[ℝ] Hb.Phase)} {L D c : Hy ℝ} {R : Hy (Mat 2 2)}
  (h : MidLaw A L D R c) {d : Hy Ends}
include h

/-- In the contact plane and with bounded transverse endpoint variation,
the longitudinal variation must in fact be tiny even after scaling up. -/
theorem axial (hz : Ev ((A d).1.1 = 0)) (hx : ‖d.1.2‖ ≲ 1) (hy : ‖d.2‖ ≲ 1) :
    L * d.1.1 ≺ 1 := by
  have hl := h.large.nz
  let u : Hy Ends := ((L⁻¹, 0), 0)
  let v : Hy Ends := ((0, d.1.2), d.2)
  have hl' : Ev (L * L⁻¹ = 1) := hl.mono fun h => mul_inv_cancel₀ h
  have hb := Bound.const ‖(0 : V 2)‖
  have hu : (A u).1.1 - L * L⁻¹ ≺ 1 := (h.law u (Bound.of_ev_eq hl') hb hb).1
  have hv : (A v).1.1 ≺ 1 := by
    simpa [v] using (h.law v (show L * 0 ≲ 1 by simpa using (Bound.zero : 0 ≲ 1)) hx hy).1
  have he : Ev (L * d.1.1 * (A u).1.1 + (A v).1.1 = 0) := by
    filter_upwards [hz, hl] with _ hz hl
    have eq : (L * d.1.1) • u + v = d := by
      ext <;> simp [u, v]
      field_simp
    rw [← hz]
    exact congrArg (fun z => z.1.1) (show (L * d.1.1) • A u + A v = A d by
      rw [← map_smul, ← map_add, eq])
  ugrow [hl', hu, hv, he]
theorem average (hz : Ev ((A d).1.1 = 0)) (hx : ‖d.1.2‖ ≲ 1) (hy : ‖d.2‖ ≲ 1) :
    ‖(2 : ℝ) • (A d).1.2 - (d.1.2 + R *ᵥ d.2)‖ ≺ 1 :=
  (h.law d (h.axial hz hx hy).bound hx hy).2.1

theorem screen_bound (hz : Ev ((A d).1.1 = 0)) (hx : ‖d.1.2‖ ≲ 1) (hy : ‖d.2‖ ≲ 1) :
    ‖(A d).1.2‖ ≲ 1 := by
  vgrow! [h.average hz hx hy, hx, hy, h.turn d.2]

theorem flat (hz : Ev ((A d).1.1 = 0)) (hx : ‖d.1.2‖ ≲ 1) (hy : ‖d.2‖ ≲ 1)
    (ho : ‖d.1.2‖ ≺ 1 ∨ ‖d.2‖ ≺ 1) (hp : ‖(A d).1.2‖ ≺ 1) :
    ‖d‖ ≺ 1 := by
  have hxy : ‖d.1.2‖ ≺ 1 ∧ ‖d.2‖ ≺ 1 := by
    vgrow! [h.average hz hx hy, h.turn d.2, ho, hp]
  vgrow [hxy, h.axial hz hx hy, h.large]

theorem angle (hz : Ev ((A d).1 = 0)) (hx : ‖d.1.2‖ ≲ 1) (hy : ‖d.2‖ ≲ 1) :
    ‖D • (A d).2 + c • d.1.2‖ ≺ 1 :=
  (h.law d (h.axial (hz.mono fun h => congrArg Prod.fst h) hx hy).bound hx hy).2.2 hz

end MidLaw

theorem Show.gaze_law {a : Hy Show} {t : Hy Tick} {u : Hy ℝ} {v : Hy Vertex}
    (hs : Tempo a.s)
    (hv : Player.MidView a.p a.s a.g t u (a.X.chord t) v) :
    ∃ R c, MidLaw (a.gaze t v) a.s.L (a.p.duration t) R c := by
  obtain ⟨R, c, hb, hd, hc, hpos, h⟩ := hv.law
  refine ⟨R, c, hs.L_large, turn hb hd, hc, hpos, ?_⟩
  intro d hl hx hy
  let z : Hy Hb.Phase := a.p.viewD a.s a.g t u v (a.X.chord t)
    (a.s.L * d.1.1) d.1.2 d.2
  have he : Ev (a.gaze t v d = z) := by
    filter_upwards [hv.time, hs.L_pos] with _ ht hp
    dsimp [z, Player.viewD, Show.gaze]
    rw [ht, mul_div_cancel_left₀ _ hp.ne']
    rfl
  obtain ⟨hu, hs, ha⟩ := h _ _ _ hl hx hy
  refine ⟨(Bound.of_ev_eq (he.mono ?_)).trans_strict hu,
    (Bound.of_ev_eq (he.mono ?_)).trans_strict hs, fun hp =>
      (Bound.of_ev_eq (he.mono ?_)).trans_strict (ha ?_)⟩
  · intro _ h; rw [h]
  · intro _ h; rw [h]
  · intro _ h; rw [h]
  · exact (he.and hp).mono fun h => (congrArg Prod.fst h.1).symm.trans h.2

/-! ## Link clarity -/

private theorem gaze_zero [SectionAPI] {a : Show} (h : a.Done) {t v}
    (ht : a.s.Leg t) (hm : a.p.Mid a.s t (v.x 0))
    (hv : Aligned a.g (a.p.state a.g t (v.x 0) (a.X.chord t)) v)
    {d : Ends}
    (hz : (fderiv ℝ (a.p.state a.g t (v.x 0)) (a.X.chord t) d).1 = 0) :
    (a.gaze t v d).1 = 0 := by
  let f := a.p.state a.g t (v.x 0)
  let q := a.X.chord t
  have df : DifferentiableAt ℝ f q :=
    ((h.safe ht).cd_state (Ioo_subset_Icc_self (h.mid ht hm))).differentiableAt (by decide)
  have dv : DifferentiableAt ℝ (v.cut.chart ∘ f) q :=
    ((chart_cd hv.valid).differentiableAt (by decide)).comp _ df
  have he := DFunLike.congr_fun (dv.hasFDerivAt.fst.unique
    ((v.cd_cut_coord (n := 1)).contDiffAt.differentiableAt one_ne_zero |>.hasFDerivAt.comp _
      df.hasFDerivAt.fst)) d
  have he' : (fderiv ℝ (v.cut.chart ∘ f) q d).1 = 0 := he.trans
    ((congrArg (fderiv ℝ v.cut.coord (f q).1) hz).trans (map_zero _))
  exact (congrArg (a.s.r⁻¹ • ·) he').trans (smul_zero _)

private theorem tiny_one {a : Hy Show} (hs : Tempo a.s) {d : Hy Ends} (hd : ‖d‖ ≲ 1)
    (h : Ev (∃ s, a.X.Tight s d)) :
    ‖d.1.2‖ ≺ 1 ∨ ‖d.2‖ ≺ 1 := by
  have h' : Ev (‖d.1.2‖ ≤ a.s.ε ^ 95 * ‖d‖ ∨ ‖d.2‖ ≤ a.s.ε ^ 95 * ‖d‖) := by
    filter_upwards [h] with _ h
    obtain ⟨_ | _, hs⟩ := h
    · exact .inr hs
    · exact .inl hs
  ugrow [h', hd, hs.ε_small]

private theorem tighten_scale {X : Strings} {s : End} {d : Ends}
    (h : X.Tight s d) (c : ℝ) : X.Tight s (c • d) := by
  rw [Strings.Tight, show hand s (c • d) = c • hand s d by cases s <;> rfl,
    norm_smul, norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem Show.clear [SectionAPI] {a : Hy Show} (h : Ev a.Done) (hs : Tempo a.s) {M : ℝ}
    (hp : Player.Style a.p a.s M a.g) : Ev a.Clear := by
  simp only [Clear]
  rw [ev_forall]
  intro l
  rw [ev_imp]
  intro hl
  let t : Hy Tick := a.chair (.link l)
  have ht : Ev (a.s.Step t ∧ a.p.Mid a.s t (a.seat l)) :=
    (h.and hl).mono fun hz => hz.1.card.seats _ hz.2
  obtain ⟨v, hv⟩ := hp.mid ht.left ht.right (h.mono fun h => (h.chord_box t).le)
  obtain ⟨_, _, law⟩ := Show.gaze_law hs hv
  rw [ev_forall]
  intro s
  rw [ev_forall]
  intro q
  rw [ev_imp, ev_imp]
  intro hq hz
  by_contra hn
  have hn' : Ev (q ≠ 0) := ev_not.mpr hn
  let d : Hy Ends := ‖q‖⁻¹ • q
  have he : Ev (‖d‖ = 1) := hn'.mono fun h => by simp [d, norm_smul, h]
  have hd := Bound.of_ev_eq he
  have ho := tiny_one hs hd (hq.mono fun hq => ⟨_, tighten_scale hq _⟩)
  have hz' : Ev ((a.gaze t v d).1 = 0) := by
    filter_upwards [h, ht, hv.time, hv.aligned, hz] with _ h ht he hv hz
    apply gaze_zero h ht.1.leg (he.symm ▸ ht.2) (he.symm ▸ hv)
    simp only [he, d, map_smul, Prod.smul_fst]
    exact (congrArg (‖q‖⁻¹ • ·) hz).trans (smul_zero _)
  have hf : Ev (‖(a.gaze t v d).1.2‖ = 0) := hz'.mono fun h => by rw [h]; exact norm_zero
  have hf' := law.flat (hz'.mono fun h => congrArg Prod.fst h) (by vgrow [hd])
    (by vgrow [hd]) ho (by ugrow [hf])
  exact hf' (Bound.of_ev_eq (he.mono fun h => h.symm))

/-! ## Hinge analysis -/

namespace MidOrbit

/-- Good mid-leg data with the comparisons on bounded variations. -/
structure Sweet (m : Hy MidOrbit) (R : Hy (Mat 2 2)) (c : Hy ℝ) : Prop where
  good : Ev m.Good
  tempo : Tempo m.a.s
  K : m.a.K ≲ 1
  κ : m.a.κ ≺ 1
  short : m.a.p.duration m.t ≐ m.a.s.b * m.a.s.a ^ 24
  plates : MidLaw m.A m.a.s.L (m.a.p.duration m.t) R c

namespace Sweet

variable {m : Hy MidOrbit} {R : Hy (Mat 2 2)} {c : Hy ℝ} (h : Sweet m R c)
include h

variable {x : Hy (V 2)}

theorem jac (hx : ‖x‖ ≲ 1) (s : End) : ‖m.jac s x‖ ≲ 1 := by
  have hb : Ev (‖m.jac s x‖ ≤ m.a.K * ‖x‖) := h.good.mono fun h => h.jac_bound s x
  ugrow [hb, hx, h.K]

private theorem jac_small (hx : ‖x‖ ≲ 1) (s : End) :
    ‖hand s (m.jac s x)‖ ≺ 1 := by
  have hb : Ev (‖hand s (m.jac s x)‖ ≤ m.a.κ * ‖x‖) :=
    h.good.mono fun h => h.jac_hand s x
  ugrow [hb, hx, h.κ]

section Banks
variable [SectionAPI] [EndAPI]

private theorem picture (hx : ‖x‖ ≲ 1) (s : End) :
    ‖m.screen s x‖ ≲ 1 ∧ (‖m.screen s x‖ ≺ 1 → ‖x‖ ≺ 1) := by
  let d : Hy Ends := m.jac s x
  have hd : ‖d‖ ≲ 1 := h.jac hx s
  have hx₁ : ‖d.1.2‖ ≲ 1 := by vgrow [hd]
  have hx₂ : ‖d.2‖ ≲ 1 := by vgrow [hd]
  have hz : Ev ((m.A d).1.1 = 0) := h.good.mono fun h => h.contact s x
  refine ⟨h.plates.screen_bound hz hx₁ hx₂, fun he => ?_⟩
  have ho : ‖d.1.2‖ ≺ 1 ∨ ‖d.2‖ ≺ 1 := by
    cases s
    · exact .inr (h.jac_small hx .stable)
    · exact .inl (h.jac_small hx .unstable)
  have hb : Ev (‖x‖ ≤ ‖d‖) := by
    filter_upwards [h.good] with _ h
    have hl : outer s d = x := h.jac_outer s x
    rw [← hl]
    cases s
    · exact (norm_snd_le _).trans (norm_fst_le d)
    · exact norm_snd_le d
  exact (Bound.of_le (.of_forall (norm_nonneg _)) hb).trans_strict
    (h.plates.flat hz hx₁ hx₂ ho he)

theorem regular_screen (s : End) :
    ‖m.screen s‖ ≲ 1 ∧ Ev (m.screen s).IsInvertible ∧ ‖(m.screen s).inverse‖ ≲ 1 :=
  regular fun _ hx => h.picture hx s

theorem parameter (hx : ‖x‖ ≲ 1) (s : End) : ‖(m.screen s).inverse x‖ ≲ 1 := by
  vgrow [hx, (h.regular_screen s).2.2]

theorem position (s : End) (x : Hy (V 2)) :
    Ev (m.A (m.lift s x) = graph (m.slope s) x) :=
  (h.good.and (h.regular_screen s).2.1).mono fun p => p.1.lift p.2 _

theorem lifted (hx : ‖x‖ ≲ 1) (s : End) : ‖m.lift s x‖ ≲ 1 :=
  h.jac (h.parameter hx s) s

private theorem retreat (hx : ‖x‖ ≲ 1) : ‖(m.lift .unstable x).1.2‖ ≺ 1 :=
  h.jac_small (h.parameter hx _) .unstable

private theorem double (hx : ‖x‖ ≲ 1) :
    ‖(2 : ℝ) • x - (m.lift .stable x).1.2‖ ≺ 1 := by
  let d : Hy Ends := m.lift .stable x
  have hp : Ev ((m.A d).1 = (0, x)) := (h.position .stable x).mono fun h => congrArg Prod.fst h
  have hz : Ev ((m.A d).1.1 = 0) := hp.mono fun h => congrArg Prod.fst h
  have hd : ‖d‖ ≲ 1 := h.lifted hx _
  have hv := h.plates.average hz (by vgrow [hd]) (by vgrow [hd])
  have hr : ‖R *ᵥ d.2‖ ≺ 1 := (h.plates.turn d.2).1.trans_strict
    (h.jac_small (h.parameter hx .stable) .stable)
  have he : Ev ((2 : ℝ) • x - d.1.2 =
      (2 : ℝ) • (m.A d).1.2 - (d.1.2 + R *ᵥ d.2) + R *ᵥ d.2) :=
    hp.mono fun h => by rw [h, ← sub_sub, sub_add_cancel]
  change ‖(2 : ℝ) • x - d.1.2‖ ≺ 1
  vgrow [he, hv, hr]

private theorem gap_vector (hx : ‖x‖ ≲ 1) :
    ‖(m.a.p.duration m.t / (2*c)) • (m.slope .unstable x - m.slope .stable x) - x‖ ≺ 1 := by
  let d : Hy Ends := m.lift .unstable x - m.lift .stable x
  let y : Hy (V 2) := m.slope .unstable x - m.slope .stable x
  let D : Hy ℝ := m.a.p.duration m.t
  have hp : Ev (m.A d = (0, y)) := by
    filter_upwards [h.position .unstable x, h.position .stable x] with _ hu hs
    rw [show d = _ - _ from rfl, map_sub, hu, hs]
    exact Prod.ext (sub_self (0, x)) rfl
  have hd : ‖d‖ ≲ 1 := by dsimp [d]; vgrow [h.lifted hx .unstable, h.lifted hx .stable]
  have hz : Ev ((m.A d).1 = 0) := hp.mono fun h => congrArg Prod.fst h
  have ha : ‖D • (m.A d).2 + c • d.1.2‖ ≺ 1 :=
    h.plates.angle hz (by vgrow [hd]) (by vgrow [hd])
  have hv : ‖d.1.2 + (2:ℝ) • x‖ ≺ 1 := by
    simp only [d, Prod.fst_sub, Prod.snd_sub, sub_add_eq_add_sub, add_sub_assoc]
    vgrow [h.double hx, h.retreat hx]
  have he : Ev ((D / (2*c)) • y - x = (2*c)⁻¹ • (D • (m.A d).2 + c • d.1.2) -
      (2:ℝ)⁻¹ • (d.1.2 + (2:ℝ) • x)) := by
    filter_upwards [hp, h.plates.positive] with _ hp hc
    rw [hp]
    dsimp only
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show (2*c)⁻¹ * D = D / (2*c) by ring,
      show (2*c)⁻¹ * c = 2⁻¹ by field_simp,
      inv_mul_cancel₀ (by norm_num), one_smul]
    abel
  change ‖(D / (2*c)) • y - x‖ ≺ 1
  vgrow [he, ha, hv, h.plates.factor]

theorem gap :
    ‖(m.a.p.duration m.t / (2*c)) • (m.slope .unstable - m.slope .stable) - 1‖ ≺ 1 := by
  obtain ⟨_, hx, hf⟩ := probe ((m.a.p.duration m.t / (2*c)) •
    (m.slope .unstable - m.slope .stable) - 1)
  exact hf.trans_strict (h.gap_vector hx)

end Banks

theorem tilt [SectionAPI] :
    Ev (0 < (deriv m.curve 0).1.1) ∧
    (deriv m.curve 0).1.1 ≲ m.a.s.r * m.a.s.L ∧
    ‖(deriv m.curve 0).1.2‖ ≲ (deriv m.curve 0).1.1 := by
  let e : Hy Ends := deriv (m.Y.center m.i) 0
  let d : Hy Ends := m.a.s.L⁻¹ • e
  have he : ‖e‖ ≲ 1 :=
    (Bound.of_le (.of_forall (norm_nonneg _)) (h.good.mono fun h => h.tangent h.node m.i)).trans h.K
  have he' : Ev (8/10 ≤ e.1.1) := h.good.mono fun h => h.longitudinal h.node m.i
  have hd : ‖d‖ ≲ 1 := by dsimp [d]; vgrow [he, h.plates.large]
  have hw : Ev (m.a.s.L * d.1.1 = e.1.1) :=
    h.plates.large.nz.mono fun h => mul_inv_cancel_left₀ h _
  have hw' : Ev (8/10 ≤ m.a.s.L * d.1.1) := (he'.and hw).mono fun h => h.1.trans_eq h.2.symm
  have hl : m.a.s.L * d.1.1 ≲ 1 :=
    (Bound.of_ev_eq hw).trans (by vgrow [he])
  have hx : ‖d.1.2‖ ≲ 1 := by vgrow [hd]
  have hy : ‖d.2‖ ≲ 1 := by vgrow [hd]
  obtain ⟨ha, hb, -⟩ := h.plates.law d hl hx hy
  have hz : (m.A d).1.1 ≐ 1 ∧ Ev (0 < (m.A d).1.1) := by ugrow [hw', ha, hl]
  have ht : ‖(m.A d).1.2‖ ≲ 1 := by vgrow! [hb, hx, (h.plates.turn _).1.trans hy]
  let w : Hy ℝ := m.a.s.r * m.a.s.L
  have wp : Ev (0 < w) := (h.tempo.r_pos.and h.tempo.L_pos).mono fun h => mul_pos h.1 h.2
  have eq : Ev (deriv m.curve 0 = w • m.A d) := by
    filter_upwards [h.good, wp] with _ h hp
    rw [show d = _ • e from rfl, map_smul,
      show m.A e = _ from h.deriv_curve, smul_smul _ _ (deriv m.curve 0),
      ← mul_inv_rev, smul_inv_smul₀ hp.ne']
  have eqy := eq.mono fun h => congrArg (fun z => z.1.2) h
  have eqz := eq.mono fun h => congrArg (fun z => z.1.1) h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at eqy eqz
  change _ ∧ (deriv m.curve 0).1.1 ≲ w ∧ _
  constructor
  · exact ((eqz.and wp).and hz.2).mono fun h => (mul_pos h.1.2 h.2).trans_eq h.1.1.symm
  have hz' : (deriv m.curve 0).1.1 ≐ w := by ugrow [eqz, hz.1]
  refine ⟨hz'.1, Bound.trans ?_ hz'.2⟩
  vgrow [eqy, ht]

private theorem contraction : m.rate ≲ (m.a.s.ε ^ 2) := by
  have hn : (m.a.s.N : ℝ) ^ 2 * m.rate ≲ 1 := by
    obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one (r := 1/2) 2
      (by norm_num) (by norm_num)).abs.bddAbove_range
    refine bound_one_iff.mpr ⟨C, h.good.mono fun h => ?_⟩
    unfold rate
    rw [← Int.toNat_of_nonneg h.score.N_pos.le, zpow_natCast, Int.cast_natCast]
    exact hC (mem_range_self _)
  ugrow [hn, h.tempo.N_size]

private theorem Δ_size :
    m.a.p.duration m.t / (2*c) ≐[Budget.level 1] m.a.s.b := by
  have hai : Std 1 m.a.s.a⁻¹ := h.tempo.a.map Inv.inv
  have ha : m.a.s.a ≐[Budget.level 1] 1 := by
    ugrow [hai.level_bound, h.tempo.a.level_bound, h.tempo.a_pos]
  ugrow [ha, h.short, h.plates.factor]

private theorem margin (Λ : ℝ) :
    m.rate ≺ (m.a.p.duration m.t / (2*c)) * Real.exp (-3 * Λ * m.a.s.P) := by
  have hi : Std 1 (Real.exp (-3 * Λ * m.a.s.P))⁻¹ :=
    h.tempo.P.map (fun x => (Real.exp (-3 * Λ * x))⁻¹)
  have hp : Ev (0 < Real.exp (-3 * Λ * m.a.s.P)) := .of_forall (Real.exp_pos _)
  ugrow [h.contraction, h.tempo.ε_same, h.Δ_size, hp, hi.level_bound,
    h.tempo.bend, h.tempo.b_pos]

private theorem bulge : 1 ≲ deriv (deriv m.Y.f) 0 := by
  have he : Ev (0 < m.a.K ∧ 1/m.a.K ≤ -deriv (deriv m.Y.f) 0) :=
    h.good.mono fun h => ⟨h.K_pos, (h.spindle'.bulge h.good.zero_small).1⟩
  ugrow [he, h.K]

private theorem strong [SectionAPI] :
    (deriv m.curve 0).1.1 ≺ (m.a.p.duration m.t / (2*c)) * deriv (deriv m.Y.f) 0 := by
  have hr : m.a.s.r ≺[Budget.level 1] m.a.s.b := by
    ugrow [h.tempo.width, h.tempo.bend]
  ugrow [hr, h.tilt.2.1, h.tempo.L_bound, h.Δ_size, h.bulge]

variable [SectionAPI] [EndAPI]

private theorem stretch (s : End) : m.stretch s ≲ m.rate := by
  unfold MidOrbit.stretch
  ugrow [(h.regular_screen s).1, (h.regular_screen s).2.2]

theorem hinge [StrongAPI] {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    Ev ((∃ b, AtBridge m.a.s.P m.a.g (m.a.bridge m.j) b) ∧
      Hinge Λ m.a.s.P m.a.g (m.a.bridge m.j) m.v) := by
  have hi : Ev (∀ s, (m.screen s).IsInvertible) :=
    ((h.regular_screen .stable).2.1.and (h.regular_screen .unstable).2.1).mono
      fun h s => by cases s; exact h.1; exact h.2
  obtain ⟨G, hG⟩ := ev_exists.mp <| ((h.good.and hi).and h.tilt.1).mono
    fun h => h.1.1.splits h.1.2 h.2
  obtain ⟨J, k⟩ := ev_exists.mp hG
  have hg : ‖G‖ ≲ m.rate :=
    (Bound.of_le (.of_forall (norm_nonneg _)) k.left).trans (h.stretch _)
  have hj : ‖J‖ ≲ m.rate :=
    (Bound.of_le (.of_forall (norm_nonneg _)) k.right.left).trans (h.stretch _)
  refine StrongAPI.bridge (.of_forall hΛ) (h.good.mono fun h => h.trip.per)
    (h.good.mono fun h => h.trip.unit) (h.good.mono fun h => h.reg)
    (h.good.mono fun h => h.trip.fixed) (h.good.mono fun h => h.inside)
    (h.good.mono fun h => h.aligned_axis) k.right.right ?_ ?_
    h.gap ((hg.add hj).trans_strict (h.margin Λ)) h.strong h.tilt.2.2
  · exact (h.good.and h.plates.positive).mono fun p =>
      div_pos (sub_pos.mpr (p.1.player.lt p.1.l)) (mul_pos (by norm_num) p.2)
  ugrow [h.Δ_size, h.tempo.bend]

end Sweet
end MidOrbit

namespace Show

variable [SectionAPI] [EndAPI] [StrongAPI]
variable {a : Hy Show} (h : Ev a.Done) (hs : Tempo a.s) {M Λ η : ℝ}
    (hp : Player.Style a.p a.s M a.g) (hK : a.K ≲ 1) (hκ : a.κ ≺ 1)
    (hΛ : 0 ≤ Λ) (hη : 0 < η)
include h hs hp hK hκ hΛ hη

private theorem each_hinge {j : Hy Node} (hj : Ev (j ∈ a.s.c.nodes)) {i : Hy ℤ}
    (hi : Ev (a.s.Here (cy j i))) {u : Hy ℝ} (hu : Ev (a.p.Mid a.s (cy j i) u)) :
    Ev ((∃ b, AtBridge a.s.P a.g (a.bridge j) b) ∧
      ∃ v, Hinge Λ a.s.P a.g (a.bridge j) v ∧ v.x 0 = u ∧
        ‖v.E - (a.p.v (cy j i)).E‖ ≤ η) := by
  have ht : Ev (a.s.Step (cy j i)) := hj
  obtain ⟨v, hv⟩ := hp.mid ht hu (h.mono fun h => (h.chord_box (cy j i)).le)
  obtain ⟨R, c, law⟩ := Show.gaze_law hs hv
  let m : Hy MidOrbit := ⟨a, j, i, v⟩
  have hm : MidOrbit.Sweet m R c := by
    refine ⟨?_, hs, hK, hκ, hp.short ht, law⟩
    filter_upwards [h, hj, hi, hu, hv.time, hv.aligned] with _ h hj hi hu he ha
    rw [← he] at hu ha
    exact ⟨h, hj, hi, hu, ha⟩
  have hb : Ev (‖v.E - (a.p.v (cy j i)).E‖ ≤ η) := by ugrow [hv.close, hη]
  filter_upwards [hm.hinge hΛ, hv.time, hb] with _ h he hb using ⟨h.1, v, h.2, he, hb⟩

theorem hinged : Ev (a.Hinged Λ η) := by
  have hboth (j : Hy Node) (hj : Ev (j ∈ a.s.c.nodes)) :
      Ev (∃ b, AtBridge a.s.P a.g (a.bridge j) b) := by
    let u : Hy ℝ := (a.p.stamp (cy j 0) + a.p.stamp (cy j 0).succ) / 2
    have hi : Ev (a.s.Here (cy j 0)) := h.mono fun h => ⟨le_rfl, h.score.N_pos⟩
    have hu : Ev (a.p.Mid a.s (cy j 0) u) := by
      filter_upwards [h, hj] with _ h hj
      rw [Drum.Mid, show u - _ = 0 from sub_self _, abs_zero]
      exact (mul_pos h.tune.a_pos (sub_pos.mpr (h.player.lt
        (show a.s.Leg (cy j 0) from hj)))).le
    exact (each_hinge h hs hp hK hκ hΛ hη hj hi hu).left
  refine Ev.mono (ev_and.mpr ⟨?_, ?_⟩) (fun he => Hinged.mk he.1 he.2)
  · exact ev_forall.mpr fun j => ev_imp.mpr (hboth j)
  · simp only [ev_forall, ev_imp]
    exact fun _ hj _ hi _ hu => (each_hinge h hs hp hK hκ hΛ hη hj hi hu).right

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
