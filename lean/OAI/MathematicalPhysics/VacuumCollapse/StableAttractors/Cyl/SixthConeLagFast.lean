module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Disconj
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonHorizontal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthConeTools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Generator Lagrangian and late disconjugacy

We apply the monotonicity comparison in two settings:

* `gen_ref` gives reference planes at horizon generators: use the
  horizon itself (vary momentum scale too). Thus disconjugacy
  along these.
* `fast_vertical` rules out vertical, fast and non-axial, given a
  reference only axially intersecting the fast plane, projecting
  well over the whole attracting half-ray. Indeed, at late times
  the pullback of vertical limits into fast by horizontal rigidity,
  so use `Disconj.late`.

In particular we get this vertical conclusion at generators: the
above reference is transverse since asymptotic labeling on the
horizon has full rank. Finally translate into fast-plane nonfocality
and asymptotic-label sky rank.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open scoped Accelerate FastAdditive

open Extensions

open Set _root_.Function _root_.Filter Topology Ray

open Module

variable {s : Side} {g : GField} {h : Horizon} {k : ℕ}
variable {z v : Phase 3} {θ : X 3} {a b : ℝ}

/-! ## Reference at a generator -/

def genField (s : Side) (h : Horizon) (a : ℝ) (θ : X 3) :
    (ortho θ × ℝ) →ₗ[ℝ] Phase 3 :=
  ((fderiv ℝ (horLift s h a) θ).toLinearMap.domRestrict _).coprod
    (LinearMap.toSpanSingleton ℝ _ (euler (horLift s h a θ)))

def genPlane (s : Side) (h : Horizon) (a : ℝ) (θ : X 3) : Plane :=
  (genField s h a θ).range

lemma genField_eq (s : Side) (h : Horizon) (a : ℝ) (θ : X 3) (w : ortho θ × ℝ) :
    genField s h a θ w = fderiv ℝ (horLift s h a) θ w.1 + w.2 • euler (horLift s h a θ) := rfl

lemma omega_adj {w : Phase 3} (hv : taut z v = 0) (hw : taut z w = 0) (c d : ℝ) :
    omega (v + c • euler z) (w + d • euler z) = omega v w := by
  unfold taut at hv hw
  simp [Ray.omega, taut, euler, add_dotProduct, smul_dotProduct, hv, hw]

namespace IsHorizon

variable (hh : IsHorizon 2 s g univ h) (hg : GoodSide 2 s g) (hn : θ ∈ shell 3)
include hh hg hn

lemma gen_kernel {w : ortho θ × ℝ}
    (he : (rayJac g a b (horLift s h a θ) (genField s h a θ w)).1 = 0) :
    (w.1 : X 3) = 0 := by
  have h0 := ne_zero_of_mem_shell hn
  have seg := (hh.segment_lift hg a b h0).flows
  rw [genField_eq, map_add, map_smul, (rayJac_can seg).euler_eq, Prod.fst_add, Prod.smul_fst,
    euler, smul_zero, add_zero] at he
  have hy : (flow g 0 a b (horLift s h a θ)).1 ≠ 0 := by
    change (dflow g a b (horLift s h a θ)).1 ≠ 0
    rw [hh.dflow_lift hg a b h0]
    exact hh.pos_ne (mem_univ b) (ne_zero_of_mem_shell (hh.flow_mem hg a b h0))
  have d : DifferentiableAt ℝ (horLift s h a) θ := DifferentiableAt.comp θ
    ((hh.reg_lift (j := 1) le_rfl (mem_univ a) h0).diff le_rfl)
    ((differentiableAt_const a).prodMk differentiableAt_id)
  have he' : fderiv ℝ (horFlow s g h a b) θ w.1 = 0 := by
    refine ((((Moves.of_diff d).trans (.of_diff seg.differentiableAt)).fst.trans
      (.of_diff (differentiableAt_ang hy))).velocity).trans ?_
    rw [he, map_zero]
  have hs := hh.diff_flow_symm hg a b h0 w.1
  rwa [he', map_zero, fderiv_ang_of_mem hn, tanPart_of_dot (mem_ortho.mp w.1.property),
    eq_comm] at hs

lemma gen_lag (a : ℝ) : IsLag (horLift s h a θ) (genPlane s h a θ) := by
  have h0 := ne_zero_of_mem_shell hn
  have tc := hh.taut_lift le_rfl (mem_univ a) h0
  have hi : Injective (genField s h a θ) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have h1 := hh.gen_kernel hg hn (a := a) (b := a) (w := w)
      (by rw [hw, map_zero]; rfl)
    rw [genField_eq, h1, map_zero, zero_add, smul_eq_zero] at hw
    have he := euler_ne (hh.segment_lift hg a a h0).flows.start.snd_ne
    exact Prod.ext (Subtype.ext h1) (hw.resolve_right he)
  constructor
  · exact ⟨(0, 1), by simp [genField_eq, euler]⟩
  · rintro _ ⟨w, rfl⟩
    simpa [genField_eq, euler, taut] using tc w.1
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [genField_eq, genField_eq, omega_adj (tc _) (tc _)]
    exact hh.omega_lift le_rfl (mem_univ a) h0 _ _
  · rw [genPlane, LinearMap.finrank_range_of_inj hi, finrank_prod, finrank_self, ortho_dim h0]

lemma gen_ref (a b : ℝ) :
    Disconj.Ref g a (horLift s h a θ) (genPlane s h a θ) b := by
  have seg := (hh.segment_lift hg a b (ne_zero_of_mem_shell hn)).flows
  have hl := hh.gen_lag hg hn a
  refine ⟨hl, seg, (prop_iff seg hl).mpr ?_⟩
  rintro _ ⟨w, rfl⟩ he
  rw [genField_eq, hh.gen_kernel hg hn he, map_zero, zero_add]
  exact Submodule.smul_mem _ _ (euler_mem _)

omit hn in
lemma gen_disjoint (hz : (a, z) ∈ horSet s h) (hab : a ≠ b) :
    Projects 2 (prop g a b z vertPlane) := by
  obtain ⟨θ, hn, he⟩ := hz
  dsimp at he
  subst z
  exact Disconj.disjoint hab fun t _ => hh.gen_ref hg hn a t

end IsHorizon

/-! ## Vertical comparison at late times -/

lemma fixed_met_cmp {j : ℕ∞} (hg : GoodSide j s g) : MetCmp j g 0 g := by
  intro t t₀ x x₀ ht hx hm
  have h : Cv t t₀ := ht.congr_ev (by evt []; rw [sub_zero])
  have hx0 := tube_mem_cons (t := t₀) |>.mpr (hx.mem_closed (ball_compact 1).isClosed hm)
  exact CvJet.fixed (hg.good _ hx0).smooth (h.xcons hx)

namespace IsAttractor

variable (ha : IsAttractor k s g h)
include ha

lemma side2 : GoodSide 2 s g := ha.good.of_le (by decide)

lemma hor2 : IsHorizon 2 s g univ h := ha.horizon.of_le (by decide)

lemma fixed_freezes : Freezes 0 s g Corr.id := by
  obtain ⟨L, hL, hp, _⟩ := ha.period
  exact MetCmp.freezes (fixed_met_cmp ha.side2) (Ev.all ha.good)
    ⟨L, Ev.all ⟨L, ⟨hL, le_rfl⟩, hp⟩⟩ (ha.of_le (Nat.zero_le k))

lemma fixed_cmp : WeakCmp g Corr.id 0 g univ :=
  MetCmp.weak (fixed_met_cmp ha.side2) (Ev.all ha.side2) ha.side2

lemma vertical_limit (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) {t : ℋ ℝ}
    (hl : ∀ R : ℝ, Ev (R ≤ s.sign * (t-a)))
    (x : ℋ (Phase 3)) (w) (hw : Cv x w)
    (he : Ev (x ∈ Disconj.vertical g a z t)) : w ∈ fast s g h a z := by
  by_contra hn
  have hn' := mt (ha.fast_dir a hx hz w).mp hn
  have hs : Ev (Segment g a t z (tube 1)) :=
    (hl 0).mono (ha.side2.segment le_rfl hz hx)
  have hc : Cv (fderiv ℝ (Corr.act Corr.id) (a, z) (0, x)) (fderiv ℝ dir z w) :=
    Cv.congr_ev (cv_eval (cvK _) hw) (.all (Corr.diff_id _ hz _ _).symm)
  have v := ha.fixed_freezes.horizontal_fst_full ha.fixed_cmp (ha.of_le (Nat.zero_le k))
    (by simpa only [sub_zero] using cvK a) (cvK _) (fun _ _ => trivial) hc hn' hs hl
  exact (Ev.not_iff.mp v) he

/-- If we have a reference Lagrangian transverse to fast, nonfocal
over the whole attracted half-ray, then fast is nonfocal here. -/
lemma fast_vertical (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) {L : Plane}
    (hr : ∀ b, 0 ≤ s.sign * (b-a) → Disconj.Ref g a z L b)
    (disj : L ⊓ fast s g h a z ≤ axial z) :
    fast s g h a z ⊓ vertPlane ≤ axial z := by
  let b : ℋ ℝ := a + s.sign * Cur.n
  have hl (R : ℝ) : Ev (R ≤ s.sign * (b-a)) := by
    obtain ⟨n, hn⟩ := exists_nat_ge R
    evt [Ev.le_n n] with hm
    rw [add_sub_cancel_left, s.sign_cancel]
    exact hn.trans (Nat.cast_le.mpr hm)
  have ht : a ≠ a + s.sign := by simp [s.sign_ne]
  refine Disconj.late ?_ disj ht ?_ (ha.vertical_limit hx hz hl)
  · exact (hl 0).mono fun hb _ ht => hr _ ((Side.sign_uIcc hb).mp ht).1
  · evt [hl 0, hl 1] with hb hi
    rw [Side.sign_uIcc hb, add_sub_cancel_left, ← sub_sub, mul_sub _ (b-a), s.sign_mul_sign]
    exact ⟨zero_le_one, sub_nonneg.mpr hi⟩

lemma mem_and_fast_vertical_lift (a : ℝ) (hn : θ ∈ shell 3) :
    let u := horLift s h a θ
    u.1 ∈ ball 1 ∧ fast s g h a u ⊓ vertPlane ≤ axial u := by
  intro u
  have h0 := ne_zero_of_mem_shell hn
  have seg := ha.hor2.segment_lift ha.side2 a a h0
  have hx := tube_mem_cons.mp seg.start
  have hz := seg.flows.start.snd_ne
  refine ⟨hx, ha.fast_vertical hx hz (fun b _ => ha.hor2.gen_ref ha.side2 hn a b) ?_⟩
  rintro _ ⟨⟨w, rfl⟩, hw⟩
  rw [genField_eq] at hw ⊢
  have hr : euler u ∈ fast s g h a u := ha.fast_radial a hx hz
  change _ ∈ fast s g h a u at hw
  rw [Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ hr),
      ha.fast_lift a h0, fderiv_ang_of_mem hn, tanPart_of_dot (mem_ortho.mp w.1.property)] at hw
  rw [hw, map_zero, zero_add]
  exact Submodule.smul_mem _ _ (euler_mem u)

lemma mem_and_fast_vertical (hz : z.2 ≠ 0) (hh : (a, dir z) ∈ horSet s h) :
    z.1 ∈ ball 1 ∧ fast s g h a z ⊓ vertPlane ≤ axial z := by
  obtain ⟨θ, hn, e⟩ := hh
  obtain ⟨hx, hf⟩ := ha.mem_and_fast_vertical_lift a hn
  dsimp at e
  rw [← e] at hx hf
  change z.1 ∈ ball 1 at hx
  refine ⟨hx, ?_⟩
  rintro v ⟨hv, hv0⟩
  have ez : fderiv ℝ dir z v = 0 :=
    axial_zero (hf ⟨(ha.fast_dir a hx hz v).mpr hv, (fderiv_dir_fst hz v).trans hv0⟩)
      (fderiv_dir_tangent hz v)
  exact mem_axial.mpr ⟨_, (radial_of_fderiv_dir_eq_zero hz ez).symm⟩

end IsAttractor

/-! ## Algebra of fast plane -/

lemma contact_dim (hz : z.2 ≠ 0) : finrank ℝ (contactPlane z) = 5 := by
  let f := (dotLin z.2).comp (LinearMap.fst ℝ (X 3) (X 3))
  have hd := ker_hyperplane f ⟨(z.2, 0), dotProduct_self_eq_zero.not.mpr hz⟩
  rw [dim_phase] at hd
  exact Nat.add_left_cancel hd

namespace IsAttractor
variable (ha : IsAttractor k s g h)
include ha

lemma lag_fast (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    IsLag z (fastPlane s g h a z) := by
  refine ⟨⟨ha.fast_radial a hx hz, dotProduct_zero _⟩, fun v hv => hv.2,
    fun v hv w hw => ha.omega_fast hx hz hv.1 hw.1 hv.2 hw.2, ?_⟩
  let f := (fderiv ℝ (label s g h a) z).toLinearMap
  have hd := rank_sum (contactPlane z) f
  have he : (contactPlane z).map f = ortho (label s g h a z) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ha.label_tangent a hx hz v
    · intro w hw
      obtain ⟨v, hv, he⟩ := ha.label_submersion a hx hz (mem_ortho.mp hw)
      exact ⟨v, hv, he⟩
  rw [he, ortho_dim (ne_zero_of_mem_shell (ha.label_mem a hx hz)), contact_dim hz, inf_comm] at hd
  exact Nat.add_left_cancel hd

lemma projects_fast (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    Projects 2 (fastPlane s g h a z) ↔ fast s g h a z ⊓ vertPlane ≤ axial z := by
  rw [(ha.lag_fast a hx hz).proj_iff hz]
  constructor
  · rintro hf v ⟨hv, hw⟩
    exact hf ⟨⟨hv, (lag_vert z).contact v hw⟩, hw⟩
  · exact fun hf _ hv => hf ⟨hv.1.1, hv.2⟩

lemma rank_fast (a : ℝ) (hx : z.1 ∈ ball 1) (hz : z.2 ≠ 0) :
    SkyRank (fun p => label s g h a (z.1, p)) z.2 ↔
    fast s g h a z ⊓ vertPlane ≤ axial z := by
  rw [slice_rank ((ha.label_fixed_reg a hx hz).diff (by decide))]
  constructor
  · intro hs v hv
    obtain ⟨w, hw, hd⟩ := exists_level hz v
    let L := fast s g h a z ⊓ vertPlane
    have he : axial z ≤ L := axial_le.mpr ⟨ha.fast_radial a hx hz, rfl⟩
    have hw' := (L.sub_mem_iff_right hv).mp (he hd)
    rwa [hs w hw'.2 hw hw'.1, sub_zero] at hd
  · exact fun hf v hv hw he => axial_zero (hf ⟨he, hv⟩) hw

end IsAttractor

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
