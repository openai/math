module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report.Straight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Sphere
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Marked tractor frames for the completion

We work with the canonical Cartan connection of the smooth completion in
the coordinate-slice coframe. We will use that along the generators this
has simple curvature, by propagation from the vertex. Thus the canonical
frame on the cylinder obeys the full table of `NP.G`; with our conventions
the σ of that table is half `surface`, so the box news is +2 ∂₀σ.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Coord Cartan NP NP.G Stage
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Through-fields -/

/-- A short bundle also used after change-of-gauge. -/
structure Law (A : Conn) (I : V 4 → V 6) (x : V 4) : Prop where
  regular : Regular A 2 x
  cd : ContDiffAt ℝ 2 I x
  vacuum : x ∈ vacClosure A I 0

namespace Law
variable {A : Conn} {I : V 4 → V 6} {x : V 4}

lemma vac [GeometryAPI] (h : Law A I x) : Vac A I 0 x :=
  vac_of_mem_closure (h.regular.of_le (by decide)) (h.cd.of_le (by decide))
    (closure_mono (fun _ hy => (interior_subset hy).2) h.vacuum)

private lemma carry {y : V 4 → V 4} {s t : Set (V 4)}
    (hz : y x ∈ closure (interior s))
    (hm : map y (𝓝 x) = 𝓝 (y x))
    (h : ∀ᶠ z in 𝓝 x, ContinuousAt y z ∧ (y z ∈ s → z ∈ t)) :
    x ∈ closure (interior t) := by
  rw [mem_closure_iff_frequently, ← hm, frequently_map] at hz
  rw [mem_closure_iff_frequently]
  refine (hz.and_eventually (eventually_eventually_nhds.mpr h)).mono ?_
  rintro z ⟨h1, h2⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h2, h2.self_of_nhds.1 (mem_interior_iff_mem_nhds.mp h1)] with u hu hus
  exact hu.2 hus

private lemma stay {s t : Set (V 4)} (hz : x ∈ closure (interior s))
    (h : ∀ᶠ z in 𝓝 x, z ∈ s → z ∈ t) :
    x ∈ closure (interior t) :=
  carry (y := id) hz map_id (h.mono fun _ g => ⟨continuousAt_id, g⟩)

lemma vanishes [YMAPI] (h : Law A I x) : ym A x = 0 := by
  apply YMAPI.ym_vanish (I := I) h.regular
  apply stay h.vacuum
  filter_upwards [h.cd.eventually (by decide)] with z hi hz
  exact ⟨hz.2.normal, hi, hz.2.parallel, by rw [pair_X_right]; exact hz.1⟩

variable [Cartan.GaugeAPI]

lemma change {H : V 4 → Mat 6 6} (h : Law A I x) (hh : ContDiffAt ℝ 3 H x)
    (hg : ∀ᶠ z in 𝓝 x, IsGauge (H z)) :
    Law (changeGauge A H) (fun p => H p *ᵥ I p) x := by
  refine ⟨h.regular.changeGauge hh hg, (hh.of_le (by decide)).matrix_mulVec h.cd, stay h.vacuum ?_⟩
  filter_upwards [hh.eventually (by decide), eventually_eventually_nhds.mpr hg,
    h.regular.eventually (by decide), h.cd.eventually (by decide)]
    with z H' g a i hz
  refine ⟨?_, vac_changeGauge (a.of_le (by decide)) (i.differentiableAt (by decide))
    (H'.of_le (by decide)) g hz.2⟩
  rw [omegaOf, g.self_of_nhds.top]
  exact mul_ne_zero g.self_of_nhds.factor_ne hz.1

lemma rechart {y} (h : Law A I (y x)) (hy : ContDiffAt ℝ 3 y x)
    (hd : (jacmat y x).det ≠ 0) :
    Law (Cartan.pullback A y) (I ∘ y) x := by
  have m := (hy.jacmat (show 2 + 1 ≤ 3 by decide)).continuousAt.matrix_det
  refine ⟨h.regular.pullback hy hd, h.cd.comp x (hy.of_le (by decide)), carry h.vacuum ?_ ?_⟩
  · apply (hy.hasStrictFDerivAt (by decide)).map_nhds_eq_of_surj
    rw [LinearMap.range_eq_top]
    intro v
    refine ⟨(jacmat y x)⁻¹ *ᵥ v, (jacmat_mulVec ..).symm.trans ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  · filter_upwards [hy.eventually (by decide), m.eventually_ne hd,
      hy.continuousAt.eventually (h.regular.eventually (by decide)),
      hy.continuousAt.eventually (h.cd.eventually (by decide))] with z hy' D a i
    exact ⟨hy'.continuousAt, fun hz => ⟨hz.1, vac_pullback (a.of_le (by decide))
      (i.differentiableAt (by decide)) (hy'.of_le (by decide)) D hz.2⟩⟩

end Law

/-! ## Canonical construction -/

variable {w : CapWing} {R : ℝ} {p : V 4}

def basis (w : CapWing) (p) := sliceCoframe (w.c.g p)
def pot (w : CapWing) := canon w.c.g (basis w)
def lamp (w : CapWing) := canonI w.c.g (basis w) w.c.Ω

lemma light (w : CapWing) : omegaOf (lamp w) = w.c.Ω :=
  omegaOf_canonI ..

/-- Good at the point, including a neighborhood. -/
def Clear (w : CapWing) (p) := ∀ᶠ q in 𝓝 p, w.c.Vacuum ∞ q

namespace Clear

variable (h : Clear w p)
include h

lemma near : ∀ᶠ q in 𝓝 p, Clear w q := eventually_eventually_nhds.mpr h

lemma vacuum : w.c.Vacuum ∞ p := Eventually.self_of_nhds h

lemma sliced : Sliced (w.c.g p) := h.vacuum.sliced.self_of_nhds

lemma frame : Framed w.c.g (basis w) ∞ p :=
  .slice h.vacuum.cd_g h.vacuum.sliced

lemma ein : p ∈ einClosure w.c.g w.c.Ω 0 := by
  rw [einClosure, mem_closure_iff_frequently]
  refine ((mem_closure_iff_frequently.mp h.vacuum.dense.self_of_nhds).and_eventually h).mono ?_
  rintro q ⟨hne, hv⟩
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hv.ricci, hv.cd_Ω.continuousAt.eventually_ne hne] with z hr hz
  exact ⟨hz, by rw [mul_zero, zero_smul]; exact hr hz⟩

lemma shape : metric (pot w p) = w.c.g p := h.frame.canon_metric

variable [GeometryAPI]

lemma reg : Regular (pot w) ∞ p := regular_canon h.frame
lemma lit : ContDiffAt ℝ ∞ (lamp w) p := cd_canonI h.frame h.vacuum.cd_Ω

lemma law : Law (pot w) (lamp w) p where
  regular := h.reg.of_le (by decide)
  cd := h.lit.of_le (by decide)
  vacuum := mem_vacClosure_canon (h.frame.of_le (by decide))
    (h.vacuum.cd_Ω.of_le (by decide)) h.ein

lemma represents : Matches (pot w) w.c.g w.c.Ω p (lamp w p) := by
  refine ⟨h.shape.symm, ?_, ?_⟩
  · exact christ_congr (h.near.mono fun _ g => g.shape.symm)
  · intro u
    rw [← light, fderiv_apply_eq_sum_pd]
    simp only [pd_omegaOf h.reg.good.1 (d h.lit) h.law.vac.parallel,
      evalOne, pair_sum_right, pair_smul_right, smul_eq_mul]

end Clear

lemma Album.clear (h : Album w R) (hp : p ∈ w.face R) : Clear w p :=
  h.vacuum hp.1 (h.face_ne_zero hp)

lemma Album.tip (h : Album w R) :
    ∃ c : ℝ, 0 < c ∧ lamp w w.v = c • X := by
  obtain ⟨b, hb, he⟩ := h.shape.hess
  have m := h.metric (vertex h)
  exact ⟨-b, neg_pos.mpr hb, canonI_apex m.isSymm m.det_ne h.shape.Ω_zero
    (fun i => by simp [pd, h.shape.crit]) he⟩

lemma simple [GeometryAPI] (s : Sheet w R) (h : Plate w R)
    (hp : p ∈ w.face R) (hn : p ≠ w.v) :
    ∀ i j, ∃ u, pair X u = 0 ∧ F (pot w) p i j = wedge X u := by
  let γ (t : ℝ) := s.Y (t • s.Z p)
  have face t (ht : t ∈ Icc (0 : ℝ) 1) := scri_down (s.in_scri hp) ht
  have maps t ht : γ t ∈ w.face R := s.Y_face (face t ht)
  have law t ht := h.clear (maps t ht)
  have y t ht := s.cdY' (s.of_face (face t ht))
  have e : γ 1 = p := by dsimp [γ]; rw [one_smul, s.YZ hp.1]
  obtain ⟨b, hb, he⟩ := h.tip
  rw [← e]
  refine (generator_F zero_le_one
    (fun t ht => (law t ht).reg.of_le (by decide))
    (fun t ht => (law t ht).lit.of_le (by decide))
    (fun t ht => (law t ht).law.vacuum) hb.ne' ?_ ?_ ?_ ?_).2
  · simp only [γ, zero_smul, s.Y0 h, he]
  · exact fun t ht => ((y t ht).comp t (contDiffAt_id.smul contDiffAt_const)).of_le (by decide)
  · rw [light]
    exact fun t ht => (maps t ht).2
  · intro t ht
    have ht' := Ioc_subset_Icc_self ht
    obtain ⟨a, _, ha⟩ := s.radial_face h (face t ht')
      (smul_ne_zero ht.1.ne' (s.Z_ne h hp.1 hn))
    have hd : HasDerivAt (fun r : ℝ => r • s.Z p) (s.Z p) t := by
      simpa using (hasDerivAt_id' t).smul_const (s.Z p)
    have hd' : HasDerivAt γ _ t := (d (y t ht')).hasFDerivAt.comp_hasDerivAt _ hd
    refine ⟨t⁻¹ * a, ?_⟩
    rw [hd'.deriv, light, gradUp, toMetric, (law t ht').shape, mul_smul,
      ← gradUp, ← ha, map_smul, inv_smul_smul₀ ht.1.ne']

/-! ## The frame and table -/

def σ (w : CapWing) (R : ℝ) (z) := (2⁻¹ : ℝ) • surface w R z

def stars (w : CapWing) (R : ℝ) :=
  canonical (pot w) (cut w R) (scale w R) (normal w R)

abbrev Table (w : CapWing) (R : ℝ) :=
  ConfigAt (stars w R) (pot w) (cut w R) (scale w R) (normal w R) (σ w R)

namespace Plate
variable (h : Plate w R) {z : V 4}
include h

lemma da_cut (hz : z ∈ cyl) (i) : da i (cut w R) z = side w R z i := by
  have e : cut w R ∘ toCyl = cut w R := funext fun y => by
    rw [Function.comp_apply, toCyl, cut_tx]; exact cut_dir ..
  rw [← pd_succ_comp_toCyl hz (d (h.cd_cut (nz hz))), e]; rfl

lemma round_at [GAPI] (hz : z ∈ cyl) :
    News.RoundAt w.c.g w.c.Ω (cut w R) (scale w R) (normal w R) z := by
  have ne := nz hz
  have hs := h.pos_scale ne
  have a := h.slot hz
  refine ⟨hs, h.cd_scale ne, (h.fixed.reg_normal ne).cd, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [h.da_cut hz, h.da_cut hz, ← smul_bil]
    exact (h.hasScreen hz).ee i j
  · intro v
    rw [← ruling, h.ruling_eq ne, bil_smul_left, bil_grad (h.isMetric ne),
      mul_inv_cancel_left₀ hs.ne']
  · simpa only [canvas, smul_bil, mul_eq_zero, or_iff_right (pow_ne_zero _ hs.ne')] using a.vv
  · intro i
    rw [h.da_cut hz]
    simpa only [canvas, smul_bil, mul_eq_zero, or_iff_right (pow_ne_zero _ hs.ne')] using a.ve i
  · rw [← smul_bil]
    exact a.vl

lemma twice (hz : z ∈ cyl) (i j) :
    News.d₂ w.c.g (cut w R) i j z =
      ∑ k, q z k i • acc w.c.g (cut w R) z k.succ j.succ := by
  have cd := h.cd_cut (nz hz)
  have eq : da j (cut w R) =ᶠ[𝓝[cyl] z] pd j.succ (cut w R) :=
    (eventually_mem_nhdsWithin).mono fun _ hy => h.da_cut hy j
  rw [News.d₂, da_congr hz eq (d (cd_da cd le_rfl _)) (d (cd.pd _ le_rfl)),
    da_eq_sum, h.da_cut hz j, side, da_eq_sum]
  simp only [acc, along, smul_add, Finset.sum_add_distrib, christApply_sum_left,
    christApply_smul_left]

variable [GAPI] [SecondAPI]

lemma twice_pair (hz : z ∈ cyl) (i j) :
    -bil (w.c.g (cut w R z)) (normal w R z) (News.d₂ w.c.g (cut w R) i j z) =
      bendForm w R z i j := by
  have shape := h.bendForm_shape (z 0) hz
  rw [tx_sp] at shape
  have he : ∑ k, sp z k • bendForm w R z k j = 0 := by
    rw [← Pi.zero_apply (M := fun _ : Fin 3 => ℝ) j, ← shape.2]
    unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [shape.1.apply, smul_eq_mul, mul_comm]
  rw [h.twice hz, bil_sum_right, ← Finset.sum_neg_distrib, ← q_project he i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bil_smul_right, q_symm, ← mul_neg]
  rfl

lemma shears (hz : z ∈ cyl) :
    News.ShearAt w.c.g (cut w R) (scale w R) (normal w R) (σ w R) z := by
  have ha : σ w R z ∈ angular (sp z) := by
    rw [σ, surface, Function.comp_apply, fixed_unit hz]
    apply Submodule.smul_mem
    simpa only [tx_sp] using h.crease_angular (z 0) hz
  refine ⟨⟨(contDiffAt_const (c := (2⁻¹ : ℝ))).smul (h.fixed.reg_surface (nz hz)).cd, ha.1, ha.2.2, ha.2.1⟩,
    -(scale w R z ^ 2 * (bendForm w R z).trace / 2), fun i j => ?_⟩
  rw [σ, surface, Function.comp_apply, fixed_unit hz, crease,
    ← neg_neg (bil ..), h.twice_pair hz]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end Plate

variable {z : V 4}

lemma Story.reg_σ {S : Stage} {w : S.Ix → CapWing} (h : Story S w R) (hz : sp z ≠ 0) :
    S.Varies (fun i => σ (w i) R) z :=
  .smul .const (h.reg_surface hz)

lemma frequency (w : CapWing) (R : ℝ) (z) :
    pd 0 (σ w R) z = (2⁻¹ : ℝ) • recount w R z :=
  pd_const_smul _

structure Reading (w : CapWing) (R : ℝ) : Prop extends Plate w R where
  straight : Nonempty (Sheet w R)
  table {z : V 4} : z ∈ cyl → Table w R z
  ray {z : V 4} : z ∈ cyl → (stars w R).L z = lamp w (cut w R z)

lemma read [Static.API] [SecondAPI] [CurvatureAPI] [GeometryAPI] [GAPI]
    (h : Authentic w R) : Reading w R := by
  obtain ⟨s⟩ := straighten h
  have mark z (hz : z ∈ cyl) :
      MarkAt (pot w) w.c.g w.c.Ω (lamp w) (cut w R) (scale w R) (normal w R) z := by
    have m := h.map_cut (nz hz)
    have a := h.clear m
    refine ⟨h.round_at hz, a.reg, h.cd_cut (nz hz), a.lit, d a.vacuum.cd_Ω, a.represents,
      m.2, ?_, a.law.vac.parallel, a.law.vac.normal.1,
      simple s h.toPlate m (h.maps _ (nz hz)).2⟩
    rw [pair_X_right]
    exact (congrFun (light w) _).trans m.2
  have eq z (hz : z ∈ cyl) := config_of_shear hz
    (eventually_mem_nhdsWithin.mono mark) (eventually_mem_nhdsWithin.mono fun _ => h.shears)
  exact ⟨h.toPlate, ⟨s⟩, fun hz => (eq _ hz).1, fun hz => (eq _ hz).2⟩

/-! ## Regularity of the operations -/

variable {S : Stage}

namespace Stage.Varies
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma ang {f : S.Ix → V 4 → F} (hf : S.Varies f z) (i) :
    S.Varies (fun j => da i (f j)) z :=
  hf.D.clm (fix (cd_ea i).contDiffAt)

lemma ratio {f : S.Ix → E → ℝ} {x} (hf : S.Varies f x) (a : ℝ) :
    S.Varies (fun j b => f j b / a) x :=
  hf.post (contDiffAt_id.div_const _)

lemma ric {g : S.Ix → V 4 → Mat 4 4} (hg : S.Varies g p) (hd : (g S.o p).det ≠ 0) :
    S.Varies (fun j => ricci (g j)) p := by
  apply mat
  intro j l
  have c a b d := (((hg.Γ hd).app a).app b).app d
  have dc k a b d := ((((hg.Γ hd).pd k).app a).app b).app d
  exact sum fun i => ((dc i i l j).sub (dc l i i j)).add
    (sum fun a => ((c i i a).mul (c a l j)).sub ((c i l a).mul (c a i j)))

lemma sch {g : S.Ix → V 4 → Mat 4 4} (hg : S.Varies g p) (hd : (g S.o p).det ≠ 0) :
    S.Varies (fun j => schouten (g j)) p := by
  have h := hg.ric hd
  exact smul const (h.sub (((sum fun i => sum fun j =>
    ((hg.mi hd).elem i j).mul (h.elem i j)).ratio _).smul hg))

variable {c : S.Ix → CapWing}

lemma potential (hg : S.Varies (fun i => (c i).c.g) p) (hs : Sliced ((c S.o).c.g p)) :
    S.Varies (fun i => pot (c i)) p := by
  have hd := hs.det_ne
  have m := hg.post hs.contDiffAt_sliceCoframe
  have dm : S.Varies (fun i z a => SmoothBranching.pd a (basis (c i)) z) p := pi fun a => m.pd a
  have u := ((hg.pair m).pair ((hg.sch hd).pair (hg.Γ hd))).pair dm
  exact u.post (cd_buildSlot contDiffAt_fst.fst.fst hd contDiffAt_fst.fst.snd
    hs.det_sliceCoframe_pos.ne' contDiffAt_fst.snd.fst contDiffAt_fst.snd.snd contDiffAt_snd)

lemma tractor (hg : S.Varies (fun i => (c i).c.g) p) (ho : S.Varies (fun i => (c i).c.Ω) p)
    (hs : Sliced ((c S.o).c.g p)) :
    S.Varies (fun i => lamp (c i)) p := by
  have hd := hs.det_ne
  have m := hg.post hs.contDiffAt_sliceCoframe
  have u := ((hg.pair m).pair (hg.sch hd)).pair
    ((ho.pair (hg.grad ho hd)).pair (hg.hess ho hd))
  exact u.post (cd_buildISlot contDiffAt_fst.fst.fst hd contDiffAt_fst.fst.snd contDiffAt_fst.snd
    contDiffAt_snd.fst.fst contDiffAt_snd.fst.snd contDiffAt_snd.snd)

variable {u v : S.Ix → E → V 6} {x : E}

lemma duo (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i b => Cartan.pair (u i b) (v i b)) x :=
  (hu.pair hv).post (cd_pair contDiffAt_fst contDiffAt_snd)

lemma rank (hu : S.Varies u x) (hv : S.Varies v x) :
    S.Varies (fun i b => dyad (u i b) (v i b)) x :=
  (hu.pair hv).post (cd_dyad contDiffAt_fst contDiffAt_snd)

lemma solder {A : S.Ix → E → Fiber} (ha : S.Varies A x) :
    S.Varies (fun i b => e (A i b)) x :=
  ha.post (cd_e contDiffAt_id)

lemma slotOne {A : S.Ix → E → Fin 4 → F} (ha : S.Varies A x)
    {v : S.Ix → E → V 4} (hv : S.Varies v x) :
    S.Varies (fun i b => evalOne (A i b) (v i b)) x :=
  (ha.pair hv).post (cd_evalOne contDiffAt_fst contDiffAt_snd)

end Stage.Varies

namespace Story

variable {w : S.Ix → CapWing} (h : Story S w R)
include h

lemma reg_pot (hp : p ∈ (w S.o).face R) : S.Varies (fun i => pot (w i)) p :=
  .potential (h.reg_g hp) (h.clear hp).sliced

lemma reg_sky (hz : sp z ≠ 0) : S.Varies (fun i => pot (w i) ∘ cut (w i) R) z :=
  (h.reg_cut hz).andThen (h.reg_pot (h.map_cut hz))

lemma reg_pole (hz : sp z ≠ 0) :
    S.Varies (fun i => alongL (pot (w i)) (cut (w i) R)) z :=
  (h.reg_sky hz).slotOne ((h.reg_cut hz).pd 0)

lemma reg_side (hz : sp z ≠ 0) (j) :
    S.Varies (fun i y => alongE (pot (w i)) (cut (w i) R) y j) z :=
  (h.reg_sky hz).slotOne ((h.reg_cut hz).ang j)

lemma reg_ξ (hz : sp z ≠ 0) : S.Varies (fun i => (stars (w i) R).ξ) z :=
  (h.reg_scale hz).smul .const

lemma reg_L (hz : sp z ≠ 0) : S.Varies (fun i => (stars (w i) R).L) z :=
  ((h.reg_scale hz).smul ((h.reg_sky hz).solder.slotOne ((h.reg_cut hz).pd 0))).add
    (((h.reg_scale hz).pd 0).smul .const)

lemma reg_E (hz : sp z ≠ 0) (j) : S.Varies (fun i => (stars (w i) R).E j) z :=
  ((h.reg_scale hz).smul ((h.reg_sky hz).solder.slotOne ((h.reg_cut hz).ang j))).add
    (((h.reg_scale hz).ang j).smul .const)

lemma reg_N (hz : sp z ≠ 0) : S.Varies (fun i => (stars (w i) R).N) z := by
  have n := (h.reg_scale hz).smul ((h.reg_sky hz).solder.slotOne (h.reg_normal hz))
  have r := Varies.sum fun i => n.duo (((h.reg_E hz i).ang i).add
    ((h.reg_side hz i).mv (h.reg_E hz i)))
  exact n.add ((r.ratio 2).smul (h.reg_ξ hz))

lemma reg_Y (hz : sp z ≠ 0) : S.Varies (fun i => (stars (w i) R).Y) z := by
  have t := ((h.reg_scale hz).inv (h.pos_scale hz).ne').smul (.const (c := Y₀))
  have l := h.reg_L hz
  have n := h.reg_N hz
  have u := ((t.sub ((t.duo n).smul l)).sub ((t.duo l).smul n)).sub
    (.sum fun i => (t.duo (h.reg_E hz i)).smul (h.reg_E hz i))
  exact u.sub (((u.duo u).ratio 2).smul (h.reg_ξ hz))

end Story

/-! ## Comparing frames

Like `map_intertwines`, but allowing two different shears, by
adding the explicit angular shift to the target potentials.
-/

section
open scoped TangentTactic TensorLinear
open NP.G.Proof (Dir tang tang_congr matrix_ext)

variable {T U : SkyFrame} {a b : Mat 6 6} {α β : Fin 3 → Mat 6 6} {u : News}

private def proj (a : Mat 6 6) (α : Fin 3 → Mat 6 6) : Dir → Mat 6 6
  | .time => a
  | .ang i => α i

private lemma intertwine_rows [GAPI] (hz : z ∈ cyl)
    (ht : ∀ᶠ y in 𝓝[cyl] z, BasisAt T y) (hu : ∀ᶠ y in 𝓝[cyl] z, BasisAt U y)
    (dt : SmoothAt T z) (du : SmoothAt U z)
    (r : RowsAt T a α u z) (s : RowsAt U b β u z) (t : Dir) :
    tang t (T.map U) z + proj b β t * T.map U z = T.map U z * proj a α t := by
  have eq := (ht.and hu).mono fun y h => (GAPI.frame_map h.1 h.2).2
  have m := eq.self_of_nhdsWithin hz
  have hd := d (GAPI.cd_map dt du)
  have test {f g} (h : ContDiffAt ℝ ∞ f z) (k : ContDiffAt ℝ ∞ g z)
      (he : (fun y => T.map U y *ᵥ f y) =ᶠ[𝓝[cyl] z] g)
      (he' : T.map U z *ᵥ (tang t f z + proj a α t *ᵥ f z) =
        tang t g z + proj b β t *ᵥ g z) :
      (tang t (T.map U) z + proj b β t * T.map U z) *ᵥ f z =
        (T.map U z * proj a α t) *ᵥ f z := by
    rw [← tang_congr hz he (hd.matrix_mulVec (d h)) (d k), ← he.self_of_nhdsWithin hz] at he'
    tangent_deriv (along := tang) (disch := first | assumption | exact d h) at he'
    tensor_linear [he' => [2]]
  apply matrix_ext (ht.self_of_nhdsWithin hz)
  · refine test dt.cdξ du.cdξ (eq.mono fun _ h => h.ξ) ?_
    cases t
    · erw [r.lξ, s.lξ, m.L]
    · erw [r.eξ, s.eξ, m.E]
  · refine test dt.cdL du.cdL (eq.mono fun _ h => h.L) ?_
    cases t
    · erw [r.lL, s.lL, Matrix.mulVec_zero]
    · erw [r.eL, s.eL, Matrix.mulVec_zero]
  · intro i
    refine test (dt.cdE i) (du.cdE i) (eq.mono fun _ h => h.E i) ?_
    cases t
    · erw [r.lE, s.lE, Matrix.mulVec_zero]
    · erw [r.eE, s.eE]
      tensor_linear [m.E, m.L, m.Y, m.ξ]
  · refine test dt.cdY du.cdY (eq.mono fun _ h => h.Y) ?_
    cases t
    · erw [r.lY, s.lY]
      tensor_linear [m.L]
    · erw [r.eY, s.eY]
      tensor_linear [m.E, m.L]
  · refine test dt.cdN du.cdN (eq.mono fun _ h => h.N) ?_
    cases t
    · erw [r.lN, s.lN]
      tensor_linear [m.Y, m.ξ]
    · erw [r.eN, s.eN]
      tensor_linear [m.E, m.ξ]

end

/-- With source `w` varying and target `v` fixed. -/
def lens (w v : CapWing) (R) := (stars w R).map (stars v R)
def axisL (w : CapWing) (R) := alongL (pot w) (cut w R)
def axisE (w : CapWing) (R) := alongE (pot w) (cut w R)

def adjust (w v : CapWing) (R) (z) (i) :=
  axisE v R z i + NP.G.shift (stars v R) (σ w R) z i -
    NP.G.shift (stars v R) (σ v R) z i

structure Optics (w v : CapWing) (R) (z) : Prop where
  cd : ContDiffAt ℝ ∞ (lens w v R) z
  maps : FrameMapAt (stars w R) (stars v R) (lens w v R z) z
  gauge : IsGauge (lens w v R z)
  ratio : factor (lens w v R z) = scale w R z / scale v R z
  turn : pd 0 (lens w v R) z + axisL v R z * lens w v R z =
    lens w v R z * axisL w R z
  tilt : ∀ i, da i (lens w v R) z + adjust w v R z i * lens w v R z =
    lens w v R z * axisE w R z i

variable {v : CapWing}

namespace Reading

lemma nearby (h : Reading w R) (z) : ∀ᶠ y in 𝓝[cyl] z, Table w R y :=
  eventually_mem_nhdsWithin.mono fun _ => h.table

lemma optics [GAPI] (h : Reading w R) (k : Reading v R) (hz : z ∈ cyl) :
    Optics w v R z := by
  have t := h.table hz
  have u := k.table hz
  obtain ⟨ho, hm⟩ := GAPI.frame_map t.basis u.basis
  have hx : lens w v R z *ᵥ X = (scale v R z / scale w R z) • X := by
    apply smul_right_injective _ t.adapted.positive.ne'
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ t.adapted.positive.ne', ← Matrix.mulVec_smul,
      ← t.adapted.ξ, ← u.adapted.ξ]
    exact hm.ξ
  have r : RowsAt (stars v R) (axisL v R z) (adjust w v R z) (σ w R) z :=
    (GAPI.rows_iff u.basis u.rows ((k.nearby z).mono fun _ a => a.angular)
      ((h.nearby z).mono fun _ a => a.angular) ..).mpr ⟨rfl, fun _ => rfl⟩
  have eq := intertwine_rows hz ((h.nearby z).mono fun _ a => a.basis)
    ((k.nearby z).mono fun _ a => a.basis) t.smooth u.smooth t.rows r
  exact ⟨GAPI.cd_map t.smooth u.smooth, hm, ⟨ho, _, hx⟩, by rw [factor_eq hx, inv_div],
    eq .time, fun i => eq (.ang i)⟩

lemma flat [GAPI] (h : Reading w R) (hz : z ∈ cyl) : lens w w R z = 1 := by
  symm
  exact GAPI.eq_frame_map (h.table hz).basis
    (by constructor <;> simp only [Matrix.one_mulVec, implies_true])

end Reading

lemma reg_lens {w v : S.Ix → CapWing} (h : Story S w R) (k : Story S v R) (hz : sp z ≠ 0) :
    S.Varies (fun i => lens (w i) (v i) R) z :=
  (((k.reg_ξ hz).rank (h.reg_Y hz)).add
    ((k.reg_Y hz).rank (h.reg_ξ hz)) |>.add
    ((k.reg_L hz).rank (h.reg_N hz)) |>.add
    ((k.reg_N hz).rank (h.reg_L hz))).add
    (.sum fun i => (k.reg_E hz i).rank (h.reg_E hz i))

lemma Story.static (S : Stage) (h : Plate w R) : Story S (fun _ => w) R where
  toPlate := h
  reg_g hp := .fix (h.metric hp).1
  reg_Ω hp := .fix (h.cd hp)

lemma pot_congr [GeometryAPI] (hm : w.c.g =ᶠ[𝓝 p] v.c.g) : pot w =ᶠ[𝓝 p] pot v := by
  filter_upwards [hm.eventuallyEq_nhds] with _ e
  exact canon_congr e (e.mono fun _ => congrArg sliceCoframe)

namespace Duplicate
variable (a : Duplicate w v R z)
include a

lemma point : cut w R z = cut v R z := a.path.self_of_nhds

lemma angle (i) : da i (cut w R) z = da i (cut v R) z := by
  rw [da, da, a.path.fderiv_eq]

variable [GeometryAPI]

lemma curvature :
    F (pot w) (cut w R z) = F (pot v) (cut v R z) := by
  rw [← a.point, F_congr (pot_congr a.g)]

lemma copy :
    IntertwinesAt (pot w) (cut w R) (pot v) (cut v R) (fun _ => 1) z where
  l := by
    rw [pd_const, zero_add, mul_one, one_mul, alongL, alongL, ← a.point,
      a.path.pd_eq, (pot_congr a.g).self_of_nhds]
  angular i := by
    rw [da, fderiv_const_apply, zero_apply, zero_add, mul_one,
      one_mul, alongE, alongE, ← a.point, a.angle, (pot_congr a.g).self_of_nhds]

end Duplicate

lemma Reading.rim_lens [GeometryAPI] [SecondAPI] [GAPI]
    (h : Reading w R) (k : Reading v R) (hz : z ∈ cyl) (hu : z 0 = first R) :
    lens w v R z = 1 := by
  have near : ∀ᶠ y in 𝓝[cyl] z, Duplicate w v R y :=
    (h.rim_local k.toPlate (nz hz) hu).filter_mono nhdsWithin_le_nhds
  have sh : σ w R =ᶠ[𝓝[cyl] z] σ v R := by
    filter_upwards [near, eventually_mem_nhdsWithin] with y a hy
    simp only [σ, surface, Function.comp_apply, fixed_unit hy, a.crease_eq]
  symm
  refine GAPI.map_unique (H := fun _ => 1) hz (h.nearby z)
    (B := pot v) (z' := cut v R) (w' := scale v R) (v' := normal v R) ?_ ?_
  · filter_upwards [k.nearby z, h.nearby z, eventually_eventually_nhdsWithin.mpr sh.symm]
      with y a b e
    exact GAPI.config_congr a b.angular e
  · exact near.mono fun _ a =>
      ⟨isGauge_one, by rw [factor_one]; exact zero_lt_one, differentiableAt_const _, a.copy⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Report
