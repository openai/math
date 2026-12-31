module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Smooth compactified forms

ADf3. Extension formulas from the spacetime 1-jet at each point,
in marked threaded gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Fundamental

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

abbrev M₃ := Mat 3 3
abbrev M₄ := Mat 4 4

structure Nice (g : Rep) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ g p
  sliced : Sliced (g p)

variable {g : Rep} {p : V 4} {x : V 3}

theorem nice_near (hg : g.Compatible) (hp : p ∈ sheet) :
    ∀ᶠ q in 𝓝 p, Nice g q := by
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨S, hs, hd⟩ := hg.regular
  obtain ⟨U, hu, hr⟩ := hd.regularNear
  obtain ⟨hgood, hopen, hc⟩ := Lor.regular_flat.mp hr
  change ContDiffOn ℝ ∞ g U at hc
  have h := hu (hs ⟨x, hx, rfl⟩)
  have ha := hg.spacelike x hx
  rw [first_tx] at ha
  have hs' : Sliced (g (tx 0 x)) := sliced_of_sliceMetric (hgood.good _ h).isSymm ha
    (hg.time _ ⟨x, hx, rfl⟩).1
  have nh := hopen.mem_nhds h
  filter_upwards [(hc.contDiffAt nh).continuousAt.eventually hs'.eventually_symm, nh] with q hq hm
  exact ⟨hc.contDiffAt (hopen.mem_nhds hm), hq (hgood.good q hm).isSymm⟩

theorem nice (hg : g.Compatible) (hp : p ∈ sheet) : Nice g p :=
  (nice_near hg hp).self_of_nhds

/-! ### Reading forms from a 1-jet -/

theorem contDiff_z : ContDiff ℝ ∞ defZ :=
  (cd_iff_contDiff (flat 4) line).mp (cd_defZ _)

theorem z_pos (hx : x ∈ interior disk) : 0 < defZ (tx 0 x) :=
  defZ_pos.mpr (by rw [sp_tx]; exact hx)

abbrev OneJet := V 4 × M₄ × (V 4 →L[ℝ] M₄)

def jet (g : Rep) (p : V 4) : OneJet := (p, g p, fderiv ℝ g p)

/-- Weighted physical derivative components z³ ∂γ. -/
def P (j : OneJet) (a : Fin 4) : M₄ :=
  defZ j.1 • j.2.2 (Pi.single a 1) - (2 * pd a defZ j.1) • j.2.1

/-- Weighted physical connection zΓ. -/
def C (j : OneJet) (a b c : Fin 4) : ℝ :=
  2⁻¹ * ∑ i, j.2.1⁻¹ a i * (P j b c i + P j c b i - P j i b c)

/-- Extension formula for the compactified forms. -/
def read (j : OneJet) : M₃ × M₃ :=
  (sliceMetric j.2.1,
    Matrix.of fun i k => sliceLapse j.2.1 * C j 0 i.succ k.succ)

lemma Nice.cd_jet (h : Nice g p) : ContDiffAt ℝ ∞ (jet g) p :=
  contDiffAt_id.prodMk (h.cd.prodMk (h.cd.fderiv_right (by simp)))

lemma cd_P (j) (a) : ContDiffAt ℝ ∞ (P · a) j :=
  ((contDiff_z.contDiffAt.comp j contDiffAt_fst).smul
    (contDiffAt_snd.snd.clm_apply contDiffAt_const)).sub
    ((contDiffAt_const.mul ((contDiff_z.contDiffAt.pd a (by simp)).comp j contDiffAt_fst)).smul
      contDiffAt_snd.fst)

lemma cd_C {j} (h : Sliced j.2.1) (a b c) : ContDiffAt ℝ ∞ (C · a b c) j :=
  contDiffAt_const.mul (ContDiffAt.sum fun i _ =>
    ((contDiffAt_snd.fst.matrix_inv h.det_ne).matrix_elem a i).mul
      ((((cd_P j b).matrix_elem c i).add ((cd_P j c).matrix_elem b i)).sub
        ((cd_P j i).matrix_elem b c)))

lemma cd_read {j} (h : Sliced j.2.1) : ContDiffAt ℝ ∞ read j :=
  contDiffAt_snd.fst.sliceMetric.prodMk (contDiffAt_matrix.mpr fun i k =>
    (contDiffAt_snd.fst.sliceLapse h).mul (cd_C h 0 i.succ k.succ))

abbrev γ (g : Rep) : Rep := g.wall.g.mat

section Interior
variable (hp : 0 < defZ p)
include hp

lemma near_z : ∀ᶠ q in 𝓝 p, 0 < defZ q :=
  contDiff_z.continuous.continuousAt.eventually (lt_mem_nhds hp)

lemma γ_eq : γ g p = (defZ p ^ 2)⁻¹ • g p :=
  congrArg Cone.g (Wall.g_cone (W := g.wall) hp)

lemma nz_γ_eq : g p = defZ p ^ 2 • γ g p := by
  rw [γ_eq hp, smul_inv_smul₀ (by positivity)]

lemma Nice.cd_γ (h : Nice g p) : ContDiffAt ℝ ∞ (γ g) p :=
  (((contDiff_z.contDiffAt.pow 2).inv (by positivity)).smul h.cd).congr_of_eventuallyEq
    ((near_z hp).mono fun _ hq => γ_eq hq)

lemma Nice.P_eq (h : Nice g p) (a) :
    P (jet g p) a = defZ p ^ 3 • pd a (γ g) p := by
  have e : g =ᶠ[𝓝 p] (defZ * defZ) • γ g :=
    (near_z hp).mono fun q hq ↦ by
      simpa [sq] using (nz_γ_eq (g := g) hq)
  have hd := contDiff_z.differentiable (by simp) p
  change defZ p • pd a g p - (2 * pd a defZ p) • g p = _
  rw [e.pd_eq, pd_smul (hd.mul hd) ((h.cd_γ hp).differentiableAt (by simp)),
    pd_mul hd hd, nz_γ_eq (g := g) hp, Pi.mul_apply, smul_add]
  simp only [smul_smul]
  ring_nf
  exact add_sub_cancel_left ..

lemma γ_inv : (γ g p)⁻¹ = defZ p ^ 2 • (g p)⁻¹ := by
  rw [γ_eq hp, mat_inv_real_smul, inv_inv]

lemma γ_lapse : sliceLapse (γ g p) = (defZ p)⁻¹ * sliceLapse (g p) := by
  rw [sliceLapse, γ_inv hp, Matrix.smul_apply, smul_eq_mul, ← mul_neg,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, mul_inv]
  rfl

lemma Nice.C_eq (h : Nice g p) (a b c) :
    C (jet g p) a b c = defZ p * Coord.christ (γ g) p a b c := by
  rw [C, Coord.christ, mul_left_comm, γ_inv hp, Finset.mul_sum (a := defZ p)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [h.P_eq hp, Matrix.smul_apply, smul_eq_mul]
  simp only [jet]
  ring

lemma phys_ofSlice :
    g.wall.g.cone p = (Lor.ofSlice (γ g)).cone p := by
  rw [Wall.g_cone (W := g.wall) hp]
  change _ = Cone.ofSlice (γ g p)
  rw [γ_eq hp, Cone.ofSlice_smul (by positivity)]
  rfl

end Interior

def reduced (g : Rep) : V 3 → M₃ × M₃ :=
  read ∘ jet g ∘ tx 0

theorem cd_slice : ContDiff ℝ ∞ (tx (n := 3) 0) :=
  contDiff_const.tx contDiff_id

lemma Nice.cd_reduced (h : Nice g (tx 0 x)) : ContDiffAt ℝ ∞ (reduced g) x :=
  (cd_read h.sliced).comp x (h.cd_jet.comp x cd_slice.contDiffAt)

lemma Nice.sliced_γ (h : Nice g p) (hp : 0 < defZ p) : Sliced (γ g p) := by
  rw [γ_eq hp]
  exact h.sliced.smul (by positivity)

theorem Nice.reduced_sliceData [SecondAPI] (h : Nice g (tx 0 x)) (hp : 0 < defZ (tx 0 x)) :
    reduced g x = defZ (tx 0 x) ^ 2 •
      (sliceMetric (γ g (tx 0 x)),
        Coord.second (γ g) (tx 0) x (sliceNormal (γ g (tx 0 x)))) := by
  apply Prod.ext
  · change sliceMetric (g (tx 0 x)) = _
    rw [nz_γ_eq (g := g) hp]
    rfl
  change (read _).2 = _ • Coord.second _ _ _ _
  ext i j
  simp only [read, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h.C_eq hp,
    Coord.second, Coord.acc_tx, (h.sliced_γ hp).bil_sliceNormal, γ_lapse hp, Function.comp_apply]
  simp only [jet]
  field_simp

theorem Nice.reduced_data [SecondAPI] [SurfaceAPI] (h : Nice g (tx 0 x)) (hx : x ∈ interior disk) :
    reduced g x = defZ (tx 0 x) ^ 2 • (g.data.h x, g.data.k x) := by
  have hp := z_pos hx
  have hn : g.wall.g.normal (flat 3) (tx 0) x = sliceNormal (γ g (tx 0 x)) := by
    rw [← Lor.ofSlice_normal_tx _ _ _ (h.sliced_γ hp), Lor.normal, Lor.normal, phys_ofSlice hp]
  simp only [Rep.data, Wall.data, indicator_of_mem hx]
  rw [first_tx, Lor.dataK, hn, Lor.flat_second]
  exact h.reduced_sliceData hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Fundamental
