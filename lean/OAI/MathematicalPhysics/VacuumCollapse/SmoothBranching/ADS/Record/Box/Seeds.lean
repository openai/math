module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The direct phase through an aperture

Securing a full-dimensional cone of frequencies as well as regularity of the direct phase along the ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Extensions

variable {N : ℕ}

lemma cast_le {i j : ℕ} (h : i ≤ j) : (i : ℕ∞ω) ≤ j := by exact_mod_cast h

lemma at_least_one : 1 ≤ ((N+2:ℕ) : ℕ∞ω) := by exact_mod_cast (show 1 ≤ N+2 by omega)

lemma infinite {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

open Eikonal

/-- Restrict covectors to listener parameters. -/
def response (J : V 3 →L[ℝ] V 4) : V 4 →L[ℝ] V 3 :=
  (LinearMap.toContinuousLinearMap) {
    toFun := fun k i => k ⬝ᵥ J (Pi.single i 1)
    map_add' := fun _ _ => funext fun _ => add_dotProduct ..
    map_smul' := fun _ _ => funext fun _ => smul_dotProduct ..
  }

lemma response_apply (J : V 3 →L[ℝ] V 4) (k : V 4) (i : Fin 3) :
    response J k i = k ⬝ᵥ J (Pi.single i 1) := rfl

variable {f : V 3 → V 4} {x : V 3} {φ : V 4 → ℝ}

lemma response_grad (df : DifferentiableAt ℝ f x) (dφ : DifferentiableAt ℝ φ (f x)) :
    response (fderiv ℝ f x) (grad φ (f x)) = grad (φ ∘ f) x := by
  funext i
  rw [response_apply, grad_dot, grad, pd_comp dφ df]
  rfl

lemma tangent_response (hf : Listener f x) (v : V 3) :
    grad depth (f x) ⬝ᵥ fderiv ℝ f x v = 0 := by
  have e : depth ∘ f =ᶠ[𝓝 x] fun _ => 0 := hf.on_wall
  rw [grad_dot, ← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (diff_depth _)
    (hf.smooth.differentiableAt (by decide)), e.fderiv_eq]
  simp

private lemma dims : Module.finrank ℝ (ℝ × V 3) = Module.finrank ℝ (V 4) :=
  (txCLE 3).toLinearEquiv.finrank_eq

private lemma detect (hf : Listener f x)
    {v : V 4} (trans : grad depth (f x) ⬝ᵥ v ≠ 0)
    {k : V 4} (zero : k ⬝ᵥ v = 0) (no : response (fderiv ℝ f x) k = 0) :
    k = 0 := by
  let J := fderiv ℝ f x
  let D : ℝ × V 3 →ₗ[ℝ] V 4 :=
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).coprod J.toLinearMap
  have surj : Function.Surjective D := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp
      ((injective_iff_map_eq_zero D).mpr ?_)
    rintro ⟨a, w⟩ e
    change a • v + fderiv ℝ f x w = 0 at e
    have z := congrArg (grad depth (f x) ⬝ᵥ ·) e
    rw [dotProduct_add, dotProduct_smul, tangent_response hf, add_zero,
      dotProduct_zero, smul_eq_mul] at z
    obtain rfl := (mul_eq_zero.mp z).resolve_right trans
    rw [zero_smul, zero_add] at e
    exact Prod.ext rfl (hf.rank (e.trans (map_zero _).symm))
  funext i
  obtain ⟨⟨a, w⟩, e⟩ := surj (Pi.single i 1)
  change a • v + J w = _ at e
  rw [← dotProduct_single_one k i, ← e, dotProduct_add, dotProduct_smul, zero,
    smul_zero, zero_add, clm_apply_eq_sum J w, dotProduct_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ej : k ⬝ᵥ J (Pi.single j 1) = 0 := congrFun no j
  rw [dotProduct_smul, ej, smul_zero]

lemma aperture (hf : Listener f x)
    {g : Met} (s : Solution g φ (f x))
    (out : grad depth (f x) ⬝ᵥ direction g φ (f x) ≠ 0)
    {U : Set (V 4)} (hU : U ∈ 𝓝 (grad φ (f x))) :
    ∀ᶠ ξ in 𝓝 (response (fderiv ℝ f x) (grad φ (f x))),
      ∃ k ∈ U, Wav (g (f x)) k ∧ response (fderiv ℝ f x) k = ξ := by
  let M := (g (f x))⁻¹
  let Q : V 4 → ℝ := fun k => bil M k k
  let L := response (fderiv ℝ f x)
  let K := grad φ (f x)
  have cd : ContDiffAt ℝ 1 Q K := contDiffAt_const.bil contDiffAt_id contDiffAt_id
  let D := fderiv ℝ Q K
  have dk (k) : D k = bil M k K + bil M k K := by
    have i : DifferentiableAt ℝ (fun x => x) K := differentiableAt_id
    rw [show D = fderiv ℝ (fun x => bil M x x) K from rfl,
      fderiv_bil (differentiableAt_const _) i i,
      fderiv_fun_const]
    change bil 0 K K + bil M (fderiv ℝ id K k) K + bil M K (fderiv ℝ id K k) = _
    have sym : M.IsSymm := (slice s).isSymm.inv
    rw [zero_bil, zero_add, fderiv_id, ContinuousLinearMap.id_apply, bil_comm sym K k]
  have surj : (D.prod L).toLinearMap.range = ⊤ := by
    rw [LinearMap.range_eq_top, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      dims.symm]
    refine (injective_iff_map_eq_zero _).mpr (fun k e => ?_)
    change (D k, L k) = (0, 0) at e
    obtain ⟨z, no⟩ := Prod.mk.inj e
    refine detect hf out ?_ no
    have b : k ⬝ᵥ M *ᵥ K = 0 := show bil M k K = 0 by linarith only [dk k, z]
    unfold direction
    change k ⬝ᵥ (_ • (M *ᵥ K)) = _
    rw [dotProduct_smul, b, smul_zero]
  let V₀ := {k ∈ U | (M *ᵥ k) 0 < 0}
  have v : V₀ ∈ 𝓝 K := by
    have c : Continuous (fun k => (M *ᵥ k) 0) :=
      (continuous_apply _).comp (continuous_const.matrix_mulVec continuous_id)
    exact inter_mem hU (c.continuousAt.eventually (gt_mem_nhds (wave s).neg))
  have op := ((cd.hasStrictFDerivAt (by decide)).prodMk L.hasStrictFDerivAt).map_nhds_eq_of_surj surj
  have im : (fun k => (Q k, L k)) '' V₀ ∈ 𝓝 (Q K, L K) :=
    op ▸ image_mem_map v
  rw [show Q K = 0 from (wave s).null] at im
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
    (eventually_mem_set.mpr im)] with ξ h
  obtain ⟨k, kv, e⟩ := h
  obtain ⟨z, r⟩ := Prod.mk.inj e
  exact ⟨k, kv.1, ⟨z, kv.2⟩, r⟩

variable {B : Box} {g : Met} {q : V 4} {γ : ℝ → V 4}

lemma Beam.lives [Eikonal.API] (b : B.Beam g φ q γ) :
    Lives g (q 0) (sp q, sp (grad φ q)) 0 := by
  obtain ⟨e, f, _⟩ := Eikonal.API.back_info (b.reach_of b.right b.left) .rfl
  have l := f.lives
  have k : grad (φ ∘ tx (q 0)) (sp q) = sp (grad φ q) := by
    have d : DifferentiableAt ℝ φ (tx (q 0) (sp q)) := by
      rw [tx_sp]
      exact (b.front.sol _ b.end_mem).cd.differentiableAt (by decide)
    funext i
    have ei := pd_tx_right d i
    rw [tx_sp] at ei
    exact ei
  rwa [e, b.here, k, b.time b.left] at l

private def footAt (g : Met) (q k : V 4) : V 3 :=
  (ray g (q 0) (sp q, sp k) 0).1

private lemma continuous_foot [Eikonal.API] (b : B.Beam g φ q γ) :
    ContinuousAt (footAt g q) (grad φ q) := by
  have c := (Bichar.good g).continuousOn_flowMap.continuousAt
    ((Bichar.good g).isOpen_flowSet.mem_nhds
      (show (q 0, (sp q, sp (grad φ q)), 0) ∈ (rays g).flowSet from b.lives))
  let h := fun k : V 4 => (q 0, (sp q, sp k), (0:ℝ))
  have t : Continuous h :=
    continuous_const.prodMk ((continuous_const.prodMk continuous_sp).prodMk continuous_const)
  exact (c.comp (f := h) t.continuousAt).fst

lemma Beam.upgrade [Eikonal.API] [Lor.PathTheory] (b : B.Beam g φ q γ)
    (hg : ∀ p ∈ B.Past g q, ∀ᶠ v in 𝓝 p, ContDiffAt ℝ (N+3:ℕ) g v)
    (tr : ∀ᶠ y in 𝓝 (sp q), ContDiffAt ℝ (N+3:ℕ) (φ ∘ tx (q 0)) y)
    {t : ℝ} (ht : t ∈ Icc 0 (q 0)) :
    ∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ (N+2:ℕ) φ p := by
  let A := φ ∘ tx (q 0)
  have z : {p | ContDiffAt ℝ (N+3:ℕ) A (sp p)} ∈ 𝓝 (γ (q 0)) := by
    rw [b.here]; exact continuous_sp.continuousAt.eventually tr
  have s : ∀ u ∈ uIcc (q 0) (γ t 0), {p | ContDiffAt ℝ (N+3:ℕ) g p} ∈ 𝓝 (γ u) := by
    rw [b.time ht]
    exact fun _ hu => hg _ (b.past ((ordConnected_Icc.uIcc_subset b.right ht) hu))
  filter_upwards [Eikonal.API.reach_eventually (b.reach_of b.right ht) s z] with p h
  obtain ⟨η, r, a, w⟩ := h
  obtain ⟨e, f, eq, path⟩ := Eikonal.API.back_info r .rfl
  have ca : ContDiffAt ℝ (N+3:ℕ) A (back g φ (q 0) p) := by rw [e]; exact a
  have cb := Eikonal.API.cd (k := (N+2:ℕ)) at_least_one infinite f ca (fun u hu => by
    rw [e, path _ hu]
    exact w _ hu)
  exact ((ca.of_le (cast_le (Nat.le_succ _))).comp p cb).congr_of_eventuallyEq eq.symm

/-- Direct seeds at a listener: full aperture, zero phase at target,
regularity along the incident ray, issuing in the desired mask. -/
lemma seeds [Eikonal.API] [Lor.PathTheory]
    (s : B.Safe) (a : B.Agrees 3 g)
    (hf : Listener f x) (hq : f x ∈ B.K) (pos : 0 < B.gap (f x))
    (hg : ∀ p ∈ B.Past g (f x), ∀ᶠ v in 𝓝 p, ContDiffAt ℝ (N+3:ℕ) g v)
    {U} (hU : U ∈ 𝓝 (B.foot g (f x))) :
    ∃ W : Set (V 3), IsOpen W ∧ W.Nonempty ∧
      ∀ ξ ∈ W, ∃ φ γ, B.Beam g φ (f x) γ ∧
        sp (γ 0) ∈ U ∧ 0 < B.A (sp (γ 0)) ∧
        φ (f x) = 0 ∧ grad (φ ∘ f) x = ξ ∧
        ∀ t ∈ Icc 0 (f x 0), ∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ (N+2:ℕ) φ p := by
  have r := s.ready a.toFits
  obtain ⟨_, b⟩ := r.front_w.beam r hq
  have c : ContinuousAt B.A (B.foot g (f x)) := by
    have h := (s.K_band (r.foot_past hq).left_mem).2
    rw [depth_tx] at h
    exact (s.graph_cd _ h).continuousAt
  have z := a.w_pos s hq pos
  rw [r.w_foot hq] at z
  have m : U ∩ {y | 0 < B.A y} ∈ 𝓝 (B.foot g (f x)) :=
    inter_mem hU (c.eventually (lt_mem_nhds z))
  obtain ⟨W, sub, o, w⟩ := mem_nhds_iff.mp (aperture hf (b.front.sol _ hq)
    (b.front.out _ hq).ne
    (inter_mem ((continuous_foot b) m) (s.send a.toFits _ hq)))
  refine ⟨W, o, ⟨_, w⟩, fun ξ ξw => ?_⟩
  obtain ⟨k, ⟨mem, send⟩, wave, e⟩ := sub ξw
  obtain ⟨φ, F, zero, grad, tr⟩ := send wave
  obtain ⟨γ, b'⟩ := F.beam r hq
  subst k
  change back g φ 0 (f x) ∈ U ∩ {y | 0 < B.A y} at mem
  rw [b'.back_eq] at mem
  exact ⟨φ, γ, b', mem.1, mem.2, zero,
    (response_grad (hf.smooth.differentiableAt (by decide))
      ((F.sol _ hq).cd.differentiableAt (by decide))).symm.trans e,
    fun _ => b'.upgrade hg (tr.mono fun _ c => c.of_le infinite)⟩

/-! ## Comparison across an issuing face -/

lemma one_side {p v : V 4} {r s : V 4 → ℝ} (z : r p = 0)
    (cr : ContDiffAt ℝ 2 r p) (cs : ContDiffAt ℝ 2 s p)
    (rp : 0 < fderiv ℝ r p v) (sp : 0 < fderiv ℝ s p v)
    (eq : ∀ᶠ y in 𝓝 p, r y = 0 → s y = 0) :
    ∀ᶠ y in 𝓝 p, 0 < r y → 0 < s y := by
  have nz : jac (flat 4) line r p ≠ 0 := by
    intro e
    rw [← jac_line, e, Matrix.zero_mulVec] at rp
    exact lt_irrefl _ rp
  have r' := (cr.eventually (by decide)).mono fun _ h =>
    (cdAt_iff_contDiffAt (flat 4) line).mpr h
  have s' := (cs.eventually (by decide)).mono fun _ h =>
    (cdAt_iff_contDiffAt (flat 4) line).mpr h
  obtain ⟨u, h, e⟩ := exists_div (k := 1) (by decide)
    (.of_forall fun _ => (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr contDiffAt_id)
    r' s' nz z eq
  rw [← jac_line, jac_of_mul (r'.self_of_nhds.of_le (by decide)) h.self_of_nhds z e,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, jac_line] at sp
  have pos : 0 < u p :=
    pos_of_mul_pos_left sp rp.le
  filter_upwards [h.self_of_nhds.continuousAt.eventually (lt_mem_nhds pos), e] with y hy ey ry
  rw [ey]
  exact mul_pos hy ry

/-- Globalize a phase negative off a closed core in a set. -/
lemma fill {P K : Set (V 4)} (k : IsClosed K) (zero : ∀ x ∈ K, φ x = 0)
    (near : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (N+2:ℕ) φ y ∧ (y ∈ P \ K → φ y < 0)) :
    ∃ v, ContDiff ℝ (N+2:ℕ) v ∧ (∀ x ∈ K, v =ᶠ[𝓝 x] φ) ∧
      ∀ y ∈ P, v y = 0 ↔ y ∈ K := by
  let U := interior {y | ContDiffAt ℝ (N+2:ℕ) φ y ∧ (y ∈ P \ K → φ y < 0)}
  have sub : K ⊆ U := fun _ hx => mem_interior_iff_mem_nhds.mpr (near _ hx)
  obtain ⟨χ, c, r, h1, h0⟩ := PDE.exists_contDiff_cutoff_of_isClosed k
    (show IsClosed Uᶜ from isOpen_interior.isClosed_compl)
    (disjoint_compl_right.mono_left sub)
  let v := fun y => χ y * φ y - (1 - χ y)
  have on : ∀ x ∈ K, v =ᶠ[𝓝 x] φ :=
    fun _ hx => (h1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [v, hy]
  have off : ∀ x ∉ U, v =ᶠ[𝓝 x] fun _ => -1 :=
    fun _ hx => (h0.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [v, hy]
  refine ⟨v, contDiff_iff_contDiffAt.mpr (fun x => ?_), on, fun y hy => ⟨?_,
    fun m => (on y m).eq_of_nhds.trans (zero y m)⟩⟩
  · by_cases m : x ∈ U
    · exact ((c.contDiffAt.of_le infinite).mul (interior_subset m).1).sub
        (contDiffAt_const.sub (c.contDiffAt.of_le infinite))
    exact contDiffAt_const.congr_of_eventuallyEq (off x m)
  · contrapose!
    intro n
    by_cases m : y ∈ U
    · have l := (interior_subset m).2 ⟨hy, n⟩
      rcases (r y).1.eq_or_lt with e|pos
      · simp [v, e.symm]
      · exact (sub_neg.mpr ((mul_neg_of_pos_of_neg pos l).trans_le
          (sub_nonneg.mpr (r y).2))).ne
    rw [(off y m).eq_of_nhds]
    norm_num

section
variable [Lor.PathTheory] [Eikonal.API] (r : B.Ready g) (b : B.Beam g φ q γ) (z : φ q = 0)
include r b z

lemma Beam.core {y : V 4} (hy : y ∈ B.Past g q) (zy : φ y = 0) :
    y ∈ γ '' Icc 0 (q 0) :=
  ⟨_, ⟨(Lor.Causal.left_mem hy).1, Lor.Causal.temporal_le hy r.time_K⟩,
    b.on_of_eq r hy (zy.trans z.symm)⟩

lemma Beam.fill_direct (cd : ∀ t ∈ Icc 0 (q 0), ∀ᶠ y in 𝓝 (γ t), ContDiffAt ℝ (N+2:ℕ) φ y) :
    ∃ v, ContDiff ℝ (N+2:ℕ) v ∧
      (∀ t ∈ Icc 0 (q 0), v =ᶠ[𝓝 (γ t)] φ) ∧
      ∀ y ∈ B.Past g q, v y = 0 ↔ y ∈ γ '' Icc 0 (q 0) := by
  have h := fill (φ := φ) (P := B.Past g q)
    (isCompact_Icc.image_of_continuousOn b.cont).isClosed
    (by rintro _ ⟨_, ht, rfl⟩; exact (b.value ht).trans z)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact (cd t ht).mono fun y c => ⟨c, fun d =>
        ((b.front.le d.1).trans z.le).lt_of_ne (fun e => d.2 (b.core r z d.1 e))⟩)
  obtain ⟨v, c, e, m⟩ := h
  exact ⟨v, c, fun t ht => e _ ⟨t, ht, rfl⟩, m⟩

/-- Globalize an auxiliary phase from a face: derivative difference positive
in some inward direction. The face meets the direct core only once. -/
private lemma Beam.fill_satellite {p : V 4} (hp : p ∈ γ '' Icc 0 (q 0))
    {d : V 4 → ℝ} (cd : ContDiffAt ℝ 2 d p)
    (zero : d p = 0) (nonneg : ∀ y ∈ B.K, 0 ≤ d y)
    (only : ∀ t ∈ Icc 0 (q 0), d (γ t) = 0 → γ t = p)
    {ψ : V 4 → ℝ} (reg : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ (N+2:ℕ) ψ y)
    (face : ∀ᶠ y in 𝓝 p, d y = 0 → ψ y = φ y)
    {v : V 4} (inward : 0 < fderiv ℝ d p v) (less : grad ψ p ⬝ᵥ v < grad φ p ⬝ᵥ v) :
    ∃ w, ContDiff ℝ (N+2:ℕ) w ∧ w =ᶠ[𝓝 p] ψ ∧
      ∀ y ∈ B.Past g q, w y = 0 ↔ y = p := by
  obtain ⟨t, ht, rfl⟩ := hp
  have s := b.front.sol _ (b.mem ht)
  have c := reg.self_of_nhds
  have side : ∀ᶠ y in 𝓝 (γ t), 0 < d y → 0 < φ y - ψ y :=
    one_side zero cd (s.cd.sub (c.of_le (by exact_mod_cast (show 2 ≤ N+2 by omega)))) inward
      (by
        rw [fderiv_fun_sub (s.cd.differentiableAt (by decide))
          (c.differentiableAt (by simp)), sub_apply, ← grad_dot, ← grad_dot]
        exact sub_pos.mpr less)
      (face.mono fun _ e h => sub_eq_zero.mpr (e h).symm)
  have zz := ((face.self_of_nhds zero).trans (b.value ht)).trans z
  obtain ⟨w, cw, e, k⟩ := fill (φ := ψ) (P := B.Past g q)
    (isClosed_singleton (X := V 4) (x := γ t))
    (by rintro _ rfl; exact zz)
    (by
      rintro _ rfl
      filter_upwards [reg, face, side] with y cy ey sy
      refine ⟨cy, ?_⟩
      rintro ⟨hy, n⟩
      have u := (b.front.le hy).trans z.le
      rcases (nonneg y (Lor.Causal.left_mem hy)).eq_or_lt with e|l
      · rw [ey e.symm]
        refine u.lt_of_ne (fun eq => n ?_)
        obtain ⟨t', ht', rfl⟩ := b.core r z hy eq
        exact only t' ht' e.symm
      · exact (sub_pos.mp (sy l)).trans_le u)
  exact ⟨w, cw, e _ rfl, k⟩

lemma Beam.fill_echo (wall : depth q = 0)
    {ψ : V 4 → ℝ} (reg : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ (N+2:ℕ) ψ y)
    (face : ∀ᶠ y in 𝓝 q, depth y = 0 → ψ y = φ y)
    (jump : ∃ c : ℝ, c < 0 ∧ grad ψ q = grad φ q + c • grad depth q) :
    ∃ w, ContDiff ℝ (N+2:ℕ) w ∧ w =ᶠ[𝓝 q] ψ ∧
      ∀ y ∈ B.Past g q, w y = 0 ↔ y = q := by
  let v := -direction g φ q
  have n : 0 < grad depth q ⬝ᵥ v := by
    dsimp [v]
    rw [dotProduct_neg, neg_pos]
    exact b.front.out _ b.end_mem
  refine b.fill_satellite r z ⟨_, b.right, b.here⟩ contDiff_depth.contDiffAt wall
    (fun _ h => h.2.1) ?_ reg face (n.trans_eq (grad_dot ..)) ?_
  · intro t ht eq
    rcases ht.2.eq_or_lt with e|l
    · rw [e, b.here]
    · exact ((b.depth_pos ⟨ht.1, l⟩).ne' eq).elim
  · obtain ⟨c, neg, e⟩ := jump
    rw [e, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos neg n)

private lemma Beam.fill_bottom
    {ψ : V 4 → ℝ} (reg : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ (N+2:ℕ) ψ y)
    (tr : ψ ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] φ ∘ tx 0)
    (neg : grad ψ (γ 0) 0 ≤ 0) :
    ∃ w, ContDiff ℝ (N+2:ℕ) w ∧ w =ᶠ[𝓝 (γ 0)] ψ ∧
      ∀ y ∈ B.Past g q, w y = 0 ↔ y = γ 0 := by
  let D : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine b.fill_satellite r z ⟨_, b.left, rfl⟩ D.contDiff.contDiffAt
    (b.time b.left) (fun _ h => h.1)
    (fun _ ht e => congrArg γ ((b.time ht).symm.trans e))
    reg ?_ (v := tx 1 0) ?_ ?_
  · filter_upwards [continuous_sp.continuousAt.eventually tr] with y eq e
    have ey : y 0 = 0 := e
    simpa only [Function.comp_apply, ← ey, tx_sp] using eq
  · rw [D.fderiv]; exact zero_lt_one
  · have s := b.front.sol _ (b.mem b.left)
    refine lt_of_le_of_lt ?_ ((slice s).good.mono_dot_pos ((wave s).mono (slice s))
      (wave s).ne (r.angles_K (b.mem b.left)).time)
    rw [tx_single_zero, dotProduct_single_one]
    exact neg

end

private lemma Beam.start (b : B.Beam g φ q γ) :
    tx 0 (sp (γ 0)) = γ 0 :=
  (congrArg (fun t => tx t _) (b.time b.left).symm).trans (tx_sp _)

lemma Beam.tx_start (b : B.Beam g φ q γ) :
    Tendsto (tx 0) (𝓝 (sp (γ 0))) (𝓝 (γ 0)) := by
  have t := ((continuous_const (y := 0)).tx continuous_id).tendsto (sp (γ 0))
  rw [id_eq, b.start] at t
  exact t

private lemma launch_regular [Eikonal.API]
    {A : V 3 → ℝ} {p : V 3} (n : grad A p ≠ 0)
    (ca : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ (N+3:ℕ) A y)
    (cg : ∀ᶠ y in 𝓝 (tx 0 p), ContDiffAt ℝ (N+3:ℕ) g y)
    (s : ∀ᶠ y in 𝓝 (tx 0 p), Sliced (g y)) :
    ∃ u, u ∘ tx 0 =ᶠ[𝓝 p] A ∧
      ∀ᶠ y in 𝓝 (tx 0 p), ContDiffAt ℝ (N+2:ℕ) u y ∧ Wav (g y) (grad u y) := by
  let l : Filter Unit := (⊤ : Filter Unit)
  have f := Eikonal.API.localFoot_tends (k := (N+2:ℕ)) (l := l) at_least_one infinite n
    ca.self_of_nhds.tendsCAt cg.self_of_nhds.tendsCAt s (tendsto_snd.eventually s)
  have w := f.upgrade (m := (N+2:ℕ)) at_least_one infinite (tendsto_snd.eventually ca)
    (fun _ _ => tendsto_snd.eventually cg)
  have along : Tendsto (fun y => ((), y)) (𝓝 (tx 0 p)) (l ×ˢ 𝓝 (tx 0 p)) :=
    tendsto_top.prodMk tendsto_id
  have near := along.eventually f.eventually_foot
  refine ⟨A ∘ localFoot g 0 A, ?_, (near.and (along.eventually w)).mono fun _ h =>
    ⟨h.2.2, h.1.optical.1, h.1.optical.2⟩⟩
  have t : Tendsto (tx 0) (𝓝 p) (𝓝 (tx 0 p)) :=
    (continuous_const.tx continuous_id).continuousAt
  filter_upwards [t.eventually near] with y hy
  rw [Function.comp_apply, Function.comp_apply, hy.trace (tx_zero ..), sp_tx]

private lemma grad_neg {n : ℕ} (u : V n → ℝ) (y : V n) : grad (-u) y = -grad u y :=
  funext fun _ => pd_neg

section
variable [Eikonal.API] [Lor.PathTheory] (r : B.Ready g) (b : B.Beam g φ q γ) (z : φ q = 0)
include r b z

lemma Beam.contra
    (cg : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ (N+3:ℕ) g y)
    (cd : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ (N+3:ℕ) φ y) :
    ∃ w, ContDiff ℝ (N+2:ℕ) w ∧
      (∀ y ∈ B.Past g q, w y = 0 ↔ y = γ 0) ∧
      w ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] φ ∘ tx 0 ∧
      ∀ᶠ y in 𝓝 (γ 0), Wav (g y) (-grad w y) := by
  have s := b.front.sol _ (b.mem b.left)
  have n : grad (-(φ ∘ tx 0)) (sp (γ 0)) ≠ 0 := by
    have e : grad (φ ∘ tx 0) (sp (γ 0)) = sp (grad φ (γ 0)) := by
      have d : DifferentiableAt ℝ φ (tx 0 (sp (γ 0))) := by
        rw [b.start]
        exact s.cd.differentiableAt (by decide)
      funext i
      have h := pd_tx_right d i
      rw [b.start] at h
      exact h
    rw [grad_neg, e, neg_ne_zero]
    exact (wave s).sp_ne (slice s)
  obtain ⟨u, t, H⟩ := launch_regular n ((b.tx_start.eventually cd).mono fun _ h =>
    (h.comp _ (contDiffAt_const.tx contDiffAt_id)).neg)
    (by rwa [b.start]) (by rw [b.start]; exact s.regular.sliced_near)
  rw [b.start] at H
  have tr : (-u) ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] φ ∘ tx 0 := by
    filter_upwards [t] with y e
    exact (congrArg Neg.neg e).trans (neg_neg _)
  have h := H.self_of_nhds.2
  have neg : grad (-u) (γ 0) 0 ≤ 0 := by
    have pos := (slice s).good.mono_dot_pos (h.mono (slice s)) h.ne
      (r.angles_K (b.mem b.left)).time
    rw [tx_single_zero, dotProduct_single_one] at pos
    rw [grad_neg, Pi.neg_apply, neg_nonpos]; exact pos.le
  obtain ⟨w, c, e, k⟩ := b.fill_bottom (ψ := -u) r z (H.mono fun _ h => h.1.neg) tr neg
  refine ⟨w, c, k, (e.comp_tendsto b.tx_start).trans tr, ?_⟩
  filter_upwards [e.eventuallyEq_nhds, H] with y ey hy
  rw [grad_congr ey, grad_neg, neg_neg]
  exact hy.2

lemma Beam.hold (cd : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ (N+2:ℕ) φ y) :
    ∃ w, ContDiff ℝ (N+2:ℕ) w ∧
      (∀ y ∈ B.Past g q, w y = 0 ↔ y = γ 0) ∧
      w ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] φ ∘ tx 0 ∧
      ∀ᶠ y in 𝓝 (γ 0), grad w y 0 = 0 := by
  let A := φ ∘ tx 0
  have ca : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ (N+2:ℕ) A (sp y) :=
    ((b.tx_start.comp continuous_sp.continuousAt).eventually cd).mono fun y h =>
      h.comp (f := tx 0) (sp y) (contDiffAt_const.tx contDiffAt_id)
  have tr : (A ∘ sp) ∘ tx 0 =ᶠ[𝓝 (sp (γ 0))] φ ∘ tx 0 :=
    .of_forall fun _ => congrArg A (sp_tx ..)
  have zero : ∀ᶠ y in 𝓝 (γ 0), grad (A ∘ sp) y 0 = 0 := by
    filter_upwards [ca] with y cy
    rw [grad, pd_comp (cy.differentiableAt (by simp)) (differentiable_sp _),
      pd_sp, sp_single_zero, map_zero]
  obtain ⟨w, c, e, k⟩ := b.fill_bottom r z
    (ca.mono fun y h => h.comp y contDiff_sp.contDiffAt) tr zero.self_of_nhds.le
  refine ⟨w, c, k, (e.comp_tendsto b.tx_start).trans tr, ?_⟩
  filter_upwards [e.eventuallyEq_nhds, zero] with y ey hy
  rwa [grad_congr ey]

end

/-- Local phase reflection task. -/
def EchoWorks : Prop :=
  ∀ {N : ℕ} {g : Met} {φ : V 4 → ℝ} {q : V 4} {e : ℝ},
    depth q = 0 → Solution g φ q →
    grad depth q ⬝ᵥ direction g φ q < 0 →
    (∀ᶠ y in 𝓝 q, Angles e g y ∧ ContDiffAt ℝ (N+3:ℕ) g y ∧ ContDiffAt ℝ (N+3:ℕ) φ y) →
    ∃ ψ, 0 < grad depth q ⬝ᵥ direction g ψ q ∧
      ∀ᶠ y in 𝓝 q, ContDiffAt ℝ (N+2:ℕ) ψ y ∧ Wav (g y) (grad ψ y) ∧
        (depth y = 0 → ψ y = φ y ∧
          ∃ c : ℝ, c < 0 ∧ grad ψ y = grad φ y + c • grad depth y)

private lemma dir_scale {h : Met} {v : V 4 → ℝ}
    (e : ∃ c : ℝ, 0 < c ∧ h q = c • g q) (eq : v =ᶠ[𝓝 q] φ) :
    direction h v q = direction g φ q := by
  obtain ⟨c, pos, hc⟩ := e
  rw [direction, direction, hc, grad_congr eq, mat_inv_real_smul, Matrix.smul_mulVec]
  rw [Pi.smul_apply, smul_eq_mul, mul_inv_rev, inv_inv, smul_smul, mul_assoc,
    mul_inv_cancel₀ pos.ne', mul_one]

private lemma wav_scale {m n : Mat 4 4} {k : V 4}
    (e : ∃ c : ℝ, 0 < c ∧ n = c • m) (w : Wav m k) : Wav n k := by
  obtain ⟨c, pos, rfl⟩ := e
  exact w.scale pos

lemma phases_of_echo [Eikonal.API] [Lor.PathTheory] (echo : EchoWorks) : PhaseAPI where
  emit N {B g h} s a {f y} hf hq pos gap reg {_} u := by
    have r := s.ready a.three.toFits
    obtain ⟨W, o, n, hs⟩ := seeds (N := N+1) s a.three hf hq gap
      (fun p hp => (reg p hp).mono fun _ e => e.1.of_le (cast_le (by omega))) u
    refine ⟨W, o, n, fun ξ hξ => ?_⟩
    obtain ⟨φ, γ, b, xu, pre, z, k, cd⟩ := hs ξ hξ
    obtain ⟨d, dc, de, dk⟩ := b.fill_direct r z cd
    obtain ⟨c, cc, ck, ce, cw⟩ := b.contra (N := N) r z
      ((reg _ (b.past b.left)).mono fun _ e => e.1.of_le (cast_le (by omega))) (cd _ b.left)
    obtain ⟨l, lc, lk, le, lw⟩ := b.hold r z (cd _ b.left)
    have cq := cd _ b.right
    have dq := de _ b.right
    rw [b.here] at cq dq
    have wall := hf.on_wall.self_of_nhds
    have rq := reg _ (Lor.Causal.refl hq)
    have band := open_band.eventually_mem (r.K_band hq)
    have out := b.front.out _ hq
    obtain ⟨ψ, angle, E⟩ := echo (N := N) wall (b.front.sol _ hq) out
      ((band.and (rq.and cq)).mono fun _ t => ⟨r.angles_band _ t.1, t.2.1.1.of_le (cast_le (by omega)),
         t.2.2⟩)
    have face := E.mono fun _ t hy => (t.2.2 hy).1
    obtain ⟨e, ec, ee, ek⟩ := b.fill_echo r z wall (E.mono fun _ t => t.1) face
      (E.self_of_nhds.2.2 wall).2
    have tr := (de _ b.left).comp_tendsto b.tx_start
    have dr {t : ℝ} (ht : t ∈ Icc 0 (f y 0)) :=
      dir_scale (reg _ (b.past ht)).self_of_nhds.2 (de _ ht)
    refine ⟨_, xu, pre, ⟨d, c, l, e, γ⟩, ?_, (grad_congr (dq.comp_tendsto
      hf.smooth.continuousAt)).trans k⟩
    exact {
      positive := pos
      depth_zero := wall
      start := b.start.symm
      finish := b.here
      time := fun _ => b.time
      inside := fun _ => b.depth_pos
      mem := fun _ => b.past
      deriv := fun _ ht => (b.der ht).congr_deriv (dr ht).symm
      direct := dc.of_le (cast_le (by omega))
      contra := cc.of_le (cast_le (by omega))
      hold := lc.of_le (cast_le (by omega))
      echo := ec.of_le (cast_le (by omega))
      direct_core := dk
      contra_core := by rw [b.start]; exact ck
      hold_core := by rw [b.start]; exact lk
      echo_core := ek
      contra_eq := ce.trans tr.symm
      hold_eq := le.trans tr.symm
      echo_eq := eventually_nhdsWithin_iff.mpr
        ((ee.and (dq.and face)).mono fun _ h z =>
          h.1.trans ((h.2.2 z).trans h.2.1.symm))
      direct_wave := fun t ht =>
        (((reg _ (b.past ht)).and (de _ ht).eventuallyEq_nhds).and
          (b.front.sol _ (b.mem ht)).optical_near).mono fun _ t =>
            wav_scale t.1.1.2 ((grad_congr t.1.2).symm ▸ ⟨t.2.1, t.2.2⟩)
      contra_wave := by
        rw [b.start]
        exact (cw.and (reg _ (b.past b.left))).mono fun _ t => wav_scale t.2.2 t.1
      hold_still := by rw [b.start]; exact lw
      echo_wave :=
        ((rq.and E).and ee.eventuallyEq_nhds).mono fun _ t =>
          wav_scale t.1.1.2 ((grad_congr t.2).symm ▸ t.1.2.2.1)
      direct_angle := by
        change _ ⬝ᵥ direction h d _ < _
        rwa [dir_scale rq.self_of_nhds.2 dq]
      echo_angle := by
        change _ < _ ⬝ᵥ direction h e _
        rwa [dir_scale rq.self_of_nhds.2 ee]
      reflected := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [ee.eventuallyEq_nhds, dq.eventuallyEq_nhds, E] with p ep dp hp w
        obtain ⟨a, neg, eq⟩ := (hp.2.2 w).2
        refine ⟨a, neg.ne, ?_⟩
        change grad e p = grad d p + _
        rwa [grad_congr ep, grad_congr dp]
    }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box
