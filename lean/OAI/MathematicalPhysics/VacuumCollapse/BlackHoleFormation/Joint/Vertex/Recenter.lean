module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Tube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Recentering in tiny frames
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Lor
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {c : Cell} {w : Window} {p : X} {l : Filter ℕ}
  {b : ℕ → Frame} {m : Field} {P : X → X} {U W : Set X}
variable [GeoAPI] [GeoConvergenceAPI]

lemma Gallery.returning (s : Gallery c l w p W) {ι : Type} {L : Filter ι} {n : ι → ℕ} {x y : ι → X}
    (hn : Tendsto n L l) (hx : Tendsto (fun j => x j - w.shift (n j)) L (𝓝 p))
    (hy : Tendsto (fun j => y j - w.shift (n j)) L (𝓝 p)) :
    ∀ᶠ j in L, c.device.exp (x j) (c.device.log (x j) (y j)) = y j := by
  filter_upwards [(hn.prodMk (hx.prodMk_nhds hy)).eventually s.short] with j h
  simpa only [add_sub_cancel] using h.1

lemma Track.returning (s : Gallery c l w p W) (t : Track c l w p b)
    {ι : Type} {L : Filter ι} {n : ι → ℕ} {x : ι → X} (hn : Tendsto n L l)
    (hx : Tendsto (fun j => x j - w.shift (n j)) L (𝓝 p)) :
    ∀ᶠ j in L, (b (n j)).emit c.device ((b (n j)).read c.device (x j)) = x j := by
  filter_upwards [s.returning hn (t.center.comp hn) hx, hn.eventually t.valid] with j h v
  rwa [Frame.emit, Frame.read, mulVec_mulVec, mul_nonsing_inv _ v.det.isUnit, one_mulVec]

namespace Tube

variable {ι : Type} {L : Filter ι} {n : ι → ℕ} {r : ι → ℝ} {x y : ι → X} {u : X}

omit [GeoAPI] [GeoConvergenceAPI] in
lemma also (hr : Tendsto r L (𝓝 0)) (nz : ∀ᶠ i in L, r i ≠ 0)
    (h : Tendsto (fun i => (r i)⁻¹ • x i) L (𝓝 u)) :
    Tendsto x L (𝓝 0) := by
  have h := hr.smul h
  rw [zero_smul] at h
  exact h.congr' (nz.mono fun _ hi => smul_inv_smul₀ hi _)

abbrev D (c : Cell) (b : Frame) (x : X) : Matrix4 :=
  jacmat (b.emit c.device) (b.read c.device x)

omit [GeoAPI] [GeoConvergenceAPI] in
lemma D_det (t : Tube c l w p b m P U) (hn : Tendsto n L l)
    (hx : Tendsto (fun j => (b (n j)).read c.device (x j)) L (𝓝 0)) :
    ∀ᶠ j in L, (D c (b (n j)) (x j)).det ≠ 0 := by
  filter_upwards [hn.eventually t.iso, hx.eventually (t.reg.isOpen.eventually_mem t.mem)]
    with j h v using h.det _ v

lemma recent (s : Gallery c l w p W) (t : Tube c l w p b m P U)
    (hn : Tendsto n L l)
    (hr : Tendsto r L (𝓝 0)) (nz : ∀ᶠ i in L, r i ≠ 0)
    (hx : Tendsto (fun j => x j - w.shift (n j)) L (𝓝 p))
    (hy : Tendsto (fun j => y j - w.shift (n j)) L (𝓝 p))
    (hu : Tendsto (fun j => (r j)⁻¹ • (b (n j)).read c.device (x j)) L (𝓝 u)) (v : X) :
    Tendsto (fun j => (r j)⁻¹ • (b (n j)).read c.device (y j)) L (𝓝 v) ↔
      Tendsto (fun j => (r j)⁻¹ • ((D c (b (n j)) (x j))⁻¹ *ᵥ c.device.log (x j) (y j)))
        L (𝓝 (v - u)) := by
  have X0 := also hr nz hu
  have d := t.D_det hn X0
  have Xc := t.returning s hn hx
  constructor
  · intro hv
    have Y0 := also hr nz hv
    apply (t.log_slope t.mem hn X0 Y0 (c := fun j => (r j)⁻¹)
      (by simpa only [smul_sub] using hv.sub hu)).congr'
    filter_upwards [t.log_map s hn X0 Y0, d, Xc, t.returning s hn hy] with j h d X Y
    dsimp at h
    rw [X,Y] at h
    rw [h, D, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
  · intro hv
    have Z := also hr nz hv
    have k := (t.exp_slope t.mem hn X0 Z hv).add hu
    rw [sub_add_cancel] at k
    apply k.congr'
    filter_upwards [d, Xc, hn.eventually (t.exp_map s.ok),
      (hn.prodMk (X0.prodMk_nhds Z)).eventually (t.lives t.mem),
      s.returning hn hx hy, hn.eventually t.left] with j d X T H S l
    have g := T _ _ H
    rw [X, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, S] at g
    rw [smul_sub, sub_add_cancel]
    exact congrArg _ ((l H.pos_mem).symm.trans (congrArg _ g))

end Tube

omit [GeoAPI] [GeoConvergenceAPI] in
public lemma Cell.pull_smul (c : Cell) (x : X) {r : ℝ} (h : 0 < r) (A : Matrix4) :
    (c.lor.cone x).pull (r • A) = ((c.lor.cone x).pull A).scale (r ^ 2) := by
  refine Cone.ext (SmoothBranching.pull_smul _ _ _) (funext fun v => propext ?_)
  change (Cone.ofSlice (c.g x)).time ((r • A) *ᵥ v) ↔ (Cone.ofSlice (c.g x)).time (A *ᵥ v)
  rw [smul_mulVec, Cone.ofSlice_time, bil_smul_smul, Cone.ofSlice_time, Pi.smul_apply, smul_eq_mul,
    mul_pos_iff_of_pos_left h, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (pow_pos h 2), neg_pos]

section
omit [GeoAPI] [GeoConvergenceAPI]

def amp (b : Frame) : Frame := ⟨b.p, ‖b.A‖⁻¹ • b.A, ‖b.A‖⁻¹ * b.len⟩

lemma norm_pos {b : Frame} (h : b.Valid c) : 0 < ‖b.A‖ :=
  norm_pos_iff.mpr fun z => h.det (by rw [z, det_zero])

lemma amplify {b : Frame} (h : b.Valid c) : (amp b).Valid c := by
  have p := inv_pos.mpr (norm_pos h)
  refine ⟨mul_pos p h.positive, ?_, ?_, ?_⟩ <;> dsimp [amp]
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ p.ne') h.det
  · rw [c.pull_smul _ p, h.cone, Cone.scale_scale, mul_pow]
  · rw [norm_smul, Real.norm_of_nonneg p.le, inv_mul_cancel₀ (norm_pos h).ne']
lemma Track.amplify (t : Track c l w p b) :
    Track c l w p (amp ∘ b) :=
  ⟨t.valid.mono fun _ h => Vertex.amplify h, t.center⟩

lemma undo {b : Frame} (h : b.Valid c) (x : X) :
    ‖b.A‖⁻¹ • (amp b).read c.device x = b.read c.device x := by
  simp only [Frame.read, amp, Coord.inv_smul, smul_mulVec, inv_inv]
  exact inv_smul_smul₀ (norm_pos h).ne' _

end

variable {u : Ultrafilter ℕ}

lemma Track.first (s : Gallery c u w p W) (t : Track c u w p b)
    (a : Tendsto (fun i => (b i).A) u (𝓝 0)) (x : X) :
    Tendsto
      (fun z => let b := b z.1; ‖b.A‖⁻¹ • (b.emit c.device z.2 - b.p - b.A *ᵥ z.2))
      (u ×ˢ 𝓝 x) (𝓝 0) := by
  obtain ⟨A, h⟩ := t.amplify.limit
  have Y := (a.comp tendsto_fst).matrix_mulVec (tendsto_snd (g := 𝓝 x))
  rw [zero_mulVec] at Y
  have V := (h.comp tendsto_fst).matrix_mulVec (tendsto_snd (g := 𝓝 x))
  simp only [Function.comp_apply, amp, smul_mulVec] at V
  have Xc := t.center.comp (tendsto_fst (g := 𝓝 x))
  have E := (s.exp_slope s.base tendsto_fst Xc Y V).sub V
  rw [sub_self] at E
  apply E.congr'
  filter_upwards [(tendsto_fst.prodMk (Xc.prodMk_nhds Y)).eventually s.transport] with z ez
  dsimp at ez ⊢
  rw [add_sub_cancel] at ez
  rw [Frame.emit, ez, add_comm, sub_sub_eq_add_sub, ← smul_sub]

public lemma Tube.small [NormalAPI] (s : Gallery c u w p W) (t : Tube c u w p b m P U)
    (H : X → X) (a : Tendsto (fun i => (b i).A) u (𝓝 0)) :
    Patch.Small c.device u w p ⟨b,H,m,P⟩ := by
  refine ⟨.of_forall fun x => congrFun (t.dead a) x, ?_, t.first s a, ?_⟩
  · filter_upwards [(tendsto_fst.prodMk ((t.center.comp tendsto_fst).prodMk_nhds
      tendsto_snd)).eventually s.short] with z h
    simpa using h.1
  obtain ⟨_, _, _, N⟩ := Tube.get s t.amplify
  intro x v hx hv
  let r i := ‖(b i).A‖
  let f := amp ∘ b
  have nz : ∀ᶠ i in u, r i ≠ 0 := t.valid.mono fun _ h => (norm_pos h).ne'
  have tr : Tendsto r u (𝓝 0) := by simpa using a.norm
  have hx' : Tendsto (fun i => (r i)⁻¹ • (f i).read c.device (x i)) u (𝓝 v) :=
    hv.congr' (t.valid.mono fun _ h => (undo h _).symm)
  refine ⟨fun i => r i • D c (f i) (x i), ?_, ?_⟩
  · filter_upwards [nz, N.D_det tendsto_id (also tr nz hx')] with i ri di
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ ri) di
  intro ι L n y hn hy v'
  have K := N.recent s hn (tr.comp hn) (hn.eventually nz)
    (x := x ∘ n) (hx.comp hn) hy (hx'.comp hn) v'
  simp only [Coord.inv_smul, smul_mulVec]
  exact Iff.trans (tendsto_congr' ((hn.eventually t.valid).mono fun _ h => (undo h _).symm)) K

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
