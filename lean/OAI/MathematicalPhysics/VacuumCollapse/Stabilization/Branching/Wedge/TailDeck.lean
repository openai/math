module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.StabPlayTailStationProof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailPolarProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.Global.Interface
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.TailDeck

open scoped Names

open_stabilization_methods

/-!
# Lane optics: polarization and the red match

For the physical WKB operator and the tail run we work interchangeably
in Eulerian and label coordinates. Once the basic run estimates are in
place, we verify the hypotheses for the abstract propagation theorem
given a red match. We also construct the oscillation-side data for the match
from the comparison to a red state (red dynamics later in this file).
Crucially, we match the polarization data not after a
time of flight from a finite slice, but in the past limit.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
section
open SmoothBranching SmoothBranching.Wedge
open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Studio _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast
sb_fix_matrix
open Function (uncurry)

local notation "Z" => V 4
variable {θ : Turf} {n : ℕ}

section
variable (a : TailDeck θ n)
def fld : Reduced.Polar.Field where
  u := a.u
  φ := a.phase
  param := a.param

def q (σ) := a.fld.Q σ ∘ a.χ σ
def s (σ) := a.fld.S σ ∘ a.χ σ
def c (σ) := a.fld.scalar σ ∘ a.χ σ

structure Drives (M : Mold) (w δ : ℝ) : Prop extends a.Patch M w δ where
  run : a.run.Good (a.tray w δ)
end

/-- Overlap data at fixed points. -/
structure Hinge (a : TailDeck θ n) (y x : Z) : Prop extends a.Chart y x where
  raw : ContDiffAt ℝ ∞ (uncurry a.run.phase) (0,y)
  rawL : ContDiffAt ℝ ∞ (uncurry a.run.L) (0,y)

variable {a : TailDeck θ n} {M : Mold} {w δ : ℝ} {y x : Z}

namespace Hinge

variable (u : a.Hinge y x)
include u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℝ → Z → E}

lemma pull_cd (c : ContDiffAt ℝ ∞ (uncurry F) (0,y)) :
    ContDiffAt ℝ ∞ (uncurry fun σ => F σ ∘ a.ζ σ) (0,x) := by
  rw [← u.preimage] at c
  exact go (contDiffAt_fst.prodMk u.ζ_cd) c

lemma send_cd (c : ContDiffAt ℝ ∞ (uncurry F) (0,x)) :
    ContDiffAt ℝ ∞ (uncurry fun σ => F σ ∘ a.χ σ) (0,y) := by
  rw [← u.image] at c
  exact go (contDiffAt_fst.prodMk u.χ_cd) c

lemma phase_cd : ContDiffAt ℝ ∞ (uncurry a.phase) (0,x) := u.pull_cd u.raw
lemma L_cd : ContDiffAt ℝ ∞ (uncurry a.L) (0,x) := u.pull_cd u.rawL

lemma ζ_move : DifferentiableAt ℝ (fun σ => a.ζ σ x) 0 :=
  (u.ζ_cd.comp₂ contDiffAt_id contDiffAt_const).differentiableAt (by decide)
lemma χ_move : DifferentiableAt ℝ (fun σ => a.χ σ y) 0 :=
  (u.χ_cd.comp₂ contDiffAt_id contDiffAt_const).differentiableAt (by decide)

lemma pull_teq (p : Pact y F G) :
    Teq (fun σ => F σ (a.ζ σ x)) (fun σ => G σ (a.ζ σ x)) := by
  rw [← u.preimage] at p
  exact Pact.trail p u.ζ_move

lemma send : Tendsto (fun σ => (σ,a.χ σ y)) (𝓝 0) (𝓝 (0,x)) := by
  rw [← u.image]; exact tendsto_id.prodMk_nhds u.χ_move.continuousAt

lemma pull : Tendsto (fun σ => (σ,a.ζ σ x)) (𝓝 0) (𝓝 (0,y)) := by
  rw [← u.preimage]; exact tendsto_id.prodMk_nhds u.ζ_move.continuousAt

lemma right : ∀ᶠ σ in 𝓝 0, a.χ σ (a.ζ σ x) = x :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually u.right_inv

end Hinge

/-- Pointwise rechart for a smooth label phase. -/
structure Swivel (a : TailDeck θ n) (σ : ℝ) (y x : Z) : Prop where
  re : Rechart (a.ζ σ) x y (a.d y) (a.euler σ x) (a.run.l σ y)
  phase : ContDiffAt ℝ 2 (a.run.phase σ) y

namespace Swivel

variable {σ : ℝ} (v : a.Swivel σ y x)
include v

lemma rate : a.fld.rate σ x = a.run.rate σ y :=
  (v.re.rate v.phase).symm

lemma velocity : a.run.vel σ y = fderiv ℝ (a.ζ σ) x (a.fld.velocity σ x) :=
  v.re.vel v.phase

lemma dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Z → E}
    (df : DifferentiableAt ℝ (F σ) y) :
    a.run.dir F σ y = fderiv ℝ (F σ ∘ a.ζ σ) x (a.fld.velocity σ x) := by
  rw [TailRun.dir,v.velocity,fderiv_comp _ (by rwa [v.re.eq]) v.re.diff,v.re.eq]
  rfl

end Swivel

namespace Hinge

variable (u : a.Hinge y x)
include u

omit u in
lemma cds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Z → E}
    (c : ContDiffAt ℝ ∞ (uncurry F) (0,y)) :
    ∀ᶠ z in 𝓝 (0,y), ContDiffAt ℝ 2 (F z.1) z.2 := by
  filter_upwards [(c.of_le (show 2 ≤ _ by decide)).eventually (by decide)] with z cz
  have h := go ((contDiffAt_const (c := z.1)).prodMk (contDiffAt_id (x := z.2))) cz
  exact h

lemma send_swivel : ∀ᶠ σ in 𝓝 0, a.Swivel σ y (a.χ σ y) := by
  have t : Tendsto (fun σ => (σ,y)) (𝓝 0) (𝓝 ((0:ℝ),y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually u.rechart_left,t.eventually (cds u.raw)] with _ r c using ⟨r,c⟩

lemma pull_swivel : ∀ᶠ σ in 𝓝 0, a.Swivel σ (a.ζ σ x) x := by
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually u.rechart_right,
    u.pull.eventually (cds u.raw)] with _ r c using ⟨r,c⟩

lemma send_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ → Z → E}
    (c : ContDiffAt ℝ ∞ (uncurry F) (0,x)) :
    ∀ᶠ σ in 𝓝 0, fderiv ℝ (F σ) (a.χ σ y) (a.fld.velocity σ (a.χ σ y)) =
      a.run.dir (fun t => F t ∘ a.χ t) σ y := by
  filter_upwards [u.send_swivel,
    u.send.eventually (eventually_eventually_nhds.mpr u.right_inv),
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (cds (u.send_cd c))]
    with σ v e cd
  have q : F σ =ᶠ[𝓝 (a.χ σ y)] (F σ ∘ a.χ σ) ∘ a.ζ σ :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e).mono
      fun _ h => congrArg (F σ) h.symm
  rw [v.dir (cd.differentiableAt (by decide)), ← q.fderiv_eq]

lemma polarized [Reduced.RateAPI] (h : a.fld.Fine x) :
    TPolar (fun σ => a.q σ y) (fun σ => a.s σ y)
      (fun σ => a.run.dir a.q σ y) (fun σ => a.run.dir a.s σ y)
      (fun σ => a.run.rate σ y) (fun σ => a.c σ y) :=
  (h.polarity u.χ_move u.image).congr_dir (u.send_dir h.cd_Q) (u.send_dir h.cd_S)
    (u.send_swivel.mono fun _ v => v.rate)

end Hinge

/-! ### With basic run estimates: reducing to a match -/

namespace Drives

variable [RetAPI] (d : a.Drives M w δ)
include d

lemma hinge (hy : y ∈ a.tray w δ) :
    a.Hinge y (a.f.map a.i y) :=
  ⟨d.chart (d.pass hy), (d.run.jet_phase (ev_const.mpr hy)).smooth_here,
    (d.run.jet_L (ev_const.mpr hy)).smooth_here⟩

lemma trail
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ℝ → Z → E}
    (hy : y ∈ a.tray w δ) (c : ContDiffAt ℝ ∞ (uncurry F) (0,y))
    (c' : ContDiffAt ℝ ∞ (uncurry G) (0,y))
    (e : ∀ z ∈ a.tray w δ, Teq (fun σ => F σ z) (fun σ => G σ z)) :
    Teq (fun σ => F σ (a.ζ σ (a.f.map a.i y))) (fun σ => G σ (a.ζ σ (a.f.map a.i y))) :=
  (d.hinge hy).pull_teq ⟨c,c', Eventually.mono (d.past.isOpen.mem_nhds hy) e⟩

lemma eik (hy : y ∈ a.tray w δ) :
    Teq (fun σ => symb (a.euler σ (a.f.map a.i y)).a (a.k σ (a.f.map a.i y))) 0 := by
  let F (σ) (z : Z) := symb (a.run.l σ z).a (a.run.ξ σ z).1
  have ck := (Pact.refl (d.hinge hy).raw).jCov.left.fst
  have cd : ContDiffAt ℝ ∞ (uncurry F) (0,y) := by
    simp only [F,Patch.symb_eq]
    exact (d.nice (ev_const.mpr hy)).coeff.smooth_here.fst.bil ck ck

  have t := d.trail (G := fun _ _ => 0) hy cd contDiffAt_const (fun _ => d.run.phase_eik)
  let x := a.f.map a.i y
  have q := (Teq.const (a.d x)⁻¹).mul t
  simp only [mul_zero] at q
  refine q.congr_left ?_
  filter_upwards [(d.hinge hy).pull_swivel] with σ v
  have e : F σ (a.ζ σ x) = a.d x * symb (a.euler σ x).a (a.k σ x) :=
    v.re.symbol v.phase
  rw [e,inv_mul_cancel_left₀ (a.d_pos _).ne']

lemma fine (hy : y ∈ a.tray w δ) : a.fld.Fine (a.f.map a.i y) := by
  have u := d.hinge hy
  let x := a.f.map a.i y
  refine ⟨u.u_cd,u.phase_cd,u.param_cd,?_,?_,?_⟩
  · change Reduced.Good (a.u 0 x)
    rw [u_zero]; exact d.mix.good (d.inside u.on_)
  · change a.k 0 x ≠ 0
    intro e
    apply d.run.tc_ne hy
    have hit : ContDiffAt ℝ 2 (a.run.phase 0) y := (Hinge.cds u.raw).self_of_nhds
    have t : a.run.tc 0 y = a.d y * (a.euler 0 x).tc (a.k 0 x) := u.rechart.tc hit
    simp [t,e,LC.tc,LC.vec]
  · have p : Tendsto (a.ζ 0) (𝓝 x) (𝓝 y) := by
      rw [← u.preimage]
      exact u.rechart.diff.continuousAt
    filter_upwards [p.eventually (d.past.isOpen.mem_nhds hy),
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually u.right_inv] with z hz e

    have t := d.eik hz
    have eq : a.f.map a.i (a.ζ 0 z) = z := by rw [← d.χ0]; exact e
    rw [eq] at t
    simp_rw [Patch.symb_eq] at t
    exact t

lemma q_cd (hy : y ∈ a.tray w δ) : ContDiffAt ℝ ∞ (uncurry a.q) (0,y) :=
  (d.hinge hy).send_cd (d.fine hy).cd_Q

lemma s_cd (hy : y ∈ a.tray w δ) : ContDiffAt ℝ ∞ (uncurry a.s) (0,y) :=
  (d.hinge hy).send_cd (d.fine hy).cd_S

lemma gram_cd (hy : y ∈ a.tray w δ) :
    ContDiffAt ℝ ∞ (uncurry (a.run.gram a.s)) (0,y) := by
  have l := (d.hinge hy).rawL
  exact (l.matrix_transpose.matrix_mul (d.s_cd hy)).matrix_mul l

lemma transport (hy : y ∈ a.tray w δ) :
    let x := a.f.map a.i y
    Teq (fun σ => fderiv ℝ (a.L σ) x (a.fld.velocity σ x))
      (fun σ => a.fld.rate σ x * a.L σ x) := by
  intro x
  have u := d.hinge hy
  have h := ev_const.mpr hy
  have c : ContDiffAt ℝ ∞ (uncurry (a.run.dir a.run.L)) (0,y) :=
    (Pact.refl u.rawL).fderiv.left.clm_apply (d.run.jet_vel h).smooth_here
  have r : ContDiffAt ℝ ∞ (uncurry fun σ z => a.run.rate σ z * a.run.L σ z) (0,y) :=
    (d.run.jet_rate h).smooth_here.matrix_mul u.rawL
  have t := d.trail hy c r (fun _ => d.run.L_eq)
  refine (t.congr_right ?_).congr_left ?_
  · filter_upwards [u.pull_swivel] with σ v
    rw [v.rate]; rfl
  · filter_upwards [u.pull_swivel,u.pull.eventually (Hinge.cds u.rawL)] with σ v cd
    exact (v.dir (cd.differentiableAt (by decide))).symm

variable (p : a.run.Polarity a.q a.s a.c (a.tray w δ))
include p

lemma lor (hy : y ∈ a.tray w δ) :
    Teq (fun σ => a.fld.Q σ (a.f.map a.i y) * a.L σ (a.f.map a.i y)) 0 := by
  have u := d.hinge hy
  have c : ContDiffAt ℝ ∞ (uncurry fun σ z => a.q σ z * a.run.L σ z) (0,y) :=
    (d.q_cd hy).matrix_mul u.rawL
  refine (d.trail hy (G := fun _ _ => 0) c contDiffAt_const (fun _ => p.lor d.run)).congr_left ?_
  filter_upwards [u.right] with σ e
  rw [q,Function.comp_apply,e]; rfl

lemma point (hy : y ∈ a.tray w δ) : a.Point y (a.f.map a.i y) := by
  let x := a.f.map a.i y
  have f := d.fine hy
  have u := d.hinge hy
  have l := d.lor p hy
  have eq : ∀ᶠ σ in 𝓝 0, a.run.gram a.s σ (a.ζ σ x) = a.gram σ x := by
    filter_upwards [u.right] with σ e
    rw [TailRun.gram, s, Function.comp_apply, e]
    rfl
  refine ⟨u.toChart,u.phase_cd,f.cd_k,u.L_cd,f.good,f.ne,f.tc_ne,d.eik hy,
    d.transport hy,l,?_,?_,?_⟩
  · have a0 := f.u.comp₂ contDiffAt_id contDiffAt_const
    have k0 := f.cd_k.comp₂ contDiffAt_id contDiffAt_const
    have c := Reduced.sC_cd a0 k0 f.good
    have t := (Teq.refl (c.differentiableAt (by decide))).mmul l

    simp only [Pi.zero_apply, Matrix.mul_zero] at t
    refine t.congr_left ?_
    filter_upwards [a0.continuousAt.eventually (Reduced.isOpen_good.mem_nhds f.good),
      k0.continuousAt.eventually_ne f.ne] with σ g n
    dsimp only [uncurry,id_eq] at g n ⊢
    rw [← Matrix.mul_assoc,Reduced.Polar.Field.Q,Reduced.sC_proj2 g n]
    rfl
  · have c : ContDiffAt ℝ ∞ (uncurry fun σ z =>
        a.run.gram a.s σ z 0 0 • (1 : Mat 2 2)) (0,y) :=
      (contDiffAt_matrix.1 (d.gram_cd hy) 0 0).smul contDiffAt_const
    have t := d.trail hy (d.gram_cd hy) c (fun _ => p.gram_scalar d.run)
    exact (t.congr_left (eq.mono fun _ e => e.symm)).congr_right
      (eq.mono fun _ e => by dsimp only; rw [e])
  · rw [← eq.self_of_nhds,u.preimage]
    exact p.intensity_pos d.run hy

end Drives

lemma Drives.works [RetAPI] [Reduced.RateAPI] (d : a.Drives M w δ)
    (m : ∀ y : Hy Z, Ev (y ∈ a.tray w δ) → Near atBot (y 0) →
      ∃ Q S : Hy (ℝ → Mat 10 10), a.run.RedMatch a.q a.s y Q S) :
    a.Works w δ := by
  have p : a.run.Polarity a.q a.s a.c (a.tray w δ) := by
    refine .of_match d.run (fun _ h => (d.q_cd h).of_le (by decide))
      (fun _ h => (d.s_cd h).of_le (by decide))
      (fun _ h => ((d.hinge h).send_cd (d.fine h).cd_scalar).differentiableAt (by decide))
      (fun _ h => (d.hinge h).polarized (d.fine h)) (fun y h t ht => m _ ?_ ht)
    exact (ht.ev (eventually_le_atBot (y 0))).mono fun e => d.past.past (by simpa) e
  exact ⟨d.parameters,d.χ0,d.ζ0,d.phase0,d.run,fun h e => e.symm ▸ d.point p h⟩

/-! ### Reading Lorenz projection from spatial momentum

For either sign of frequency, normalize to the forward branch. This
works to first order (one can rectify the metric before reading).
-/

section
open EAlg.Reduced

def bodyQ (z : Ten ℝ × V 3) :=
  proj2 z.1 (Bichar.wav (mat (body z.1)) z.2)

lemma bodyQ_cd {u : Ten ℝ} {p : V 3} (h : Good u) (n : p ≠ 0) :
    ContDiffAt ℝ ∞ bodyQ (u,p) := by
  have m : ContDiffAt ℝ ∞ (fun z : Ten ℝ × V 3 => mat (body z.1)) (u,p) :=
    go (body_cd contDiffAt_fst) mat.contDiff.contDiffAt
  refine proj2_cd contDiffAt_fst (go (m.prodMk contDiffAt_snd)
    (Bichar.cd_wav h.sliced n)) h ?_
  intro e; apply n
  simpa [Bichar.sp_wav] using congrArg sp e

lemma oriented {u : Ten ℝ} {k : Z} (h : Good u) (nu : Polar.symbol u k = 0)
    (v : (psym u *ᵥ k) 0 < 0) :
    Bichar.Wav (mat (body u)) k where
  null := (bil_psym_zero h).mp nu
  neg := by
    rw [psym,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul] at v
    exact neg_of_mul_neg_right v (inv_pos.mpr h.den_pos).le

lemma bodyQ_read {f : Polar.Field} {z : ℝ → Z} (h : f.Fine (z 0))
    (dz : DifferentiableAt ℝ z 0) {r : ℝ → ℝ} (dr : DifferentiableAt ℝ r 0) (ne : r 0 ≠ 0)
    (p : (psym (f.u 0 (z 0)) *ᵥ (r 0 • f.k 0 (z 0))) 0 < 0) :
    Teq (fun t => bodyQ (f.u t (z t), sp (r t • f.k t (z t)))) (fun t => f.Q t (z t)) := by
  obtain ⟨v,b,m⟩ := h.mend
  let k t := f.k t (z t)
  let u t := f.u t (z t)
  let l t := r t • k t
  let w t := v t (z t)
  have e : Teq u w := b.trail dz
  have s := differentiableAt_id.prodMk dz
  have dk : DifferentiableAt ℝ k 0 := (h.cd_k.differentiableAt (by decide)).comp (g := uncurry f.k) 0 s
  have dl : DifferentiableAt ℝ l 0 := dr.smul dk
  have g : Good (w 0) := e.eq ▸ (show Good (u 0) from h.good)
  have c : ContinuousAt (fun t => (psym (w t) *ᵥ l t) 0) 0 :=
    continuousAt_pi.mp (((psym_cd (n := 0) contDiffAt_id g).continuousAt.comp (f := w)
      e.right.continuousAt).matrix_mulVec dl.continuousAt) 0
  have wav : ∀ᶠ t in 𝓝 0, Good (w t) ∧ Bichar.Wav (mat (body (w t))) (l t) := by
    have neg : (psym (w 0) *ᵥ l 0) 0 < 0 := by rw [← e.eq]; exact p

    filter_upwards [s.continuousAt.eventually m, c.eventually (gt_mem_nhds neg),
      e.right.continuousAt.eventually (isOpen_good.mem_nhds g)] with t nt p gt
    refine ⟨gt, oriented gt ?_ p⟩
    change bil _ (r t • k t) (r t • k t) = 0
    rw [bil_smul_smul,show bil (psym (w t)) (k t) (k t) = 0 from nt, mul_zero]
  have b0 := wav.self_of_nhds.2.sp_ne g.sliced
  have dsp : DifferentiableAt ℝ (sp ∘ l) 0 := (spCLM 3).differentiableAt.comp 0 dl
  refine ((e.prodMk (.refl dsp)).comp
    ((bodyQ_cd h.good b0).differentiableAt (by decide))).trans ?_
  have cp : ContDiffAt ℝ ∞ (uncurry proj2) (u 0,k 0) :=
    proj2_cd contDiffAt_fst contDiffAt_snd h.good h.ne
  refine ((e.prodMk (.refl dk)).comp (cp.differentiableAt (by decide))).symm.congr_left ?_
  filter_upwards [wav,dr.continuousAt.eventually_ne ne] with t wt rt
  change bodyQ (w t, sp (l t)) = proj2 (w t) (k t)
  simp only [bodyQ]
  rw [← wt.2.eq wt.1.sliced]
  exact proj2_smul _ rt _

end

/-! ### Spatial readout in the zoom regime

Across slot variation, pull the eikonal gradient back to the comoving
chart on a lane. There we can safely use its longitudinal component for
normalization: this is nonzero uniformly, by page transversality.
Converting back to physical coordinates and multiplying by the
longitudinal length-scale then gives the red spatial momentum to high
accuracy, as angular contributions are multiplied by small aspect
ratios. All of this works in first-order families. Thus, given
high-accuracy agreement of states, we also have high-accuracy agreement
of projectors onto the Lorenz constraint error.
-/

namespace Echo

def wide (a : TailDeck θ n) (y : Z) (σ : ℝ) (i : Fin 3) :=
  pd i.succ a.B (a.A y) ⬝ᵥ (a.run.ξ σ y).1

/-- Angles dilate more slowly, so these ratios decay in the past. -/
def aspect (r : Frame.Rates) (t : ℝ) (j : Fin 2) :=
  r.d 0 t / r.dil t j.succ

def off (a : TailDeck θ n) (y : Z) :=
  sp (a.τ.rates.roll 0 (a.A y))

def readP (p : Frame.Slot θ.a × V 3 × V 3 × V 2) : V 3 :=
  let k := p.2.2.1
  ((p.1.DX p.2.1)ᵀ)⁻¹ *ᵥ tx 1 ((k 0)⁻¹ • (p.2.2.2 * sp k))

/-- Spatial momentum, normalized longitudinally. -/
def bow (a : TailDeck θ n) (y : Z) (σ : ℝ) :=
  readP (θ := θ)
    (a.τ.varFrame a.song σ (y 0), off a y, wide a y σ, aspect a.τ.rates (y 0))

lemma spatial {σ : ℝ} (ho : a.Overlap y (a.A y)) (ok : (a.τ.varFrame a.song σ (y 0)).OK)
    (d : DifferentiableAt ℝ (a.run.phase σ) y)
    (e : DifferentiableAt ℝ (a.phase σ) (a.χ σ y)) (ne : wide a y σ 0 ≠ 0) :
    sp ((a.d y / wide a y σ 0) • a.k σ (a.χ σ y)) = bow a y σ := by

  let b := a.τ.varFrame a.song σ (y 0)
  let D := b.DX (off a y)
  let p := sp (a.k σ (a.χ σ y))
  let r := a.τ.rates.dil (y 0)
  have eq (i : Fin 3) : wide a y σ i = r i * (Dᵀ *ᵥ p) i := by
    let v : V 3 := Pi.single i 1
    let s (t : ℝ) := sp (a.A y) + t • v
    let z t := tx (y 0) (s t)
    have zs : z 0 = a.A y := by
      rw [show z 0 = tx (a.A y 0) (s 0) from rfl]
      simp only [s,zero_smul,add_zero,tx_sp]
    have sd : HasDerivAt s v 0 := hasDerivAt_linearize ..
    have dz : HasDerivAt z (Pi.single i.succ 1) 0 := by
      have e : tx 0 v = Pi.single i.succ 1 := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [v,Pi.single_apply]
      rw [←e]
      exact (hasDerivAt_const 0 (y 0)).tx sd
    have dB := (ho.B_cd.differentiableAt (by decide)).hasFDerivAt
    have dl : HasDerivAt (a.run.phase σ ∘ (a.B ∘ z)) (wide a y σ i) 0 := by
      have m := d.hasFDerivAt.comp_hasDerivAt_of_eq _ (dB.comp_hasDerivAt_of_eq _ dz zs.symm)
        (by rw [Function.comp_apply,zs,ho.B_eq])
      rw [fderiv_apply_eq_sum_pd] at m
      exact m
    have same (t) : a.B (z t) = a.ζ σ (a.τ.playOut a.song σ (z t)) :=
      Overlap.B_out ok
    rw [show a.run.phase σ ∘ (a.B ∘ z) = a.phase σ ∘ (a.τ.playOut a.song σ ∘ z)
      from funext fun t => congrArg (a.run.phase σ) (same _)] at dl

    have dx : HasDerivAt (a.τ.playOut a.song σ ∘ z) (tx 0 (D *ᵥ (r * v))) 0 := by
      have cx : ContDiffAt ℝ 1 b.X (off a y) :=
        Frame.Slot.cd_X contDiffAt_const contDiffAt_id
      have oy : r * s 0 = off a y := by simp [off,sp_roll,s,r,A]
      have du := (cx.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _
        (sd.const_mul r) oy.symm
      have e (t) : a.τ.playOut a.song σ (z t) = tx (y 0) (b.X (r * s t)) := by
        simp [Take.playOut,z,Frame.Rates.roll,Frame.chart_tx,r,b]
      rw [show a.τ.playOut a.song σ ∘ z = _ from funext e]
      unfold D Frame.Slot.DX
      rw [jacmat_mulVec]
      exact (hasDerivAt_const 0 (y 0)).tx du
    have ed := dl.unique (e.hasFDerivAt.comp_hasDerivAt_of_eq _ dx
      (by rw [Function.comp_apply,zs,χ_eq]; rfl))
    rw [fderiv_apply_eq_sum_pd, Fin.sum_univ_succ,tx_zero,zero_smul,zero_add] at ed
    change wide a y σ i = (D *ᵥ (r * v)) ⬝ᵥ p at ed
    rw [ed,dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    simp [dotProduct,v,Pi.single_apply]
    ring

  have ip (i) : 0 < r i := a.τ.rates.dil_pos ..
  have q (i) : (Dᵀ *ᵥ p) i = wide a y σ i / r i := by
    rw [eq, mul_div_cancel_left₀ _ (ip i).ne']
  have r0 : r 0 = a.d y := by unfold TailDeck.d r Frame.Rates.d; rw [sub_zero]
  let s := a.d y / wide a y σ 0
  have pe : tx 1 ((wide a y σ 0)⁻¹ •
      (aspect a.τ.rates (y 0) * sp (wide a y σ))) = Dᵀ *ᵥ (s • p) := by
    rw [Matrix.mulVec_smul]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change 1 = s * _
      rw [q,r0]
      have := a.d_pos y
      unfold s; field_simp
    · change _ * ((a.d y / r j.succ) * wide a y σ j.succ) = s * _
      rw [q]; unfold s; ring
  have un : IsUnit Dᵀ.det := by rw [Matrix.det_transpose]; exact ok.unit_DX _
  rw [sp_smul,bow]
  simp only [readP]
  rw [pe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ un, Matrix.one_mulVec]

lemma readP_zero {b : Frame.Slot θ.a} (ok : b.OK) (k) :
    readP (θ := θ) (b,0,k,0) = b.ray.2 := by
  have m : (b.DX 0)ᵀ *ᵥ b.ray.2 = Pi.single 0 1 := by
    simpa [Frame.Slot.ray] using ok.mulVec_normal 0
  simp only [readP,zero_mul,smul_zero,tx_single_zero]
  rw [← m, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
    rw [Matrix.det_transpose]; exact ok.unit_DX _), Matrix.one_mulVec]

lemma readP_cd {b : Frame.Slot θ.a} (ok : b.OK) {x k : V 3} (h : k 0 ≠ 0) {z : V 2} :
    ContDiffAt ℝ ∞ (readP (θ := θ)) (b,x,k,z) := by
  unfold readP
  have d := Frame.Slot.cd_DX (k := ∞) (z := (b,x,k,z)) contDiffAt_fst contDiffAt_snd.fst
  refine (d.matrix_transpose.matrix_inv ?_).matrix_mulVec (contDiffAt_const.tx
    (((contDiffAt_pi.mp contDiffAt_snd.snd.fst _).inv (by exact h)).smul
      (contDiffAt_snd.snd.snd.mul contDiffAt_snd.snd.fst.sp)))
  rw [Matrix.det_transpose]
  exact (ok.det_DX_pos _).ne'

end Echo
open Echo
namespace Drives

variable (g : a.Drives M w δ) {y : Z}
include g

lemma wide_zero (hy : y ∈ a.tray w δ) :
    wide a y 0 0 = Patch.slope a y * pd 1 a.B (a.A y) 1 := by
  rw [Echo.wide,TailRun.ξ,a.run.phase_zero]
  change _ ⬝ᵥ grad _ _ = _
  rw [(g.φ_shape hy.1.le).1]
  simp

variable [RetAPI]

lemma oriented (hy : y ∈ a.tray w δ) (hp : 0 < pd 1 a.B (a.A y) 1) :
    let x := a.χ 0 y
    wide a y 0 0 ≠ 0 ∧
      (Reduced.psym (a.u 0 x) *ᵥ ((a.d y / wide a y 0 0) • a.k 0 x)) 0 < 0 := by
  intro x
  have ne := (g.φ_shape hy.1.le).2
  obtain ⟨_,_,tc,_⟩ := g.toPatch.eik hy
  let v := (Reduced.psym (a.u 0 x) *ᵥ (a.k 0 x)) 0
  have re := (g.hinge hy).send_swivel.self_of_nhds
  have t := re.re.tc re.phase
  have tc' : Patch.slope a y * (a.run.l 0 y).tc (Pi.single 1 1) = a.d y * (-2 * v) := by
    have kx : (a.euler 0 x).tc (a.k 0 x) = -2 * v := Reduced.Polar.tc ..
    rw [←kx,←tc]
    exact (congrArg (a.run.l 0 y |>.tc) (by rw [a.run.phase_zero])).trans t
  rw [g.wide_zero hy,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]

  refine ⟨mul_ne_zero ne hp.ne', ?_⟩
  change _ * v < 0
  have e : a.d y / (Patch.slope a y * pd 1 a.B (a.A y) 1) * v =
      -(a.run.l 0 y).tc (Pi.single 1 1) / (2 * pd 1 a.B (a.A y) 1) := by
    field_simp
    linarith
  rw [e]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (g.raw (g.pass hy)).1) (by positivity)

lemma read_q (hy : y ∈ a.tray w δ) (ho : a.Overlap y (a.A y)) (hp : 0 < pd 1 a.B (a.A y) 1)
    (dw : DifferentiableAt ℝ (fun σ => wide a y σ 0) 0) :
    Teq (fun σ => bodyQ (a.u σ (a.χ σ y), bow a y σ)) (fun σ => a.q σ y) := by
  obtain ⟨ne,hp⟩ := g.oriented hy hp
  have u := g.hinge hy
  have hk : a.fld.Fine (a.χ 0 y) := u.image.symm ▸ g.fine hy
  refine (bodyQ_read (z := fun σ => a.χ σ y) (r := fun σ => a.d y / wide a y σ 0) hk u.χ_move
    ((differentiableAt_const _).div dw ne)
    (div_ne_zero (a.d_pos _).ne' ne) hp).congr_left ?_
  have s := (g.spin (y 0)).cd.comp₂ contDiffAt_id contDiffAt_const
  filter_upwards [dw.continuousAt.eventually_ne ne,u.send_swivel,
    u.send.eventually (Hinge.cds u.phase_cd), s.continuousAt.eventually
      (g.spin (y 0)).ok.eventually] with σ n v cd ok
  rw [← spatial (σ := σ) ho ok (v.phase.differentiableAt (by decide))
    (cd.differentiableAt (by decide)) n]
  rfl

end Drives

lemma Reach.ratio {y : Hy Z} (r : a.Reach M y) :
    ‖off a y‖ ≲ a.run.η (y 0) ∧ ‖aspect a.τ.rates (y 0)‖ ≲ a.run.η (y 0) := by
  let h := r.mix.rates
  let d : Hy ℝ := a.d y
  let p := 0.4 * θ.α
  have pos : Ev (0 < d) := .of_forall (a.d_pos _)
  have le := (near_zero_iff.mpr r.trip.tiny).mem (gt_mem_nhds zero_lt_one)
  have l : p ≤ a.τ.rates.α 0 := by
    change 0.4 * Frame.common θ.a ≤ _
    linarith [h.α_lower' 0,Frame.common_pos θ.a]
  constructor
  · have n : ‖a.τ.rates.dil (y 0 - 0)‖ ≲ a.run.η (y 0) := by
      refine .of_le (.of_forall (norm_nonneg _)) ?_
      filter_upwards [le,pos] with _ b dp
      refine (pi_norm_le_iff_of_nonneg (show 0 ≤ a.run.η (y 0) from (Real.exp_pos _).le)).mpr fun i => ?_
      rw [Real.norm_of_nonneg (a.τ.rates.dil_pos _ _).le,a.η,← scale_d h.weights]
      exact Real.rpow_le_rpow_of_exponent_ge dp b.le (l.trans (h.weight_min _))
    simp_rw [off,sp_roll,show ∀ v, a.A v 0 = v 0 from fun _ => Fleet.A_time ..]
    exact (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_mul_le ..))).trans
      ((n.mul r.far.bound).trans (by ugrow []))

  · refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [le,pos] with _ b dp
    refine (pi_norm_le_iff_of_nonneg (show 0 ≤ a.run.η (y 0) from (Real.exp_pos _).le)).mpr fun j => ?_
    have m : p + a.τ.rates.α j ≤ 1 := by linarith [h.α_small 0,h.α_small j]
    have e : a.τ.rates.dil (y 0) j.succ = d ^ a.τ.rates.α j := by
      rw [← sub_zero (y 0),← scale_d h.weights]; rfl
    rw [aspect,Real.norm_of_nonneg (div_pos dp (a.τ.rates.dil_pos _ _)).le,
      div_le_iff₀ (a.τ.rates.dil_pos ..),a.η,e]
    exact (Real.rpow_one _).symm.trans_le
      ((Real.rpow_le_rpow_of_exponent_ge dp b.le m).trans_eq (Real.rpow_add dp ..))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p e : Hy ℝ} {f g : Hy (ℝ → E)}

lemma pair_lim (he : e ≺ 1) (h : TPair p e 1 f g)
    {z : E} (n : Near (𝓝 z) (g 0)) :
    Near (𝓝 z) (f 0) := by
  have n' : Near (𝓝 (0:E)) (f 0 - g 0) := by
    rw [near_nhds_iff]
    simp only [dist_zero_right]
    ugrow [h.error.base,he]
  simpa using n'.add n

lemma pair_zero (he : e ≺ 1) {v : Hy E} (h : ‖v‖ ≲ e) :
    TPair p e 1 (fun _ => v) (fun _ => (0:E)) :=
  .of_right .zero
    ⟨.of_forall (differentiableAt_const _), by simpa, by simp; ugrow []⟩ (by ugrow [he])

end

namespace Drives

variable [RetAPI] (g : a.Drives M w δ) {y : Hy Z} (hy : Ev (y ∈ a.tray w δ))
  (ht : Near atBot (y 0))
include g hy ht

lemma wide_bound :
    TSize (a.run.v (y 0)) 1 (wide a y) ∧
    ∃ k : V 3, k 0 ≠ 0 ∧ Near (𝓝 k) (wide a y 0) := by
  have r := g.reach hy ht
  have j := (g.run.jet_phase hy).jCov.fst

  have jw : TJetAt .base (a.run.v (y 0)) 1
      (fun σ z (i : Fin 3) => pd i.succ a.B (a.A y) ⬝ᵥ (a.run.ξ σ z).1) y := by
    refine .pi (fun i => .sum fun k _ => ?_)
    exact ((TJetAt.const ((r.rigid_B.der i.succ).apply k).val).mul (j.apply k)).mono (by ugrow [])
  obtain ⟨k,n⟩ := jw.exists_near
  refine ⟨jw.size,k,fun eq => ?_,n⟩
  have n0 : wide a y 0 0 ≺ 1 := near_zero_iff.mp (eq ▸ near_pi.mp n 0)
  obtain ⟨l,b,p⟩ := g.lim_label hy
  obtain ⟨c,ne⟩ := g.shape _ b
  have low : 1 ≲ Patch.slope a y :=
    Patch.near_unit (p.fst.map_nhds
      (((c.fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt)) ne
  exact n0 (by ugrow [low,r.trip.lower,hy.mono fun h => g.wide_zero h])

lemma pair_bow :
    TPair (a.run.v (y 0)) (a.run.η (y 0)) 1 (bow a y)
      (fun σ => (a.τ.varFrame a.song σ (y 0)).ray.2) := by
  have r := g.reach hy ht
  have e := (g.run.small ht).1
  obtain ⟨b,k,nk,ne⟩ := g.wide_bound hy ht
  obtain ⟨t,nt⟩ := g.mix.frame_limit (y 0)
  have i := TPair.prod (.refl (g.mix.frame_var (y 0)).size) ((pair_zero e r.ratio.1).prod
    ((TPair.refl b).prod (pair_zero e r.ratio.2)))
  have lim := nt.prodMk ((Near.const (0:V 3)).prodMk (ne.prodMk (Near.const (0:V 2))))
  simp only [← a.τ.varFrame_zero a.song] at lim
  have c : ∀ᶠ z in 𝓝 (a.τ.varFrame a.song 0 t,(0:V 3),k,(0:V 2)),
      ContDiffAt ℝ ∞ (readP (θ := θ)) z := by
    rw [Take.varFrame_zero]
    filter_upwards [continuousAt_fst.eventually (g.mix.ok t).eventually,
      ((continuous_apply (0:Fin 3)).comp continuous_snd.snd.fst).continuousAt.eventually_ne nk]
      with _ o n using readP_cd o n
  have pair := i.smooth (pair_lim e i lim) lim c
  refine pair.congr (pair.left.diff.mono fun h => .refl h) ?_
  filter_upwards [pair.right.diff] with _ d
  refine .of_eventuallyEq d ?_
  have s := g.spin (y 0)
  filter_upwards [((s.cd.comp₂ contDiffAt_id contDiffAt_const).continuousAt.eventually s.ok.eventually)] with σ o
  change (a.τ.varFrame a.song σ (y 0)).OK at o
  exact (readP_zero o _).symm

lemma pair_principal {v : Hy (ℝ → Ten ℝ)}
    (pu : TPair (a.run.v (y 0)) (a.run.η (y 0)) 1 (fun σ => a.u σ (a.χ σ y)) v)
    {z : Ten ℝ} (good : Reduced.Good z) (nz : Near (𝓝 z) (v 0)) :
    TPair (a.run.v (y 0)) (a.run.η (y 0)) 1 (fun σ => a.q σ y)
      (fun σ => bodyQ (v σ,(a.τ.varFrame a.song σ (y 0)).ray.2)) ∧
    TPair (a.run.v (y 0)) (a.run.η (y 0)) 1 (fun σ => a.s σ y)
      (fun σ => Reduced.tt (v σ)) := by
  have e := (g.run.small ht).1
  have nl := pair_lim e pu nz
  constructor
  · have p := pu.prod (g.pair_bow hy ht)
    obtain ⟨t,nt⟩ := g.mix.frame_limit (y 0)
    have ok := g.mix.ok t
    have ny : Near (𝓝 (z,(a.τ.frame t).ray.2))
        (v 0,(a.τ.varFrame a.song 0 (y 0)).ray.2) := by
      simp_rw [Take.varFrame_zero]
      exact nz.prodMk (nt.map_nhds
        (Frame.Slot.cd_ray (k := 1) contDiffAt_id ok).snd.continuousAt)
    have ne : (a.τ.frame t).ray.2 ≠ 0 := ok.normal_ne _
    have c : ∀ᶠ z in 𝓝 (z,(a.τ.frame t).ray.2), ContDiffAt ℝ ∞ bodyQ z := by
      filter_upwards [continuousAt_fst.eventually (Reduced.isOpen_good.mem_nhds good),
        continuousAt_snd.eventually_ne ne] with ⟨_,_⟩ hg n using bodyQ_cd hg n

    have q := p.smooth (pair_lim e p ny) ny c
    refine q.congr ?_ (q.right.diff.mono fun h => .refl h)
    have r := g.reach hy ht
    filter_upwards [hy,r.overlap,r.trip.pos,(g.wide_bound hy ht).1.diff]
      with _ hy ho hp dw
    exact g.read_q hy ho hp (differentiableAt_pi.mp dw _)
  · have c : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ Reduced.tt t :=
      Eventually.mono (Reduced.isOpen_good.mem_nhds good)
        fun _ h => Reduced.tt_cd contDiffAt_id h
    exact pu.smooth nl nz c

end Drives

end

/-!
# Lane optics: matching to the red dynamics

On the red slot trajectory, the lift equation in the chosen
normalization gives exact transport on the two-plane of messages.
We differentiate this equation, preserving both the equation
and the polarizations. We verify estimates for these reference
amplitudes all the way to the past, as well as the hypotheses
for propagation to the tray. This completes the tail adapter.
-/
section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Wedge
open Branching.EAlg SmoothBranching.EAlg Branching.WJ SmoothBranching.WJ SmoothBranching.Ultra Branching.Stab SmoothBranching.Stab Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray Studio _root_.Set _root_.Filter Branching.Cusp SmoothBranching.Cusp
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise SmoothBranching.Weyl.Fast Cusp.Fast
sb_fix_matrix
open Function (uncurry)

local notation "Z" => V 4
variable {θ : Turf} {n : ℕ} {a : TailDeck θ n} {M : Mold} {w δ : ℝ}

variable [Engine]

structure Pump (a : TailDeck θ n) (M : Mold) (w δ : ℝ) : Prop extends a.Patch M w δ where
  live : a.τ.On
  motion : a.τ.tip.Motion univ
  data : ∃ γ, Global.Background a.τ γ ∧ Global.SongBackground a.τ γ a.run.v a.song
  quiet : a.song.rates = 0

lemma Setup.pump [Gear.Climate] [Tracks] [StateAPI] [RegularityAPI] [MoldAPI] [StationAPI]
    [AlignAPI] [LocatorAPI] [Global.BaseAPI]
    {s : Show θ} (h : a.Setup s M w) (d : 0 < δ) : a.Pump M w δ where
  toPatch := h.patch d
  live := h.live
  motion := by rw [h.take]; exact h.vocal.tip_motion
  quiet := h.rates
  data := by
    rw [h.take]
    obtain ⟨γ,r⟩ := Global.BaseAPI.rider h.vocal
    exact ⟨γ,r.background,r.songBackground h.in_song⟩

namespace Pump

variable (p : a.Pump M w δ)
include p

lemma enough : buffer θ ≤ Global.floor θ := by
  unfold buffer Global.floor N
  upar at p.live.valid.tower

lemma low : 5 ≤ Global.floor θ := by unfold Global.floor; upar at p.live.valid.tower

lemma dmotion : a.τ.tip.DMotion (songTip a.song) univ := by
  obtain ⟨_,_,h⟩ := p.data
  refine ⟨⟨.zero,fun t _ x => ?_⟩,ev_const.mp h.law, fun t _ => ?_⟩
  · exact ev_const.mp ((h.fieldJets (tx t x)).of_le (ev_const.mpr p.enough)).cd
  · exact ev_const.mp ((h.slotJets t).of_le (ev_const.mpr (le_trans (by decide) p.low))).cd

lemma drift : a.run.μ = a.τ.rates.drift := (mul_comm ..).trans p.mix.rates.κ_mul_m'

lemma grows [TransportAPI] [LocatorAPI] :
    Grows a.run.μ (a.tray w δ) (fun y => a.run.R 0 (y 0)) := by
  obtain ⟨C,h,_⟩ := TransportAPI.cool p.mix.valid (p.motion.lamp p.mix.valid)
    p.mix.per p.live.periodic p.live.damped
  rw [R_zero]
  intro x s t _ st
  have := Bound.of_le (.of_forall (norm_nonneg _))
    (st.mono fun i => h.redR_bound _ _ i)
  exact this.trans (by rw [p.drift]; change C * Real.exp (a.τ.rates.drift * (t - s)) ≲ _; ugrow [])

omit [Engine] p in
private lemma outer {E F X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ∞ω} {x : X} {f : X → E} {g : E → F}
    (c : ContDiffAt ℝ k f x) (d : ContDiffAt ℝ k g (f x)) : ContDiffAt ℝ k (g ∘ f) x :=
  d.comp x c

lemma R_jet (t : Hy ℝ) : TJetAt .base (a.run.v t) 1 a.run.R t := by
  refine (p.mix.red_op t).redR (r := fun _ _ => a.τ.rates) (.const (.const _)) ?_
  simp only [Take.redOp_zero]
  ugrow [p.mix.w_unit t]

lemma alc (t : ℝ) :
    HasDerivAt (fun σ => (a.τ.shiftTip a.song σ).alc (tx t 0))
      (a.τ.tip.dalc (songTip a.song) (tx t 0)) 0 := by
  obtain ⟨_,b,d⟩ := p.data
  let x := a.τ.tip.tip t
  have hu : ContDiffAt ℝ (1 + 2) (fun w => (a.τ.shiftTip a.song w.1).u.uncurry w.2) (0,x) := by
    have le : 1 + 2 ≤ (Global.floor θ : ℕ∞ω) := by exact_mod_cast le_trans (by decide) p.low
    exact (outer (x := ((0:ℝ),x)) contDiffAt_snd ((ev_const.mp (b.fieldJets x).cd).of_le le)).add
      (contDiffAt_fst.smul (outer (x := ((0:ℝ),x)) contDiffAt_snd ((ev_const.mp (d.fieldJets x).cd).of_le le)))
  have lc : ContDiffAt ℝ 1 (fun w => (a.τ.shiftTip a.song w.1).lc w.2) (0,x) := by
    have cj := Cusp.cd_j2_param (f := fun σ => (a.τ.shiftTip a.song σ).u.uncurry) hu
    have cp := (outer (x := ((0:ℝ),x)) contDiffAt_snd
      ((p.mix.env.of_le (by decide)).contDiffAt)).prodMk cj
    unfold Input.lc
    simp_rw [Take.shiftTip_env]
    exact outer cp ((Reduced.lin_cd (by rw [Take.shiftTip_zero]; exact p.motion.good t trivial)).of_le (by decide))

  have c := ((p.spin t).of_le (show 1 + 2 ≤ _ by decide)).alc_cd
    (z := tx t 0) (by rw [Take.varFrame_zero]; simp [Frame.chart]; exact lc)
  exact ((c.comp (0:ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)).hasDerivAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [Engine] p
private lemma ha (x y : E) : HasDerivAt (fun s : ℝ => x + s • y) y 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
private lemma hat {f g : ℝ → E} {x} (hf : HasDerivAt f x 0) (hg : HasDerivAt g x 0) (e : f 0 = g 0) :
    Teq f g := ⟨hf.differentiableAt, hg.differentiableAt,e,hf.deriv.trans hg.deriv.symm⟩

end

lemma dR (t : ℝ) : HasDerivAt (fun σ => a.run.R σ t) (a.τ.tip.dR (songTip a.song) t) 0 := by
  let A σ := (a.τ.shiftTip a.song σ).alc (tx t 0)
  have ta : Teq A (fun σ => a.τ.tip.alc (tx t 0) + σ • a.τ.tip.dalc (songTip a.song) (tx t 0)) :=
    hat (p.alc t) (ha ..) (by simp [A,Take.shiftTip_zero])
  have hw : 2 * (A 0).w ≠ 0 := by
    simp only [A, Take.shiftTip_zero]
    exact mul_ne_zero (by norm_num) (p.mix.w_neg t).ne
  have d : DifferentiableAt ℝ (fun l : LC SymIx ℝ => l.redR a.τ.rates) (A 0) := by
    unfold LC.redR
    refine differentiableAt_const _ |>.sub (((differentiableAt_const _ |>.mul ?_).inv hw).smul ?_)
    · unfold LC.w LC.a
      fun_prop
    · unfold LC.b
      fun_prop

  have e : (fun σ => (a.τ.shiftTip a.song σ).R t) =
      fun σ => (A σ).redR a.τ.rates - a.τ.rates.drift • 1 := by
    funext σ
    unfold Input.R LC.R
    rw [show (a.τ.shiftTip a.song σ).r = _ from
      show a.τ.rates + σ • a.song.rates = a.τ.rates by simp [p.quiet]]
  have tr : Teq (fun σ => (A σ).redR a.τ.rates) (fun σ => a.run.R σ t) := ta.comp d
  unfold Input.dR
  change HasDerivAt _ (deriv (fun σ => (a.τ.shiftTip a.song σ).R t) 0) 0
  rw [e,deriv_sub_const,tr.deriv]
  exact tr.right.hasDerivAt

omit [Engine] p in
def feed (a : TailDeck θ n) (t : ℝ) :=
  a.τ.tip.dJ (songTip a.song) t * a.τ.rates.msg t

omit [Engine] p in
lemma feed_eq (σ : ℝ) : a.run.J σ = fun t => a.run.J 0 t + σ • feed a t := by
  simp [run,feed,Matrix.add_mul]

omit [Engine] p in
lemma feed_deriv (t) : HasDerivAt (fun σ => a.run.J σ t) (feed a t) 0 := by
  rw [show (fun σ => a.run.J σ t) = _ from funext fun σ => congrFun (feed_eq (a := a) σ) t]
  exact ha ..

section
variable [LiftAPI]

omit p [Engine] [LiftAPI] in
private lemma absorb (r : Frame.Rates) (J J' E : Mat 10 2) (R : Mat 10 10) (m : Mat 2 2)
    (h : J' = (R - r.drift • 1) * J + E - J * r.spin) :
    J' * m + J * (r.U * m) = R * (J * m) + E * m := by
  rw [show r.U = r.drift • 1 + r.spin from rfl,h]
  simp [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,Matrix.mul_assoc]
  abel

lemma ode (t) : HasDerivAt (a.run.J 0) (a.run.R 0 t * a.run.J 0 t) t := by
  rw [a.R_zero,a.J_zero]
  have l := LiftAPI.lift p.mix.valid .univ p.motion t trivial
  have e := absorb a.τ.rates (a.τ.tip.J t) _ 0 (a.τ.tip.redR t) (a.τ.rates.msg t) (by rw [add_zero])
  rw [Matrix.zero_mul,add_zero] at e
  rw [← e]
  exact l.matrix_mul (Frame.Rates.hasDerivAt_msg ..)

lemma dode (t) : HasDerivAt (feed a)
    (delta a.run.R t * a.run.J 0 t + a.run.R 0 t * feed a t) t := by
  unfold delta feed
  rw [(p.dR t).deriv,a.R_zero,a.J_zero, ← Matrix.mul_assoc _ (a.τ.tip.J t), add_comm]
  have l := LiftAPI.dlift p.mix.valid .univ p.motion p.dmotion (mem_univ t)
  have z : (songTip a.song).r.spin = 0 := by
    change a.song.rates.spin = _
    rw [p.quiet]
    simp [Frame.Rates.spin, show Frame.Rates.ω 0 = 0 from rfl]
  rw [z,Matrix.mul_zero,sub_zero] at l
  rw [← absorb a.τ.rates _ _ _ _ _ rfl]
  exact l.matrix_mul (Frame.Rates.hasDerivAt_msg ..)

lemma eq (t) : Teq (fun s => deriv (a.run.J s) t) (fun s => a.run.R s t * a.run.J s t) := by
  have e s : deriv (a.run.J s) t =
      a.run.R 0 t * a.run.J 0 t + s • (delta a.run.R t * a.run.J 0 t + a.run.R 0 t * feed a t) := by
    rw [feed_eq s]
    exact ((p.ode t).add ((p.dode t).const_smul s)).deriv
  simp_rw [e]
  exact hat (ha ..) ((p.dR t).differentiableAt.hasDerivAt.matrix_mul (feed_deriv t)) (by simp)

omit [Engine] [LiftAPI] p in
private lemma bootstrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t : Hy ℝ} {A : Hy ℝ}
    (d : ∀ s, HasDerivAt f (g s) s) (b : ‖f t‖ ≲ A)
    (r : ∀ k : ℕ, JetAt .base k A f t → JetAt .base k A g t) :
    AllJetAt .base A f t := by
  have c : ContDiff ℝ 0 f := contDiff_zero.mpr
    (continuous_iff_continuousAt.mpr fun s => (d s).continuousAt)
  intro k
  induction k with
  | zero => exact .of_order_zero (.of_forall c.contDiffAt) (by ugrow [b])
  | succ k ih =>
    exact .of_hasFDerivAt ((r k ih).map (ContinuousLinearMap.smulRightL ℝ ℝ E 1))
      (by ugrow [b]) (.of_forall (.of_forall fun y => (d y).hasFDerivAt))

lemma jet (t : Hy ℝ) (s : TSize (a.run.v t) (a.run.M t) (fun σ => a.run.J σ t)) :
    TJetAt .base (a.run.v t) (a.run.M t) a.run.J t := by
  let L : Mat 10 10 →L[ℝ] Mat 10 2 →L[ℝ] Mat 10 2 :=
    isBoundedBilinearMap_matrix_mul.toContinuousLinearMap
  have j := bootstrap p.ode s.base fun k h =>
    (((p.R_jet t).base k).bilinear L h (.const k)).mono (by ugrow [])
  have f := s.tan
  simp_rw [(feed_deriv (a := a) _).deriv] at f
  have dj := bootstrap p.dode f fun k h =>
    ((((p.R_jet t).tan k).bilinear L (j k) (.const k)).mono (by ugrow [])).add
      ((((p.R_jet t).base k).bilinear L h (.const k)).mono (by ugrow []))
  refine ⟨?_,j,?_⟩
  · intro k
    filter_upwards [(j k).cd,(dj k).cd] with _ c d
    rw [show a.run.J = _ from funext (feed_eq (a := a))]
    exact (c.comp ((0:ℝ),t) contDiffAt_snd).add
      (contDiffAt_fst.smul (d.comp ((0:ℝ),t) contDiffAt_snd))
  · simpa only [show delta a.run.J = feed a from funext fun x => (feed_deriv x).deriv]
end

/-! ### Comparing states in the past
The deck state at a past point differs little from the red slot state at
the same time. This works using only global low norm bounds. -/

end Pump

namespace Sec

omit [Engine]
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {v e b : Hy ℝ} {x y : Hy (ℝ → E)} {f : Hy (E → F)}

lemma size (h : TSize v 1 x) (j : JetAt .base 1 b f (x 0)) :
    TSize v b (fun s => f (x s)) := by
  have d : Ev (HasDerivAt (fun s => f (x s)) (fderiv ℝ f (x 0) (deriv x 0)) 0) := by
    filter_upwards [h.diff, j.cd] with _ u c
    exact (c.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ u.hasDerivAt
  refine ⟨d.mono (fun a => a.differentiableAt),by ugrow [j.val],?_⟩
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) (d.mono fun a =>
    le_trans (le_of_eq (congrArg norm a.deriv)) (ContinuousLinearMap.le_opNorm ..))) ?_
  ugrow [(j.fderiv (k := 0)).val,h.tan]

lemma pair [CompleteSpace F] (h : TPair v e 1 x y) (j : ∀ z : Hy E, JetAt .base 2 b f z) :
    TPair v e b (fun s => f (x s)) (fun s => f (y s)) := by
  have l z := (j z).of_le (ev_const.mpr (show 1 ≤ 2 by decide))
  refine ⟨size h.left (l _), size h.right (l _), ?_⟩
  have q := size (h.left.prod h.right) (JetAt.chord fun z _ => j z)
  have r := h.error.bilinear (ContinuousLinearMap.apply ℝ F) q
  refine (r.mono (by ugrow [])).congr ?_
  have c : Ev (∀ z, ContDiffAt ℝ 1 f z) :=
    ev_forall.mpr fun z => by simpa using (l z).cd
  filter_upwards [c,r.diff] with _ c d
  rw [← show (fun s => chord f (x s, y s) (x s - y s)) = _ from
    funext fun _ => chord_apply_sub fun z _ => c z]
  exact .refl d

lemma add {x' y' : Hy (ℝ → E)} (h : TPair v e b x y) (k : TPair v e b x' y') :
    TPair v e b (fun s => x s + x' s) (fun s => y s + y' s) := by
  refine ⟨h.left.add k.left, h.right.add k.right, ?_⟩
  simpa only [sub_add_sub_comm] using h.error.add k.error

lemma vary [CompleteSpace F] {g : Hy (E → F)}
    (h : TPair v e 1 x y) (j : ∀ z : Hy E, JetAt .base 2 1 f z)
    (k : ∀ z : Hy E, JetAt .base 2 v g z) (b : Ev (v ≠ 0)) :
    TPair v e 1 (fun s => f (x s) + s • g (x s)) (fun s => f (y s) + s • g (y s)) := by
  have a : TSize v v⁻¹ (fun s => s) :=
    ⟨.of_forall differentiableAt_id, by simp; ugrow [], by ugrow [b]⟩
  exact add (pair h j) (((TPair.refl a).bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
    (pair h k)).mono (by ugrow [b]))

end

lemma space {b t : Hy ℝ} {u : Hy (Z → Ten ℝ)} {x : Hy (V 3)}
    (h : JetAt .base 2 b u (tx t x)) :
    JetAt .base 2 b (fun y => u (tx t y)) x := by
  refine JetAt.comp_centered (f := tx t) h ?_ (.const _)
  simp_rw [← tx_sub]

  simp_rw [sub_self, sub_eq_neg_add]
  refine JetAt.comp_add_left (f := tx 0) _ ?_
  simp only [neg_add_cancel]
  exact JetAt.of_near (contDiffAt_const.tx contDiffAt_id) (.const 0)

end Sec

def look (a : TailDeck θ n) (t σ) := (a.τ.shiftTip a.song σ).view t

namespace Pump

variable (p : a.Pump M w δ)
include p

lemma state {t : Hy ℝ} {x y : Hy (ℝ → V 3)} {e : Hy ℝ}
    (h : TPair (a.run.v t) e 1 x y) :
    TPair (a.run.v t) e 1 (fun s => a.u s (tx t (x s))) (fun s => a.u s (tx t (y s))) := by
  obtain ⟨_,b,d⟩ := p.data
  have l := ev_const.mpr (show 2 ≤ _ from le_trans (by decide) p.low)
  have j (z : Hy (V 3)) := Sec.space ((b.fieldJets (tx t z)).of_le l)
  have k (z : Hy (V 3)) := Sec.space ((d.fieldJets (tx t z)).of_le l)
  have := Sec.vary h j k (.of_forall (Real.exp_pos _).ne')
  exact this

lemma edge {e t : Hy ℝ} (he : e ≺ 1) {x : Hy (V 3)} (h : ‖x‖ ≲ e) :
    TPair (a.run.v t) e 1
      (fun s => a.u s (tx t ((a.τ.varFrame a.song s t).X x))) (fun s => (a.look t s).u) := by
  obtain ⟨t₀,l⟩ := p.mix.frame_limit t
  have n : Near (𝓝 (a.τ.frame t₀)) (a.τ.varFrame a.song 0 t) := by
    simpa only [Take.varFrame_zero]
  have z := (TPair.refl (p.mix.frame_var t).size).prod (pair_zero he h)
  have r := n.prodMk (Near.const (0 : V 3))
  have c := z.smooth (ψ := fun q => q.1.X q.2) (pair_lim he z r) r
    (.of_forall fun _ => Frame.Slot.cd_X contDiffAt_fst contDiffAt_snd)
  exact p.state c

omit p [Engine] in
lemma look_zero (t) : a.look t 0 = a.τ.tip.view t := by rw [look,Take.shiftTip_zero]

lemma fine (t) : (a.look t 0).Fine := by
  rw [look_zero]
  exact p.motion.toFine.view trivial

lemma size (t : Hy ℝ) : TSize (a.run.v t) 1 (a.look t) := by
  obtain ⟨_,b,d⟩ := p.data
  have q : TSize (a.run.v t) 1 (fun s => a.τ.slots t + s • a.song.slots t) := by
    refine ⟨.of_forall (ha ..).differentiableAt, ?_, ?_⟩
    · simp only [zero_smul,add_zero]
      ugrow [(b.slotJets t).val]
    · simp_rw [(ha ..).deriv]
      ugrow [(d.slotJets t).val]
  have r : TSize (a.run.v t) 1 (fun s => a.τ.rates + s • a.song.rates) := by
    simp only [p.quiet,smul_zero,add_zero]
    exact ⟨.of_forall (differentiableAt_const _),.const _,by simp; ugrow []⟩
  exact r.prod (q.prod (p.edge (t := t) (x := 0) (e := 0) (by ugrow []) (by simp; ugrow [])).right)

lemma lim (t : Hy ℝ) : ∃ t₀, Near (𝓝 (a.look t₀ 0)) (a.look t 0) := by
  simp_rw [look_zero]
  refine p.mix.per_limit t (fun s => ?_) ?_
  · rw [← Input.view_shift,p.live.periodic.shift_eq]
  · apply continuous_iff_continuousAt.mpr
    intro s
    have q := p.motion.qclass s trivial
    have x := (Frame.Slot.cd_pt q.fst contDiffAt_id).continuousAt
    exact continuousAt_const.prodMk (q.continuousAt.prodMk
      ((p.motion.reg.u.at trivial).continuousAt.comp x))

lemma dlook (t : ℝ) : HasDerivAt (a.look t) (a.τ.tip.dview (songTip a.song) t) 0 := by
  have b : (buffer θ : ℕ∞ω) ≠ 0 := by
    exact_mod_cast Nat.ne_zero_of_lt (show 0 < buffer θ by unfold buffer N; upar at p.mix.valid.tower)
  exact Input.view_var ((p.motion.reg.u.at trivial).differentiableAt b)
    (p.dmotion.reg.u.at trivial).continuousAt

variable [TransportAPI]

lemma smooth (t) : (a.look t 0).Smooth := TransportAPI.smooth p.mix.valid (p.fine t)

lemma J (t) : Teq (fun s => a.run.J s t) (fun s => (a.look t s).J * a.τ.rates.msg t) := by
  have dj : HasDerivAt (fun s => (a.look t s).J) (a.τ.tip.dJ (songTip a.song) t) 0 := by
    rw [Input.dJ,← look_zero]
    exact ((p.smooth t).cd_J.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (p.dlook t)
  have e := hat (ha (a.τ.tip.J t) _) dj (by simp [look_zero,Input.J])
  exact e.mmul (.refl (differentiableAt_const _))

lemma drives [LiftAPI] [LocatorAPI] : a.Drives M w δ := by
  refine ⟨p.toPatch,p.toPatch.good p.grows (fun t => p.jet t ?_) p.eq⟩
  obtain ⟨s,l⟩ := p.lim t
  have h := (p.size t).smooth l (p.smooth s).cd_J
  have b : TSize (a.run.v t) (a.run.M t) (fun _ => a.τ.rates.msg t) := by
    refine ⟨.of_forall (differentiableAt_const _), ?_, by simp; ugrow []⟩
    simp only [TailRun.M,p.drift]
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (Frame.Rates.norm_msg_le ..))
  exact ((h.bilinear matrixMulB b).mono (by ugrow [])).congr (.of_forall (p.J _).symm)

lemma facts (t) : ∀ᶠ s in 𝓝 (0:ℝ), (a.look t s).LiftFacts :=
  ((p.dlook t).continuousAt.eventually (p.fine t).eventually).mono fun _ =>
    TransportAPI.facts p.mix.valid

lemma lor (t) {Q : ℝ → Mat 10 10}
    (e : Q = fun s => Reduced.proj2 (a.look t s).u (a.look t s).ζ)
    (d : DifferentiableAt ℝ Q 0) :
    Teq (fun s => Q s * a.run.J s t) (fun _ => 0) := by
  refine ((Teq.refl d).mmul (p.J t)).congr_right ?_
  filter_upwards [p.facts t] with s h
  rw [e,← Matrix.mul_assoc,h.proj2_J,Matrix.zero_mul]

lemma gram (t) :
    Teq (fun s => (a.run.J s t)ᵀ * Reduced.tt (a.look t s).u * a.run.J s t)
      (fun s => (((a.look t s).ρ ^ 2)⁻¹ * a.run.M t ^ 2) • 1) := by
  have d := ((Reduced.tt_cd (contDiffAt_id (n := 1)) (p.fine t).good).differentiableAt (by decide)).comp
    0 (p.dlook t).differentiableAt.snd.snd
  change DifferentiableAt ℝ (fun s => Reduced.tt (a.look t s).u) 0 at d
  have j := p.J t
  refine ((j.transpose.mmul (.refl d)).mmul j).congr_right ?_
  filter_upwards [p.facts t] with s h
  rw [Matrix.transpose_mul,Matrix.mul_assoc _ (a.look t s).Jᵀ,← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (a.look t s).J,h.gram]
  simp [Frame.Rates.msg,TailRun.M,p.drift,pow_two,mul_smul]
  simp only [smul_smul]
  congr 1
  ring

lemma value (t) :
    ((a.run.J 0 t)ᵀ * Reduced.tt (a.look t 0).u * a.run.J 0 t) 0 0 =
      ((a.look t 0).ρ ^ 2)⁻¹ * a.run.M t ^ 2 := by rw [(p.gram t).eq]; simp

lemma works [LiftAPI] [LocatorAPI] [RetAPI] [Reduced.RateAPI] : a.Works w δ := by
  have g := p.drives
  apply g.works
  intro y hy ht
  let t : Hy ℝ := y 0
  obtain ⟨s,l⟩ := p.lim t
  have h := p.edge (t := t) (g.run.small ht).1 (p.reach hy ht).ratio.1
  have u : TPair (a.run.v t) (a.run.η t) 1
      (fun σ => a.u σ (a.χ σ y)) (fun σ => (a.look t σ).u) := by
    simp_rw [χ_eq]
    exact h
  obtain ⟨q,b⟩ := g.pair_principal hy ht u (p.fine s).good l.snd.snd
  refine ⟨_,_,ht,q,b, q.right.diff.mono (fun d => p.lor _ rfl d), ?_, ?_, ?_⟩

  · refine .of_forall (((p.gram t).map TailRun.nonscalar).congr_right
      (.of_forall fun σ => by simp [TailRun.nonscalar]))
  · apply Ev.of_forall
    intro _
    dsimp [t]
    rw [p.value]
    exact mul_pos (inv_pos.mpr (pow_pos (p.facts _).self_of_nhds.rho _)) (pow_pos (Real.exp_pos _) _)
  · have j := ((p.size t).smooth l (p.smooth s).cd_ρ).base
    have e : Ev ((a.look t 0).ρ ≠ 0) := .of_forall (p.facts _).self_of_nhds.rho.ne'
    simp only [t,p.value]
    dsimp [t] at j e
    ugrow [j,e]

end Pump

theorem tailAdapter_provider [Gear.Climate] [Tracks] [StateAPI] [RegularityAPI] [MoldAPI] [StationAPI]
    [AlignAPI] [LocatorAPI] [Global.BaseAPI] [TransportAPI] [LiftAPI] [RetAPI] [Reduced.RateAPI] :
    TailAdapterAPI where
  works h _ d := (h.pump d).works

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Wedge.TailDeck.tailAdapter_provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Wedge.TailDeck
