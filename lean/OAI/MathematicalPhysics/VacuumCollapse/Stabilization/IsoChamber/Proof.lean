module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Basic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber.Rim
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Echo conjugacy

Take the orbit of a chamber isometry (given in arbitrary C² extensions)
under echo conjugation. Rim control gives compactness of isometry jets;
isolation from absence of infinitesimal isometries then forces a collision,
so the given isometry already respects a power of the echo. Reconstruction
also upgrades regularity of extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open SmoothBranching.Coord Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "M" => V 4
local notation "Jet" => M →L[ℝ] M
local notation "Met" => M → Mat 4 4

section

/-!
## Reconstructing an isometry from its jet

Transport an isometry jet along a straight segment, using the connection
equation. The transport reconstructs the isometry on the entire chamber;
the flow exists because of that very isometry. This also gives smooth
dependence on jet and endpoint throughout its domain, without requiring
a priori stability across the noncompact chamber.

We then derive isolation of the isometry jet of the identity when
there are no Killing fields. At a fixed basepoint (here 0), a tangent
to the set of *realized* self-isometry jets would differentiate the
reconstruction to give a Killing vector field: differentiate metric
preservation, using symmetry of the second derivative to pass through
the spacetime derivative. If this field vanishes, its first jet at 0
recovers the tangent, hence trivial too. By finite dimensionality this
gives isolation. Jet transport from other points, including on the
boundary, to 0 then gives a version allowing moving basepoints.
-/

local notation "Data" => M × (Jet)
local notation "State" => M × Data × M

/-- First jet. -/
def data (f : M → M) (x : M) : Data := (f x, fderiv ℝ f x)

def system (g h : Met) : ℝ × State → State := fun (_, x, (q, J), v) =>
  (v, (J v, accel g h x q J v), 0)

/-- Transport of jet to endpoint. Args `(start, jet, end)`. -/
def transport (g h : Met) (s : State) : Data :=
  ((ode univ (system g h)).flow 0 (s.1, s.2.1, s.2.2 - s.1) 1).2.1

section
variable [CurvatureAPI]
  {P r : ℝ} {m : ℕ} {g h : Met} {f : M → M} {x z : M}
  (hr : 0 < r) (hm : 2 ≤ m)
  (hg : Geometry m P r g) (hh : Geometry m P r h)
include hr hm hg hh

lemma reconstruct (hf : Preserves r g h f) (hx : x ∈ cylinder r) (hz : z ∈ cylinder r) :
    transport g h (x, data f x, z) = data f z ∧
      ContDiffAt ℝ (m - 1 : ℕ) (transport g h) (x, data f x, z) := by
  let k : ℕ∞ω := (m - 1 : ℕ)
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (by omega : 1 ≤ m - 1)
  have le : k + 1 ≤ m := by unfold k; exact_mod_cast (by omega : m - 1 + 1 ≤ m)
  have low : (1 : ℕ∞ω) ≤ m := hk.trans ((le_self_add).trans le)
  have cd : ContDiff ℝ k (system g h) :=
    contDiff_snd.snd.snd.prodMk (((contDiff_snd.snd.fst.snd.clm_apply contDiff_snd.snd.snd).prodMk
      (accel_cd hg.metric hh.metric le contDiff_snd.fst contDiff_snd.snd.fst.fst
        contDiff_snd.snd.fst.snd contDiff_snd.snd.snd)).prodMk contDiff_const)
  have good := ode_good_of_contDiff isOpen_univ (cd.of_le hk)
  let line : ℝ → M := AffineMap.lineMap x z
  let path : ℝ → State := fun t => (line t, data f (line t), z - x)
  have sol : (ode univ (system g h)).Sol path (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    refine ⟨mem_univ _, HasDerivAt.hasDerivWithinAt ?_⟩
    have mem := convex_cylinder.mapsTo_lineMap hx hz ht
    have vel : HasDerivAt line (z - x) t := AffineMap.hasDerivAt_lineMap
    have velF := (hf.diff mem).hasFDerivAt.comp_hasDerivAt t vel
    have velJ := (((hf.regular _ mem).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t vel
    rw [connection hf.pulls mem (uniqueDiff hr) ((hg.metric _).of_le low)
      ((hh.metric _).of_le low) (hf.regular _ mem)] at velJ
    exact vel.prodMk ((velF.prodMk velJ).prodMk (hasDerivAt_const t (z - x)))
  have initial : path 0 = (x, data f x, z - x) := by simp [path, line]
  constructor
  · have e := good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
    rw [initial] at e
    change ((ode _ _).flow 0 (x, data f x, z - x) 1).2.1 = _
    rw [e]
    simp [path, line]
  · let seed : State → ℝ × State × ℝ :=
      fun s => (0, (s.1, s.2.1, s.2.2 - s.1), 1)
    have cs : ContDiff ℝ k seed :=
      contDiff_const.prodMk ((contDiff_fst.prodMk (contDiff_snd.fst.prodMk
        (contDiff_snd.snd.sub contDiff_fst))).prodMk contDiff_const)
    have cf : ContDiffAt ℝ k (ode univ (system g h)).flowMap (seed (x, data f x, z)) :=
      good.contDiffAt_flowMap ⟨path, sol, initial⟩ hk (by simp [k]) (fun _ _ => cd.contDiffAt)
    exact (cf.comp _ cs.contDiffAt).snd.fst

lemma extend (hf : Preserves r g h f) :
    ∃ f', EqOn f' f (cylinder r) ∧ ∀ z ∈ cylinder r, ContDiffAt ℝ (m-1 : ℕ) f' z := by
  let s (z : M) := ((0 : M), data f 0, z)
  have rec' {z} (hz : z ∈ cylinder r) :=
    reconstruct hr hm hg hh hf (inside_sub (zero_inside hr)) hz
  have cs : ContDiff ℝ (m-1 : ℕ) s := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  exact ⟨fun z => (transport g h (s z)).1, fun z hz => congrArg Prod.fst (rec' hz).1,
    fun z hz => ((rec' hz).2.comp (f := s) z cs.contDiffAt).fst⟩

end

/-! ## Isolation from absence of infinitesimal isometries -/

section
open SmoothBranching.Extensions

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma Dt_eq {a b : E → F} {s : Set E} {p u : E}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hp : p ∈ s) (hu : u ∈ tangentConeAt ℝ s p) (he : EqOn a b s) :
    fderiv ℝ a p u = fderiv ℝ b p u :=
  ha.hasFDerivAt.hasFDerivWithinAt.unique_on
    (hb.hasFDerivAt.hasFDerivWithinAt.congr he (he hp)) hu

lemma Dleft {a : E × F → G} {p : E} {x : F}
    (ha : DifferentiableAt ℝ a (p, x)) (u : E) :
    fderiv ℝ (fun q => a (q, x)) p u = fderiv ℝ a (p, x) (u, 0) := by
  exact DFunLike.congr_fun (ha.hasFDerivAt.comp p (f := fun q => (q, x))
    ((hasFDerivAt_id p).prodMk (hasFDerivAt_const x p))).fderiv u

lemma Dright {a : E × F → G} {p : E} {x : F}
    (ha : DifferentiableAt ℝ a (p, x)) (v : F) :
    fderiv ℝ (fun y => a (p, y)) x v = fderiv ℝ a (p, x) (0, v) := by
  exact DFunLike.congr_fun
    (ha.hasFDerivAt.comp x ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))).fderiv v

lemma Deval {a : E → F} {x : E} (ha : DifferentiableAt ℝ (fderiv ℝ a) x) (u v : E) :
    fderiv ℝ (fun y => fderiv ℝ a y u) x v = fderiv ℝ (fderiv ℝ a) x v u := by
  rw [fderiv_clm_apply ha (differentiableAt_const u), fderiv_fun_const, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, zero_add]
  rfl

lemma exchange {a : E × F → G} {p : E} {x : F}
    (ha : ContDiffAt ℝ 3 a (p, x)) (u : E) (v : F) :
    fderiv ℝ (fun q => fderiv ℝ a (q, x) (0, v)) p u =
      fderiv ℝ (fun y => fderiv ℝ a (p, y) (u, 0)) x v := by
  have d := (ha.fderiv_right (m := 2) le_rfl).differentiableAt (by decide)
  rw [Dleft (d.clm_apply (differentiableAt_const (0, v))),
    Dright (d.clm_apply (differentiableAt_const (u, 0))), Deval d, Deval d]
  exact ha.isSymmSndFDerivAt (by simp; decide) _ _

/-- Infinitesimal isometry equation at one point. -/
lemma infinitesimal {s : Set E} {p u : E} {a : E × M → M} {x : M} {g : Met}
    (hp : p ∈ s) (hu : u ∈ tangentConeAt ℝ s p)
    (hg : DifferentiableAt ℝ g x) (ha : ContDiffAt ℝ 3 a (p, x))
    (base : a (p, x) = x)
    (jet : ∀ v, fderiv ℝ a (p, x) (0, v) = v)
    (inv : ∀ q ∈ s, ∀ v w, bil (g (a (q, x)))
      (fderiv ℝ a (q, x) (0, v)) (fderiv ℝ a (q, x) (0, w)) = bil (g x) v w) :
    lieDeriv (fun y => fderiv ℝ a (p, y) (u, 0)) g x = 0 := by
  refine bil_ext fun v w => ?_
  have d := ha.differentiableAt (by decide)
  have d' := (ha.fderiv_right (m := 2) le_rfl).differentiableAt (by decide)
  have slice : DifferentiableAt ℝ (fun q => (q, x)) p :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have dg : DifferentiableAt ℝ g (a (p, x)) := base.symm ▸ hg
  have cg : DifferentiableAt ℝ (fun q => g (a (q, x))) p :=
    dg.comp p (d.comp p slice)
  have cv (z : M) : DifferentiableAt ℝ (fun q => fderiv ℝ a (q, x) (0, z)) p :=
    (d'.comp p slice).clm_apply (differentiableAt_const _)
  have eq := Dt_eq (cg.bil (cv v) (cv w)) (differentiableAt_const (bil (g x) v w))
    hp hu fun _ h => inv _ h v w
  have chain : fderiv ℝ (fun q => g (a (q, x))) p =
      (fderiv ℝ g (a (p, x))).comp (fderiv ℝ (fun q => a (q, x)) p) :=
    fderiv_comp p dg (d.comp p slice)
  rw [fderiv_bil cg (cv v) (cv w), chain, ContinuousLinearMap.comp_apply,
    Dleft d, jet, jet, base, exchange ha, exchange ha, fderiv_fun_const] at eq
  rw [lieDeriv, add_bil, add_bil, ← bil_mulVec_left, ← bil_mulVec_right,
    jacmat_mulVec, jacmat_mulVec, zero_bil, ← add_assoc]
  exact eq

lemma rigid_data {s : Set (Data)} {p u : Data} {a : (Data) × M → M} {x : M}
    (hp : p ∈ s) (hu : u ∈ tangentConeAt ℝ s p)
    (ha : ContDiffAt ℝ 3 a (p, x))
    (param : ∀ q ∈ s, a (q, x) = q.1 ∧ ∀ v, fderiv ℝ a (q, x) (0, v) = q.2 v)
    (vanish : (fun y => fderiv ℝ a (p, y) (u, 0)) =ᶠ[𝓝 x] 0) :
    u = 0 := by
  have d := ha.differentiableAt (by decide)
  have d' := (ha.fderiv_right (m := 2) le_rfl).differentiableAt (by decide)
  have slice : DifferentiableAt ℝ (fun q => (q, x)) p :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_)
  · let L := ContinuousLinearMap.fst ℝ M (Jet)
    have e : L u = fderiv ℝ (fun q => a (q, x)) p u := by
      have he := Dt_eq (d.comp p slice) L.differentiableAt hp hu fun q h => (param q h).1
      rw [L.fderiv] at he
      exact he.symm
    rw [Dleft d] at e
    exact e.trans vanish.eq_of_nhds
  · let L : (Data) →L[ℝ] M :=
      (ContinuousLinearMap.apply ℝ M v).comp (ContinuousLinearMap.snd ℝ M (Jet))
    have cv : DifferentiableAt ℝ (fun q => fderiv ℝ a (q, x) (0, v)) p :=
      (d'.comp p slice).clm_apply (differentiableAt_const _)
    have e := Dt_eq cv L.differentiableAt hp hu fun q h => (param q h).2 v
    rw [L.fderiv, exchange ha, vanish.fderiv_eq, fderiv_zero] at e
    exact e.symm

lemma isolated_of_tangent [ProperSpace E] {s : Set E} {p : E}
    (h : ∀ u ∈ tangentConeAt ℝ s p, u = 0) : ∀ᶠ q in 𝓝 p, q ∈ s → q = p := by
  by_contra! contra
  obtain ⟨q, hq, hm⟩ := exists_seq_forall_of_frequently contra
  let d n := q n - p
  have hd : Tendsto d atTop (𝓝 0) :=
    (sub_self p) ▸ hq.sub_const p
  have ne (n) : ‖d n‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hm n).2)
  have unit (n) : ‖d n‖⁻¹ • d n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne n)]
  obtain ⟨u, hu, φ, mono, lim⟩ := (isCompact_sphere ..).tendsto_subseq unit
  have hit := mem_tangentConeAt_of_seq (x := p) (s := s) atTop
    (fun n => ‖d (φ n)‖⁻¹) (d ∘ φ) (hd.comp mono.tendsto_atTop)
    (Eventually.of_forall fun n => by simpa [d] using (hm (φ n)).1) lim
  rw [h u hit] at hu
  simp at hu

end

section
variable [Coord.KillingAPI]
  {r : ℝ} {g : Met}

def realized (r : ℝ) (g : Met) : Set (Data) :=
  {q | ∃ f, Preserves r g g f ∧ q = data f 0}

lemma isolated_aux (hr : 0 < r) (hg : ∀ x, IsMetricAt 2 g x)
    (hk : NoKilling g (inside r)) (a : (Data) × M → M)
    (recon : ∀ {f}, Preserves r g g f → ∀ x ∈ inside r,
      a (data f 0, x) = f x ∧ ContDiffAt ℝ 3 a (data f 0, x)) :
    ∀ᶠ q in 𝓝 (data id 0), q ∈ realized r g → q = data id 0 := by
  have jet {f} (hf : Preserves r g g f) (x) (hx : x ∈ inside r) (v) :
      fderiv ℝ a (data f 0, x) (0, v) = fderiv ℝ f x v := by
    have eq : (fun y => a (data f 0, y)) =ᶠ[𝓝 x] f :=
      (isOpen_inside.eventually_mem hx).mono fun y hy => (recon hf y hy).1
    rw [← Dright ((recon hf x hx).2.differentiableAt (by decide)), eq.fderiv_eq]
  let p := data id 0
  have id_ok : Preserves r g g id := .identity
  have hp : p ∈ realized r g := ⟨_, id_ok, rfl⟩
  have cd (x) (hx : x ∈ inside r) : ContDiffAt ℝ 3 a (p, x) :=
    (recon id_ok x hx).2
  refine isolated_of_tangent fun u hu => rigid_data hp hu (cd 0 (zero_inside hr)) ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨(recon hf 0 (zero_inside hr)).1, jet hf 0 (zero_inside hr)⟩
  let X := fun x => fderiv ℝ a (p, x) (u, 0)
  suffices vanish : EqOn X 0 (inside r) from
    vanish.eventuallyEq_of_mem (isOpen_inside.mem_nhds (zero_inside hr))
  refine (Coord.KillingAPI.vector_iff (fun x _ => hg x)).mp hk X 0 (fun _ => rfl) ?_ ?_
  · intro x hx
    exact (((cd x hx).fderiv_right (m := 2) le_rfl).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const
  rw [zero_smul]
  intro x hx
  refine infinitesimal hp hu ((hg x).contDiffAt.differentiableAt (by decide)) (cd x hx)
    (recon id_ok x hx).1 (fun v => ?_) ?_
  · exact (jet id_ok x hx v).trans (by rw [fderiv_id]; rfl)
  · rintro _ ⟨f, hf, rfl⟩ v w
    rw [(recon hf x hx).1, jet hf x hx, jet hf x hx]
    exact hf.invariant (inside_sub hx) v w

/-- A self-isometry sufficiently close to the identity in one jet (with
basepoint allowed to vary) is the identity. -/
lemma isolated [CurvatureAPI] {m : ℕ} {P : ℝ} {x : M}
    (hr : 0 < r) (hm : 4 ≤ m) (hg : Geometry m P r g)
    (hk : NoKilling g (inside r)) (hx : x ∈ cylinder r) :
    ∀ᶠ z in 𝓝 (x, data id x), z.1 ∈ cylinder r →
      ∀ f, Preserves r g g f → z.2 = data f z.1 → EqOn f id (cylinder r) := by
  have h2 : 2 ≤ m := by omega
  have h3 : (3 : ℕ∞ω) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : 3 ≤ m - 1)
  have h0 := inside_sub (zero_inside hr)
  have at_zero : ∀ᶠ q in 𝓝 (data id 0), q ∈ realized r g → q = data id 0 := by
    refine isolated_aux hr (fun x => (hg.metric x).of_le (by exact_mod_cast h2)) hk
      (fun z => (transport g g (0, z)).1) ?_
    intro f hf y hy
    have he := reconstruct hr h2 hg hg hf h0 (inside_sub hy)
    exact ⟨congrArg Prod.fst he.1,
      ((he.2.of_le h3).comp _ (contDiffAt_const.prodMk contDiffAt_id)).fst⟩
  have recId := reconstruct hr h2 hg hg .identity hx h0
  have lim : Tendsto (fun z : M × Data => transport g g (z.1, z.2, 0))
      (𝓝 (x, data id x)) (𝓝 (data id 0)) := by
    rw [← recId.1]
    exact recId.2.continuousAt.tendsto.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  filter_upwards [lim.eventually at_zero] with z hz hz1 f hf jet y hy
  rw [jet, (reconstruct hr h2 hg hg hf hz1 h0).1] at hz
  have d := (reconstruct hr h2 hg hg hf h0 hy).1
  rw [hz ⟨f, hf, rfl⟩, (reconstruct hr h2 hg hg .identity h0 hy).1] at d
  exact congrArg Prod.fst d.symm

end

end

section

/-! ## Proof of conjugacy -/

variable {m : ℕ} {P r : ℝ} {g h : Met} {f l : M → M} {x : M}

def shift (T : ℝ) (f : M → M) (x : M) : M := f (x + tx T 0) - tx T 0

lemma plus (hx : x ∈ cylinder r) (T : ℝ) : x + tx T 0 ∈ cylinder r := by
  show rad (sp _) ≤ r
  rwa [sp_add, sp_tx, add_zero]

lemma minus (hx : x ∈ cylinder r) (T : ℝ) : x - tx T 0 ∈ cylinder r := by
  show rad (sp _) ≤ r
  rwa [sp_sub, sp_tx, sub_zero]

lemma shift_ok (hg : Geometry m P r g) (hh : Geometry m P r h)
    (hf : Preserves r g h f) : Preserves r g h (shift P f) where
  maps _ hx := minus (hf.maps (plus hx _)) _
  edge x hx := by
    have h : x + tx P 0 ∈ rim r := by
      show rad (sp _) = r
      rwa [sp_add, sp_tx, add_zero]
    show rad (sp (_ - _)) = r
    rw [sp_sub, sp_tx, sub_zero]
    exact hf.edge h
  regular x hx := ((hf.regular _ (plus hx P)).comp x
    (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const
  pulls x hx := pulls_iff.mpr fun v w => by
    have d : fderiv ℝ (shift P f) x = fderiv ℝ f (x + tx P 0) :=
      (((hf.diff (plus hx P)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const
        (tx P 0))).sub_const (tx P 0)).fderiv
    apply mul_left_cancel₀ (Real.exp_ne_zero (2*P))
    rw [d, ← smul_bil, ← smul_bil, ← hh.echo, ← hg.echo, shift, sub_add_cancel]
    exact hf.invariant (plus hx P) v w

lemma pair_step (hg : Geometry m P r g) (hh : Geometry m P r h)
    (p : Pair r g h f l) : Pair r g h (shift P f) (shift P l) where
  fwd := shift_ok hg hh p.fwd
  bwd := shift_ok hh hg p.bwd
  roundtrip := by
    constructor
    · intro x hx
      rw [shift, shift, sub_add_cancel, p.symm.left (plus hx P), add_sub_cancel_right]
    · intro x hx
      rw [shift, shift, sub_add_cancel, p.left (plus hx P), add_sub_cancel_right]

lemma shift_zero (f : M → M) : shift 0 f = f := by
  ext
  simp [shift]

lemma shift_add (T S : ℝ) (f : M → M) :
    shift (T+S) f = shift S (shift T f) := by
  have e : (tx (T+S) 0 : M) = tx T 0 + tx S 0 := by rw [← tx_add, add_zero]
  funext x
  rw [shift, shift, shift, e, sub_sub, add_assoc (a := x), add_comm (tx S 0)]

lemma pair_shift (hg : Geometry m P r g) (hh : Geometry m P r h)
    (p : Pair r g h f l) (n : ℕ) : Pair r g h (shift (n*P) f) (shift (n*P) l) := by
  induction n with
  | zero =>
    rwa [Nat.cast_zero, zero_mul, shift_zero, shift_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shift_add, shift_add]
    exact pair_step hg hh ih

lemma shift_cancel {T S : ℝ} (eq : EqOn (shift T f) (shift S f) (cylinder r)) :
    ∀ x ∈ cylinder r, f (x + tx (S - T) 0) = f x + tx (S - T) 0 := by
  intro x hx
  rw [← sub_eq_iff_eq_add]
  show shift (S - T) f x = f x
  rw [sub_eq_add_neg, shift_add, shift, ← eq (plus hx (-T)), ← shift, ← shift_add,
    add_neg_cancel, shift_zero]

section
variable [CurvatureAPI] [Coord.KillingAPI]

lemma collision (hm : 4 ≤ m) (hP : 0 < P) (hr : 0 < r)
    (hg : Geometry m P r g) (hh : Geometry m P r h) (hk : NoKilling g (inside r))
    {F L : ℕ → M → M} (p : ∀ i, Pair r g h (F i) (L i)) {q : M} (hq : q ∈ rim r) :
    ∃ i j, i < j ∧ EqOn (F i) (F j) (cylinder r) := by
  let x i := L i q
  have mem (i) : x i ∈ rim r := (p i).bwd.edge hq
  let A i := fderiv ℝ (F i) (x i)
  let B i := fderiv ℝ (L i) q
  obtain ⟨_, _, C, bc⟩ := rim_control hr hP hg hh
  obtain ⟨a, b, D, bd⟩ := rim_control hr hP hh hg
  have bound (i) : (x i, A i, B i) ∈ band r (q 0 - a) (b + q 0) ×ˢ
      Metric.closedBall 0 C ×ˢ Metric.closedBall 0 D := by
    have back := bd (p i).symm q hq
    exact ⟨back.1, mem_closedBall_zero_iff.mpr (bc (p i) _ (mem i)).2,
      mem_closedBall_zero_iff.mpr back.2⟩
  obtain ⟨⟨y,U,V⟩, in_bound, φ, mono, lim⟩ :=
    ((band_compact ..).prod ((isCompact_closedBall ..).prod
      (isCompact_closedBall ..))).tendsto_subseq bound
  have hit i : F i (x i) = q := (p i).symm.left (rim_sub hq)
  have xl : Tendsto (x ∘ φ) atTop (𝓝 y) := lim.fst_nhds
  have al : Tendsto (A ∘ φ) atTop (𝓝 U) := lim.snd_nhds.fst_nhds
  have bl : Tendsto (B ∘ φ) atTop (𝓝 V) := lim.snd_nhds.snd_nhds
  have comp : Continuous (fun z : (Jet) × (Jet) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have inv : V.comp U = ContinuousLinearMap.id ℝ M := by
    apply tendsto_nhds_unique (comp.continuousAt.tendsto.comp (bl.prodMk_nhds al))
    refine tendsto_const_nhds.congr fun n => ?_
    have e := (p (φ n)).D_left hr (rim_sub (mem (φ n)))
    rw [hit] at e
    exact e.symm
  let z n := (x (φ n), x (φ (n+1)), (B (φ (n+1))).comp (A (φ n)))
  have lim_z : Tendsto z atTop (𝓝 (y, data id y)) := by
    rw [data, fderiv_id, ← inv]
    exact xl.prodMk_nhds ((xl.comp (tendsto_add_atTop_nat 1)).prodMk_nhds
      (comp.continuousAt.tendsto.comp ((bl.comp (tendsto_add_atTop_nat 1)).prodMk_nhds al)))
  obtain ⟨n, hn⟩ := (lim_z.eventually
    (isolated hr hm hg hk (rim_sub in_bound.1.1))).exists
  let i := φ n
  let j := φ (n+1)
  have hx := rim_sub (mem i)
  have eq : EqOn (L j ∘ F i) id (cylinder r) := by
    refine hn hx _ ((p j).bwd.comp (p i).fwd) ?_
    show (x j, (B j).comp (A i)) = data _ (x i)
    rw [data, fderiv_comp _ ((p j).bwd.diff ((p i).fwd.maps hx)) ((p i).fwd.diff hx),
      Function.comp_apply, hit]
  exact ⟨i, j, mono (Nat.lt_succ_self _), fun w hw =>
    ((p j).symm.left ((p i).fwd.maps hw)).symm.trans (congrArg (F j) (eq hw))⟩

lemma commutes (hm : 4 ≤ m) (hP : 0 < P) (hr : 0 < r)
    (hg : Geometry m P r g) (hh : Geometry m P r h) (hk : NoKilling g (inside r))
    (p : Pair r g h f l) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ cylinder r, f (x + tx (n*P) 0) = f x + tx (n*P) 0 := by
  have q : tx 0 (Pi.single 0 r) ∈ rim r := by
    show rad (sp _) = _
    simp [rad, Real.sqrt_mul_self hr.le]
  obtain ⟨i, j, lt, eq⟩ := collision hm hP hr hg hh hk (pair_shift hg hh p) q
  refine ⟨j-i, Nat.sub_pos_of_lt lt, ?_⟩
  rw [Nat.cast_sub lt.le, sub_mul]
  exact shift_cancel eq

end

/-- Existence form: given an isometry, there's one with an extension
of improved regularity and commuting with some echo power. -/
public theorem conjugacy [CurvatureAPI] [Coord.KillingAPI]
    (hm : 4 ≤ m) (hP : 0 < P) (hr : 0 < r)
    (hg : Geometry m P r g) (hh : Geometry m P r h)
    (hk : Coord.NoKilling g (inside r)) (hiso : Isometric r g h) :
    ∃ (n : ℕ), 0 < n ∧ ∃ f l, Pair r g h f l ∧
      Extends (m-1) (n*P) r f ∧ Extends (m-1) (n*P) r l := by
  obtain ⟨a, b, p⟩ := hiso
  have le : 2 ≤ m := by omega
  have le' : (2 : ℕ∞ω) ≤ (m - 1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m - 1)
  obtain ⟨f, ef, cf⟩ := extend hr le hg hh p.fwd
  obtain ⟨l, el, cl⟩ := extend hr le hh hg p.bwd
  have q : Pair r g h f l := by
    refine ⟨p.fwd.congr hr ef (fun x hx => (cf x hx).of_le le'),
      p.bwd.congr hr el (fun x hx => (cl x hx).of_le le'),
      (fun x hx => ?_), (fun x hx => ?_)⟩
    · rw [el hx, ef (p.bwd.maps hx), p.symm.left hx]
    · rw [ef hx, el (p.fwd.maps hx), p.left hx]
  obtain ⟨n, pos, eq⟩ := commutes hm hP hr hg hh hk q
  refine ⟨n, pos, f, l, q, ⟨cf, fun _ => q.detects hr, eq⟩,
    ⟨cl, fun _ => q.symm.detects hr, fun x hx => ?_⟩⟩
  have e := q.left (plus (q.bwd.maps hx) (n*P))
  rwa [eq _ (q.bwd.maps hx), q.symm.left hx] at e

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IsoChamber
