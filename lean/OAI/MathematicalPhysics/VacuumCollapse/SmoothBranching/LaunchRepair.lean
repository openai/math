module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Splice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESobolevBridge

/-!
# Local supported repair on converging disk data

This packages the torus solver (Zd1) for use in several constraint splices.

* We first recall the local behavior of the constraint residual under
  convergence.
* We address a local source-repair problem. Use a fixed periodic
  compression map to bring in data for the solver. With an interior
  no-adjoint-patch at the reference data, the solver delivers corrections,
  identically zero outside a prescribed shell or disk, with high norm
  estimates and continuous dependence (with loss).
* A disk splice: change the residual to zero on the inner disk, leaving
  the innermost core alone when it already solves. Obtain repairs tending
  to zero in fixed norms, smooth when the data are smooth. Keep the
  polynomial estimates at every order; they can be chosen uniformly
  on a neighborhood of the reference patch.
* An application with vanishing first-order residual on a band: here
  we want to leave a given first-order variation intact.
* An extension variant, routing the splice through smooth data.
* The full two-stage splice used in preparing launch data.

In the local repair arguments all data and witnesses are local to the disk;
their extensions (if any) need not be vacuum or even controlled.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

/-! ## Convergence and constraints -/

namespace TendsCAt

open Coord

variable {ι : Type*} {l : Filter ι} {k m : ℕ∞ω}

section
variable {n : ℕ} {f s : ι → V n → Mat n n} {g d : V n → Mat n n} {x : V n}

lemma ricci_flat (h : TendsCAt m l f g x) (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun j => ricci (f j)) (ricci g) x := by
  have r := h.riemannUp hm hd
  exact pi fun j => pi fun u => sum (s := Finset.univ) fun a _ =>
    (((r.apply a).apply j).apply a).apply u

lemma scalar_flat (h : TendsCAt m l f g x) (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun j => scalar (f j)) (scalar g) x := by
  have r := h.ricci_flat hm hd
  have hi := (h.of_le ((self_le_add_right _ _).trans hm)).post
    (contDiffAt_id.matrix_inv hd)
  exact sum fun _ _ => sum fun _ _ => (hi.matrix_elem _ _).mul (r.matrix_elem _ _)

lemma nabla_flat (h : TendsCAt m l f g x) (hs : TendsCAt m l s d x)
    (hm : k + 1 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun j => nabla (f j) (s j)) (nabla g d) x := by
  have hc := h.christ hm hd
  have c a b c := ((hc.apply a).apply b).apply c
  have p (a) : TendsCAt k l (fun j => pd a (s j)) (pd a d) x :=
    (hs.fderiv_right hm).clm_apply tendsCAt_fixed
  have t := hs.of_le ((self_le_add_right _ _).trans hm)
  exact pi fun i => pi fun j => pi fun u => ((p i).matrix_elem j u).sub (sum fun _ _ =>
    ((c _ _ _).mul (t.matrix_elem _ _)).add ((c _ _ _).mul (t.matrix_elem _ _)))

private theorem tr_mat (h : TendsCAt k l f g x) :
    TendsCAt k l (fun j y => (f j y).trace) (fun y => (g y).trace) x :=
  sum (s := Finset.univ) fun i _ => h.matrix_elem i i

lemma ham_flat (h : TendsCAt m l f g x) (hs : TendsCAt k l s d x)
    (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun j => ham (f j) (s j)) (ham g d) x := by
  have ha := ((h.of_le ((self_le_add_right _ _).trans hm)).prodMk hs).post
    ((contDiffAt_id.fst.matrix_inv (by exact hd)).matrix_mul contDiffAt_id.snd)
  exact ((h.scalar_flat hm hd).add (ha.tr_mat.pow 2)).sub
    (ha.post (contDiffAt_id.matrix_mul contDiffAt_id)).tr_mat

lemma mom_flat (h : TendsCAt m l f g x) (hs : TendsCAt m l s d x)
    (hm : k + 1 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun j => mom (f j) (s j)) (mom g d) x := by
  have hn := h.nabla_flat hs hm hd
  have hi := (h.of_le ((self_le_add_right _ _).trans hm)).post (contDiffAt_id.matrix_inv hd)
  exact pi fun _ => sum fun _ _ => sum fun _ _ =>
    (hi.matrix_elem _ _).mul ((((hn.apply _).apply _).apply _).sub
      (((hn.apply _).apply _).apply _))

end

open Constraint

lemma constraintResidual {v : ι → Data} {d : Data} {x}
    (h : TendsCAt m l v d x) (hm : k + 2 ≤ m) (hd : (d.h x).det ≠ 0) (Λ : ℝ) :
    TendsCAt k l (fun i => Res Λ (v i)) (Res Λ d) x := by
  have lo := h.of_le ((self_le_add_right _ _).trans hm)
  have hh := h.fst.ham_flat lo.snd hm hd
  have hmom := h.fst.mom_flat h.snd ((add_le_add le_rfl (by norm_num)).trans hm) hd
  exact ((lo.fst.post contDiffAt_id.matrix_det).neg.mul (hh.sub tendsCAt_fixed)).prodMk
    ((lo.fst.prodMk hmom).post
      ((contDiffAt_id.fst.matrix_inv (by exact hd)).matrix_mulVec contDiffAt_id.snd))

end TendsCAt

namespace Constraint.Repair

open PDE

variable {v w : Data} {x : V 3}

lemma res_congr [SecondAPI] (Λ : ℝ) (he : v =ᶠ[𝓝 x] w) :
    Res Λ v x = Res Λ w x := by
  have hh : fst v =ᶠ[𝓝 x] fst w := he.mono fun _ hy => congrArg Prod.fst hy
  have hk : snd v =ᶠ[𝓝 x] snd w := he.mono fun _ hy => congrArg Prod.snd hy
  rw [Res, Res, Coord.ham_congr hh hk, Coord.mom_congr hh hk, hh.self_of_nhds]

private lemma det_ne (h : v.ValidAt x) : (v.h x).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp h.pos.isUnit).ne_zero

lemma res_zero_iff (h : v.ValidAt x) : Res 0 v x = 0 ↔ v.VacAt x := by
  rw [Res]
  change (_, _) = ((0 : ℝ), (0 : V 3)) ↔ _
  have hm := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr h.pos.isUnit)
  rw [show fst v = v.h from rfl, Prod.mk.injEq, mul_zero, sub_zero,
    mul_eq_zero_iff_left (neg_ne_zero.mpr (det_ne h)),
    hm.eq_iff' (Matrix.mulVec_zero _)]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h, h₁, h₂⟩, fun g => ⟨g.ham, g.mom⟩⟩

lemma res_zero_of (h : v.VacAt x) : Res 0 v x = 0 := (res_zero_iff h.toValidAt).mpr h

lemma valid_iff : Valid v ↔ ∀ x, v.ValidAt x :=
  ⟨fun h x => ⟨h.2 x, (h.1 x).2⟩, fun h => ⟨fun x => ⟨(h x).pos.1, (h x).symm⟩, fun x => (h x).pos⟩⟩

/-! ## Support region -/

/-- All radii are in coordinates with the unit cube as period.
We work within `disk r` and support corrections in the shell `a ≤ rad ≤ b`.
Use `a < 0` for a solid ball. -/
structure Layout (a b r : ℝ) : Prop where
  ne : a ≠ 0
  pos : 0 < b
  lt : a < b
  room : b < r
  small : r < 1 / 2

def disk (r : ℝ) : Set (V 3) := {x | rad x ≤ r}

def ring (a b : ℝ) : Set (V 3) := rad ⁻¹' Icc a b

variable {a b c r s : ℝ} {k : ℕ}

lemma closed_ring : IsClosed (ring a b) :=
  isClosed_Icc.preimage continuous_rad

def Clear (a b : ℝ) (w : Data) : Prop :=
  ∃ U : Set (V 3), U.Nonempty ∧ IsOpen U ∧ U ⊆ rad ⁻¹' Ioo a b ∧
    ∀ y, AdjKernel 0 w y U → EqOn y 0 U

structure Patch (a b r : ℝ) (w : Data) : Prop where
  valid : ∀ x ∈ disk r, w.ValidAt x
  cd : ∀ x ∈ disk r, ContDiffAt ℝ 48 w x
  clear : Clear a b w

variable {E : Type*}

section Support
variable [Zero E] {g : V 3 → E}

/-- Vanishing off a closed support means vanishing of the germ. -/
lemma germ_zero {D : Set (V 3)} (hc : IsClosed D) (hg : Function.support g ⊆ D)
    (hx : x ∉ D) : g =ᶠ[𝓝 x] 0 :=
  (hc.isOpen_compl.eventually_mem hx).mono fun _ hy => not_ne_iff.mp fun hn => hy (hg hn)

def singleHit (a b : ℝ) (g : V 3 → E) : V 3 → E :=
  (ring a b).indicator g

lemma support_singleHit :
    Function.support (singleHit a b g) ⊆ ring a b :=
  support_indicator_subset

variable (L : Layout a b r)
include L

private lemma singleHit_eq (hg : Function.support g ⊆ shell a b) (hx : x ∈ disk r) :
    singleHit a b g =ᶠ[𝓝 x] g := by
  have hs : rad x < 1 / 2 := lt_of_le_of_lt hx L.small
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_lt_nhds hs)]
    with y hy
  by_cases hm : y ∈ ring a b
  · exact indicator_of_mem hm _
  rw [singleHit, indicator_of_notMem hm]
  exact (not_ne_iff.mp fun hn =>
    hm ((mem_shell_iff_of_lt (L.room.trans L.small) hy).mp (hg hn))).symm

lemma periodize_supp (hg : Function.support g ⊆ ring a b) :
    Function.support (periodize g) ⊆ shell a b :=
  fun _ hx => (mem_shell_iff (L.room.trans L.small)).mpr (hg hx)

end Support

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extend_cBall {g : V 3 → E} {D : Set (V 3)}
    (hc : IsClosed D) (hg : Function.support g ⊆ D) (h : CBall k D g s) :
    CBall k univ g s := by
  refine CBall.of_singleton h.nonneg fun x _ => ?_
  by_cases hx : x ∈ D
  · exact h.singleton hx
  exact (CBall.zero.mono h.nonneg).congr_nhds (by rintro _ rfl; exact germ_zero hc hg hx)

namespace Layout

variable (L : Layout a b r)
include L

lemma sub : ring a b ⊆ disk r := fun _ hx => hx.2.trans L.room.le

lemma cBall_single {g : V 3 → E} (hg : Function.support g ⊆ shell a b)
    (h : CBall k univ g s) :
    CBall k univ (singleHit a b g) s :=
  extend_cBall closed_ring support_singleHit
    ((h.restrict (subset_univ _)).congr_nhds fun _ hx => singleHit_eq L hg (L.sub hx))

private lemma cone : ConeFamily {shell a b} :=
  coneFamily_shell L.ne L.pos (L.room.trans L.small) L.lt

private lemma cBall_per {g : V 3 → E} (hg : Function.support g ⊆ ring a b)
    (h : CBall k (disk r) g s) :
    CBall k univ (periodize g) s := by
  apply extend_cBall (L.cone.closed rfl) (periodize_supp L hg)
  refine CBall.of_singleton h.nonneg fun x hx => ?_
  obtain ⟨n, hx⟩ := hx
  have hx' := L.sub hx
  have hz : ‖x + latt n‖ < 1 / 2 := (norm_le_rad _).trans_lt (lt_of_le_of_lt hx' L.small)
  refine ((h.comp_add_right (latt n)).singleton hx').congr_nhds ?_
  rintro _ rfl
  exact (reduce_eventuallyEq hz).mono fun _ he => congrArg g he

end Layout

/-! ## Preparing a compressed problem -/

variable {p : V 3 → V 3} {f : Source}

lemma compressed_valid (hp : DiskCompression b r p)
    (hv : ∀ x ∈ disk r, v.ValidAt x) : Valid (v ∘ p) :=
  valid_iff.mpr fun x => let h := hv _ (hp.range x).le; ⟨h.pos, h.symm⟩

private lemma pairBall_of (h : HBall (k + 1) v s) : PairBall k v s :=
  ⟨h.fst, h.snd.lower (Nat.le_succ k)⟩

lemma compressed_bounds (L : Layout a b r) (hp : DiskCompression b r p) (m : ℕ) :
    ∃ C > 0,
      (∀ (v : Data) s, CBall (m + 2) (disk r) v s → PairBall (m + 1) (v ∘ p) (C * s)) ∧
      (∀ (f : Source), Function.support f ⊆ ring a b →
        ∀ s, CBall m (disk r) f s → HBall m (periodize f) (C * s)) := by
  obtain ⟨d, hd⟩ := hp.per.exists_cBall (m := m + 2) (hp.cd.of_le (WithTop.coe_le_coe.mpr le_top))
  let B := ((m + 2).factorial : ℝ) * max 1 d ^ (m + 2)
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨max (2^(m + 2) * B) (2^m), lt_max_of_lt_right (by positivity), ?_, ?_⟩
  · intro v s hs
    have h (x) := hs.contDiffAt _ (hp.range x).le
    have comp : CBall (m + 2) univ (v ∘ p) (B * s) := by
      refine ⟨mul_nonneg hB hs.nonneg,
        fun x hx => (h x).comp x (hd.contDiffAt x hx), fun x hx => ?_⟩
      unfold B
      rw [mul_right_comm]
      exact (jnorm_comp (h x) (hd.contDiffAt x hx)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hs.bound _ (hp.range x).le) (by positivity))
        (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (hd.bound x hx)) _)
        (by positivity) (mul_nonneg (by positivity) hs.nonneg))
    refine pairBall_of ((comp.hBall (hp.per.comp _)).mono ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hs.nonneg
  · intro f hf s hs
    exact ((L.cBall_per hf hs).hBall (isPeriodic_periodize f)).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) hs.nonneg)

lemma patch_solver [API] [Adj.API] (L : Layout a b r) (hp : DiskCompression b r p)
    (hw : Patch a b r w) :
    HasSolver 0 (w ∘ p) {shell a b} (fun _ => univ) := by
  have cd : ContDiff ℝ 48 (w ∘ p) :=
    contDiff_iff_contDiffAt.mpr fun x => (hw.cd _ (hp.range x).le).comp x
      (hp.cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hpw := hp.per.comp w
  have hv := compressed_valid hp hw.valid
  refine API.full _ _ _ hv ?_ L.cone
    (Adj.API.witness hpw cd hv (isPeriodic_shell _ _) ?_)
  · obtain ⟨_, h⟩ := hpw.exists_cBall (m := 8) (cd.of_le (by norm_num))
    exact ⟨_, pairBall_of (h.hBall hpw)⟩
  · obtain ⟨U, hn, ho, hsub, hw⟩ := hw.clear
    refine adjWitness_shell L.ne L.pos L.lt hn ho hsub fun y hy =>
      hw y (hy.congr ho (fun x hx => ?_))
    exact congrArg w (hp.eq x (hsub hx).2.le).self_of_nhds

/-! ## Local source solver -/

/-- Output conditions for a single repair with prescribed source.
The new data are `v + h`. -/
structure Corrects (a b r : ℝ) (v : Data) (f : Source) (h : Data) (R : ℕ → Rate) : Prop where
  support : Function.support h ⊆ ring a b
  valid : ∀ x ∈ disk r, (v + h).ValidAt x
  res : Res 0 (v + h) = Res 0 v + f
  estimate (k : ℕ) {s t : ℝ} : t ≤ s →
    CBall (k + 8) (disk r) v s → CBall (k + 6) (disk r) f t →
    CBall k univ h (R k s * t)

section Compressed
variable {δ : ℝ} {z : ℝ → Data → Source → Data}

/-- Return from the torus solve; true residual and positivity. -/
lemma release [SecondAPI] (L : Layout a b r) (hp : DiskCompression b r p)
    (hv : ∀ x ∈ disk r, v.ValidAt x) (hf : Function.support f ⊆ ring a b)
    (hs : Function.support (w - v ∘ p) ⊆ shell a b)
    (ha : Valid w) (he : EqOn (Res 0 w) (Res 0 (v ∘ p) + periodize f) univ) :
    let h := singleHit a b (w - v ∘ p)
    (∀ x ∈ disk r, (v + h).ValidAt x) ∧ Res 0 (v + h) = Res 0 v + f := by
  intro h
  have off {x} (hx : x ∉ ring a b) : v + h =ᶠ[𝓝 x] v :=
    (germ_zero closed_ring support_singleHit hx).mono fun y (hy : h y = 0) =>
      by rw [Pi.add_apply, hy, add_zero]
  have eq {x} (hx : x ∈ ring a b) : v ∘ p =ᶠ[𝓝 x] v :=
    (hp.eq x hx.2).mono fun _ => congrArg v
  have inner {x} (hx : x ∈ ring a b) : v + h =ᶠ[𝓝 x] w := by
    filter_upwards [singleHit_eq L hs (L.sub hx), eq hx] with y (hy : h y = _) he
    rw [Pi.add_apply, hy, Pi.sub_apply, he, add_sub_cancel]
  constructor
  · intro x hx
    by_cases h : x ∈ ring a b
    · exact (valid_iff.mp ha x).congr (inner h).self_of_nhds
    · exact (hv x hx).congr (off h).self_of_nhds
  funext x
  by_cases hx : x ∈ ring a b
  · have hn : ‖x‖ < 1 / 2 := (norm_le_rad x).trans_lt (lt_of_le_of_lt (L.sub hx) L.small)
    rw [res_congr 0 (inner hx), he (mem_univ x), Pi.add_apply,
      res_congr 0 (eq hx), periodize_eq f hn, Pi.add_apply]
  · have hz : f x = 0 := (germ_zero closed_ring hf hx).self_of_nhds
    rw [res_congr 0 (off hx), Pi.add_apply, hz, add_zero]

lemma released_bound (L : Layout a b r) (hp : DiskCompression b r p)
    (hz : Solves 0 (w ∘ p) {shell a b} (fun _ => univ) δ z) (hδ : 0 < δ) (k : ℕ) :
    ∃ R : Rate, ∀ {v f s t}, Function.support f ⊆ ring a b →
      Input (w ∘ p) (shell a b) δ (v ∘ p) (periodize f) →
      t ≤ s → CBall (k + 8) (disk r) v s → CBall (k + 6) (disk r) f t →
      CBall k univ (singleHit a b (z 0 (v ∘ p) (periodize f) - v ∘ p)) (R s * t) := by
  obtain ⟨C, hC, cv, cf⟩ := compressed_bounds L hp (k + 6)
  obtain ⟨B, hB⟩ := hz.estimate (k + 6) (by omega)
  have hc : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ.le
  have hK := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k) embConst_pos.le
  let cR := Rate.const C hC.le
  refine ⟨Rate.const _ hK * (B.comp (cR * Rate.X) * cR), ?_⟩
  intro v f s t hs hi ht hv hf
  have h1 := hB.bound rfl hc hi (cv v s hv) (cf f hs s (hf.mono ht)) (cf f hs t hf)
  apply L.cBall_single (hz.support rfl hc hi)
  have h2 := (h1.1.lower (Nat.le_succ _)).prodMk_same h1.2
  simp only [cR, Rate.mul_apply, Rate.comp_apply, Rate.const_apply, Rate.X_apply]
  rw [mul_assoc, mul_assoc (B.toFun _)]
  exact h2.cBall (by omega)

end Compressed

variable {δ : ℝ} {R : ℕ → Rate}

lemma compact_disk (r : ℝ) : IsCompact (disk r) := isCompact_rad_le r

section Solver

structure Ready (a b r : ℝ) (w : Data) (δ : ℝ) (v : Data) (f : Source) : Prop where
  valid : ∀ x ∈ disk r, v.ValidAt x
  near : CBall 8 (disk r) (v - w) δ
  supp : Function.support f ⊆ ring a b
  small : CBall 6 (disk r) f δ

def Box (r : ℝ) (k : ℕ) (v : Data) (f : Source) (s : ℝ) : Prop :=
  CBall (k + 8) (disk r) v s ∧ CBall (k + 6) (disk r) f s

structure Solver (a b r : ℝ) (w : Data) (δ : ℝ) (R : ℕ → Rate)
    (F : Data → Source → Data) : Prop where
  pos : 0 < δ
  correct {v : Data} {f : Source} : Ready a b r w δ v f → Corrects a b r v f (F v f) R
  lip (k : ℕ) (s : ℝ) : ∃ C : ℝ, ∀ {v v' f f' t},
    Ready a b r w δ v f → Ready a b r w δ v' f' →
    Box r k v f s → Box r k v' f' s → Box r k (v' - v) (f' - f) t →
    CBall k univ (F v' f' - F v f) (C * t)

private lemma both {v : Data} {s : ℝ} (h : PairBall k v s) : HBall k v s :=
  (h.1.lower (Nat.le_succ _)).prodMk_same h.2

private lemma hit_sub (a b) (v w : Data) :
    singleHit a b v - singleHit a b w = singleHit a b (v - w) :=
  (indicator_sub _ v w).symm

lemma solve [API] [Adj.API] [SecondAPI] (L : Layout a b r) (hw : Patch a b r w) :
    ∃ δ R F, Solver a b r w δ R F := by
  obtain ⟨p, hp⟩ := exists_diskCompression L.room (L.pos.trans L.room) L.small
  obtain ⟨δ, hδ, z, hz⟩ := patch_solver L hp hw
  choose R hR using released_bound L hp hz hδ
  obtain ⟨c, hc, hv, hf⟩ := compressed_bounds L hp 6
  have he : c * (δ / c) = δ := mul_div_cancel₀ δ hc.ne'
  have hb : |(0 : ℝ) - 0| ≤ δ := by simpa using hδ.le
  have hi {v f} (h : Ready a b r w (δ / c) v f) :
      Input (w ∘ p) (Constraint.shell a b) δ (v ∘ p) (periodize f) :=
    ⟨compressed_valid hp h.valid, he ▸ hv _ _ h.near,
      he ▸ hf _ h.supp _ h.small, periodize_supp L h.supp⟩
  let g (v : Data) f := z 0 (v ∘ p) (periodize f) - v ∘ p
  have hs {v f} (h : Ready a b r w (δ / c) v f) :
      Function.support (g v f) ⊆ Constraint.shell a b := hz.support rfl hb (hi h)
  refine ⟨δ / c, R, fun v f => singleHit a b (g v f), div_pos hδ hc, ?_, ?_⟩
  · intro v f h
    have rel := release L hp h.valid h.supp (hs h) (hz.valid rfl hb (hi h)) (hz.res rfl hb (hi h))
    exact ⟨support_singleHit, rel.1, rel.2, fun k => hR k h.supp (hi h)⟩
  · intro k s
    -- Transfer the pair estimate for compressed data.
    obtain ⟨C, -, mv, mf⟩ := compressed_bounds L hp (k + 6)
    obtain ⟨B, hB⟩ := hz.estimate (k + 6) (by omega)
    refine ⟨3 ^ k * embConst * (B (C * s) * C + C), ?_⟩
    intro v v' f f' t h h' u u' d
    have dv := mv _ _ d.1
    have dz := hB.lip rfl hb hb (hi h) (hi h')
      (mv _ _ u.1) (mf _ h.supp _ u.2) (mv _ _ u'.1) (mf _ h'.supp _ u'.2)
      (by simpa using dv.nonneg) dv
      (mf _ ((Function.support_sub ..).trans (union_subset h'.supp h.supp)) _ d.2)
    rw [hit_sub]
    refine L.cBall_single ?_ ?_
    · exact (Function.support_sub ..).trans (union_subset (hs h') (hs h))
    unfold g
    rw [sub_sub_sub_comm, mul_assoc, add_mul, mul_assoc (B.toFun _)]
    exact ((both dz).sub (both dv)).cBall (by omega)

variable {F : Data → Source → Data}
variable {ι : Type*} {l : Filter ι}

private lemma tiny (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ t > 0, t ≤ 1 ∧ C * t ≤ ε := by
  have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have m := h.const_mul C
  rw [mul_zero] at m
  exact (eventually_mem_nhdsWithin.and
    ((h.eventually (ge_mem_nhds one_pos)).and (m.eventually (ge_mem_nhds hε)))).exists

-- Continuity using k + 8 derivatives of input data, k + 6 of source.

lemma Solver.tends (S : Solver a b r w δ R F) {v : ι → Data} {f : ι → Source} {y g}
    (hy : Ready a b r w δ y g) (hi : ∀ᶠ i in l, Ready a b r w δ (v i) (f i))
    (hv : TendsCOn (k + 8 : ℕ) l v y (disk r))
    (hf : TendsCOn (k + 6 : ℕ) l f g (disk r)) :
    TendsCOn k l (fun i => F (v i) (f i)) (F y g) univ := by
  have hc := compact_disk r
  obtain ⟨s, bs⟩ : ∃ s, Box r k y g s := by
    obtain ⟨s, b⟩ := exists_cBall hc fun x hx => (hv x hx).contDiffAt
    obtain ⟨t, c⟩ := exists_cBall hc fun x hx => (hf x hx).contDiffAt
    exact ⟨_, b.mono (le_max_left s t), c.mono (le_max_right ..)⟩
  refine TendsCOn.of_sub_limit (Shrinks.cBall_tendsCOn ?_ isOpen_univ)
    ((S.correct hy).estimate k le_rfl bs.1 bs.2).contDiffAt
  have hs : s ≤ 1 + s := le_add_of_nonneg_left zero_le_one
  obtain ⟨C, hC⟩ := S.lip k (1 + s)
  intro ε hε
  obtain ⟨t, ht, ht1, htε⟩ := tiny C hε
  filter_upwards [hi, hv.shrinks_cBall_sub le_rfl hc t ht, hf.shrinks_cBall_sub le_rfl hc t ht]
    with i ri dv df
  refine (hC hy ri ⟨bs.1.mono hs, bs.2.mono hs⟩ ⟨?_, ?_⟩ ⟨dv, df⟩).mono htε
  · simpa only [sub_add_cancel] using (dv.mono ht1).add bs.1
  · simpa only [sub_add_cancel] using (df.mono ht1).add bs.2

lemma Solver.center (S : Solver a b r w δ R F) (hw : Patch a b r w) :
    Ready a b r w δ w 0 ∧ F w 0 = 0 := by
  have h : Ready a b r w δ w 0 :=
    ⟨hw.valid, by rw [sub_self]; exact CBall.zero.mono S.pos.le,
      by simp, CBall.zero.mono S.pos.le⟩
  obtain ⟨s, bs⟩ := exists_cBall (k := 8) (compact_disk r) fun x hx =>
    (hw.cd x hx).of_le (by decide)
  refine ⟨h, funext fun x => ?_⟩
  simpa using ((S.correct h).estimate 0 bs.nonneg bs CBall.zero).norm_le (mem_univ x)

end Solver

/-! ## Repair along a sequence

Allow an error scale: if the source is little-o of the scale then so is
the correction.
-/

lemma Corrects.smooth {h} (hi : Corrects a b r v f h R)
    (hv : ∀ x ∈ disk r, ContDiffAt ℝ ∞ v x) (hf : ∀ x ∈ disk r, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ h := by
  refine contDiff_infty.mpr fun k => ?_
  obtain ⟨s, hs⟩ := exists_cBall (k := k + 8) (compact_disk r) fun x hx =>
    (hv x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨t, ht⟩ := exists_cBall (k := k + 6) (compact_disk r) fun x hx =>
    (hf x hx).of_le (WithTop.coe_le_coe.mpr le_top)
  exact (hi.estimate k (le_max_right s t) (hs.mono (le_max_left ..)) ht).contDiff

private lemma rescale_bound {t : ℝ} {g : V 3 → E}
    (h : CBall k (disk r) (t⁻¹ • g) s) (ht : 0 < t) :
    CBall k (disk r) g (t * s) := by
  simpa only [abs_of_pos ht, smul_inv_smul₀ ht.ne'] using h.smul t

private lemma of_rescale_bound {t : ℝ} {g : V 3 → E}
    (h : CBall k (disk r) (t⁻¹ • g) s) (ht : t ∈ Ioc 0 1) : CBall k (disk r) g s :=
  (rescale_bound h ht.1).mono (mul_le_of_le_one_left h.nonneg ht.2)

variable {ι : Type*} {l : Filter ι}

private lemma shrinks_scaled {t : ι → ℝ} (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1)
    {v h : ι → Data} {f : ι → Source}
    (hv : Good (CBall (k + 8) (disk r)) l v)
    (hf : Shrinks (CBall (k + 6) (disk r)) l (fun i => (t i)⁻¹ • f i))
    (hi : ∀ᶠ i in l, Corrects a b r (v i) (f i) (h i) R) :
    Shrinks (CBall k univ) l (fun i => (t i)⁻¹ • h i) := by
  obtain ⟨p, hp, hv⟩ := good_iff.mp hv
  have hc := (R k).nonneg hp.le
  intro ε hε
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hp (div_pos hε
    (add_pos_of_nonneg_of_pos hc one_pos)))
  obtain ⟨hsp, hsc⟩ := lt_min_iff.mp hs'
  have hse : R k p * s ≤ ε := by
    linarith only [(lt_div_iff₀ (by positivity)).mp hsc, hs]
  filter_upwards [ht, hv, hf s hs, hi] with i ht hv hf hi
  have he : t i * s ≤ p := (mul_le_of_le_one_left hs.le ht.2).trans hsp.le
  refine ((hi.estimate k he hv (rescale_bound hf ht.1)).smul _).mono ?_
  rw [abs_of_pos (inv_pos.mpr ht.1), mul_left_comm, inv_mul_cancel_left₀ ht.1.ne']
  exact hse

private lemma Solver.seq {F : Data → Source → Data} {t : ι → ℝ} (S : Solver a b r w δ R F)
    (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1)
    {v : ι → Data} {e : Data} {f : ι → Source}
    (hv : TendsCOn (k + 8 : ℕ) l v e (disk r))
    (he : CBall 8 (disk r) (e - w) (δ / 2))
    (hf : TendsCOn (k + 6 : ℕ) l (fun i => (t i)⁻¹ • f i) 0 (disk r))
    (ha : ∀ᶠ i in l, ∀ x ∈ disk r, (v i).ValidAt x)
    (hs : ∀ᶠ i in l, Function.support (f i) ⊆ ring a b) :
    Shrinks (CBall k univ) l (fun i => (t i)⁻¹ • F (v i) (f i)) ∧
      ∀ᶠ i in l, Ready a b r w δ (v i) (f i) := by
  have hδ := S.pos
  have vg := hv.good_cBall le_rfl (compact_disk _)
  have vd := hv.shrinks_cBall_sub le_rfl (compact_disk _)
  have sf := hf.shrinks_cBall le_rfl (compact_disk _)
  suffices hx : ∀ᶠ i in l, Ready a b r w δ (v i) (f i) by
    exact ⟨shrinks_scaled ht vg sf (hx.mono fun _ => S.correct), hx⟩
  filter_upwards [vd _ (half_pos hδ), ht, sf δ hδ, ha, hs] with i hd ht hf ha hs
  refine ⟨ha, ?_, hs, (of_rescale_bound hf ht).lower (by omega)⟩
  simpa only [sub_add_sub_cancel, add_halves] using
    (hd.lower (by omega : 8 ≤ k + 8)).add he

/-! ## Repair up to a radius -/

/-- Raw-data splice. If the residual already vanishes inside the shell,
we can correct supported within the shell. Require exact vacuum up to
`c` and also preserve it where it holds farther out. -/
structure Fix (a b r c : ℝ) (v h : Data) (R : ℕ → Rate) : Prop where
  support : Function.support h ⊆ ring a b
  valid : ∀ x ∈ disk r, (v + h).ValidAt x
  core : ∀ x ∈ disk c, (v + h).VacAt x
  keep : ∀ x, v.VacAt x → (v + h).VacAt x
  smooth : (∀ x ∈ disk r, ContDiffAt ℝ ∞ v x) → ContDiff ℝ ∞ h
  estimate (j : ℕ) {p t : ℝ} : t ≤ p →
    CBall (j + 8) (disk r) v p →
    CBall (j + 6) (disk r) (Res 0 v) t →
    CBall j univ h (R j p * t)

/-- Sequences in a splice. We only require interior region
`disk a` solved; no assumptions on the residual of the input on
the outer rim. -/
structure Raw (a r : ℝ) (k : ℕ) (e : Data) (v : ℕ → Data) : Prop where
  valid : ∀ᶠ i in atTop, ∀ x ∈ disk r, (v i).ValidAt x
  interior : ∀ᶠ i in atTop, ∀ x ∈ disk a, (v i).VacAt x
  conv : TendsCOn (k + 8 : ℕ) atTop v e (disk r)
  vacuum : ∀ x ∈ disk r, ∀ᶠ y in 𝓝 x, e.VacAt y

private def sink (χ : V 3 → ℝ) (v : Data) : Source :=
  -(χ • Res 0 v)

private lemma sink_off (χ : V 3 → ℝ) (v : Data) (hx : v.VacAt x) :
    sink χ v x = 0 := by
  rw [sink, Pi.neg_apply, Pi.smul_apply', res_zero_of hx, smul_zero, neg_zero]

variable {χ : V 3 → ℝ}

private lemma sink_cost (hc : ContDiff ℝ ∞ χ) (j : ℕ) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Data) t,
      CBall j (disk r) (Res 0 v) t → CBall j (disk r) (sink χ v) (C * t) := by
  obtain ⟨s, hs⟩ := exists_cBall (k := j) (compact_disk r) fun _ _ =>
    (hc.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hC := mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j) hs.nonneg
  refine ⟨_, hC, fun v t ht => CBall.neg ⟨mul_nonneg hC ht.nonneg,
    fun x hx => (hs.contDiffAt _ hx).smul (ht.contDiffAt _ hx), ?_⟩⟩
  exact fun x hx => (jnorm_smul (hs.contDiffAt _ hx) (ht.contDiffAt _ hx)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hs.bound _ hx) (by positivity))
      (ht.bound _ hx) (jnorm_nonneg ..) hC)

private lemma vac_sink {h : Data} (hi : Corrects a b r v (sink χ v) h R)
    (hx : x ∈ disk r) (hc : χ x = 1) : (v + h).VacAt x := by
  rw [← res_zero_iff (hi.valid _ hx), hi.res, Pi.add_apply, sink, Pi.neg_apply, Pi.smul_apply',
    hc, one_smul, add_neg_cancel]

private lemma sink_lift (L : Layout a b r) (hc : c < b) (hχ : DiskCutoff c b χ) (R : ℕ → Rate) :
    ∃ B, ∀ {v h : Data}, (∀ x ∈ disk r, v.ValidAt x) →
      Corrects a b r v (sink χ v) h R → Fix a b r c v h B := by
  choose C hC hsc using fun k => sink_cost hχ.cd (k + 6) r
  let B (k) := Rate.const _ (hC k)
  refine ⟨fun k => (R k).comp (Rate.X + B k * Rate.X) * B k,
    fun {v h} hv hi => ⟨hi.support, hi.valid,
      fun _ hx => vac_sink hi (lt_of_le_of_lt hx (hc.trans L.room)).le
        (hχ.one _ hx).self_of_nhds,
      ?_, ?_, ?_⟩⟩
  · intro x hx
    have hvalid : (v + h).ValidAt x := by
      by_cases hin : x ∈ disk r
      · exact hi.valid _ hin
      apply hx.toValidAt.congr
      have hz : h x = 0 := not_ne_iff.mp fun hn => hin (L.sub (hi.support hn))
      rw [Pi.add_apply, hz, add_zero]
    rw [← res_zero_iff hvalid, hi.res, Pi.add_apply, sink_off χ v hx, add_zero]
    exact res_zero_of hx
  · intro hv'
    refine hi.smooth hv' fun x hx => (hχ.cd.contDiffAt.smul ?_).neg
    exact ((hv' x hx).tendsCAt (l := pure ()).constraintResidual
      (WithTop.coe_le_coe.mpr le_top)
      (det_ne (hv x hx)) 0).contDiffAt
  · intro k p t ht hv hf
    simp only [B, Rate.mul_apply, Rate.comp_apply, Rate.add_apply, Rate.X_apply, Rate.const_apply]
    rw [mul_assoc]
    refine hi.estimate k ?_
      (hv.mono (le_add_of_nonneg_right (mul_nonneg (hC k) hv.nonneg))) (hsc k _ _ hf)
    exact (mul_le_mul_of_nonneg_left ht (hC k)).trans (le_add_of_nonneg_left hv.nonneg)

theorem disk_repair [API] [Adj.API] [SecondAPI]
    (L : Layout a b r) (hc : c < b) (hw : Patch a b r w) :
    ∃ δ > 0, ∃ R, ∀ {k e v}, Raw a r k e v → CBall 8 (disk r) (e - w) δ →
      ∃ h : ℕ → Data, TendsCOn k atTop h 0 univ ∧ ∀ᶠ i in atTop, Fix a b r c (v i) (h i) R := by
  obtain ⟨χ, hχ⟩ := exists_diskCutoff hc
  obtain ⟨δ, R, F, S⟩ := solve L hw
  have hδ := S.pos
  obtain ⟨B, hB⟩ := sink_lift L hc hχ R
  refine ⟨δ / 2, half_pos hδ, B, ?_⟩
  intro k e v hv he
  have hs : ∀ᶠ i in atTop, Function.support (sink χ (v i)) ⊆ ring a b := by
    filter_upwards [hv.interior] with i hi x hx
    constructor
    · exact le_of_not_gt fun h => hx (sink_off χ _ (hi x h.le))
    · refine le_of_not_gt fun h => hx ?_
      rw [sink, Pi.neg_apply, Pi.smul_apply', (hχ.zero x h.le).self_of_nhds, zero_smul, neg_zero]
  have hf : TendsCOn (k + 6 : ℕ) atTop (fun i => sink χ (v i)) 0 (disk r) := by
    intro x hx
    have htx := hv.vacuum x hx
    have h := (hv.conv x hx).constraintResidual (k := (k + 6 : ℕ)) (by norm_cast)
      (det_ne htx.self_of_nhds.toValidAt) 0
    have hχ' := hχ.cd.of_le (m := (k + 6 : ℕ)) (WithTop.coe_le_coe.mpr le_top)
    refine (hχ'.contDiffAt.tendsCAt.smul h).neg.congr (Eventually.of_forall fun _ => rfl) ?_
    exact htx.mono fun _ hy => sink_off χ _ hy
  obtain ⟨ht, hi⟩ := S.seq (t := fun _ => 1)
    (Eventually.of_forall fun _ => ⟨one_pos, le_rfl⟩)
    hv.conv he (by simpa using hf) hv.valid hs
  simp only [inv_one, one_smul] at ht
  refine ⟨_, ht.cBall_tendsCOn isOpen_univ, ?_⟩
  filter_upwards [hi, hv.valid] with i hi hv
  exact hB hv (S.correct hi)

/-! ## Vanishing first-order residual on a band -/

private lemma band_cutoff (ha : c < a) (hb : b < r) :
    ∃ χ : V 3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ ring a b, χ x = 1) ∧
      Function.support χ ⊆ ring c r := by
  obtain ⟨f, hf⟩ := exists_diskCutoff ha
  obtain ⟨g, hg⟩ := exists_diskCutoff hb
  refine ⟨fun x => (1 - f x) * g x, (contDiff_const.sub hf.cd).mul hg.cd, ?_, ?_⟩
  · intro x hx
    dsimp
    rw [(hf.zero x hx.1).self_of_nhds, (hg.one x hx.2).self_of_nhds, sub_zero, one_mul]
  intro x hx
  rw [Function.mem_support] at hx
  constructor
  · exact le_of_not_gt fun h => hx (by rw [(hf.one x h.le).self_of_nhds, sub_self, zero_mul])
  · exact le_of_not_gt fun h => hx (by rw [(hg.zero x h.le).self_of_nhds, mul_zero])

section Band

variable {v : ι → Data} {t : ι → ℝ}

private lemma sink_transition (L : Layout a b r) (ha : c < a)
    (hoff : ∀ᶠ i in l, EqOn (Res 0 (v i)) 0 (ring c r \ ring a b))
    (ht : TendsCOn k l (fun i => (t i)⁻¹ • Res 0 (v i)) 0 (ring a b)) :
    ∃ χ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ i in l, Function.support (sink χ (v i)) ⊆ ring a b) ∧
      TendsCOn k l (fun i => (t i)⁻¹ • sink χ (v i)) 0 (disk r) ∧
      (∀ x ∈ ring a b, χ x = 1) := by
  obtain ⟨χ, hc, hχ, hs⟩ := band_cutoff ha L.room
  have hs' : ∀ᶠ i in l, Function.support (sink χ (v i)) ⊆ ring a b := by
    filter_upwards [hoff] with i hi x hx
    by_contra hn
    apply hx
    rw [sink, Pi.neg_apply, Pi.smul_apply']
    by_cases hz : χ x = 0
    · rw [hz, zero_smul, neg_zero]
    · rw [hi ⟨hs hz, hn⟩, Pi.zero_apply, smul_zero, neg_zero]
  refine ⟨χ, hc, hs', fun x _ => ?_, hχ⟩
  by_cases hx : x ∈ ring a b
  · have hc' := hc.of_le (m := (k : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)
    refine (hc'.contDiffAt.tendsCAt.smul (ht _ hx)).neg.congr ?_ ?_
    · refine Eventually.of_forall fun z => ?_
      simp only [Pi.smul_apply, sink, Pi.neg_apply, Pi.smul_apply', smul_neg]
      rw [smul_comm]
    · exact Eventually.of_forall fun z => by simp
  refine (contDiffAt_const (c := 0)).tendsCAt.congr ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually hs',
    tendsto_snd.eventually (closed_ring.isOpen_compl.eventually_mem hx)]
    with z hs hx
  rw [Pi.smul_apply, (germ_zero closed_ring hs hx).self_of_nhds, Pi.zero_apply, smul_zero]

/-- Preserve a first-order variation while correcting a band. No condition on
the cosmological-zero residual outside `ring c r`. For continuous families
(e.g. index by a path and sequence number, `l` approaching infinity
uniformly), ensure eventually also continuity at fixed sequence number. -/
theorem band_repair [API] [Adj.API] [SecondAPI]
    [TopologicalSpace ι]
    (hl : ∀ P : ι → Prop, (∀ᶠ i in l, P i) → ∀ᶠ i in l, ∀ᶠ j in 𝓝 i, P j)
    (L : Layout a b r) (ha : c < a) (hw : Patch a b r w)
    (hv : ∀ᶠ i in l, ∀ x ∈ disk r, (v i).ValidAt x)
    (hc : TendsCOn (k + 8 : ℕ) l v w (disk r))
    (hcc : ∀ᶠ i in l, TendsCOn (k + 8 : ℕ) (𝓝 i) v (v i) (disk r))
    (hoff : ∀ᶠ i in l, EqOn (Res 0 (v i)) 0 (ring c r \ ring a b))
    (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1)
    (he : TendsCOn (k + 6 : ℕ) l (fun i => (t i)⁻¹ • Res 0 (v i)) 0 (ring a b)) :
    ∃ h : ι → Data,
      TendsCOn k l (fun i => (t i)⁻¹ • h i) 0 univ ∧
      ∀ᶠ i in l, TendsCOn k (𝓝 i) h (h i) univ ∧ Function.support (h i) ⊆ ring a b ∧
        ∀ x ∈ ring c r, (v i + h i).VacAt x := by
  obtain ⟨δ, R, F, S⟩ := solve L hw
  obtain ⟨χ, cd, hs, hf, hχ⟩ := sink_transition L ha hoff he
  obtain ⟨hsmall, hi⟩ := S.seq ht hc
    (by rw [sub_self]; exact CBall.zero.mono (half_pos S.pos).le) hf hv hs
  refine ⟨_, hsmall.cBall_tendsCOn isOpen_univ, ?_⟩
  filter_upwards [hl _ hi, hcc, hoff] with i h cc hoff
  have hr := h.self_of_nhds
  have hi := S.correct hr
  refine ⟨S.tends hr h cc (fun x hx => ?_), hi.support, ?_⟩
  · exact ((cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt.smul
      ((cc x hx).constraintResidual (by norm_cast) (det_ne (hr.valid x hx)) 0)).neg
  intro x hx
  by_cases hin : x ∈ ring a b
  · exact vac_sink hi hx.2 (hχ x hin)
  rw [← res_zero_iff (hi.valid _ hx.2), hi.res, Pi.add_apply, sink, Pi.neg_apply,
    Pi.smul_apply', hoff ⟨hx, hin⟩, Pi.zero_apply, smul_zero, neg_zero, add_zero]

end Band

/-! ## Extending an exact interior

On top of a global limiting slice, replace an inner disk (up to a
slightly smaller radius), correcting only in a shell. Route the splice
through smooth approximations in the middle of the shell. This lets us
also upgrade the entire output to smooth, if the disk replacements and
the tail are smooth.
-/

private lemma truncate_symm (hs : IsSymm w) (hc : Continuous w) (n : ℕ) :
    IsSymm (truncate n w) := by
  let T := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  let L := T.prodMap T
  have he : (fun x => L (w x)) = w := by
    funext x
    exact Prod.ext (hs x).1 (hs x).2
  intro x
  have hn := (truncate_clm hc L n x).symm
  rw [he] at hn
  exact ⟨congrArg Prod.fst hn, congrArg Prod.snd hn⟩

lemma approx (L : Layout a b r)
    (hc : ContDiff ℝ (k + 2 : ℕ) w) (hs : IsSymm w) :
    ∃ f : ℕ → Data, (∀ n, IsSymm (f n)) ∧ (∀ n, ContDiff ℝ ∞ (f n)) ∧
      TendsCOn k atTop f w (disk b) := by
  obtain ⟨p, hp⟩ := exists_diskCompression L.room (L.pos.trans L.room) L.small
  have cd := hc.comp (hp.cd.of_le (WithTop.coe_le_coe.mpr le_top))
  have conv := (hp.per.comp w).tendsCOn_truncate cd
  refine ⟨_, truncate_symm (fun x => hs _) cd.continuous, fun _ => contDiff_truncate _ _, ?_⟩
  exact fun x hx => (conv x trivial).congr (Eventually.of_forall fun _ => rfl)
    ((hp.eq x hx).mono fun _ => congrArg w)

section Blend

def blend (χ : V 3 → ℝ) (u v : Data) : Data := v + χ • (u - v)

lemma blend_one {y : V 3} (h : χ y = 1) (u v : Data) :
    blend χ u v y = u y := by simp [blend, h]

lemma blend_zero {y : V 3} (h : χ y = 0) (u v : Data) :
    blend χ u v y = v y := by simp [blend, h]

private lemma blend_converges (h : DiskCutoff a b χ) {u v : ℕ → Data}
    (hu : TendsCOn k atTop u w (disk b)) (hv : TendsCOn k atTop v w univ) :
    TendsCOn k atTop (fun n => blend χ (u n) (v n)) w univ := by
  intro x hx
  specialize hv x hx
  rcases le_total b (rad x) with hb|hb
  · refine hv.congr ?_ (Eventually.of_forall fun _ => rfl)
    exact (tendsto_snd.eventually (h.zero x hb)).mono fun _ hy => (blend_zero hy _ _).symm
  refine (hv.add ((h.cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt.smul
    ((hu x hb).sub hv))).congr (Eventually.of_forall fun _ => rfl) ?_
  exact Eventually.of_forall fun _ => by simp

lemma blend_symm (h : DiskCutoff a b χ)
    (hw : ∀ x ∈ disk b, (w x).1.IsSymm ∧ (w x).2.IsSymm) (hv : IsSymm v) :
    IsSymm (blend χ w v) := by
  intro x
  rcases le_total b (rad x) with hb|hb
  · rw [blend_zero (h.zero x hb).self_of_nhds]
    exact hv x
  exact ⟨(hv x).1.add (((hw x hb).1.sub (hv x).1).smul (χ x)),
    (hv x).2.add (((hw x hb).2.sub (hv x).2).smul (χ x))⟩

lemma blend_smooth (h : DiskCutoff a b χ)
    (hw : ∀ x ∈ disk b, ContDiffAt ℝ ∞ w x)
    (hv : ∀ x, a < rad x → ContDiffAt ℝ ∞ v x)
    (hab : a < b) :
    ContDiff ℝ ∞ (blend χ w v) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  rcases le_or_gt (rad x) a with ha|ha
  · exact (hw x (ha.trans hab.le)).congr_of_eventuallyEq
      ((h.one x ha).mono fun _ hy => blend_one hy _ _)
  rcases le_total (rad x) b with hb|hb
  · exact (hv x ha).add (h.cd.contDiffAt.smul ((hw x hb).sub (hv x ha)))
  exact (hv x ha).congr_of_eventuallyEq ((h.zero x hb).mono fun _ hy => blend_zero hy _ _)

end Blend

private lemma disk_valid {v : ℕ → Data}
    (hv : TendsCOn k atTop v w (disk r)) (hs : ∀ᶠ n in atTop, IsSymm (v n))
    (hw : ∀ x ∈ disk r, w.ValidAt x) :
    ∀ᶠ n in atTop, ∀ x ∈ disk r, (v n).ValidAt x := by
  apply (compact_disk r).eventually_all
  intro x hx
  have hp := (hv x hx).fst.tendsto.eventually (hw x hx).pos.eventually_symm
  filter_upwards [hp, tendsto_fst.eventually hs] with z hp hs
  exact ⟨hp (hs _).1, (hs _).2⟩

/-- Exact extension over the ring `[a,b]`. Also preserve smoothness,
provided the given replacements are smooth and the old slice is smooth
beyond `t`. -/
structure Extends (a s t b : ℝ) (w v z : Data) (k : ℕ) : Prop where
  vac : ∀ x, z.VacAt x
  cd : ContDiff ℝ k z
  inner : ∀ x, rad x < a → z =ᶠ[𝓝 x] v
  outer : ∀ x, b < rad x → z =ᶠ[𝓝 x] w
  smooth : (∀ x ∈ disk s, ContDiffAt ℝ ∞ v x) →
    (∀ x, t < rad x → ContDiffAt ℝ ∞ w x) → ContDiff ℝ ∞ z

section Extend

variable [SecondAPI] {t : ℝ} {v : ℕ → Data}

private structure Bridge (a s t c : ℝ) (w v u : Data) : Prop where
  inner : ∀ x, rad x ≤ a → u =ᶠ[𝓝 x] v
  outer : ∀ x, c ≤ rad x → u =ᶠ[𝓝 x] w
  smooth : (∀ x ∈ disk s, ContDiffAt ℝ ∞ v x) →
    (∀ x, t < rad x → ContDiffAt ℝ ∞ w x) → ContDiff ℝ ∞ u

private lemma bridge
    (L : Layout a b r) (ha : a < s) (hs : s < t) (ht : t < c) (hc : c < b)
    (hw : ContDiff ℝ (k + 10 : ℕ) w) (hwv : ∀ x, w.VacAt x)
    (hv : TendsCOn (k + 8 : ℕ) atTop v w (disk s))
    (hvv : ∀ᶠ n in atTop, ∀ x ∈ disk s, (v n).VacAt x) :
    ∃ u, Raw a r k w u ∧ TendsCOn (k + 8 : ℕ) atTop u w univ ∧
      ∀ n, Bridge a s t c w (v n) (u n) := by
  have hw' := fun x => (hwv x).toValidAt
  have hws := (valid_iff.mpr hw').1
  obtain ⟨f, hfs, hfc, hf⟩ := approx (k := k + 8) L hw hws
  obtain ⟨ψ, hψ⟩ := exists_diskCutoff ht
  obtain ⟨χ, hχ⟩ := exists_diskCutoff ha
  let u n := blend χ (v n) (blend ψ (f n) w)
  have hconv : TendsCOn (k + 8 : ℕ) atTop u w univ :=
    blend_converges hχ hv (blend_converges hψ
      (fun x hx => hf x (le_trans hx hc.le))
      (fun _ _ =>
        (hw.of_le (by exact_mod_cast (show k + 8 ≤ k + 10 by omega))).contDiffAt.tendsCAt))
  have hsymm : ∀ᶠ n in atTop, IsSymm (u n) := hvv.mono fun n hn =>
    blend_symm hχ (fun x hx => ⟨(hn x hx).pos.1, (hn x hx).symm⟩)
      (blend_symm hψ (fun x _ => hfs n x) hws)
  have hcr : TendsCOn (k + 8 : ℕ) atTop u w (disk r) := fun x _ => hconv x trivial
  have hin (n) (x) (hx : rad x ≤ a) : u n =ᶠ[𝓝 x] v n :=
    (hχ.one x hx).mono fun _ hy => blend_one hy _ _
  refine ⟨u, ⟨disk_valid hcr hsymm (fun x _ => hw' x),
    hvv.mono (fun n hn x hx => (hn x (le_trans hx ha.le)).congr (hin _ _ hx)),
    hcr, fun _ _ => Eventually.of_forall hwv⟩,
    hconv, fun n => ⟨hin n, ?_, ?_⟩⟩
  · intro x hx
    filter_upwards [hχ.zero x ((hs.trans ht).le.trans hx), hψ.zero x hx] with y hy hy'
    exact (blend_zero hy _ _).trans (blend_zero hy' _ _)
  exact fun hv hw => blend_smooth hχ hv
    (fun _ _ => (blend_smooth hψ (fun _ _ => (hfc _).contDiffAt) hw ht).contDiffAt) ha

theorem extend [API] [Adj.API]
    (L : Layout a b r) (ha : a < s) (hs : s < t) (ht : t < b)
    (hw : ContDiff ℝ (k + 50 : ℕ) w) (hwv : ∀ x, w.VacAt x) (hcl : Clear a b w)
    (hv : TendsCOn (k + 8 : ℕ) atTop v w (disk s))
    (hvv : ∀ᶠ n in atTop, ∀ x ∈ disk s, (v n).VacAt x) :
    ∃ z, TendsCOn k atTop z w univ ∧ ∀ᶠ n in atTop, Extends a s t b w (v n) (z n) k := by
  obtain ⟨c, ht, hc⟩ := exists_between ht
  obtain ⟨u, hraw, hu, br⟩ := bridge L ha hs ht hc
    (hw.of_le (by exact_mod_cast (show k + 10 ≤ k + 50 by omega))) hwv hv hvv
  have patch : Patch a b r w :=
    ⟨fun x _ => (hwv x).toValidAt,
      fun _ _ => (hw.of_le (by exact_mod_cast (show 48 ≤ k + 50 by omega))).contDiffAt, hcl⟩
  obtain ⟨δ, hδ, R, repair⟩ := disk_repair L hc patch
  obtain ⟨h, conv, fix⟩ := repair hraw (by rw [sub_self]; exact CBall.zero.mono hδ.le)
  have hz : TendsCOn k atTop (fun n => u n + h n) w univ := by
    intro x hx
    simpa using! ((hu x hx).of_le (by exact_mod_cast (show k ≤ k + 8 by omega))).add (conv x hx)
  have hin : TendsCOn k atTop (fun n => u n + h n) w (disk b) := fun x _ => hz x trivial
  obtain ⟨_, _, bnd⟩ := good_iff.mp (hin.good_cBall le_rfl (compact_disk b))
  refine ⟨_, hz, ?_⟩
  filter_upwards [fix, bnd] with n hi hd
  have off {x} (hx : x ∉ ring a b) : u n + h n =ᶠ[𝓝 x] u n := by
    filter_upwards [germ_zero closed_ring hi.support hx] with y (hy : h n y = 0)
    rw [Pi.add_apply, hy, add_zero]
  have tail (x) (hx : b < rad x) : u n + h n =ᶠ[𝓝 x] w :=
    (off (fun h => hx.not_ge h.2)).trans ((br n).outer x (hc.le.trans hx.le))
  refine ⟨?_, ?_, fun x hx =>
    (off (fun h => hx.not_ge h.1)).trans ((br n).inner x hx.le), tail, ?_⟩
  · intro x
    rcases le_total (rad x) c with hx|hx
    · exact hi.core _ hx
    · exact hi.keep x ((hwv x).congr ((br n).outer x hx))
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases le_or_gt (rad x) b with hx|hx
    · exact hd.contDiffAt x hx
    exact ((hw.of_le (by exact_mod_cast (show k ≤ k + 50 by omega))).contDiffAt)
      |>.congr_of_eventuallyEq (tail x hx)
  · intro hv hw
    have hc := (br n).smooth hv hw
    exact hc.add (hi.smooth (fun _ _ => hc.contDiffAt))

end Extend
end Constraint.Repair

/-! ## Launch splice

First splice into a genuine (local) vacuum slice, with support through
radius 0.132. Then extend by a second splice supported **outside** radius
0.131, so that only the first repair has to be estimated on the launch
disk. Both times one has the witness inside the repair region.
-/

namespace Launch

open Constraint Constraint.Repair PDE

private lemma clear {d : Data} (h : SpliceWitness d) {a b : ℝ}
    (ha : a ≤ 0.131) (hb : 0.132 ≤ b) : Clear a b d := by
  obtain ⟨U, hn, ho, hs, hw⟩ := h
  exact ⟨U, hn, ho, fun x hx => ⟨ha.trans_lt (hs x hx).1, (hs x hx).2.trans_le hb⟩, hw⟩

theorem twoStage [API] [Adj.API] [SecondAPI] : SpliceLaw := by
  constructor
  intro w hw
  have small : disk 0.1322 ⊆ protoCore :=
    fun _ hx => lt_of_le_of_lt hx (by norm_num : (0.1322 : ℝ) < 0.1323)
  have L : Layout (-1) 0.132 0.1322 := by constructor <;> norm_num
  obtain ⟨δ, hδ, R, repair⟩ := disk_repair L (c := 0.1315) (by norm_num)
    (w := w) ⟨fun x hx => hw.valid x (small hx),
      fun _ hx => hw.cd.contDiffAt (isOpen_protoCore.mem_nhds (small hx)),
      clear hw.witness (by norm_num) le_rfl⟩
  refine ⟨δ, hδ, R, ?_⟩
  intro K d proto sp near
  have raw : Raw (-1) 0.1322 (K + 8) d proto :=
    ⟨sp.valid.mono (fun n hv x hx => hv x (small hx)),
      Eventually.of_forall fun _ x hx => False.elim
        ((rad_nonneg x).not_gt (lt_of_le_of_lt hx (by norm_num))),
      fun x hx => (sp.tends x (small hx)).of_le
        (by exact_mod_cast (show K + 8 + 8 ≤ K + 60 by omega)),
      fun _ _ => Eventually.of_forall sp.vac⟩
  obtain ⟨h, conv, fix⟩ := repair raw ((near.lower (by decide)).restrict small)
  have ss : disk 0.1315 ⊆ disk 0.1322 :=
    fun _ hx => le_trans hx (by norm_num : (0.1315 : ℝ) ≤ 0.1322)
  have hv : TendsCOn (K + 8 : ℕ) atTop (fun n => proto n + h n) d (disk 0.1315) := by
    intro x hx
    have hu := (raw.conv x (ss hx)).of_le
      (m := (K + 8 : ℕ)) (by exact_mod_cast (show K + 8 ≤ K + 8 + 8 by omega))
    simpa using! hu.add (conv x trivial)
  have L' : Layout 0.131 0.35 0.4 := by constructor <;> norm_num
  obtain ⟨c, hc, hi⟩ := extend L' (t := 0.25) (by norm_num) (by norm_num) (by norm_num)
    (sp.cd.of_le (by exact_mod_cast (show K + 50 ≤ K + 60 by omega))) sp.vac
    (clear sp.witness le_rfl (by norm_num))
    hv (fix.mono fun n hn => hn.core)
  refine ⟨c, ?_, fun x => hc x trivial, ?_⟩
  · filter_upwards [sp.smooth, fix, hi] with n hs hf hi
    have hd (x) (hx : x ∈ disk 0.1322) : ContDiffAt ℝ ∞ (proto n) x :=
      hs.contDiffAt (isOpen_protoCore.mem_nhds (small hx))
    exact ⟨⟨hi.smooth
      (fun x hx => (hd x (ss hx)).add (hf.smooth hd).contDiffAt) sp.tail, hi.vac⟩,
      fun x hx => (hi.outer x (lt_of_lt_of_le (by norm_num) hx)).self_of_nhds⟩
  · filter_upwards [fix, hi] with n hf hi j p b hb hp hr
    have bd := hf.estimate j hb (hp.restrict small)
      ((hr.lower (by omega)).restrict small)
    refine (bd.restrict (subset_univ _)).congr_nhds fun x hx => ?_
    have hx' : rad x < 0.131 := lt_of_le_of_lt hx (by norm_num)
    filter_upwards [hi.inner x hx'] with y hy
    rw [Pi.sub_apply, hy, Pi.add_apply, add_sub_cancel_left]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Launch.twoStage

end Launch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
