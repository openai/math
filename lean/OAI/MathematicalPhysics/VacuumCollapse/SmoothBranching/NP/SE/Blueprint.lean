module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE.Formal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI

/-!
# Prescription through first order

See `News.Prep` (incoming radiation, CLK characteristic strategy).
In the Cartan Yang–Mills version the important preparation is already
through first order along scri: this captures boundary connection and curvature.
Here we implement explicit formulas realizing the prescription of
`News.G.GAPI` for these two, and we set the Lorenz gauge source to get
the reduced equation on the boundary.

We give raw formulas and check the boundary identities assuming
smoothness/regularity. Then we prove estimates at a given scale in
terms of estimates for our inputs. These will be used to get the assumed
regularity as well as the desired perturbative estimates. Higher formal corrections
are handled by `News.SE.Formal`.
For spatial-end persistence use `Family.prepare`, which keeps estimates
for an individual preparation as well. Here is the structure:

* `Regime`: an estimate propagation lemma, used for different comparisons.
* `Kit.individual`: estimate near vertex to establish individual flatness.
* `Visit`: at a given scale the cutoff and input differences pay a
  small cost `w`. `regime` compares against quiet solution. This comparison
  both makes the family seeds admissible (smooth/regular, exact properties)
  and shows they are `Controlled` in the family.
* For a *single* admissible seed we get a similar `Visit` at small scales
  (otherwise use plain smoothness; no smallness claimed).
* Thus when we run `Formal.control_first` for the first correction, the
  source estimates work in both settings.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open NP.Extensions
section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Ultra News Cartan G
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## The blueprint -/

def nL (k : Reference) (p) := middle (k.T.L p)
def nE (k : Reference) (p) (i) := middle (k.T.E i p)
def nV (k : Reference) (p) := middle (k.T.N p)

/-- Pair with `x` against η, return `m` (encoded). -/
def rank (x : V 4) (m : Mat 6 6) : WVal :=
  fun s => (eta 4 *ᵥ x) s.1 * upper m s.2

/-- Connection patch setting tangent slots to `l`, `a i`. -/
def patch (k : Reference) (p : V 4) (l : Mat 6 6) (a : Fin 3 → Mat 6 6) : WVal :=
  k.w p • (rank (nV k p) l + ∑ i, rank (nE k p i) (a i))

/-- Wrap coefficients on the marked cylinder as corrections in spacetime. -/
def fill {ι : Type} (k : Reference) (g : V 4 → ι → ℝ) := wrap k.κ (g ∘ k.point)

def shiftOf (k : Reference) (f : News) := G.shift k.T (dataS f)
def goalL (k : Reference) (f : News) := goalLV k.T (dataS f) (dataC f)
def goalE (k : Reference) (f : News) := goalVA k.T (dataS f) (dataC f) (dataB f)

def actualL (r : Rig) (k : Reference) (u : WField) := actualLV (cx r.b u) k.z k.v
def actualE (r : Rig) (k : Reference) (u : WField) := actualVA (cx r.b u) k.z k.v

def current (r : Rig) (u : WField) := residual r.b u (drive r.b u)

def readRow (w : WVal) (x : V 4) : HVal := evalOne (wRow w) x

structure Seed (r : Rig) (k : Reference) where
  f : News
  ρ : ℝ

variable {r : Rig} {k : Reference} {z p : V 4}

namespace Seed

variable (a : Seed r k)

def β (z : V 4) := cut (a.ρ⁻¹ • z)

/-- Blend reference into the flat comparison field near the tip. -/
def blend : WField :=
  fun z => r.w0 z + a.β z • (k.star z - r.w0 z)

def changeE (p : V 4) (i : Fin 3) :=
  shiftOf k a.f p i - (1 - a.β (k.z p)) • shiftOf k k.f p i

def reset (p : V 4) := patch k p 0 (a.changeE p)

/-- First correction: sets the trace of the connection for the given shear. -/
def draft : WField :=
  fun z => a.blend z + fill k a.reset z

def deltaL (p : V 4) := actualL r k a.draft p - goalL k a.f p
def deltaE (p : V 4) (i : Fin 3) := goalE k a.f p i - actualE r k a.draft p i

def needle (p : V 4) := patch k p (k.w p • a.deltaL p) (fun i => k.w p • a.deltaE p i)

/-- Second correction: sets transverse derivatives for the prescribed mixed curvature. -/
def u : WField :=
  fun z => a.draft z + r.Ω0 z • fill k a.needle z

def last (p : V 4) := readRow (current r a.u (k.z p)) (nV k p)

/-- Source gauge: fixes gauge on the cone and cancels remaining reduced equation. -/
def h : HField :=
  fun z => drive r.b a.u z + r.Ω0 z • fill k a.last z

end Seed

structure Kit (r : Rig) (k : Reference) : Prop where
  rig : r.Good
  valid : k.Valid r

/-- Points of the tip neighborhood where the flat comparison works. -/
structure Star (r : Rig) (k : Reference) (z : V 4) : Prop where
  sound : Sound r.b k.star z
  zero : F (cx r.b k.star) z = 0
  frame : z ∈ scri → e (cx r.b k.star z) = e (r.A0 z)
  config {p : V 4} : p ∈ cyl → k.z p = z →
    ConfigAt k.T (cx r.b k.star) k.z k.w k.v 0 p

structure Admissible (a : Seed r k) : Prop where
  kit : Kit r k
  data : Schwartz a.f
  radius : a.ρ ∈ Ioo 0 topTime
  blend {z : V 4} : a.β z ≠ 0 → Star r k z
  draft {z : V 4} : z ∈ scri → z ≠ 0 → Sound r.b a.draft z
  needle {z : V 4} : z ∈ scri → z ≠ 0 → Sm (fill k a.needle) z
  last {z : V 4} : z ∈ scri → z ≠ 0 → Sm (fill k a.last) z
  soundOn {z : V 4} : z ∈ r.S → Sound r.b a.u z
  sm {z : V 4} : z ∈ r.S → Sm a.h z
  tip : FlatAt (a.u - k.star) 0
  tip_h : FlatAt (a.h - drive r.b k.star) 0

/-! ## Algebra -/

lemma lin_e : IsLinearMap ℝ e where
  map_add _ _ := funext fun _ => Matrix.add_mulVec ..
  map_smul c a := funext fun i => Matrix.smul_mulVec c (a i) X

lemma lin_eval (a : Fiber) : IsLinearMap ℝ (evalOne a) :=
  ⟨evalOne_add a, fun _ _ => evalOne_smul ..⟩

lemma lin_at (x : V 4) : IsLinearMap ℝ (fun a : Fiber => evalOne a x) where
  map_add _ _ := by simp only [evalOne, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul c _ := by simp only [evalOne, Pi.smul_apply, Finset.smul_sum, smul_comm c]

lemma eval_add (a b : Fiber) (x) :
    evalOne (a+b) x = evalOne a x + evalOne b x := (lin_at x).map_add ..
lemma eval_sub (a b : Fiber) (x) :
    evalOne (a-b) x = evalOne a x - evalOne b x := (lin_at x).map_sub ..
lemma eval_smul (c : ℝ) (a : Fiber) (x) :
    evalOne (c • a) x = c • evalOne a x := (lin_at x).map_smul ..

lemma eval_decode (b : Mat 4 4) (w : WVal) (x) :
    evalOne (decode b w) x = lower (readRow w (b *ᵥ x)) := by
  simp only [readRow, evalOne, lin_lower.map_fsum, lin_lower.map_smul, Matrix.mulVec, dotProduct,
    decode, Finset.smul_sum, Finset.sum_smul, smul_smul, mul_comm (x _)]
  rw [Finset.sum_comm]

lemma row_smul (w : WVal) (c : ℝ) (x) : readRow w (c • x) = c • readRow w x :=
  evalOne_smul ..

lemma wRow_rank (x : V 4) (m : Mat 6 6) (i) :
    wRow (rank x m) i = (eta 4 *ᵥ x) i • upper m := rfl

lemma eval_rank (x) {m : Mat 6 6} (hm : skew m) (b : Mat 4 4) (y) :
    evalOne (decode b (rank x m)) y = bil (eta 4) (b *ᵥ y) x • m := by
  rw [eval_decode]
  simp only [readRow, evalOne, wRow_rank, lin_lower.map_fsum, lin_lower.map_smul, lower_upper hm,
    smul_smul, bil, dotProduct, Finset.sum_smul]

lemma eval_patch {l : Mat 6 6} {a : Fin 3 → Mat 6 6}
    (hl : skew l) (ha : ∀ i, skew (a i)) (b : Mat 4 4) (y) :
    evalOne (decode b (patch k p l a)) y =
      bil (eta 4) (k.w p • (b *ᵥ y)) (nV k p) • l +
      ∑ i, bil (eta 4) (k.w p • (b *ᵥ y)) (nE k p i) • a i := by
  rw [patch, (lin_decode _).map_smul, (lin_decode _).map_add, (lin_decode _).map_fsum,
    eval_smul, eval_add, (lin_at _).map_fsum]
  simp only [eval_rank _ hl, eval_rank _ (ha _), bil_smul_left, smul_add, Finset.smul_sum,
    smul_smul]

abbrev Two := Fin 4 → Fin 4 → Mat 6 6

lemma skew_two {g : Two} (hg : ∀ i j, skew (g i j)) (x y) : skew (evalTwo g x y) :=
  skew_sum fun _ _ => skew_sum fun _ _ => (hg ..).smul _

lemma lin_two_right (g : Two) (x) : IsLinearMap ℝ (evalTwo g x) where
  map_add _ _ := by simp only [evalTwo, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul c _ := by
    simp only [evalTwo, Pi.smul_apply, smul_eq_mul, mul_left_comm c, Finset.smul_sum, smul_smul]

lemma two_smul_left (g : Two) (c : ℝ) (x y) :
    evalTwo g (c • x) y = c • evalTwo g x y := by
  simp only [evalTwo, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.smul_sum, smul_smul]

lemma two_change {A B : Conn} {f : V 4 → ℝ}
    (ha : DifferentiableAt ℝ A z) (hb : DifferentiableAt ℝ B z)
    (hf : DifferentiableAt ℝ f z) (hz : f z = 0) (x y) :
    evalTwo (F (A + f • B) z) x y =
      evalTwo (F A z) x y + fderiv ℝ f z x • evalOne (B z) y -
        fderiv ℝ f z y • evalOne (B z) x := by
  have h (i j) : F (A + f • B) z i j =
      F A z i j + pd i f z • B z j - pd j f z • B z i := by
    simp only [F, pd_add ha (hf.smul hb), pd_smul hf hb, Pi.add_apply, Pi.smul_apply,
      show (f • B) z = f z • B z from rfl, hz, Pi.zero_apply, zero_smul, add_zero]
    abel
  simp only [evalTwo, h, smul_add, smul_sub, smul_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, fderiv_apply_eq_sum_pd, smul_eq_mul, Finset.sum_smul]
  simp only [evalOne, Finset.smul_sum, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm (f := fun i j => _ • B z i)]

lemma bare (b : BField) (u : WField) (z) :
    reduced (cx b u) (gauge b u (drive b u)) z = ym (cx b u) z := by
  have hz : gauge b u (drive b u) = fun _ => 0 := funext fun _ => by
    rw [gauge, sub_self, lin_lower.map_zero]
  funext i
  simp only [hz, reduced, adD, pd_const, mul_zero, zero_mul, add_zero, sub_zero]

lemma decode_current [ReducedAPI] {u : WField} (hu : Sound r.b u z) :
    decode (r.b z) (current r u z) = ym (cx r.b u) z :=
  (ReducedAPI.reduced_eq (hu.fields hu.drive)).symm.trans (bare ..)

lemma current_zero {u : WField} (h : F (cx r.b u) =ᶠ[𝓝 z] fun _ => 0) :
    current r u z = 0 := by
  have hy : ym (cx r.b u) z = 0 := by
    funext i
    simp [ym, nablaF, h.eq_of_nhds, h.pd_eq, pd_const]
  rw [current, residual, bare, hy, (lin_encode _).map_zero]

lemma reduced_change {A : Conn} {f : V 4 → ℝ} {g : V 4 → Mat 6 6}
    (hf : DifferentiableAt ℝ f z) (hz : f z = 0) (hg : DifferentiableAt ℝ g z)
    (x) :
    evalOne (reduced A (f • g) z) x =
      evalOne (ym A z) x + fderiv ℝ f z x • g z := by
  simp only [evalOne, reduced, adD, pd_smul hf hg, show (f • g) z = f z • g z from rfl,
    hz, zero_smul, mul_zero, zero_mul, add_zero, sub_zero, smul_add, smul_smul,
    Finset.sum_add_distrib, fderiv_apply_eq_sum_pd, smul_eq_mul, Finset.sum_smul]

lemma angular_nhds {σ : News} (hs : Angular σ) : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y :=
  eventually_mem_nhdsWithin.mono hs

lemma shift_zero (T : SkyFrame) (p i) : G.shift T 0 p i = 0 := by
  simp [G.shift, divT, pd_zero, da]

/-! ## Reference identities -/

namespace Kit
variable (h : Kit r k)
include h

lemma collar : Collar r k.κ := ⟨h.rig, h.valid.band⟩

lemma decay : HasDecay k.f := .of_four h.valid.smooth h.valid.control

lemma star [RefAPI] : ∀ᶠ z in 𝓝 (0 : V 4), Star r k z := by
  filter_upwards [eventually_eventually_nhds.mpr h.valid.flat,
    h.rig.isOpen.eventually_mem (scri_sub h.rig pole)] with z hu hz
  obtain ⟨_, hg, hz', he, hp⟩ := hu.self_of_nhds
  have hs := ref_sound h.rig hz
  exact ⟨⟨hs.bSm, hu.mono (fun _ hy => hy.1), hs.reg.1, hg.good.det⟩, hz', he,
    fun hm => hp _ hm⟩

lemma star_eq [RefAPI] :
    current r k.star =ᶠ[𝓝 0] fun _ => 0 :=
  (eventually_eventually_nhds.mpr h.star).mono fun _ hg =>
    current_zero (hg.mono fun _ hy => hy.zero)

variable (hp : p ∈ cyl)
include hp

lemma face : k.z p ∈ scri := (h.valid.parametrizes.bij.1 hp).1
lemma ne : k.z p ≠ 0 := (h.valid.parametrizes.bij.1 hp).2
lemma mem : k.z p ∈ r.S := scri_sub h.rig (h.face hp)
lemma zero : r.Ω0 (k.z p) = 0 := h.rig.zero _ (h.face hp)
lemma good : Cartan.Good (r.A0 (k.z p)) := (h.rig.regular _ (h.mem hp)).good

open Clock in
lemma filled {ι : Type} (g : V 4 → ι → ℝ) : fill k g (k.z p) = g p := by
  have hz := slab_of_scri (h.face hp) (h.ne hp)
  rw [fill, ← cz_zc hz, wrap_cz ((zc_mem_cyl hz).mpr (h.face hp)),
    Function.comp_apply, h.valid.point_left _ hp]

lemma d_scale (x : V 4) :
    fderiv ℝ r.Ω0 (k.z p) x = pair (k.T.L p) (evalOne (e (r.A0 (k.z p))) x) := by
  have hm := h.mem hp
  change fderiv ℝ (omegaOf _) _ _ = _
  rw [h.valid.L_eq _ hp, fderiv_apply_eq_sum_pd]
  simp only [pd_omegaOf (h.good hp).sk ((h.rig.cd_I0 _ hm).differentiableAt (by simp))
    (h.rig.parallel _ hm), evalOne, pair_sum_right, pair_smul_right, smul_eq_mul]

variable [IntegralAPI]

lemma center :
    ConfigAt k.T r.A0 k.z k.w k.v (dataS k.f) p ∧
    MixedAt k.T r.A0 k.z k.v (dataS k.f) (dataC k.f) (dataB k.f) p :=
  let ⟨ha, hp', hd, hc⟩ := IntegralAPI.integrate h.decay
  h.valid.reference ha hp' hd hc _ hp

lemma basis : BasisAt k.T p := (h.center hp).1.basis
lemma adapted : AdaptedAt k.T (e (r.A0 (k.z p))) k.z k.w k.v p := (h.center hp).1.adapted
lemma w_ne : k.w p ≠ 0 := (h.adapted hp).positive.ne'

lemma mixed [RefAPI] :
    actualL r k r.w0 p = goalL k k.f p ∧ actualE r k r.w0 p = goalE k k.f p :=
  have hm := (h.center hp).2.copy (F_congr (ref_eq h.rig (h.mem hp)))
  ⟨hm.lv, hm.va⟩

lemma nL_eq : k.w p • (r.b (k.z p) *ᵥ pd 0 k.z p) = nL k p := by
  rw [nL, (h.adapted hp).L, middle_add, middle_smul, middle_smul, middle_X, smul_zero, add_zero,
    Rig.b, coframe_mulVec]

lemma nE_eq (i) : k.w p • (r.b (k.z p) *ᵥ da i k.z p) = nE k p i := by
  rw [nE, (h.adapted hp).E, middle_add, middle_smul, middle_smul, middle_X, smul_zero, add_zero,
    Rig.b, coframe_mulVec]

lemma nV_eq : k.w p • (r.b (k.z p) *ᵥ k.v p) = nV k p := by
  obtain ⟨_, he⟩ := (h.adapted hp).N
  rw [nV, he, middle_add, middle_smul, middle_smul, middle_X, smul_zero, add_zero, Rig.b,
    coframe_mulVec]

omit [IntegralAPI] in
lemma d_slot {x : V 4} {u : V 6} {c : ℝ}
    (hu : u = k.w p • evalOne (e (r.A0 (k.z p))) x + c • X) :
    fderiv ℝ r.Ω0 (k.z p) x * k.w p = pair (k.T.L p) u := by
  have hz : pair (k.T.L p) X = 0 := by
    rw [h.valid.L_eq _ hp, pair_X_right]; exact h.zero hp
  rw [h.d_scale hp, hu, pair_add_right, pair_smul_right, pair_smul_right, hz, mul_zero,
    add_zero, mul_comm]

lemma dL : fderiv ℝ r.Ω0 (k.z p) (pd 0 k.z p) = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (h.w_ne hp)
  rw [h.d_slot hp (h.adapted hp).L, (h.basis hp).LL]

lemma dE (i) : fderiv ℝ r.Ω0 (k.z p) (da i k.z p) = 0 := by
  apply (mul_eq_zero.mp _).resolve_right (h.w_ne hp)
  rw [h.d_slot hp ((h.adapted hp).E i), (h.basis hp).LE]

lemma dV : fderiv ℝ r.Ω0 (k.z p) (k.v p) * k.w p = 1 := by
  obtain ⟨_, he⟩ := (h.adapted hp).N
  rw [h.d_slot hp he, (h.basis hp).LN]

lemma tangent_basis [GAPI] :
    Screen p (k.w p ^ 2 • r.g0 (k.z p)) (pd 0 k.z p) (fun i => da i k.z p) ∧
    LastSlot (k.w p ^ 2 • r.g0 (k.z p)) (pd 0 k.z p) (fun i => da i k.z p) (k.v p) :=
  GAPI.adapted_screen (h.basis hp) (h.adapted hp) (h.good hp).frame.orth

lemma fiber_zero [GAPI] {a : Fiber}
    (hl : evalOne a (pd 0 k.z p) = 0)
    (he : ∀ i, evalOne a (da i k.z p) = 0)
    (hv : evalOne a (k.v p) = 0) : a = 0 := by
  obtain ⟨hs, hb⟩ := h.tangent_basis hp
  funext i
  rw [← evalOne_single a i, ← GAPI.spacetime_expand hs hb (Pi.single i 1)]
  simp only [evalOne_add, evalOne_smul, (lin_eval _).map_fsum, hl, he, hv, smul_zero, add_zero,
    Finset.sum_const_zero, Pi.zero_apply]

lemma bil_slot {x y : V 6} (hx : pair (k.T.ξ p) x = 0) (hy : pair (k.T.ξ p) y = 0) :
    bil (eta 4) (middle x) (middle y) = pair x y := by
  rw [(h.adapted hp).ξ, pair_smul_left, pair_X_left, mul_eq_zero, or_iff_right (h.w_ne hp)] at hx hy
  rw [pair_slots, hx, hy, zero_mul, mul_zero, zero_add, zero_add]

lemma patch_eval {l : Mat 6 6} {a : Fin 3 → Mat 6 6}
    (hl : skew l) (ha : ∀ i, skew (a i)) (ht : ∑ i, sp p i • a i = 0) :
    evalOne (decode (r.b (k.z p)) (patch k p l a)) (pd 0 k.z p) = l ∧
    ∀ i, evalOne (decode (r.b (k.z p)) (patch k p l a)) (da i k.z p) = a i := by
  have hb := h.basis hp
  constructor
  · rw [eval_patch hl ha, h.nL_eq hp]
    simp only [nL, nE, nV, h.bil_slot hp hb.ξL hb.ξN, h.bil_slot hp hb.ξL (hb.ξE _),
      hb.LN, hb.LE, one_smul, zero_smul, Finset.sum_const_zero, add_zero]
  · intro i
    rw [eval_patch hl ha, h.nE_eq hp]
    simp only [nE, nV, h.bil_slot hp (hb.ξE _) hb.ξN, h.bil_slot hp (hb.ξE _) (hb.ξE _),
      Cartan.pair_comm (k.T.E i p) (k.T.N p), hb.NE, hb.EE, zero_smul, zero_add, q_project ht]

lemma shift_X [GAPI] (f : News) (i) : shiftOf k f p i *ᵥ X = 0 := by
  have hz := GAPI.shift_ann (h.basis hp) (dataS f) i
  rwa [(h.adapted hp).ξ, Matrix.mulVec_smul, smul_eq_zero, or_iff_right (h.w_ne hp)] at hz

end Kit

/-! ## The seed identities -/

lemma Seed.cx_u (a : Seed r k) :
    cx r.b a.u = cx r.b a.draft + r.Ω0 • cx r.b (fill k a.needle) := by
  funext z
  rw [cx, Seed.u, (lin_decode _).map_add, (lin_decode _).map_smul]; rfl

lemma Seed.gauge_h (a : Seed r k) :
    gauge r.b a.u a.h = r.Ω0 • (fun z => -lower (fill k a.last z)) := by
  funext z
  rw [gauge, Seed.h, sub_add_cancel_left, lin_lower.map_neg, lin_lower.map_smul, ← smul_neg]
  rfl

namespace Admissible

open Seed
variable {a : Seed r k} (b : Admissible a)
include b

lemma decay : HasDecay a.f := .of_schwartz b.data

lemma sound {z} (hz : z ∈ scri) : Sound r.b a.u z :=
  b.soundOn (scri_sub b.kit.rig hz)

lemma both [IntegralAPI] : Angular (dataS k.f) ∧ Angular (dataS a.f) :=
  ⟨(IntegralAPI.integrate b.kit.decay).1, (IntegralAPI.integrate b.decay).1⟩

section
variable (hp : p ∈ cyl)
include hp

lemma trace_cx :
    cx r.b a.u (k.z p) = cx r.b a.blend (k.z p) + decode (r.b (k.z p)) (a.reset p) := by
  rw [cx, u, b.kit.zero hp, zero_smul, add_zero, Seed.draft, b.kit.filled hp, (lin_decode _).map_add]
  rfl

lemma gauge_zero : gauge r.b a.u a.h (k.z p) = 0 := by
  rw [a.gauge_h]
  change r.Ω0 (k.z p) • (-lower _) = 0
  rw [b.kit.zero hp, zero_smul]

variable [IntegralAPI]

lemma aspects : AspectsAt (dataS a.f) (dataC a.f) (dataB a.f) p :=
  (IntegralAPI.integrate b.decay).2.2.1 _ hp

variable [GAPI]

/-- The trace reset has exactly the assigned angular slots, and preserves `e`. -/
lemma reset_patch :
    evalOne (decode (r.b (k.z p)) (a.reset p)) (pd 0 k.z p) = 0 ∧
    (∀ i, evalOne (decode (r.b (k.z p)) (a.reset p)) (da i k.z p) = a.changeE p i) ∧
    e (decode (r.b (k.z p)) (a.reset p)) = 0 := by
  have hs (i) : skew (a.changeE p i) :=
    (GAPI.shift_skew ..).sub ((GAPI.shift_skew ..).smul _)
  have ht : ∑ i, sp p i • a.changeE p i = 0 := by
    simp only [changeE, shiftOf, smul_sub, smul_comm _ (1 - a.β _), Finset.sum_sub_distrib,
      ← Finset.smul_sum, GAPI.shift_tangent _ hp (angular_nhds b.both.1),
      GAPI.shift_tangent _ hp (angular_nhds b.both.2), smul_zero, sub_zero]
  obtain ⟨hl, he⟩ := b.kit.patch_eval hp skew_zero hs ht
  refine ⟨hl, he, funext fun i => ?_⟩
  rw [← evalOne_single (e _) i, evalOne_e, reset, eval_patch skew_zero hs, smul_zero, zero_add]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, changeE, Matrix.sub_mulVec,
    b.kit.shift_X hp, smul_zero, sub_zero, Finset.sum_const_zero, Pi.zero_apply]

lemma blend_slots [RefAPI] :
    e (cx r.b a.blend (k.z p)) = e (r.A0 (k.z p)) ∧
    alongL (cx r.b a.blend) k.z p = alongL r.A0 k.z p ∧
    ∀ i, alongE (cx r.b a.blend) k.z p i =
      alongE r.A0 k.z p i - a.β (k.z p) • shiftOf k k.f p i := by
  have he : cx r.b a.blend (k.z p) =
      r.A0 (k.z p) + a.β (k.z p) • (cx r.b k.star (k.z p) - r.A0 (k.z p)) := by
    rw [← (ref_eq b.kit.rig (b.kit.mem hp)).eq_of_nhds, cx, Seed.blend,
      (lin_decode _).map_add, (lin_decode _).map_smul, (lin_decode _).map_sub]
    rfl
  by_cases hz : a.β (k.z p) = 0
  · simp [alongL, alongE, he, hz]
  have hs := b.blend hz
  have hc := (b.kit.center hp).1
  have h0 : Angular 0 := fun _ _ => angularAt_zero _
  obtain ⟨hl, ha⟩ := (GAPI.rows_iff hc.basis hc.rows (angular_nhds b.both.1)
    (angular_nhds h0) _ _).mp (hs.config hp rfl).rows
  unfold alongL at hl ⊢
  unfold alongE at ha ⊢
  rw [he, eval_add, eval_smul, eval_sub, hl, lin_e.map_add, lin_e.map_smul, lin_e.map_sub,
    hs.frame (b.kit.face hp)]
  simp only [sub_self, smul_zero, add_zero, true_and]
  intro i
  rw [eval_add, eval_smul, eval_sub, ha i, shift_zero, add_zero,
    sub_right_comm, sub_self, zero_sub, smul_neg, ← sub_eq_add_neg, shiftOf]

lemma frame [RefAPI] :
    e (cx r.b a.u (k.z p)) = e (r.A0 (k.z p)) := by
  rw [b.trace_cx hp, lin_e.map_add, (b.reset_patch hp).2.2, add_zero, (b.blend_slots hp).1]

variable [ReducedAPI]

lemma config [RefAPI] : ConfigAt k.T (cx r.b a.u) k.z k.w k.v (dataS a.f) p := by
  have hc := (b.kit.center hp).1
  refine ⟨hc.basis, ?_, hc.smooth, (b.sound (b.kit.face hp)).cx_regular, hc.cdZ, hc.cdW, hc.cdV,
    b.both.2 _ hp, ?_⟩
  · rw [b.frame hp]; exact hc.adapted
  rw [GAPI.rows_iff hc.basis hc.rows (angular_nhds b.both.1) (angular_nhds b.both.2)]
  obtain ⟨_, hl, he⟩ := b.blend_slots hp
  constructor
  · rw [alongL, b.trace_cx hp, eval_add, (b.reset_patch hp).1, add_zero, ← hl]; rfl
  · intro i
    unfold alongE at he ⊢
    rw [b.trace_cx hp, eval_add, (b.reset_patch hp).2.1, he, changeE, sub_smul, one_smul]
    unfold shiftOf
    abel

lemma needle_patch :
    evalOne (decode (r.b (k.z p)) (a.needle p)) (pd 0 k.z p) = k.w p • a.deltaL p ∧
    ∀ i, evalOne (decode (r.b (k.z p)) (a.needle p)) (da i k.z p) = k.w p • a.deltaE p i := by
  obtain ⟨hl, he⟩ := GAPI.goal_skew k.T (dataS a.f) (dataC a.f) (dataB a.f) p
  have hr := (b.draft (b.kit.face hp) (b.kit.ne hp)).cx_regular
  have hf := skew_two (hr.of_le (by simp)).skew_F
  unfold Seed.needle
  apply b.kit.patch_eval hp
  · exact ((hf ..).sub hl).smul _
  · exact fun i => ((he i).sub (hf ..)).smul _
  have hg := GAPI.goal_tangent k.T (dataC a.f) hp (angular_nhds b.both.2) (b.aspects hp).tangent
  have ht := (b.kit.tangent_basis hp).1.tangent
  simp only [smul_comm _ (k.w p), ← Finset.smul_sum, deltaE, goalE, smul_sub, Finset.sum_sub_distrib,
    hg, actualE, actualVA, ← (lin_two_right _ _).map_smul, ← (lin_two_right _ _).map_fsum, ht,
    (lin_two_right _ _).map_zero, sub_zero, smul_zero]

lemma mixed : MixedAt k.T (cx r.b a.u) k.z k.v (dataS a.f) (dataC a.f) (dataB a.f) p := by
  have hm := b.kit.face hp
  have hd := b.draft hm (b.kit.ne hp)
  have hn := cd_decode hd.bSm.cd (b.needle hm (b.kit.ne hp)).cd
  have hc := two_change (hd.cx_regular.cd.differentiableAt (by simp))
    (B := cx r.b (fill k a.needle)) (hn.differentiableAt (by simp))
    (sm_Ω b.kit.rig (b.kit.mem hp)).diff (b.kit.zero hp)
  have he : cx r.b (fill k a.needle) (k.z p) = decode (r.b (k.z p)) (a.needle p) := by
    rw [cx, b.kit.filled hp]
  constructor
  · rw [actualLV, a.cx_u, hc, b.kit.dL hp, zero_smul, add_zero, he, (b.needle_patch hp).1]
    rw [smul_smul, b.kit.dV hp, one_smul]
    exact sub_sub_cancel _ _
  · funext i
    rw [actualVA, a.cx_u, hc, b.kit.dE hp, zero_smul, sub_zero, he, (b.needle_patch hp).2,
      smul_smul, b.kit.dV hp, one_smul]
    exact add_sub_cancel ..

lemma residual_off_tip [RefAPI] : residual r.b a.u a.h (k.z p) = 0 := by
  have hm := b.kit.face hp
  have hx := b.kit.mem hp
  have hg := ReducedAPI.cd_gauge ((b.sound hm).fields (b.sm hx))
  have ⟨hl, he⟩ := GAPI.mixed_reduced hp
    (eventually_mem_nhdsWithin.mono fun _ hy => ⟨b.config hy, b.aspects hy, b.mixed hy⟩)
    (hg.differentiableAt (by simp)) (eventually_mem_nhdsWithin.mono fun _ hy => b.gauge_zero hy)
  rw [residual, b.kit.fiber_zero hp hl he, (lin_encode _).map_zero]
  rw [a.gauge_h, reduced_change (sm_Ω b.kit.rig hx).diff (b.kit.zero hp),
    ← decode_current (b.sound hm), eval_decode, b.kit.filled hp, Seed.last,
    ← b.kit.nV_eq hp, row_smul, lin_lower.map_smul, smul_neg, smul_smul,
    b.kit.dV hp, one_smul, add_neg_cancel]
  exact (cd_lower (b.last hm (b.kit.ne hp)).cd).neg.differentiableAt (by simp)

end

variable [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI]

omit [ReducedAPI] in
lemma frame_all {z} (hz : z ∈ scri) : e (cx r.b a.u z) = e (r.A0 z) := by
  by_cases hn : z = 0
  · subst z
    have hv : a.u 0 = k.star 0 := sub_eq_zero.mp b.tip.value
    simpa only [cx, hv] using b.kit.star.self_of_nhds.frame hz
  · obtain ⟨p, hp, rfl⟩ := b.kit.valid.parametrizes.bij.surjOn ⟨hz, hn⟩
    exact b.frame hp

variable [Profile] [ProfileAPI]

lemma ready : Ready r a.u a.h := by
  have hs := b.kit.star.self_of_nhds
  have h := residual_flat hs.sound hs.sound.drive
    (FlatAt.zero.congr b.kit.star_eq) b.tip b.tip_h
  refine ⟨⟨fun _ => b.sound, fun _ hx => b.sm (scri_sub b.kit.rig hx), ?_, h⟩, ?_⟩
  · intro z hz
    change (gram (e (cx r.b a.u z)))⁻¹ = _
    rw [b.frame_all hz]; rfl
  · intro z hz
    by_cases hn : z = 0
    · exact hn ▸ h.value
    · obtain ⟨p, hp, rfl⟩ := b.kit.valid.parametrizes.bij.surjOn ⟨hz, hn⟩
      exact b.residual_off_tip hp

/-- Any admissible seed upgraded by formal corrections solves the preparation,
apart from estimates. -/
lemma prepared {w v : WField} (hg : Formalized r a.u a.h w v) :
    Prepared r w v a.h := by
  have hu := b.ready.toBoundary
  have hw := hu.above hg.above
  have hv := hu.above hg.witness
  refine ⟨fun _ hz => (b.sm hz).cd, fun _ hz => (hw.sound _ hz).eventually_fields (hw.sm _ hz),
    ?_, fun _ hz => (hg.flat _ hz).pds_zero, fun _ hz => (hv.sound _ hz).uSm,
    fun _ hz _ hl => (hg.jet _ hz).pds_eq (hv.sound _ hz).uSm (by omega), ?_⟩
  · intro z hz
    rw [hw.metric _ hz]
    exact b.kit.rig.characteristic _ hz
  · have hf : FlatAt (w - r.w0 - (k.star - r.w0)) 0 := by
      rw [sub_sub_sub_cancel_right, ← sub_add_sub_cancel w a.u k.star]
      exact hg.above.tip.add b.tip
    intro l i h
    have hs := b.kit.star.self_of_nhds.sound
    have hr := ref_sound b.kit.rig (scri_sub b.kit.rig pole)
    rw [(hf.vanish 4).pds_eq (hs.uSm.sub hr.uSm) (by omega)]
    exact b.kit.valid.tip l i h

end Admissible

/-! ## Scaled curvature

Record curvature in the reference coframe. This lets us estimate the actual
mixed slots by evaluating on the normalized slot vectors `nL`, `nV`, `nE`,
whose scaled versions are controlled by the frame estimates.
-/

def pullTwo (b : Mat 4 4) (g : Two) : Two :=
  fun i j => evalTwo g (b.col i) (b.col j)

def curv (b : BField) (u : WField) (x : V 4) : Two :=
  pullTwo (b x)⁻¹ (F (cx b u) x)

def boostTwo (d : ℝ) (g : Two) : Two :=
  fun i j => d ^ 2 • boostAdj d (g i j)

lemma lin_two_left (g : Two) (y) : IsLinearMap ℝ (fun x => evalTwo g x y) where
  map_add _ _ := by simp only [evalTwo, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul _ _ := two_smul_left ..

lemma eval_pullTwo (b : Mat 4 4) (g : Two) (x y) :
    evalTwo (pullTwo b g) x y = evalTwo g (b *ᵥ x) (b *ᵥ y) := by
  have he (x) : b *ᵥ x = ∑ i, x i • b.col i := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, mul_comm (x _)]
  rw [he, (lin_two_left _ _).map_fsum, he]
  simp only [two_smul_left]
  simp only [(lin_two_right _ _).map_fsum, (lin_two_right _ _).map_smul,
    Finset.smul_sum, smul_smul]
  rfl

lemma pullTwo_comp (b c : Mat 4 4) (g : Two) :
    pullTwo c (pullTwo b g) = pullTwo (b * c) g := by
  funext i j
  exact eval_pullTwo ..

lemma eval_boostTwo (d : ℝ) (g : Two) (x y) :
    evalTwo (boostTwo d g) x y = d ^ 2 • boostAdj d (evalTwo g x y) := by
  simp only [evalTwo, boostTwo, (lin_boostAdj _).map_fsum, (lin_boostAdj _).map_smul,
    Finset.smul_sum, smul_comm (d ^ 2)]

section
variable [ReducedAPI] {b : BField} {u : WField} {x : V 4}

lemma curv_pull [GaugeAPI] {f : V 4 → V 4}
    (ha : DifferentiableAt ℝ (cx b u) (f x))
    (hf : ContDiffAt ℝ ∞ f x) (hd : (jacmat f x).det ≠ 0) :
    curv (pullB b f) (u ∘ f) x = curv b u (f x) := by
  have he : F (pullback (cx b u) f) x = pullTwo (jacmat f x) (F (cx b u) (f x)) :=
    funext fun _ => funext fun _ => F_pullback ha (hf.of_le (by decide)) ..
  rw [curv, ReducedAPI.cx_pull, he, pullTwo_comp, pullB, Matrix.mul_inv_rev, ← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), one_mul, curv]

lemma curv_zoom {d : ℝ} (hd : 0 < d)
    (ha : DifferentiableAt ℝ (cx b u) (d • x)) :
    curv (zoom d b) (zoomW d u) x = boostTwo d (curv b u (d • x)) := by
  let A := cx b u
  let B := cx (zoom d b) (zoomW d u)
  let f : V 4 → V 4 := d • id
  have hf : DifferentiableAt ℝ f x := differentiableAt_id.const_smul d
  have he : B = fun y => (lin_boostA d).realCLM ((A ∘ f) y) :=
    funext fun _ => ReducedAPI.cx_zoom hd b u _
  have hp (i j) : pd i B x j = d ^ 2 • boostAdj d (pd i A (d • x) j) := by
    have hA : DifferentiableAt ℝ A (f x) := ha
    rw [he, pd_clm_comp _ (hA.comp _ hf), pd_comp hA hf, show f = d • id from rfl,
      pd_const_smul, pd_id, map_smul, map_smul, Pi.smul_apply, sq, mul_smul]
    rfl
  have hb : B x = boostA d (A (d • x)) := ReducedAPI.cx_zoom hd b u x
  have hF : F B x = boostTwo d (F A (d • x)) := by
    funext i j
    simp only [F, hp, hb, boostA, smul_mul_assoc, mul_smul_comm, boostTwo,
      (lin_boostAdj _).map_sub, (lin_boostAdj _).map_add, boostAdj_mul hd.ne', smul_add,
      smul_sub, sq, mul_smul]
  change pullTwo _ (F B x) = _
  rw [hF]
  funext i j
  exact eval_boostTwo ..

lemma LocalPlate.curv_eq [GaugeAPI] {d : ℝ} {f : V 4 → V 4}
    (s : LocalPlate r d f x) (hu : Sound r.b u (f (d • x))) :
    (fun y => boostTwo d (curv r.b u (f (d • y)))) =ᶠ[𝓝 x]
      curv (r.bAt d f) ((plate d f).read pW u) := by
  have hc : ContinuousAt (fun y => d • y) x := continuousAt_id.const_smul d
  filter_upwards [hc.eventually s.chart, s.good.change.sm.cont.eventually hu.eventually] with y hf h
  have ha := h.cx_regular.cd.differentiableAt (by simp)
  have hp := (ReducedAPI.pull (x := d • y) (f := f) h.fields0 hf.1 hf.2).1
  rw [← curv_pull (x := d • y) (f := f) ha hf.1 hf.2]
  exact (curv_zoom s.pos ((ReducedAPI.regular_cx hp).cd.differentiableAt (by simp))).symm

end

/-! ### Curvature estimates -/

variable {d w : Hy ℝ} {q : ℝ}

section
variable {x : Hy (V 4)}

lemma Close.mmul {g g' h h' : Hy (V 4 → Mat 6 6)}
    (hg : Close w g g' x) (hh : Close w h h' x) :
    Close w (fun y => g y * h y) (fun y => g' y * h' y) x :=
  (hg.prod hh).then_cd (contDiff_fst.matrix_mul contDiff_snd)

lemma Close.field {A B : Hy Conn} (ha : Close w A B x) :
    Close w (F A) (F B) x :=
  .pi fun i => .pi fun j =>
    ((((ha.pd i).apply j).sub ((ha.pd j).apply i)).add
      ((ha.apply i).mmul (ha.apply j))).sub ((ha.apply j).mmul (ha.apply i))

lemma Close.two {g g' : Hy (V 4 → Two)} {u u' v v' : Hy (V 4 → V 4)}
    (hg : Close w g g' x) (hu : Close w u u' x) (hv : Close w v v' x) :
    Close w (fun y => evalTwo (g y) (u y) (v y)) (fun y => evalTwo (g' y) (u' y) (v' y)) x := by
  unfold evalTwo
  exact .sum fun i => .sum fun j =>
    ((hu.apply i).mul (hv.apply j)).smul ((hg.apply i).apply j)

lemma Stable.inv_b {b : Hy BField} {v : Hy WField} (h : Stable b v x) :
    Cost 1 (fun y => (b y)⁻¹) x := by
  obtain ⟨_, hv⟩ := h.uCost.shadow
  refine h.bCost.profile fun a hb => ?_
  filter_upwards [continuousAt_id.matrix_det.eventually_ne (h.regular hb hv).1] with _ hc
  exact contDiffAt_id.matrix_inv hc

lemma Stable.curv_close {b : Hy BField} {u v : Hy WField} (h : Stable b v x)
    (hu : Close w u v x) : Close w (curv b u) (curv b v) x := by
  have ha : Close w (cx b u) (cx b v) x :=
    (h.bCost.close.prod hu).then_cd
      (contDiff_iff_contDiffAt.mpr fun _ => cd_decode contDiffAt_fst contDiffAt_snd)

  have hb (i) : Cost 1 (fun y => (b y)⁻¹ |>.col i) x := .pi fun j => h.inv_b.entry j i
  exact .pi fun i => .pi fun j => ha.field.two (hb i).close (hb j).close

end

namespace View.Solid

variable [RefAPI] [ReducedAPI] [GaugeAPI] {u v : Hy WField} {s : View r q d}

lemma read_curv (h : s.Solid u) :
    Ev ((fun y => boostTwo d (curv r.b u (s.l.k y))) =ᶠ[𝓝 s.x]
      curv s.b (s.l.read pW u)) := by
  filter_upwards [s.chart, h.sound] with _ hs hu using hs.curv_eq hu

lemma curv_close (h : s.Solid v) (hu : s.Gap pW w u v) (hw : w ≺ 1) :
    Close w (fun y => boostTwo d (curv r.b u (s.l.k y)))
      (fun y => boostTwo d (curv r.b v (s.l.k y))) s.x :=
  (h.stable.curv_close hu).congr (h.perturb hu hw).read_curv h.read_curv

end View.Solid

/-! ## Cylinder estimates -/

/-- A ring point in the reference marking. We measure cylinder fields
in clock coordinates here. -/
structure Station (r : Rig) (k : Reference) (q : ℝ) (d : Hy ℝ) where
  c : Hy (V 4)
  kit : Kit r k
  ring : RingPoint q d c

namespace Station
open Clock

variable (t : Station r k q d)

lemma tube_ev : Ev (∀ᶠ y in 𝓝 t.c, y ∈ tube k.κ) :=
  t.ring.mem.mono t.kit.collar.tube_ev

lemma cyl_ev : Ev (∀ᶠ y in 𝓝 t.c, k.point y ∈ cyl) :=
  t.tube_ev.mono fun h => h.mono fun _ hy => t.kit.valid.point_mem hy

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : Hy (V 4 → E)}

def Toll (w : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  Cost w (fun y => f (k.point y)) t.c

def agrees (f g : Hy (V 4 → E)) : Prop :=
  Ev (∀ᶠ y in 𝓝 t.c, f (k.point y) = g (k.point y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma agrees_of (h : Ev (∀ p ∈ cyl, f p = g p)) : t.agrees f g := by
  filter_upwards [h, t.cyl_ev] with _ he hc
  exact hc.mono fun _ hp => he _ hp

namespace Toll
variable {t}

lemma cost (hf : t.Toll w f) : Cost w (fun y => f (k.point y)) t.c := hf

lemma mono (hf : t.Toll w f) {w' : Hy ℝ} (hw : w ≲ w') : t.Toll w' f := hf.cost.mono hw

lemma congr (hf : t.Toll w f) (he : t.agrees g f) : t.Toll w g := hf.cost.congr he

lemma on_cyl (hf : t.Toll w f) (he : Ev (∀ p ∈ cyl, g p = f p)) : t.Toll w g :=
  hf.congr (t.agrees_of he)

lemma zero : t.Toll w (fun _ => (0 : E)) := Cost.zero

lemma add (hf : t.Toll w f) (hg : t.Toll w g) : t.Toll w (fun p => f p + g p) :=
  hf.cost.add hg

lemma sub (hf : t.Toll w f) (hg : t.Toll w g) : t.Toll w (fun p => f p - g p) :=
  hf.cost.sub hg

lemma smul {a : Hy (V 4 → ℝ)} (ha : t.Toll 1 a) (hf : t.Toll w f) :
    t.Toll w (fun p => a p • f p) := ha.cost.smul hf

lemma pow {a : Hy (V 4 → ℝ)} (ha : t.Toll 1 a) (n : ℕ) :
    t.Toll 1 (fun p => a p ^ n) := ha.cost.pow _

lemma sum {ι : Type} [Fintype ι] {f : Hy (ι → V 4 → E)}
    (hf : ∀ i, t.Toll w (f i)) : t.Toll w (fun p => ∑ i, f i p) :=
  Cost.sum (f := fun i y => f i (k.point y)) hf

end Toll

lemma toll_of_view
    (hf : ∀ s : View r q d, Ev (s.z = cz t.c) → Cost w (fun y => f (s.l.k y)) s.x) :
    t.Toll w (fun p => f (k.z p)) := by
  have hc := t.kit.collar.cost_cz t.ring f (fun _ _ hs => hf ⟨_, _, t.kit.rig, hs⟩)
  refine (Transport.project_cost t.ring.mem hc).congr ?_
  filter_upwards [t.tube_ev] with _ hy
  exact hy.mono fun _ h => congrArg f (t.kit.valid.point_map _ h)

lemma close_of_view
    (hf : ∀ s : View r q d, Close w (fun y => f (s.l.k y)) (fun y => g (s.l.k y)) s.x) :
    Close w (fun y => f (k.z (k.point y))) (fun y => g (k.z (k.point y))) t.c :=
  ⟨t.toll_of_view (f := f) fun s _ => (hf s).left,
   t.toll_of_view (f := g) fun s _ => (hf s).right,
   t.toll_of_view (f := fun z => f z - g z) fun s _ => (hf s).diff⟩

lemma toll_of (hf : Ev (∀ p ∈ cyl, ContDiffAt ℝ ∞ f p))
    (hj : AllJetAt .base w (fun y => f (k.point y)) t.c) : t.Toll w f := by
  refine ⟨?_, hj⟩
  filter_upwards [hf, t.tube_ev, t.cyl_ev] with _ hf ht hc
  filter_upwards [ht, hc] with y ht hc using (hf _ hc).comp y (t.kit.valid.point_cd y ht)

end

lemma scaled : k.Scaled d t.c :=
  t.kit.valid.scaled d t.c (t.kit.collar.toTube t.ring.mem) t.ring.pos t.ring.scale

lemma round : RoundSample k.T d k.point t.c :=
  ⟨t.ring.pos, t.cyl_ev.mono (fun h => h.self_of_nhds), t.scaled.time,
    t.scaled.jets_time, t.scaled.jets_sp, t.scaled.jets_ξ, t.scaled.jets_L, t.scaled.jets_E⟩

section
variable [IntegralAPI]

lemma toll_w : t.Toll 1 (fun p => d * k.w p) :=
  t.toll_of (.of_forall fun _ hp => contDiffAt_const.mul (t.kit.center hp).1.cdW)
    t.scaled.jets_w

lemma toll_inv : t.Toll 1 (fun p => (d * k.w p)⁻¹) :=
  t.toll_w.cost.inv t.scaled.w.2

lemma toll_nL : t.Toll 1 (fun p => d⁻¹ • nL k p) := by
  have h : t.Toll 1 (fun p => boostI d (k.T.L p)) :=
    t.toll_of (.of_forall fun _ hp =>
      (contDiffAt_const.matrix_mulVec (t.kit.center hp).1.smooth.cdL).const_smul (d⁻¹))
      t.scaled.jets_L
  simpa only [id_eq, middle_boostI] using! h.cost.then_cd
    (contDiff_iff_contDiffAt.mpr fun _ => cd_middle contDiffAt_id)

lemma toll_nE (i) : t.Toll 1 (fun p => nE k p i) := by
  have h : t.Toll 1 (fun p => boost d *ᵥ k.T.E i p) :=
    t.toll_of (.of_forall fun _ hp =>
      contDiffAt_const.matrix_mulVec ((t.kit.center hp).1.smooth.cdE i)) (t.scaled.jets_E i)
  simpa only [id_eq, middle_boost] using! h.cost.then_cd
    (contDiff_iff_contDiffAt.mpr fun _ => cd_middle contDiffAt_id)

lemma toll_nV : t.Toll 1 (fun p => d • nV k p) := by
  have h : t.Toll 1 (fun p => d • (boost d *ᵥ k.T.N p)) :=
    t.toll_of (.of_forall fun _ hp =>
      (contDiffAt_const.matrix_mulVec (t.kit.center hp).1.smooth.cdN).const_smul d)
      t.scaled.jets_N
  simpa only [id_eq, middle_smul, middle_boost] using! h.cost.then_cd
    (contDiff_iff_contDiffAt.mpr fun _ => cd_middle contDiffAt_id)

end
end Station

namespace Kit

variable [IntegralAPI] (h : Kit r k) (hp : p ∈ cyl)
variable {a : ℝ} (ha : a ≠ 0) (u : WField)
include h hp ha

lemma curv_slot (x y : V 4) :
    (a * k.w p)⁻¹ ^ 2 •
      evalTwo (boostTwo a (curv r.b u (k.z p)))
        (k.w p • (r.b (k.z p) *ᵥ x)) (k.w p • (r.b (k.z p) *ᵥ y)) =
    boostAdj a (evalTwo (F (cx r.b u) (k.z p)) x y) := by
  have hd : (r.b (k.z p)).det ≠ 0 := (h.good hp).det_coframe
  rw [two_smul_left, (lin_two_right _ _).map_smul, eval_boostTwo, curv,
    eval_pullTwo, inv_mulVec_mulVec₀ hd, inv_mulVec_mulVec₀ hd,
    smul_smul (k.w p) (k.w p), ← sq, smul_smul (k.w p ^ 2), mul_comm (k.w p ^ 2),
    ← mul_pow, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (mul_ne_zero ha (h.w_ne hp)))]

lemma boost_actualL :
    boostAdj a (actualL r k u p) = (a * k.w p)⁻¹ ^ 2 •
      evalTwo (boostTwo a (curv r.b u (k.z p))) (a⁻¹ • nL k p) (a • nV k p) := by
  rw [two_smul_left, (lin_two_right _ _).map_smul, inv_smul_smul₀ ha,
    ← h.nL_eq hp, ← h.nV_eq hp, h.curv_slot hp ha]
  rfl

lemma boost_actualE (i) :
    a • boostAdj a (actualE r k u p i) = (a * k.w p)⁻¹ ^ 2 •
      evalTwo (boostTwo a (curv r.b u (k.z p))) (a • nV k p) (nE k p i) := by
  rw [two_smul_left, smul_comm _ a, ← h.nV_eq hp, ← h.nE_eq hp, h.curv_slot hp ha]
  rfl

end Kit

lemma Station.toll_actual [IntegralAPI] [RefAPI] [ReducedAPI] [GaugeAPI]
    (t : Station r k q d) {u v : Hy WField}
    (hv : ∀ s : View r q d, s.Solid v) (hu : ∀ s : View r q d, s.Gap pW w u v) (hw : w ≺ 1) :
    t.Toll w (fun p => boostAdj d (actualL r k u p) - boostAdj d (actualL r k v p)) ∧
    ∀ i, t.Toll w (fun p =>
      d • boostAdj d (actualE r k u p i) - d • boostAdj d (actualE r k v p i)) := by
  have hc := t.close_of_view (f := fun z => boostTwo d (curv r.b u z))
    (g := fun z => boostTwo d (curv r.b v z)) (fun s => (hv s).curv_close (hu s) hw)
  constructor
  · have h := hc.two t.toll_nL.cost.close t.toll_nV.cost.close
    refine ((t.toll_inv.pow 2).cost.close.smul h).diff.congr ?_
    filter_upwards [t.cyl_ev, t.ring.nz] with _ hm hd
    filter_upwards [hm] with _ hp
    rw [t.kit.boost_actualL hp hd, t.kit.boost_actualL hp hd]
  · intro i
    have h := hc.two t.toll_nV.cost.close (t.toll_nE i).cost.close
    refine ((t.toll_inv.pow 2).cost.close.smul h).diff.congr ?_
    filter_upwards [t.cyl_ev, t.ring.nz] with _ hm hd
    filter_upwards [hm] with _ hp
    rw [t.kit.boost_actualE hp hd, t.kit.boost_actualE hp hd]

/-! ## Estimates for corrections -/

section
variable {d : ℝ}

lemma rank_smul_left (x : V 4) (c : ℝ) (m : Mat 6 6) : rank (c • x) m = c • rank x m := by
  funext i
  simp only [rank, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

lemma rank_smul_right (x : V 4) (c : ℝ) (m : Mat 6 6) : rank x (c • m) = c • rank x m := by
  funext i
  simp only [rank, lin_upper.map_smul, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]

lemma scale_rank (hd : d ≠ 0) (x : V 4) (m : Mat 6 6) :
    scaleW d (rank x m) = d • rank x (boostAdj d m) := by
  rw [← rank_smul_right]
  refine wRow_ext fun i => ?_
  rw [wRow_scaleW, wRow_rank, (lin_scaleU _).map_smul, wRow_rank, upper_boostAdj hd]

lemma scale_patch (hd : d ≠ 0) (l : Mat 6 6) (g : Fin 3 → Mat 6 6) :
    scaleW d (patch k p l g) = (d * k.w p) •
      (rank (nV k p) (boostAdj d l) + ∑ i, rank (nE k p i) (boostAdj d (g i))) := by
  simp only [patch, (lin_scaleW _).map_smul, (lin_scaleW _).map_add, (lin_scaleW _).map_fsum,
    scale_rank hd, ← Finset.smul_sum, ← smul_add, smul_smul, mul_comm (k.w p)]

lemma rank_zero (x : V 4) : rank x 0 = 0 := by
  funext i; simp only [rank, lin_upper.map_zero, Pi.zero_apply, mul_zero]

namespace Seed

variable (a : Seed r k)

lemma scale_reset (hd : d ≠ 0) :
    act pW d (a.reset p) =
      (d * k.w p) • ∑ i, rank (nE k p i) (boostAdj d (a.changeE p i)) := by
  change scaleW _ _ = _
  rw [reset, scale_patch hd, (lin_boostAdj _).map_zero, rank_zero, zero_add]

lemma scale_needle (hd : d ≠ 0) :
    act (raise pW 2) d (a.needle p) = (d * k.w p)^2 •
      (rank (d • nV k p) (boostAdj d (a.deltaL p)) +
        ∑ i, rank (nE k p i) (d • boostAdj d (a.deltaE p i))) := by
  rw [act_raise]
  change _ • scaleW _ _ = _
  rw [needle, scale_patch hd]
  simp only [(lin_boostAdj _).map_smul, rank_smul_left, rank_smul_right,
    ← Finset.smul_sum, ← smul_add, smul_smul]
  congr 1; ring

end Seed

lemma scale_row (u : WVal) (x : V 4) :
    act (raise pH 2) d (readRow u x) = readRow (act pR d u) (d • x) := by
  rw [act_raise, pR, act_raise, row_smul]
  change _ • scaleH _ _ = d • readRow (_ • scaleW _ _) _
  simp only [readRow, evalOne, scaleH_eq, (lin_scaleU _).map_fsum, (lin_scaleU _).map_smul,
    lin_wRow.map_smul, Pi.smul_apply, wRow_scaleW, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [smul_smul]
  congr 1; ring

end

namespace Station

lemma Toll.rank {t : Station r k q d} {x : Hy (V 4 → V 4)} {g : Hy (V 4 → Mat 6 6)}
    (hx : t.Toll 1 x) (hg : t.Toll w g) :
    t.Toll w (fun p => rank (x p) (g p)) := by
  have h := hx.cost.then_cd (contDiff_const (c := eta 4) |>.matrix_mulVec contDiff_id)
  exact Cost.pi fun i => (h.apply i.1).mul ((hg.cost.map lin_upper.realCLM).apply i.2)

lemma Toll.readRow {t : Station r k q d} {u : Hy WField} {x : Hy (V 4 → V 4)}
    (hu : t.Toll w u) (hx : t.Toll 1 x) :
    t.Toll w (fun p => readRow (u p) (x p)) := by
  simp only [Toll, SE.readRow, evalOne]
  exact Cost.sum fun i => (hx.cost.apply i).smul ((hu.cost.map lin_wRow.realCLM).apply i)

variable [IntegralAPI] (t : Station r k q d) {a : Hy (Seed r k)}

lemma toll_reset (hf : ∀ i, t.Toll w (fun p => boostAdj d (a.changeE p i))) :
    t.Toll w (fun p => act pW d (a.reset p)) := by
  refine (t.toll_w.smul (Toll.sum fun i => (t.toll_nE i).rank (hf i))).on_cyl ?_
  filter_upwards [t.ring.nz] with _ hd p _ using a.scale_reset hd

lemma toll_needle (hl : t.Toll w (fun p => boostAdj d (a.deltaL p)))
    (he : ∀ i, t.Toll w (fun p => d • boostAdj d (a.deltaE p i))) :
    t.Toll w (fun p => act (raise pW 2) d (a.needle p)) := by
  refine ((t.toll_w.pow 2).smul ((t.toll_nV.rank hl).add
    (Toll.sum fun i => (t.toll_nE i).rank (he i)))).on_cyl ?_
  filter_upwards [t.ring.nz] with _ hd p _ using a.scale_needle hd

lemma toll_last (hu : ∀ s : View r q d, s.Fee pR w (current r a.u)) :
    t.Toll w (fun p => act (raise pH 2) d (a.last p)) := by
  have h := t.toll_of_view (f := fun z => act pR d (current r a.u z)) fun s _ => hu s
  simp only [Seed.last, scale_row]
  exact h.readRow t.toll_nV

end Station

lemma Kit.fee_fill {ι : Type} [Fintype ι] {g : Hy (V 4 → ι → ℝ)} {p : ι → ℕ}
    (h : Kit r k) (s : View r q d)
    (hg : ∀ t : Station r k q d, t.Toll w (fun x => act p d (g x))) :
    s.Fee p w (fill k g) :=
  h.collar.wrap_fee s fun c hc => hg ⟨c, h, hc⟩

/-- A comparison regime for a seed. Either with a standard seed, compared
to `star` on infinitesimal early scales; or in a hyper-family, compared
to the center, on all scales. Here `d` is a single scale, `v` the
background for comparison, and `w` the target size of scaled differences.

We ask for the input mismatch with this background to be controlled:
the deviation of the blended field, the discrepancy of angular shifts,
and the change in mixed curvature from background to prescription.
-/
structure Regime (q : ℝ) (d w : Hy ℝ) (a : Hy (Seed r k)) (v : WField) : Prop where
  kit : Kit r k
  tiny : w ≺ 1
  solid (s : View r q d) : s.Solid v
  equation (s : View r q d) : s.Fee pR w (current r v)
  blend (s : View r q d) : s.Gap pW w a.blend v
  changeE (t : Station r k q d) (i) : t.Toll w (fun p => boostAdj d (a.changeE p i))
  goalL (t : Station r k q d) :
    t.Toll w (fun p => boostAdj d (goalL k a.f p) - boostAdj d (actualL r k v p))
  goalE (t : Station r k q d) (i) :
    t.Toll w (fun p => d • boostAdj d (goalE k a.f p i) - d • boostAdj d (actualE r k v p i))

namespace Regime

variable [IntegralAPI] {a : Hy (Seed r k)} {v : WField}
variable (h : Regime q d w a v) (s : View r q d)
include h

lemma gap_draft : s.Gap pW w a.draft v :=
  (h.blend s).shift (h.kit.fee_fill s fun t => t.toll_reset (h.changeE t)) h.tiny.bound

lemma solid_draft : s.Solid a.draft :=
  (h.solid s).perturb (h.gap_draft s) h.tiny

variable [RefAPI] [ReducedAPI] [GaugeAPI]

lemma fee_needle : s.Fee (raise pW 2) w (fill k a.needle) := by
  refine h.kit.fee_fill s fun t => t.toll_needle ?_ ?_
  · simp only [Seed.deltaL, (lin_boostAdj _).map_sub]
    simpa only [sub_sub_sub_cancel_right] using
      (t.toll_actual h.solid h.gap_draft h.tiny).1.sub (h.goalL t)
  · intro i
    simp only [Seed.deltaE, (lin_boostAdj _).map_sub, smul_sub]
    simpa only [sub_sub_sub_cancel_right] using
      (h.goalE t i).sub ((t.toll_actual h.solid h.gap_draft h.tiny).2 i)

variable [SampleAPI]

lemma gap_u : s.Gap pW w a.u v :=
  (h.gap_draft s).shift (h.fee_needle s).times h.tiny.bound

lemma solid_u : s.Solid a.u := (h.solid s).perturb (h.gap_u s) h.tiny

lemma gap_drive : s.Gap pH w (drive r.b a.u) (drive r.b v) :=
  (h.solid s).drive_gap (h.gap_u s) h.tiny

variable [Profile] [ProfileAPI]

lemma fee_current : s.Fee pR w (current r a.u) :=
  ((h.solid s).residual_gap (h.gap_u s) (h.gap_drive s) h.tiny).fee (h.equation s)

lemma fee_last : s.Fee (raise pH 2) w (fill k a.last) :=
  h.kit.fee_fill s fun t => t.toll_last fun s => h.fee_current s

lemma gap_h : s.Gap pH w a.h (drive r.b v) :=
  (h.gap_drive s).shift (h.fee_last s).times h.tiny.bound

end Regime

end

/-!
## Conclusion of characteristic preparation

Now consider our seeds, checking the hypotheses for `Regime`.
Specifically we use two comparisons:

* each individual seed vs. the flat comparison solution `star`, on vertex scales;
* the perturbation family vs. the quiet reference solution, on all scales.

For the latter, we set a sufficiently small blending radius in the seed;
we also run the comparison one seed at a time to get the right weights for
that seed at *all* orders.
-/

open Set Filter Ultra News Cartan G Clock
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {r : Rig} {k : Reference} {q : ℝ} {d w : Hy ℝ}

/-! ## The inputs at scale -/

def outS (k : Reference) (d : ℝ) (f : News) (i : Fin 3) (p : V 4) :=
  boostAdj d (shiftOf k f p i)

def outL (k : Reference) (d : ℝ) (f : News) (p : V 4) :=
  boostAdj d (goalL k f p)

def outE (k : Reference) (d : ℝ) (f : News) (i : Fin 3) (p : V 4) :=
  d • boostAdj d (goalE k f p i)

section
variable [IntegralAPI] (h : Kit r k) (b : ℝ) {f : News} (hf : HasDecay f)
variable {p : V 4} (hp : p ∈ cyl)
include h hf hp

lemma Kit.cdS (i) : ContDiffAt ℝ ∞ (outS k b f i) p :=
  (lin_boostAdj b).realCLM.contDiff.contDiffAt.comp p (contDiffAt_pi.mp
    (IntegralAPI.cd_shift (h.center hp).1.smooth ((IntegralAPI.integrate hf).1 p hp)) i)

lemma Kit.cdGoals :
    ContDiffAt ℝ ∞ (outL k b f) p ∧ ∀ i, ContDiffAt ℝ ∞ (outE k b f i) p := by
  have ha := IntegralAPI.integrate hf
  have hg := IntegralAPI.cd_goal (h.center hp).1.smooth (ha.1 p hp) (ha.2.2.1 p hp)
  have hm := (lin_boostAdj b).realCLM.contDiff (n := ∞)
  exact ⟨hm.contDiffAt.comp p hg.1, fun i =>
    (hm.contDiffAt.comp p (contDiffAt_pi.mp hg.2 i)).const_smul _⟩
end

namespace Station
variable (t : Station r k q d)

lemma germ {P : Hy (V 4 → Prop)}
    (h : ∀ s : View r q d, Ev (∀ᶠ y in 𝓝 s.z, P y)) :
    Ev (∀ᶠ y in 𝓝 t.c, P (k.z (k.point y))) := by
  obtain ⟨s, he⟩ := t.kit.collar.view t.ring
  filter_upwards [h s, he, t.ring.mem] with _ h he hc
  have ht := t.kit.collar.tube_of hc
  rw [he, ← toCyl_eq hc, ← t.kit.valid.point_map _ ht] at h
  exact (((t.kit.valid.parametrizes.cd _ (t.kit.valid.point_mem ht)).continuousAt.comp
    (t.kit.valid.point_cd _ ht).continuousAt)).eventually h

variable [IntegralAPI]

lemma inputs {f : News} (hf : HasDecay f) (h : InputEst k.T f d k.point t.c w) :
    (∀ i, t.Toll w (outS k d f i)) ∧
    t.Toll w (outL k d f) ∧
    ∀ i, t.Toll w (outE k d f i) := by
  exact ⟨fun i => t.toll_of (.of_forall fun _ hp => t.kit.cdS d hf hp i) (h.shift_est i),
    t.toll_of (.of_forall fun _ hp => (t.kit.cdGoals d hf hp).1) h.lv,
    fun i => t.toll_of (.of_forall fun _ hp => (t.kit.cdGoals d hf hp).2 i) (h.va i)⟩

lemma difference {f : Hy News} (hf : Ev (HasDecay f))
    (h : InputDiff k.T f k.f d k.point t.c w) :
    (∀ i, t.Toll w (fun p => outS k d f i p - outS k d k.f i p)) ∧
    t.Toll w (fun p => outL k d f p - outL k d k.f p) ∧
    ∀ i, t.Toll w (fun p => outE k d f i p - outE k d k.f i p) := by
  have hk := t.kit.decay
  exact ⟨fun i => t.toll_of (hf.mono fun hf _ hp =>
      (t.kit.cdS d hf hp i).sub (t.kit.cdS d hk hp i)) (h.shift_est i),
    t.toll_of (hf.mono fun hf _ hp =>
      (t.kit.cdGoals d hf hp).1.sub (t.kit.cdGoals d hk hp).1) h.lv,
    fun i => t.toll_of (hf.mono fun hf _ hp =>
      ((t.kit.cdGoals d hf hp).2 i).sub ((t.kit.cdGoals d hk hp).2 i)) (h.va i)⟩

end Station

lemma Station.positive (t : Station r k q d) (he : earlyScale q d) :
    Ev (0 ≤ k.point t.c 0) := t.scaled.early (t.ring.early he.1 he.2)

lemma Station.allowed (t : Station r k q d) :
    d ≐ 1 ∨ q ≤ 1 ∨ (q ≤ 3.9 ∧ Ev (0 ≤ k.point t.c 0)) := by
  obtain ⟨s, _⟩ := t.kit.collar.view t.ring
  rcases s.sample.cases with he | he | he
  · exact .inr (.inr ⟨he.2.2.le.trans (by norm_num), t.positive ⟨he.1, he.2.2⟩⟩)
  · exact .inr (.inl (he.2.2.2.1.le.trans (by norm_num)))
  · exact .inl he.1

/-! ## Individual seed: all-orders flat comparison -/

namespace Seed

variable (a : Seed r k)

lemma β_tip : a.β =ᶠ[𝓝 0] fun _ => 1 := by
  have ht : Tendsto (fun z : V 4 => a.ρ⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, smul_zero] using (continuousAt_id (x := (0 : V 4))).tendsto.const_smul a.ρ⁻¹
  exact ht.eventually cut_near

lemma blend_tip : a.blend =ᶠ[𝓝 0] k.star := by
  filter_upwards [a.β_tip] with _ he
  rw [blend, he, one_smul, add_sub_cancel]

lemma vertex_u : a.u 0 = k.star 0 := by
  rw [u, draft, a.blend_tip.eq_of_nhds, fill, fill, wrap_tip, wrap_tip, smul_zero, add_zero, add_zero]

lemma vertex_h : a.h 0 = drive r.b a.u 0 := by
  rw [h, fill, wrap_tip, smul_zero, add_zero]

end Seed

namespace Kit

open Seed

variable [IntegralAPI] [RefAPI] (h : Kit r k) {a : Seed r k} (hf : Schwartz a.f)
include h hf

lemma rapid_inputs (he : earlyScale q d) (m : ℝ) (t : Station r k q d) :
    (∀ i, t.Toll (d ^ m) (fun p => boostAdj d (a.changeE p i))) ∧
    t.Toll (d ^ m) (fun p => boostAdj d (goalL k a.f p) - boostAdj d (actualL r k k.star p)) ∧
    ∀ i, t.Toll (d ^ m) (fun p =>
      d • boostAdj d (goalE k a.f p i) - d • boostAdj d (actualE r k k.star p i)) := by
  obtain ⟨hs, hl, he'⟩ := t.inputs (.of_schwartz hf)
    (IntegralAPI.rapid hf t.round (t.positive he) m)

  have hb := t.germ (P := fun z => a.β z = 1) (fun s =>
    (s.early_near he).ev (eventually_eventually_nhds.mpr a.β_tip))
  have hz := t.germ (P := Star r k) (fun s => (s.early_near he).ev (eventually_eventually_nhds.mpr h.star))
  have hg (x y) : evalTwo 0 x y = 0 := by simp [evalTwo]
  refine ⟨fun i => (hs i).congr ?_, hl.congr ?_, fun i => (he' i).congr ?_⟩
  · refine hb.mono fun hb => hb.mono fun _ he => ?_
    beta_reduce
    rw [changeE, he, sub_self, zero_smul, sub_zero, outS]
  · refine hz.mono fun hz => hz.mono fun _ he => ?_
    beta_reduce
    rw [actualL, actualLV, he.zero, hg, (lin_boostAdj _).map_zero, sub_zero, outL]
  · refine hz.mono fun hz => hz.mono fun _ he => ?_
    beta_reduce
    rw [actualE, actualVA, he.zero, hg, (lin_boostAdj _).map_zero, smul_zero, sub_zero, outE]

lemma individual (he : earlyScale q d) (m : ℝ) (hm : 0 < m) :
    Regime q d (d ^ m) a k.star := by
  have hs (s : View r q d) := s.early_solid he h.star.self_of_nhds.sound
  have ht := tiny_rpow hm he.1
  have hi := h.rapid_inputs hf he m
  refine ⟨h, ht, hs, fun s => ?_, fun s => ?_, fun t => (hi t).1,
    fun t => (hi t).2.1, fun t => (hi t).2.2⟩
  · exact View.Fee.zero.congr ((s.early_near he).ev (eventually_eventually_nhds.mpr h.star_eq))
  · refine View.Gap.of_diff (hs s).fee (View.Fee.zero.congr ?_) ht.bound
    exact (s.early_near he).ev (eventually_eventually_nhds.mpr
      (a.blend_tip.mono fun _ he => sub_eq_zero.mpr he))

variable [SampleAPI] [ReducedAPI] [GaugeAPI]

lemma tip : FlatAt (a.u - k.star) 0 := by
  refine flat_of_fee h.rig pW (sub_eq_zero.mpr a.vertex_u) (fun hd n hn s => ?_)
  simpa only [Real.rpow_natCast] using!
    ((h.individual hf ⟨hd, rfl⟩ n (by exact_mod_cast hn)).gap_u s).diff

lemma sound_tip : Sound r.b a.u 0 :=
  let hs := h.star.self_of_nhds.sound
  ⟨hs.bSm,
    by simpa only [Pi.sub_apply, sub_add_cancel] using (h.tip hf).sm.add hs.uSm,
    by rw [a.vertex_u]; exact hs.reg⟩

lemma tip_h [Profile] [ProfileAPI] : FlatAt (a.h - drive r.b k.star) 0 := by
  refine flat_of_fee h.rig pH ?_ (fun hd n hn s => ?_)
  · rw [Pi.sub_apply, a.vertex_h, drive, drive, a.vertex_u,
      ((h.tip hf).vanish 2).grad_eq h.star.self_of_nhds.sound.uSm, sub_self]
  · simpa only [Real.rpow_natCast] using!
      ((h.individual hf ⟨hd, rfl⟩ n (by exact_mod_cast hn)).gap_h s).diff

end Kit

/-! ## Family comparison -/

/-- Perturbative seed: Schwartz news within `ε` of the reference marking,
and a very small blending radius. -/
structure Family (ε : Hy ℝ) (a : Hy (Seed r k)) : Prop where
  kit : Kit r k
  data : Ev (Schwartz a.f)
  pos : Ev (0 < ε)
  tiny : ε ≺ 1
  close (n : ℕ) : Ev (Control n 3.9 (a.f - k.f) ε)
  radius : Ev (0 < a.ρ)
  small : a.ρ ≺ ε ^ 10

def pack (f : News) (ε : ℝ) : Seed r k := ⟨f, ε * ε^10⟩

lemma Family.pack {f : Hy News} {ε : Hy ℝ}
    (kit : Kit r k) (hf : Ev (Schwartz f)) (hp : Ev (0 < ε)) (he : ε ≺ 1)
    (hc : ∀ n, Ev (Control n 3.9 (f - k.f) ε)) :
    Family (r := r) (k := k) ε (pack f ε) := by
  refine ⟨kit, hf, hp, he, hc, hp.mono (fun hp => mul_pos hp (pow_pos hp _)), ?_⟩
  simpa only [one_mul] using!
    he.mul_bound (Bound.refl (ε^10)) (hp.mono (fun hp => (pow_pos hp _).ne'))

lemma Seed.β_zero (a : Seed r k) (ha : 0 < a.ρ) {z : V 4} (hz : a.ρ < ‖z‖) :
    a.β =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  refine cut_off ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), le_inv_mul_iff₀ ha, mul_one]
  exact hy.le

def Active (a : Hy (Seed r k)) (q : ℝ) (d : Hy ℝ) : Prop :=
  earlyScale q d ∧ d ≲ a.ρ

/-- Criteria to apply the comparison with quiet solution. -/
structure Visit (q : ℝ) (d w : Hy ℝ) (a : Hy (Seed r k)) : Prop where
  kit : Kit r k
  data : Ev (Schwartz a.f)
  tiny : w ≺ 1
  difference (t : Station r k q d) : InputDiff k.T a.f k.f d k.point t.c w
  radius : Ev (0 < a.ρ)
  inactive : ¬ Active a q d → ∀ s : View r q d, Ev (a.β =ᶠ[𝓝 s.z] fun _ => 0)
  slack : Active a q d → d ^ (3.9 : ℝ) ≲ w

namespace Family

variable {ε : Hy ℝ} {a : Hy (Seed r k)} (h : Family ε a)
include h

lemma tiny_radius : a.ρ ≺ 1 :=
  h.small.trans_bound (by simpa only [one_pow] using h.tiny.bound.pow 10)

lemma active_of (s : View r q d) (hz : ‖s.z‖ ≲ a.ρ) : Active a q d := by
  obtain ⟨hd, he, hq⟩ := s.sample.early (near_zero.mpr (hz.trans_strict h.tiny_radius))
  have hs : ‖s.z‖ ≐ d := by
    simpa only [View.z, he, id_eq, norm_smul, Real.norm_eq_abs, mul_one]
      using (abs_same d).mul s.sample.unit
  exact ⟨⟨hd, hq⟩, hs.2.trans hz⟩

lemma β_zero {z : Hy (V 4)} (hn : ¬ ‖z‖ ≲ a.ρ) : Ev (a.β =ᶠ[𝓝 z] fun _ => 0) := by
  have he : Ev (a.ρ < ‖z‖) := by
    simp only [← not_le, ev_not]
    exact fun hz => hn (.of_le (.of_forall (norm_nonneg _)) hz)
  filter_upwards [he, h.radius] with _ he hp using a.β_zero hp he

lemma inactive (he : ¬ Active a q d) (s : View r q d) : Ev (a.β =ᶠ[𝓝 s.z] fun _ => 0) :=
  h.β_zero fun hz => he (h.active_of s hz)

lemma slack (he : Active a q d) (hp : Ev (0 < d)) :
    d ^ (3.9 : ℝ) ≲ ε * d ^ q := by
  refine .of_le (hp.mono (fun hd => Real.rpow_nonneg hd.le _)) ?_
  filter_upwards [hp, h.pos, (he.2.trans_strict h.small).lt] with _ hd ht hs
  rw [abs_of_pos hd, abs_of_pos (pow_pos ht _)] at hs
  have h₁ : d ^ (0.1 : ℝ) ≤ ε := calc
    _ ≤ (ε ^ 10) ^ (0.1 : ℝ) := Real.rpow_le_rpow hd.le hs.le (by norm_num)
    _ = ε := by rw [← Real.rpow_natCast_mul ht.le]; norm_num

  rw [he.1.2, show (3.9 : ℝ) = 0.1 + 3.8 by norm_num, Real.rpow_add hd]
  exact mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hd.le _)

lemma visit [IntegralAPI] (s : View r q d) : Visit q d (ε * d ^ q) a :=
  ⟨h.kit, h.data, s.weight_tiny h.tiny, fun t => IntegralAPI.difference h.kit.decay
    h.data h.pos h.tiny.bound h.close t.round t.allowed, h.radius, h.inactive, fun he =>
    h.slack he s.sample.pos⟩

end Family

namespace Visit

open Seed

variable {a : Hy (Seed r k)} (h : Visit q d w a)
include h

lemma cost_β (he : Active a q d) (s : View r q d) :
    Cost 1 (fun y => a.β (s.l.k y)) s.x := by
  have hb : a.ρ⁻¹ * d ≲ 1 :=
    ((Bound.refl (a.ρ⁻¹)).mul he.2).trans (.of_ev_eq (h.radius.mono (fun hp => inv_mul_cancel₀ hp.ne')))
  simp only [β, View.l, plate, sample_early s.sample he.1, id_eq, smul_smul]
  exact ((Cost.const' hb).smul (Cost.id s.sample.unit.1)).then_cd cd_cut

section
variable [RefAPI]

lemma star_fee (s : View r q d) (he : Active a q d) :
    s.Fee pW w (k.star - r.w0) := by
  have hm : d ^ (4 : ℕ) ≲ w := by
    have hb := bound_tiny_rpow he.1.1 s.sample.pos (by norm_num : (3.9 : ℝ) ≤ 4)
    simpa using hb.trans (h.slack he)
  refine View.Fee.mono ?_ hm
  have hs := h.kit.star.self_of_nhds.sound.uSm
  refine ⟨((s.early_fee pW he.1 hs).sub s.ref.fee).cost.sm, ?_⟩
  simp only [View.l, sample_early s.sample he.1]
  exact h.kit.valid.order d s.x s.sample.pos he.1.1 s.sample.unit.1

lemma blend_gap (s : View r q d) : s.Gap pW w a.blend r.w0 := by
  have hf : s.Fee pW w (fun z => a.β z • (k.star z - r.w0 z)) := by
    by_cases he : Active a q d
    · unfold View.Fee Lens.read
      simp only [act_smul]
      exact (h.cost_β he s).smul (h.star_fee s he).cost
    · refine View.Fee.zero.congr ((h.inactive he s).mono fun hz => hz.mono fun _ h => ?_)
      exact smul_eq_zero.mpr (.inl h)
  exact s.ref.fee.gap.shift hf h.tiny.bound

end

variable [IntegralAPI]

lemma shift_blend (t : Station r k q d) (i) :
    t.Toll w (fun p => a.β (k.z p) • outS k d k.f i p) := by
  by_cases he : Active a q d
  · have hi := IntegralAPI.estimates h.kit.decay t.round
      (.inr (.inr ⟨le_rfl, t.positive he.1⟩))
    exact (t.toll_of_view (f := a.β) (fun s _ => h.cost_β he s)).smul
      (((t.inputs h.kit.decay hi).1 i).mono (h.slack he))
  · refine Station.Toll.zero.congr ((t.germ (P := fun z => a.β z = 0)
      (h.inactive he)).mono fun hz => hz.mono fun _ h => ?_)
    beta_reduce; rw [h, zero_smul]

variable [RefAPI]

lemma regime : Regime q d w a r.w0 := by
  have hi (t : Station r k q d) :=
    t.difference (h.data.mono HasDecay.of_schwartz) (h.difference t)
  refine ⟨h.kit, h.tiny, fun s => s.ref, fun s => s.refR, h.blend_gap,
    fun t i => ?_, fun t => ?_, fun t i => ?_⟩
  · simp only [changeE, (lin_boostAdj _).map_sub, (lin_boostAdj _).map_smul, sub_smul, one_smul,
      ← sub_add, (lin_boostAdj _).map_add]
    exact ((hi t).1 i).add (h.shift_blend t i)
  · exact (hi t).2.1.on_cyl (.of_forall fun _ hp => by rw [(t.kit.mixed hp).1]; rfl)
  · exact ((hi t).2.2 i).on_cyl (.of_forall fun _ hp => by rw [(t.kit.mixed hp).2]; rfl)

end Visit

namespace Admissible

variable {a : Seed r k} (b : Admissible a)
include b

lemma visit [IntegralAPI] (s : View r q d) (hd : d ≺ 1) : Visit q d (d ^ q) a := by
  refine ⟨b.kit, .of_forall b.data, tiny_rpow (s.sample.exponent_pos hd) hd,
    fun t => ?_, .of_forall b.radius.1, ?_, fun he =>
      bound_tiny_rpow hd s.sample.pos (he.1.2.le.trans (by norm_num))⟩
  · have hi := IntegralAPI.estimates b.decay t.round t.allowed
    have hj := IntegralAPI.estimates b.kit.decay t.round t.allowed
    exact ⟨fun i => (hi.shift_est i).sub (hj.shift_est i), hi.lv.sub hj.lv,
      fun i => (hi.va i).sub (hj.va i)⟩
  · intro hn s
    rcases s.sample.cases with he | he | he
    · exact (hn ⟨⟨he.1, he.2.2⟩, hd.bound.trans ((Near.const a.ρ).orderOne b.radius.1.ne').2⟩).elim
    · have ht : Near (𝓝 topTime) (s.z 0) := by
        simp only [View.z, he.2.1]
        exact Sample.near_end hd s.sample.unit.1
      filter_upwards [(Near.const _).ev_lt ht b.radius.2] with _ ht
      exact a.β_zero b.radius.1
        (ht.trans_le ((le_abs_self _).trans (norm_le_pi_norm s.z 0)))
    · exact (hd he.1.2).elim

variable [SampleAPI] [IntegralAPI] [RefAPI] [ReducedAPI] [GaugeAPI] [Profile] [ProfileAPI]

lemma individual (s : View r q d) :
    s.Solid a.u ∧ s.Gap pW (d ^ q) a.u r.w0 ∧ s.Gap pH (d ^ q) a.h r.h0 := by
  by_cases hd : d ≺ 1
  · have h := (b.visit s hd).regime
    exact ⟨h.solid_u s, h.gap_u s, h.gap_h s⟩
  obtain ⟨he, hf, x, hx, hn⟩ := (s.sample.cases.resolve_left fun h => hd h.1).resolve_left
    (fun h => hd h.1)
  have hn : Near (𝓝 x) s.z := by simpa only [View.z, hf, id_eq] using hn
  have hw : d ^ q ≐ 1 := by
    simpa using he.rpow_pos s.sample.pos (.of_forall zero_lt_one) q
  have hs := s.local_solid hf hn (b.soundOn hx)
  have hh := s.local_fee pH hf hn (b.sm hx)
  exact ⟨hs, .of_diff s.ref.fee ((hs.fee.sub s.ref.fee).mono hw.2) hw.1,
    .of_diff s.refH ((hh.sub s.refH).mono hw.2) hw.1⟩

lemma controlled : Controlled r 1 a.u a.h :=
  ⟨.rfl, fun s => (b.individual s).1, fun s => by simpa using (b.individual s).2.1,
    fun s => by simpa using (b.individual s).2.2⟩

end Admissible

/-! ## Global smoothness -/

def Fine (a : Seed r k) (z : V 4) : Prop :=
  Sound r.b a.draft z ∧ Sound r.b a.u z ∧ Sm a.h z ∧
    Sm (fill k a.needle) z ∧ Sm (fill k a.last) z

lemma Sound.congr_u {b : BField} {u v : WField} {z} (h : Sound b u z)
    (he : v =ᶠ[𝓝 z] u) : Sound b v z :=
  ⟨h.bSm, h.uSm.congr he, by rw [he.eq_of_nhds]; exact h.reg⟩

lemma off [RefAPI] [ReducedAPI] (h : Kit r k) {a : Seed r k} {z : V 4} (hz : z ∈ r.S)
    (hn : z ≠ 0) (ht : z ∉ cz '' tube k.κ) (hb : a.β =ᶠ[𝓝 z] fun _ => 0) :
    Fine a z := by
  have he {ι : Type} (g : V 4 → ι → ℝ) : fill k g =ᶠ[𝓝 z] fun _ => 0 :=
    wrap_zero_germ h.valid.band.pos hn (h.rig.time_lt _ hz) ht
  have hd : Sound r.b a.draft z := by
    apply (ref_sound h.rig hz).congr_u
    filter_upwards [he a.reset, hb] with _ hr hb
    rw [Seed.draft, Seed.blend, hr, hb, zero_smul, add_zero, add_zero]

  have hu : Sound r.b a.u z := by
    apply hd.congr_u
    filter_upwards [he a.needle] with _ hy
    rw [Seed.u, hy, smul_zero, add_zero]
  have hl := Sm.const.congr (he a.last)
  exact ⟨hd, hu, hu.drive.add ((sm_Ω h.rig hz).smul hl), .congr .const (he _), hl⟩

lemma vertex_view (hr : r.Good) {z : Hy (V 4)} (hz : ‖z‖ ≺ 1) (hn : Ev (z ≠ 0)) :
    ∃ s : View r 3.8 ‖z‖, Ev (s.z = z) := by
  have hp := hn.mono fun h => norm_pos_iff.mpr h
  have hu : ‖‖z‖⁻¹ • z‖ ≐ 1 := by
    apply SameOrder.of_ev_eq
    filter_upwards [hp] with _ hp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  exact ⟨⟨_, _, hr, early_sample r hz hp hu⟩, hp.mono (fun hp => smul_inv_smul₀ hp.ne' _)⟩

namespace Family

variable [RefAPI] {ε : Hy ℝ} {a : Hy (Seed r k)} (h : Family ε a)
include h

lemma star_blend : Ev (∀ z, a.β z ≠ 0 → Star r k z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have hn : ‖z‖ ≲ a.ρ := by
    by_contra he
    exact (ev_not.mp hz) ((h.β_zero he).mono fun h => h.eq_of_nhds)
  exact (near_zero.mpr (hn.trans_strict h.tiny_radius)).ev h.kit.star

variable [SampleAPI] [IntegralAPI] [ReducedAPI] [GaugeAPI] [Profile] [ProfileAPI]

lemma fine_view {z : Hy (V 4)} (s : View r q d) (he : Ev (s.z = z)) : Ev (Fine a z) := by
  have g := (h.visit s).regime
  filter_upwards [he, (g.solid_draft s).sound, (g.solid_u s).sound, (g.gap_h s).left.sm,
    (g.fee_needle s).sm, (g.fee_last s).sm] with _ he hd hu hh hn hl
  rw [← he]
  exact ⟨hd, hu, hh, hn, hl⟩

lemma fine : Ev (∀ z ∈ r.S, z ≠ 0 → Fine a z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ev_imp.mpr fun hn => ?_
  by_cases hb : ‖z‖ ≲ a.ρ
  · obtain ⟨s, he⟩ := vertex_view h.kit.rig (hb.trans_strict h.tiny_radius) hn
    exact h.fine_view s he
  by_cases ht : Ev (z ∈ cz '' tube k.κ)
  · obtain ⟨_, _, _, _, hs, he⟩ := h.kit.collar.covers ht
    exact h.fine_view ⟨_, _, h.kit.rig, hs⟩ he
  filter_upwards [hz, hn, ev_not.mpr ht, h.β_zero hb] with _ hz hn ht hb using off h.kit hz hn ht hb

lemma admissible : Ev (Admissible a) := by
  have he : Ev (a.ρ < topTime) :=
    (near_zero_iff.mpr h.tiny_radius).ev_lt (Near.const _) (by norm_num [topTime])
  filter_upwards [h.data, h.radius, he, h.star_blend, h.fine] with _ hf hp he hb hg
  have hg' {z} (hz : z ∈ scri) := hg z (scri_sub h.kit.rig hz)
  refine ⟨h.kit, hf, ⟨hp, he⟩, hb _, fun hz hn => (hg' hz hn).1, fun hz hn => (hg' hz hn).2.2.2.1,
    fun hz hn => (hg' hz hn).2.2.2.2, ?_, ?_, h.kit.tip hf, h.kit.tip_h hf⟩
  · intro z hz
    by_cases hn : z = 0
    · subst z
      exact h.kit.sound_tip hf
    · exact (hg z hz hn).2.1
  · intro z hz
    by_cases hn : z = 0
    · subst z
      simpa only [Pi.sub_apply, sub_add_cancel] using
        (h.kit.tip_h (a := a) hf).sm.add h.kit.star.self_of_nhds.sound.drive
    · exact (hg z hz hn).2.2.1

lemma controlled : Controlled r ε a.u a.h :=
  ⟨h.tiny.bound, fun s => (h.visit s).regime.solid_u s, fun s => (h.visit s).regime.gap_u s,
    fun s => (h.visit s).regime.gap_h s⟩

end Family

/-! ## The preparation -/

def Stands (r : Rig) (v : WField) (h : HField) : Prop := PrepBounds r 1 v h

variable [SampleAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI] [GaugeAPI] [Profile]
  [ProfileAPI] [YMAPI] [IndicialAPI]

lemma Admissible.stands {a : Seed r k} (b : Admissible a) {ψ : WField}
    (hp : Formal.Solves r k.κ 0 a.u a.h ψ) :
    Stands r (Formal.correct r k.κ 0 a.u ψ) a.h :=
  Formal.control_first b.kit.collar (.of_forall b.ready.toBoundary) b.controlled (.of_forall hp)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.SE
