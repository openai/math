module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Input
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# The radial ideal

Four homogeneous symbols `Lab.atom`, of order one. Their Hamilton fields
on the radial set are the three scaled coordinate fields in `Z`
parametrization, and the zero field. A fourth generator is used for
localization. Prove that a homogeneous symbol vanishing on the set
decomposes as a linear combination of these with homogeneous coefficients;
with coefficients vanishing for quadratic vanishing (`divide`).
Use this also to write the material derivative `force` of the column vector
of generators as a matrix `connect` times the vector, with last column of
the matrix zero on the radial set.

Local division uses a projection `foot` to the radial set
with (locally) isotropic affine fibers. Take symplectic pairings
of the fiber displacement with coordinate fields, giving the three local
generators. These recover the full fiber displacement via symplectic
duality for the projection. Now use Taylor along fibers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est
open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive Wave.FastMat

open Ray (freq dil hamil)
open scoped DiffRules

/-! ## Homogeneous tails -/

abbrev Signet (E : Type) := ℝ → Phase 3 → E

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular, homogeneous in momentum and periodic in time. Requirements
off zero momentum, except for periodicity (so we can shift times without
bookkeeping, e.g. when taking derivatives). -/
structure RawSym (L : ℝ) (k : ℕ∞) (n : ℝ) (a : Signet E) : Prop where
  reg (t) {z} : z.2 ≠ 0 → CAt k (fun p : ℝ × Phase 3 => a p.1 p.2) (t, z)
  dil (t) {z c} : z.2 ≠ 0 → 0 < c → a t (dil c z) = c ^ n • a t z
  time : Function.Periodic a L

/-- Also spatially periodic (off zero momentum). -/
structure PSym (L : ℝ) (k : ℕ∞) (n : ℝ) (a : Signet E) : Prop extends RawSym L k n a where
  space (t) {z} (i) : z.2 ≠ 0 → a t (z.1 + Torus.step i, z.2) = a t z

variable {L n : ℝ} {k : ℕ∞} {a : Signet E} {z : Phase 3}

lemma RawSym.slice (ha : RawSym L k n a) (t) (hz : z.2 ≠ 0) :
    CAt k (a t) z :=
  (ha.reg t hz).right

namespace PSym

lemma tc (ha : PSym L k n a) : TCos univ k n a where
  hom t _ :=
    ⟨fun ξ h x i => ha.space (z := (x, ξ)) t i h, fun _ hc _ hz => ha.dil t hz hc⟩
  cat t _ _ hz := ha.reg t hz

lemma joint (ha : PSym L k n a) :
    Function.Periodic (fun p : ℝ × Phase 3 => a p.1 p.2) (L, 0) :=
  fun p => by simp only [Prod.fst_add, ha.time p.1, Prod.snd_add, add_zero]

lemma of_tc (ha : TCos univ k n a)
    (hp : Function.Periodic a L) :
    PSym L k n a where
  reg t _ hz := ha.cat t (mem_univ _) _ hz
  time := hp
  space t _ i hz := (ha.hom t (mem_univ _)).per _ hz _ i
  dil t _ _ hz hc := (ha.hom t (mem_univ _)).dil _ hc _ hz

lemma lower {l} (ha : PSym L k n a) (hl : l ≤ k) : PSym L l n a :=
  of_tc (ha.tc.lower hl) ha.time

lemma smul {n' : ℝ} {b : Signet ℝ} (hb : PSym L k n' b) (ha : PSym L k n a) :
    PSym L k (n' + n) (fun t z => b t z • a t z) :=
  of_tc (hb.tc.smul ha.tc) fun t => by rw [ha.time t, hb.time t]

lemma const (x : E) : PSym L k 0 (fun _ _ => x) :=
  of_tc (TCos.const x) fun _ => rfl

lemma add {b : Signet E} (ha : PSym L k n a) (hb : PSym L k n b) :
    PSym L k n (fun t z => a t z + b t z) :=
  of_tc (ha.tc.add hb.tc) fun t => by rw [ha.time t, hb.time t]

lemma sub {b : Signet E} (ha : PSym L k n a) (hb : PSym L k n b) :
    PSym L k n (fun t z => a t z - b t z) :=
  of_tc (ha.tc.sub hb.tc) fun t => by rw [ha.time t, hb.time t]

lemma power (d : ℝ) : PSym L k d (fun _ z => freq z ^ d) :=
  of_tc ((cos_freq_rpow d).fixed univ) fun _ => rfl

lemma freq_one : PSym L k 1 (fun _ => freq) := by
  simpa using power (L := L) (k := k) 1

lemma clm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : PSym L k n a) (f : E →L[ℝ] F) :
    PSym L k n (fun t z => f (a t z)) :=
  of_tc (ha.tc.clm f) fun t => by rw [ha.time t]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma pi {b : ι → Signet E} (hb : ∀ i, PSym L k n (b i)) :
    PSym L k n (fun t z i => b i t z) :=
  of_tc (TCos.pi fun i => (hb i).tc) fun t =>
    funext fun z => funext fun i => congrFun ((hb i).time t) z

lemma mat {b : ι → κ → Signet E} (hb : ∀ i j, PSym L k n (b i j)) :
    PSym L k n (fun t z => Matrix.of fun i j => b i j t z) :=
  pi fun i => pi (hb i)

end PSym

/-- Spatial periodization. -/
def wrap (a : Signet E) : Signet E :=
  fun t z => Torus.roll (fun x => a t (x, z.2)) z.1

omit [NormedSpace ℝ E] in
def InBall (a : Signet E) : Prop :=
  ∀ t, ∀ z : Phase 3, z.2 ≠ 0 → z.1 ∉ ball 1 → a t z = 0

omit [NormedSpace ℝ E] in
lemma InBall.wrap_eq (ha : InBall a) (t : ℝ) (hz : z.2 ≠ 0) (hc : z.1 ∈ Torus.cube 3) :
    wrap a t z = a t z := by
  have hs : Function.support (fun x => a t (x, z.2)) ⊆ ball 1 :=
    fun x hx => by_contra fun h => hx (ha t _ hz h)
  exact Torus.roll_eqOn_cube (hs.trans into_cube) hc

omit [NormedSpace ℝ E] in
lemma wrap_space (t : ℝ) (z : Phase 3) (i) :
    wrap a t (z.1 + Torus.step i, z.2) = wrap a t z := Torus.per_roll _ _ _

lemma dil_ne {c : ℝ} (hz : z.2 ≠ 0) (hc : 0 < c) : (dil c z).2 ≠ 0 :=
  smul_ne_zero hc.ne' hz

lemma RawSym.wrap_ok (ha : RawSym L k n a) (hs : InBall a) :
    PSym L k n (wrap a) where
  space t z i _ := wrap_space t z i
  time t := by unfold wrap; rw [ha.time t]
  dil t z c hz hc := by
    obtain ⟨i, hi⟩ := (Torus.existsUnique_cube z.1).exists
    let w : Phase 3 := (z.1 + Torus.step i, z.2)
    rw [← wrap_space t _ i, ← wrap_space t z i]
    change wrap _ _ (Ray.dil c w) = _ • wrap _ _ w
    have hw : w.2 ≠ 0 := hz
    rw [hs.wrap_eq _ (dil_ne hw hc) hi, hs.wrap_eq _ hw hi, ha.dil _ hw hc]
  reg t z hz := by
    have ct := continuousAt_snd (p := (t, z))
    refine Torus.contDiffAt_roll (ball_compact 1).isBounded ?_ ct.fst (fun i => ?_)
    · filter_upwards [ct.snd.eventually (eventually_ne_nhds hz)] with p hn
      exact fun x hx => by_contra fun e => hx (hs p.1 (x, p.2.2) hn e)
    · exact CAt.chain (f := fun p : ℝ × Phase 3 => (p.1, (p.2.1 + Torus.step i, p.2.2)))
        (ha.reg _ hz) (by est)

/-! ## Symplectic algebra -/

abbrev sympl := @Ray.omega 3

lemma sympl_sub (x y z) : sympl (x-y) z = sympl x z - sympl y z := by
  simp only [sympl, Ray.omega, Ray.taut, Prod.fst_sub, Prod.snd_sub, dotProduct_sub,
    sub_dotProduct]
  exact sub_sub_sub_comm ..

lemma sympl_zero (z) : sympl 0 z = 0 := by simp [sympl, Ray.omega, Ray.taut]

lemma sympl_flip (x y) : sympl x y = -sympl y x := Ray.omega_flip _ _

lemma sympl_sub' (x y z) : sympl x (y-z) = sympl x y - sympl x z := by
  rw [sympl_flip, sympl_sub, sympl_flip y, sympl_flip z]; ring

lemma sympl_smul (c : ℝ) (x y) : sympl (c • x) y = c * sympl x y := by
  simp [sympl, Ray.omega, Ray.taut, dotProduct_smul, smul_dotProduct, mul_sub]

lemma sympl_smul' (c : ℝ) (x y) : sympl x (c • y) = c * sympl x y := by
  rw [sympl_flip, sympl_smul, sympl_flip y, mul_neg, neg_neg]

lemma sympl_dil (c : ℝ) (x y) : sympl (dil c x) (dil c y) = c * sympl x y := by
  simp [sympl, Ray.omega, Ray.taut, Ray.dil, smul_dotProduct, mul_sub]

lemma sympl_sum' {ι : Type} (s : Finset ι) (x) (y : ι → Phase 3) :
    sympl x (∑ i ∈ s, y i) = ∑ i ∈ s, sympl x (y i) := by
  simp only [sympl, Ray.omega, Ray.taut, Prod.fst_sum, Prod.snd_sum, dotProduct_sum,
    sum_dotProduct, Finset.sum_sub_distrib]

variable {w : E} {ζ η : E → Phase 3}

@[est] lemma sympl_C (ha : CAt k ζ w) (hb : CAt k η w) :
    CAt k (fun p => sympl (ζ p) (η p)) w := by
  unfold sympl Ray.omega Ray.taut
  est

@[est] lemma sympl_moves {v : E} {y y' z z'}
    (ha : Moves ζ w v y y') (hb : Moves η w v z z') :
    Moves (fun p => sympl (ζ p) (η p)) w v (sympl y z) (sympl y' z + sympl y z') := by
  unfold sympl Ray.omega Ray.taut
  est <;> ring

namespace Lab
open StableAttractors.Extensions
open scoped EO Price
variable (m : Lab) (e : Bool) (t : ℝ) {c : ℝ} {x y : X 3}
  {τ : E → ℝ} {χ : E → X 3}

lemma isotropic (hx : x ≠ 0) (u v : X 3) :
    sympl (fderiv ℝ (m.Z e t) x u) (fderiv ℝ (m.Z e t) x v) = 0 := by
  have h (w) := variation (fun x => ((m.lift t x).1,
    len x • sign e • (m.lift t x).2)) x w
  erw [(h u).velocity, (h v).velocity]
  have hp (w) : (m.lift t x).2 ⬝ᵥ (fderiv ℝ (m.lift t) x w).1 = 0 :=
    m.hor.taut_lift le_rfl (mem_univ _) hx w
  have he :
      (fderiv ℝ (m.lift t) x u).2 ⬝ᵥ (fderiv ℝ (m.lift t) x v).1 =
      (fderiv ℝ (m.lift t) x v).2 ⬝ᵥ (fderiv ℝ (m.lift t) x u).1 :=
    sub_eq_zero.mp (m.hor.omega_lift le_rfl (mem_univ _) hx u v)
  simp [sympl, Ray.omega, Ray.taut, add_dotProduct, smul_dotProduct, hp, he]

/-- Tangent frame, equivariant for dilations. -/
def tan (x : X 3) (i : Fin 3) : Phase 3 :=
  fderiv ℝ (m.Z e t) x (len x • axis (X 3) i)

lemma tan_reg (hx : x ≠ 0) (i) :
    CAt 3000 (fun p : ℝ × X 3 => m.tan e p.1 p.2 i) (t, x) := by
  unfold tan
  est

@[est] lemma tan_C (hk : k ≤ 3000) (ht : CAt k τ w) (hx : CAt k χ w)
    (hne : χ w ≠ 0) (i) :
    CAt k (fun p => m.tan e (τ p) (χ p) i) w :=
  CAt.chain (f := fun p => (τ p, χ p)) ((m.tan_reg e _ hne i).lower hk) (by est)

lemma tan_add : m.tan e (t + m.L) = m.tan e t := by
  unfold tan
  rw [m.Z_add]

lemma tan_smul (hx : x ≠ 0) (hc : 0 < c) (i) :
    m.tan e t (c • x) i = dil c (m.tan e t x i) := by
  have hn := smul_ne_zero hc.ne' hx
  have h : (fun y => m.Z e t (c • y)) =ᶠ[𝓝 x]
      fun y => ((m.Z e t y).1, c • (m.Z e t y).2) :=
    Eventually.of_forall fun y => m.Z_smul e t y hc
  have he := variation_eq h (len x • axis (X 3) i)
  simpa only [tan, len_smul, abs_of_pos hc, mul_smul, Ray.dil, zero_smul, add_zero]
    using he

lemma sum_tan (x v : X 3) :
    (∑ i, v i • m.tan e t x i) = len x • fderiv ℝ (m.Z e t) x v := by
  unfold tan
  simp only [map_smul, smul_comm _ (len x), ← Finset.smul_sum]
  exact congrArg _ (fderiv_eq_sum (m.Z e t) x v).symm

/-! ## Projection to the radial set

Remember angle, and pairing of momentum with radial unit vector. -/

def read (z : Phase 3) : ℝ :=
  (z.2 ⬝ᵥ z.1) / ((m.unit e t z.1).2 ⬝ᵥ z.1)

def foot (z : Phase 3) : X 3 :=
  m.read e t z • ang z.1

def projZ (z : Phase 3) : Phase 3 := m.Z e t (m.foot e t z)

def Near (z : Phase 3) : Prop := z.1 ≠ 0 ∧ 0 < m.read e t z

@[est] lemma read_C (hk : k ≤ 4000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).1 ≠ 0) :
    CAt k (fun p => m.read e (τ p) (ζ p)) w := by
  unfold read
  est
  exact m.dot_unit_ne _ _ hne

@[est] lemma foot_C (hk : k ≤ 4000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).1 ≠ 0) :
    CAt k (fun p => m.foot e (τ p) (ζ p)) w := by
  unfold foot ang
  est
  exact (len_pos.mpr hne).ne'

lemma read_add : m.read e (t + m.L) = m.read e t := by
  unfold read; rw [m.unit_add]

lemma foot_add : m.foot e (t + m.L) = m.foot e t := by
  unfold foot; rw [m.read_add]

lemma projZ_add : m.projZ e (t + m.L) = m.projZ e t := by
  unfold projZ; rw [m.Z_add, m.foot_add]

lemma read_dil (c z) : m.read e t (dil c z) = c * m.read e t z := by
  simp only [read, Ray.dil, smul_dotProduct, smul_eq_mul, mul_div_assoc]

lemma foot_dil (c z) : m.foot e t (dil c z) = c • m.foot e t z := by
  rw [foot, m.read_dil, mul_smul]; rfl

lemma projZ_dil (hc : 0 < c) (z) :
    m.projZ e t (dil c z) = dil c (m.projZ e t z) := by
  rw [projZ, m.foot_dil, m.Z_smul _ _ _ hc]; rfl

lemma read_Z (hx : x ≠ 0) : m.read e t (m.Z e t x) = len x := by
  rw [read, div_eq_iff (m.dot_unit_ne _ _ (show (m.Z e t x).1 ≠ 0 from m.pos_ne t hx)),
    m.Z_fst, m.Z_snd, smul_dotProduct, unit, unit, m.lift_pos]; rfl

lemma foot_Z (hx : x ≠ 0) : m.foot e t (m.Z e t x) = x := by
  rw [foot, m.read_Z _ _ hx, m.Z_fst, m.ang_lift t hx, len_smul_ang]

lemma near_Z (hx : x ≠ 0) : m.Near e t (m.Z e t x) :=
  ⟨m.pos_ne t hx, m.read_Z e t hx ▸ len_pos.mpr hx⟩

lemma fderiv_foot_Z (hx : x ≠ 0) (v : X 3) :
    fderiv ℝ (m.foot e t) (m.Z e t x) (fderiv ℝ (m.Z e t) x v) = v := by
  have hn := (m.near_Z e t hx).1
  have he : (fun y => m.foot e t (m.Z e t y)) =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [eventually_ne_nhds hx] with y using m.foot_Z e t
  exact variation_eq he v

def err (z : Phase 3) := z - m.projZ e t z
def par (z : Phase 3) := 1 - m.radH t z.1 / len z.1

lemma err_Z (hx : x ≠ 0) : m.err e t (m.Z e t x) = 0 := by
  rw [err, projZ, m.foot_Z _ _ hx, sub_self]

lemma par_Z (hx : x ≠ 0) : m.par t (m.Z e t x) = 0 := by
  rw [par, m.Z_fst, m.len_lift t hx, m.lift_fst, m.radH_smul _ _ (m.radH_pos t x),
    m.radH_ang, div_self (m.radH_pos t x).ne', sub_self]

namespace Near

variable {m e t} (h : m.Near e t z)
include h

lemma dil (hc : 0 < c) : m.Near e t (dil c z) :=
  ⟨h.1, by rw [m.read_dil]; exact mul_pos hc h.2⟩

lemma foot_ne : m.foot e t z ≠ 0 :=
  smul_ne_zero h.2.ne' (ang_ne h.1)

lemma ev : ∀ᶠ y in 𝓝 z, m.Near e t y := by
  have hr : CAt 0 (m.read e t) z := by est; exact h.1
  filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds h.1),
    hr.continuousAt.eventually (lt_mem_nhds h.2)] with y hy hp using ⟨hy, hp⟩

lemma dot_ne : z.2 ⬝ᵥ z.1 ≠ 0 := by
  intro he
  apply h.2.ne'
  rw [read, he, zero_div]

lemma nz : z.2 ≠ 0 := fun he => h.dot_ne (by rw [he, zero_dotProduct])

lemma proj_eq : m.projZ e t z = Ray.dil (m.read e t z) (m.unit e t z.1) := by
  rw [projZ, foot, m.Z_smul _ _ _ h.2, m.Z_ang _ _ h.1]

lemma pos : (m.projZ e t z).1 = (m.radH t z.1 / len z.1) • z.1 := by
  rw [h.proj_eq, Ray.dil, m.unit_fst, m.lift_fst, ang, smul_smul, div_eq_mul_inv]

lemma fst : (m.err e t z).1 = m.par t z • z.1 := by
  rw [err, Prod.fst_sub, par, sub_smul, one_smul, h.pos]

lemma snd : (m.err e t z).2 ⬝ᵥ z.1 = 0 := by
  rw [err, h.proj_eq, Prod.snd_sub, Ray.dil, sub_dotProduct, smul_dotProduct,
    smul_eq_mul, read, div_mul_cancel₀ _ (m.dot_unit_ne _ _ h.1), sub_self]

lemma segment_ne (s : ℝ) : (m.projZ e t z + s • m.err e t z).2 ≠ 0 := by
  intro he
  rw [show m.projZ e t z = z - m.err e t z by simp [err]] at he
  have hd := congrArg (fun x => x ⬝ᵥ z.1) he
  apply h.dot_ne
  simpa [sub_dotProduct, add_dotProduct, smul_dotProduct, h.snd] using hd

end Near

@[est] lemma par_C (hk : k ≤ 4000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : (ζ w).1 ≠ 0) :
    CAt k (fun p => m.par (τ p) (ζ p)) w := by
  unfold par; est
  exact (len_pos.mpr hne).ne'

@[est] lemma projZ_C (hk : k ≤ 4000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : m.Near e (τ w) (ζ w)) :
    CAt k (fun p => m.projZ e (τ p) (ζ p)) w := by
  unfold projZ; est <;> first | exact hne.1 | exact hne.foot_ne

@[est] lemma err_C (hk : k ≤ 4000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : m.Near e (τ w) (ζ w)) :
    CAt k (fun p => m.err e (τ p) (ζ p)) w := by
  unfold err; est

/-- Error differential takes values in same isotropic fiber:
radial displacement and tangential momentum. -/
lemma fderiv_err (hx : x ≠ 0) (v : Phase 3) :
    let w := m.Z e t x
    let δ := fderiv ℝ (m.err e t) w v
    δ.1 = (fderiv ℝ (m.par t) w v) • w.1 ∧ δ.2 ⬝ᵥ w.1 = 0 := by
  have h := m.near_Z e t hx
  have hn := h.1
  constructor
  · have he : (fun y => (m.err e t y).1) =ᶠ[𝓝 (m.Z e t x)] fun y => m.par t y • y.1 :=
      h.ev.mono fun _ hw => hw.fst
    have hd := variation_eq he v
    simpa [m.par_Z e t hx] using hd
  · have he : (fun y => (m.err e t y).2 ⬝ᵥ y.1) =ᶠ[𝓝 (m.Z e t x)] fun _ => 0 :=
      h.ev.mono fun _ hw => hw.snd
    have hd := variation_eq he v
    simpa [m.err_Z e t hx] using hd

lemma fderiv_err_eq (hx : x ≠ 0) (v : Phase 3) :
    fderiv ℝ (m.err e t) (m.Z e t x) v =
      v - fderiv ℝ (m.Z e t) x (fderiv ℝ (m.foot e t) (m.Z e t x) v) := by
  have h := m.near_Z e t hx
  have hn := h.1
  have hp := h.foot_ne
  unfold err projZ
  rw [(variation _ _ v).velocity, m.foot_Z _ _ hx]

lemma Near.sympl_project {m : Lab} {e t} (h : m.Near e t z) (v : Phase 3) :
    sympl (m.err e t z) v = sympl (m.err e t z)
      (fderiv ℝ (m.Z e t) (m.foot e t z)
        (fderiv ℝ (m.foot e t) (m.projZ e t z) v)) := by
  rw [← sub_eq_zero, ← sympl_sub', projZ, ← m.fderiv_err_eq _ _ h.foot_ne]
  obtain ⟨h₁, h₂⟩ := m.fderiv_err _ _ h.foot_ne v
  have he := h.pos
  unfold projZ at he
  have hp := div_pos (m.radH_pos t z.1) (len_pos.mpr h.1)
  rw [he, dotProduct_smul, smul_eq_mul] at h₂
  rw [sympl, Ray.omega, Ray.taut, Ray.taut, h₁, he, h.fst,
    dotProduct_smul, dotProduct_smul, h.snd, dotProduct_smul,
    (mul_eq_zero.mp h₂).resolve_left hp.ne']
  simp

/-! ## Local generators -/

def seed (i : Fin 3) (t : ℝ) (z : Phase 3) : ℝ :=
  sympl (m.err e t z) (m.tan e t (m.foot e t z) i)

/-- Dual vectors on the projection fiber, up to normalization. -/
def dual (i : Fin 3) (t : ℝ) (z : Phase 3) : Phase 3 :=
  (-(len (m.foot e t z))⁻¹) • hamil (fun y => m.foot e t y i) (m.projZ e t z)

variable (i : Fin 3)

lemma sympl_dual (h : m.Near e t z) (v : Phase 3) :
    sympl v (m.dual e i t z) =
      -(len (m.foot e t z))⁻¹ * fderiv ℝ (m.foot e t) (m.projZ e t z) v i := by
  have hn : (m.projZ e t z).1 ≠ 0 := (m.near_Z e t h.foot_ne).1
  rw [dual, sympl_smul', sympl, Ray.omega_hamil,
    (variation (fun y => m.foot e t y i) (m.projZ e t z) v).velocity]

lemma resolve (h : m.Near e t z) :
    m.err e t z = ∑ i, m.seed e i t z • m.dual e i t z := by
  refine Ray.omega_ext fun v => ?_
  change sympl v _ = sympl v _
  let w := fderiv ℝ (m.foot e t) (m.projZ e t z) v
  let x := m.foot e t z
  have ht : fderiv ℝ (m.Z e t) x w = (len x)⁻¹ • ∑ i, w i • m.tan e t x i := by
    rw [m.sum_tan, inv_smul_smul₀ (len_pos.mpr h.foot_ne).ne']
  rw [sympl_flip, h.sympl_project, ht, sympl_smul', sympl_sum',
    Finset.mul_sum, ← Finset.sum_neg_distrib, sympl_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sympl_smul', sympl_smul', m.sympl_dual e t i h, seed]
  dsimp only [x, w]
  ring

lemma dual_add : m.dual e i (t + m.L) = m.dual e i t := by
  unfold dual; rw [m.foot_add, m.projZ_add]

lemma dual_reg (h : m.Near e t z) :
    CAt 3000 (fun p : ℝ × Phase 3 => m.dual e i p.1 p.2) (t, z) := by
  unfold dual Ray.hamil pd
  have hn := h.1
  have hf := h.foot_ne
  have hp := (len_pos.mpr hf).ne'
  have hj : (m.projZ e t z).1 ≠ 0 := (m.near_Z e t hf).1
  est <;> assumption

@[est] lemma dual_C (hk : k ≤ 3000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : m.Near e (τ w) (ζ w)) :
    CAt k (fun p => m.dual e i (τ p) (ζ p)) w :=
  CAt.chain (f := fun p => (τ p, ζ p)) ((m.dual_reg _ _ i hne).lower hk) (by est)

lemma seed_Z (hx : x ≠ 0) : m.seed e i t (m.Z e t x) = 0 := by
  rw [seed, m.err_Z e t hx, sympl_zero]

lemma err_add : m.err e (t + m.L) = m.err e t := by
  unfold err; rw [m.projZ_add]

lemma seed_add : m.seed e i (t + m.L) = m.seed e i t := by
  unfold seed; rw [m.err_add, m.tan_add, m.foot_add]

lemma err_dil (hc : 0 < c) (z) :
    m.err e t (dil c z) = dil c (m.err e t z) := by
  rw [err, m.projZ_dil _ _ hc, err]
  simp [Ray.dil, smul_sub]

lemma seed_dil (h : m.Near e t z) (hc : 0 < c) :
    m.seed e i t (dil c z) = c * m.seed e i t z := by
  rw [seed, m.err_dil _ _ hc, m.foot_dil, m.tan_smul _ _ h.foot_ne hc,
    sympl_dil, seed]

@[est] lemma seed_C (hk : k ≤ 3000) (ht : CAt k τ w) (hz : CAt k ζ w)
    (hne : m.Near e (τ w) (ζ w)) :
    CAt k (fun p => m.seed e i (τ p) (ζ p)) w := by
  unfold seed
  est <;> first | exact hne.foot_ne | exact hne.1

lemma dseed (hx : x ≠ 0) (v : Phase 3) :
    fderiv ℝ (m.seed e i t) (m.Z e t x) v = sympl v (m.tan e t x i) := by
  have h := m.near_Z e t hx
  have hn := h.foot_ne
  have hp := h.1
  have hm := Moves.of_diff (v := v) (CAt.diff1 (f := fun z => m.tan e t (m.foot e t z) i)
    (x := m.Z e t x) (by est))
  unfold seed
  rw [(variation _ _ v).velocity, m.err_Z e t hx, sympl_zero, add_zero,
    m.foot_Z e t hx, m.fderiv_err_eq e t hx, sympl_sub, tan,
    m.isotropic e t hx, sub_zero]

/-! ## Globalization

A cutoff localizing to `Near`. Multiply local generators by it, add a
fourth generator involving one minus cutoff squared.
So the partition is `χ² + (1−χ²)`; to divide, put one χ on the local
coefficient as well. Also periodize local constructions (`crop`). -/

def testRatio (z : Phase 3) : ℝ := 4 * (m.read e t z / freq z) - 2
def loc (z : Phase 3) : ℝ := cuff z.1 * Real.smoothTransition (m.testRatio e t z)

lemma loc_add : m.loc e (t + m.L) = m.loc e t := by
  unfold loc testRatio
  rw [m.read_add]

lemma loc_dil (hc : 0 < c) (z) : m.loc e t (dil c z) = m.loc e t z := by
  rw [loc, testRatio, m.read_dil, Ray.freq_dil hc.le, mul_div_mul_left _ _ hc.ne']
  rfl

lemma loc_zero (hx : z.1 ∉ Collar) : m.loc e t z = 0 := by
  rw [loc, cuff_zero hx, zero_mul]

lemma testRatio_reg (hz : z.2 ≠ 0) (hx : z.1 ≠ 0) :
    CAt 4000 (fun p : ℝ × Phase 3 => m.testRatio e p.1 p.2) (t, z) := by
  unfold testRatio Ray.freq
  est
  exact (Ray.freq_pos.mpr hz).ne'

lemma loc_off (hz : z.2 ≠ 0) (h : ¬m.Near e t z) :
    ∀ᶠ p : ℝ × Phase 3 in 𝓝 (t, z), m.loc e p.1 p.2 = 0 := by
  by_cases hx : z.1 ∈ Collar
  · have hn := collar_ne hx
    have hh : m.testRatio e t z < 0 := by
      have hr : m.read e t z ≤ 0 := le_of_not_gt fun hp => h ⟨hn, hp⟩
      unfold testRatio
      price only [hr, Ray.freq_pos.mpr hz]
    filter_upwards [(m.testRatio_reg e t hz hn).continuousAt.eventually
      (gt_mem_nhds hh)] with p hp
    rw [loc, Real.smoothTransition.zero_of_nonpos (le_of_lt hp), mul_zero]
  · filter_upwards [(continuousAt_snd (p := (t, z))).fst.eventually
      (collar_closed.isOpen_compl.mem_nhds hx)] with p hp
    exact m.loc_zero _ _ hp

lemma near_loc (hz : z.2 ≠ 0) (hl : m.loc e t z ≠ 0) : m.Near e t z := by
  by_contra h
  exact hl (m.loc_off e t hz h).self_of_nhds

lemma loc_one (hx : x ≠ 0) :
    ∀ᶠ p : ℝ × Phase 3 in 𝓝 (t, m.Z e t x), m.loc e p.1 p.2 = 1 := by
  have h₁ : (m.Z e t x).1 ∈ Band := m.pos_band t hx
  have h₂ : 1 < m.testRatio e t (m.Z e t x) := by
    rw [testRatio, m.read_Z e t hx, m.freq_Z e t hx, div_self (len_pos.mpr hx).ne']
    norm_num
  filter_upwards [(continuousAt_snd (p := (t, m.Z e t x))).fst.eventually
      (band_open.mem_nhds h₁),
    (m.testRatio_reg e t (m.Z_ne _ _ hx) (m.near_Z e t hx).1).continuousAt.eventually
      (lt_mem_nhds h₂)] with p hp hp'
  rw [loc, cuff_one hp, one_mul, Real.smoothTransition.one_of_one_le (le_of_lt hp')]

lemma loc_reg (hz : z.2 ≠ 0) :
    CAt 4000 (fun p : ℝ × Phase 3 => m.loc e p.1 p.2) (t, z) := by
  by_cases hn : m.Near e t z
  · unfold loc
    est [m.testRatio_reg e t hz hn.1,
      show ∀ y, CAt 4000 Real.smoothTransition y from
        fun _ => Real.smoothTransition.contDiff.contDiffAt]
  · exact CAt.congr (f := fun _ => 0) (by est) (m.loc_off e t hz hn)

def crop (a : Signet E) : Signet E := wrap fun t z => m.loc e t z • a t z

lemma loc_ball (a : Signet E) : InBall (fun t z => m.loc e t z • a t z) := by
  intro t z _ hz
  dsimp only
  rw [m.loc_zero _ _ (fun hx => hz (collar_ball hx)), zero_smul]

lemma crop_eq (a : Signet E) (hz : z.2 ≠ 0) (hc : z.1 ∈ Torus.cube 3) :
    m.crop e a t z = m.loc e t z • a t z :=
  (m.loc_ball e a).wrap_eq _ hz hc

lemma crop_ev (a : Signet E) (hx : x ≠ 0) :
    (fun p : ℝ × Phase 3 => m.crop e a p.1 p.2) =ᶠ[𝓝 (t, m.Z e t x)]
      (fun p => a p.1 p.2) := by
  have h := continuousAt_snd (p := (t, m.Z e t x))
  filter_upwards [h.fst.eventually (into_cube_nhds (m.pos_mem t hx)),
    h.snd.eventually (eventually_ne_nhds (m.Z_ne e t hx)), m.loc_one e t hx] with p hc hn he
  rw [m.crop_eq e _ a hn hc, he, one_smul]

lemma crop_Z (a : Signet E) (hx : x ≠ 0) :
    m.crop e a t (m.Z e t x) = a t (m.Z e t x) := (m.crop_ev _ _ a hx).eq_of_nhds

lemma crop_ok (hk : k ≤ 4000)
    (hr : ∀ t z, m.Near e t z → CAt k (fun p : ℝ × Phase 3 => a p.1 p.2) (t, z))
    (ht : Function.Periodic a m.L)
    (hd : ∀ t z c, m.Near e t z → 0 < c → a t (dil c z) = c ^ n • a t z) :
    PSym m.L k n (m.crop e a) := by
  refine RawSym.wrap_ok ?_ (m.loc_ball e a)
  exact {
    reg := fun t z hz => by
      by_cases hn : m.Near e t z
      · exact ((m.loc_reg e t hz).lower hk).smul (hr t z hn)
      · refine CAt.congr (f := fun _ => 0) (by est) ?_
        filter_upwards [m.loc_off e t hz hn] with p hp
        simp only [hp, zero_smul]
    time := fun t => by simp only [m.loc_add, ht t]
    dil := fun t z c hz hc => by
      rw [m.loc_dil _ _ hc]
      by_cases hl : m.loc e t z = 0
      · simp [hl]
      rw [hd t z c (m.near_loc _ _ hz hl) hc, smul_comm]
  }

abbrev Gen := Option (Fin 3)

def cut2 : Signet ℝ := m.crop e (m.loc e)

/-- Generators of the radial ideal. -/
def atom : Gen → Signet ℝ
  | some i => m.crop e (m.seed e i)
  | none => fun t z => (1 - m.cut2 e t z) * freq z

lemma cut2_ok : PSym m.L 3000 0 (m.cut2 e) := by
  apply m.crop_ok e (by decide)
  · exact fun t _ h => (m.loc_reg e t h.nz).lower (by decide)
  · exact m.loc_add e
  · intro t z c _ hc
    rw [m.loc_dil _ _ hc, Real.rpow_zero, one_smul]

lemma atom_ok (i : Gen) : PSym m.L 3000 1 (m.atom e i) := by
  cases i with
  | some i =>
    apply m.crop_ok e (by decide)
    · intro t z h
      est
    · exact fun t => m.seed_add e t i
    · intro t z c h hc
      rw [Real.rpow_one, m.seed_dil _ _ i h hc, smul_eq_mul]
  | none =>
    simpa [atom] using ((PSym.const 1).sub (m.cut2_ok e)).smul PSym.freq_one

lemma atom_none (hx : x ≠ 0) :
    ∀ᶠ p : ℝ × Phase 3 in 𝓝 (t, m.Z e t x), m.atom e none p.1 p.2 = 0 := by
  filter_upwards [m.loc_one e t hx, m.crop_ev e t (m.loc e) hx] with p hp h
  simp only [atom, cut2, h, hp, sub_self, zero_mul]

def Vanishes (a : Signet E) : Prop := ∀ t x, x ≠ 0 → a t (m.Z e t x) = 0

lemma atom_V (i : Gen) : m.Vanishes e (m.atom e i) := by
  intro t x hx
  cases i with
  | some i => rw [atom, m.crop_Z _ _ _ hx, m.seed_Z e t i hx]
  | none => exact (m.atom_none e t hx).self_of_nhds

lemma hamil_none (hx : x ≠ 0) :
    hamil (m.atom e none t) (m.Z e t x) = 0 := by
  have h : m.atom e none t =ᶠ[𝓝 (m.Z e t x)] fun _ => 0 :=
    (continuousAt_const.prodMk continuousAt_id).eventually (m.atom_none e t hx)
  refine Ray.omega_ext fun v => ?_
  rw [Ray.omega_hamil, h.fderiv_eq, Ray.omega_flip v, ← sympl, sympl_zero]
  simp

lemma hamil_atom (hx : x ≠ 0) :
    hamil (m.atom e (some i) t) (m.Z e t x) = m.tan e t x i := by
  have h : m.atom e (some i) t =ᶠ[𝓝 (m.Z e t x)] m.seed e i t :=
    (continuousAt_const.prodMk continuousAt_id).eventually (m.crop_ev e t _ hx)
  refine Ray.omega_ext fun v => ?_
  rw [Ray.omega_hamil, h.fderiv_eq]
  exact m.dseed e t i hx v

/-- If a symbol vanishes, its bracket with a generator vanishes. -/
lemma bracket_V {a : Signet E} (hv : m.Vanishes e a) (hx : x ≠ 0)
    (hd : DifferentiableAt ℝ (a t) (m.Z e t x)) (j : Gen) :
    fderiv ℝ (a t) (m.Z e t x) (hamil (m.atom e j t) (m.Z e t x)) = 0 := by
  cases j with
  | none => rw [m.hamil_none _ _ hx, map_zero]
  | some i =>
    have h : a t ∘ m.Z e t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_ne_nhds hx] with y using hv t y
    rw [m.hamil_atom e t i hx, tan, ← ContinuousLinearMap.comp_apply,
      ← fderiv_comp x hd (by exact CAt.diff1 (by est)), h.fderiv_eq]
    simp

/-! ## Division -/

/-- Vanishing phase-space differential (used together with `Vanishes`). -/
def Flat (a : Signet E) : Prop :=
  ∀ t x, x ≠ 0 → fderiv ℝ (a t) (m.Z e t x) = 0

private def slope (a : Signet E) (t : ℝ) (z : Phase 3) :=
  slopeMap (fun p : ℝ × Phase 3 => a p.1 p.2)
    ((t, m.projZ e t z), (0, m.err e t z))

private lemma slope_add (ha : PSym m.L k n a) :
    m.slope e a (t+m.L) = m.slope e a t := by
  funext z
  rw [slope, slope, m.projZ_add, m.err_add, slopeMap_def, slopeMap_def]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [show (t+m.L, m.projZ e t z) = (t, m.projZ e t z) + (m.L, 0) by
        rw [Prod.mk_add_mk, add_zero],
    add_right_comm, Function.Periodic.fderiv_real ha.joint]

variable [CompleteSpace E]

private lemma slope_reg (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000)
    (h : m.Near e t z) :
    CAt k (fun p : ℝ × Phase 3 => m.slope e a p.1 p.2) (t, z) := by
  unfold slope
  refine CAt.chain (contDiffAt_slopeMap ?_) (by est)
  intro s _
  exact ha.reg _ (h.segment_ne s)

private lemma slope_apply (ha : PSym m.L (k+1) n a)
    (hv : m.Vanishes e a) (h : m.Near e t z) :
    m.slope e a t z (0, m.err e t z) = a t z := by
  rw [slope, slopeMap_apply]
  · change a (t + 0) (m.projZ e t z + (z - m.projZ e t z)) -
      a t (m.Z e t (m.foot e t z)) = _
    rw [hv t _ h.foot_ne]
    simp
  · intro s _
    exact (ha.reg _ (h.segment_ne s)).lower (by enat_omega)

private lemma slope_Z (ha : PSym m.L (k+1) n a)
    (hx : x ≠ 0) (v) :
    m.slope e a t (m.Z e t x) (0, v) = fderiv ℝ (a t) (m.Z e t x) v := by
  rw [slope, projZ, m.foot_Z _ _ hx, m.err_Z _ _ hx, Prod.mk_zero_zero, slopeMap_zero]
  exact (fderiv_right ((ha.reg t (m.Z_ne e t hx)).diff (by enat_omega)) v).symm

private def part (a : Signet E) (i : Fin 3) : Signet E :=
  fun t z => m.slope e a t z (0, m.dual e i t z)

private lemma local_division (ha : PSym m.L (k+1) n a)
    (hv : m.Vanishes e a) (h : m.Near e t z) :
    (∑ i, m.seed e i t z • m.part e a i t z) = a t z := by
  rw [← m.slope_apply _ t ha hv h, m.resolve _ _ h]
  have he :
      ((0 : ℝ), ∑ i, m.seed e i t z • m.dual e i t z) =
      ∑ i, m.seed e i t z • ((0 : ℝ), m.dual e i t z) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [he, map_sum]
  simp only [map_smul, part]

private lemma part_reg (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000) (h : m.Near e t z) :
    CAt k (fun p : ℝ × Phase 3 => m.part e a i p.1 p.2) (t, z) := by
  unfold part; est [m.slope_reg e t ha hk h]

/-- Evaluate division coefficients at unit frequency and extend
homogeneously before cutting off for periodization. -/
private def quot (n : ℝ) (a : Signet E) : Gen → Signet E
  | some j => m.crop e fun t z => (freq z ^ (n - 1)) • m.part e a j t (Ray.dir z)
  | none => fun t z => (freq z ^ (-1 : ℝ)) • a t z

private lemma quot_ok (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000) (j) :
    PSym m.L k (n-1) (m.quot e n a j) := by
  cases j with
  | none =>
    rw [show n-1 = -1+n by ring]
    exact (PSym.power _).smul (ha.lower (by enat_omega))
  | some i =>
    apply m.crop_ok e (by enat_omega)
    · intro t z h
      have hd : m.Near e t (Ray.dir z) := h.dil (inv_pos.mpr (Ray.freq_pos.mpr h.nz))
      have hr : CAt k (fun p : ℝ × Phase 3 => (p.1, Ray.dir p.2)) (t, z) := by
        unfold Ray.dir Ray.dil Ray.freq
        est <;> first | exact h.nz | exact (len_pos.mpr h.nz).ne'
      exact ((PSym.power (L := m.L) _).reg t h.nz).smul
        (CAt.chain (f := fun p : ℝ × Phase 3 => (p.1, Ray.dir p.2))
          (m.part_reg e t i ha hk hd) hr)
    · intro t
      simp only [part, m.slope_add e t ha, m.dual_add]
    · intro t z c h hc
      rw [Ray.dir_dil hc, Ray.freq_dil hc.le,
        Real.mul_rpow hc.le (Ray.freq_pos.mpr h.nz).le, mul_smul]

private lemma division_unit (ha : PSym m.L (k+1) n a) (hv : m.Vanishes e a)
    (hf : freq z = 1) (hc : z.1 ∈ Torus.cube 3) :
    (∑ j, m.atom e j t z • m.quot e n a j t z) = a t z := by
  have hz := Ray.freq_pos.mp (hf ▸ zero_lt_one)
  have hd : Ray.dir z = z := by simp [Ray.dir, hf, Ray.dil]
  let s := m.loc e t z
  have he (i) :
      m.atom e (some i) t z • m.quot e n a (some i) t z =
      (s*s) • m.seed e i t z • m.part e a i t z := by
    simp only [atom, quot, m.crop_eq e _ _ hz hc, hf, hd, Real.one_rpow,
      one_smul, smul_eq_mul, smul_smul]
    congr 1
    dsimp [s]; ring
  rw [Fintype.sum_option]
  simp_rw [he, ← Finset.smul_sum]
  simp only [atom, quot, cut2, m.crop_eq e _ _ hz hc, smul_eq_mul, hf,
    mul_one, Real.one_rpow, one_smul]
  by_cases hl : m.loc e t z = 0
  · simp [s, hl]
  rw [m.local_division e t ha hv (m.near_loc e t hz hl), sub_smul, one_smul]
  exact sub_add_cancel _ _

private lemma division_cube (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000)
    (hv : m.Vanishes e a) (hz : z.2 ≠ 0) (hc : z.1 ∈ Torus.cube 3) :
    (∑ j, m.atom e j t z • m.quot e n a j t z) = a t z := by
  have hp := Ray.freq_pos.mpr hz
  have hd : (Ray.dir z).2 ≠ 0 := dil_ne hz (inv_pos.mpr hp)
  rw [← Ray.dil_dir z, ha.dil t hd hp,
    ← m.division_unit e t ha hv (Ray.freq_dir hz) hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(m.atom_ok e j).dil t hd hp, (m.quot_ok e ha hk j).dil t hd hp,
    smul_eq_mul, mul_comm _ (m.atom e j t _), mul_smul,
    smul_smul (freq z ^ (1:ℝ)), ← Real.rpow_add hp,
    show 1 + (n-1) = n by ring, smul_comm]

private lemma division_all (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000)
    (hv : m.Vanishes e a) (hz : z.2 ≠ 0) :
    (∑ j, m.atom e j t z • m.quot e n a j t z) = a t z := by
  obtain ⟨i, hi⟩ := (Torus.existsUnique_cube z.1).exists
  rw [← ha.space t i hz, ← m.division_cube e t ha hk hv (by exact hz) hi]
  exact Finset.sum_congr rfl fun j _ => by
    rw [(m.atom_ok e j).space t i hz, (m.quot_ok e ha hk j).space t i hz]

/-- Division with jointly regular, periodic and homogeneous coefficients.
Lose one derivative. For flat input the coefficients vanish.
The coefficient of the last (localizing) generator always vanishes. -/
theorem divide (ha : PSym m.L (k+1) n a) (hk : k ≤ 3000) (hv : m.Vanishes e a) :
    ∃ b : Gen → Signet E, (∀ j, PSym m.L k (n-1) (b j)) ∧
      (∀ t, ∀ z : Phase 3, z.2 ≠ 0 → (∑ j, m.atom e j t z • b j t z) = a t z) ∧
      m.Vanishes e (b none) ∧ (m.Flat e a → ∀ j, m.Vanishes e (b j)) := by
  have hn : m.Vanishes e (m.quot e n a none) := by
    intro t x hx
    simp only [quot, hv t x hx, smul_zero]
  refine ⟨_, m.quot_ok e ha hk, (fun t _ => m.division_all e t ha hk hv), hn, ?_⟩
  rintro hf (_|i)
  · exact hn
  intro t x hx
  let c := (freq (m.Z e t x))⁻¹
  have hp : 0 < c := inv_pos.mpr (Ray.freq_pos.mpr (m.Z_ne e t hx))
  have hc := smul_ne_zero hp.ne' hx
  simp only [quot, m.crop_Z _ _ _ hx]
  rw [Ray.dir, ← m.Z_smul e t x hp, part, m.slope_Z e t ha hc, hf t _ hc]
  simp

/-! ## Differentiated ideal -/

def force (j : Gen) (t : ℝ) (z : Phase 3) :=
  fderiv ℝ (fun p : ℝ × Phase 3 => m.atom e j p.1 p.2) (t, z) (1, hamil (m.p e t) z)

lemma atom_deriv (j) (s : ℝ) (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => m.atom e j u (traj m.q e s u z))
      (m.force e j t (traj m.q e s t z)) t := by
  have hd := (((m.atom_ok e j).reg t (m.path e s t hz).end_ne).diff (by decide)).hasFDerivAt
  have hy := (hasDerivAt_id' t).prodMk (m.path e s t hz).deriv
  exact hd.comp_hasDerivAt t hy

lemma force_eq (j) (hz : z.2 ≠ 0) :
    m.force e j t z =
      deriv (fun u => m.atom e j u z) t +
        fderiv ℝ (m.atom e j t) z (hamil (m.p e t) z) :=
  fderiv_split (((m.atom_ok e j).reg t hz).diff (by decide)) 1 _

lemma force_deriv (j) (hz : z.2 ≠ 0) :
    HasDerivAt (fun u => m.atom e j u (traj m.q e t u z))
      (m.force e j t z) t := by
  simpa only [traj_self] using m.atom_deriv e t j t hz

lemma force_V (j) : m.Vanishes e (m.force e j) := by
  intro t x hx
  have he : (fun u => m.atom e j u (traj m.q e t u (m.Z e t x))) = fun _ => 0 := by
    funext u
    rw [m.traj_Z _ _ _ hx, m.atom_V e j u _ (m.slide_ne t u hx)]
  rw [← (m.force_deriv e t j (m.Z_ne e t hx)).deriv, he]
  simp

lemma force_ok (j) : PSym m.L 2501 1 (m.force e j) where
  reg t z hz := by
    unfold force Ray.hamil pd
    est [(m.atom_ok e j).reg t hz]
  time t := by
    funext z
    unfold force
    rw [m.p_add, show (t + m.L, z) = (t, z) + (m.L, 0) by rw [Prod.mk_add_mk, add_zero],
      Function.Periodic.fderiv_real (m.atom_ok e j).joint]
  space t z i hz := by
    have hn : (z.1 + Torus.step i, z.2).2 ≠ 0 := hz
    rw [← (m.force_deriv e t j hn).deriv, ← (m.force_deriv e t j hz).deriv]
    congr 1
    funext u
    rw [(m.backdrop.periodic (by decide) (subset_univ _) hz e i).1,
      (m.atom_ok e j).space _ _ (m.path e t u hz).end_ne]
  dil t z c hz hc := by
    rw [← (m.force_deriv e t j (dil_ne hz hc)).deriv]
    refine (HasDerivAt.congr_of_eventuallyEq
      ((m.force_deriv e t j hz).const_smul (c ^ (1:ℝ)))
      (Eventually.of_forall (fun u => ?_))).deriv
    rw [(m.path e t u hz).traj_dil hc, (m.atom_ok e j).dil _ (m.path e t u hz).end_ne hc]
    rfl

lemma exists_connect (i : Gen) :
    ∃ b : Gen → Signet ℝ, (∀ j, PSym m.L 2500 0 (b j)) ∧
      (∀ t, ∀ z : Phase 3, z.2 ≠ 0 →
        (∑ j, m.atom e j t z • b j t z) = m.force e i t z) ∧
      m.Vanishes e (b none) := by
  obtain ⟨b, hb, he, hv, -⟩ := m.divide e (k := 2500) (m.force_ok e i) (by decide) (m.force_V e i)
  rw [sub_self] at hb
  exact ⟨b, hb, he, hv⟩

/-- Generator transporting the radial ideal generators. -/
def connect : Signet (EndMat Gen) :=
  fun t z => Matrix.of fun i j => (((m.exists_connect e i).choose j t z : ℝ) : ℂ)

lemma connect_ok : PSym m.L 2500 0 (m.connect e) :=
  PSym.mat (b := fun i j t z => (((m.exists_connect e i).choose j t z : ℝ) : ℂ))
    fun i j => ((m.exists_connect e i).choose_spec.1 j).clm Complex.ofRealCLM

lemma connect_eq (i : Gen) (t : ℝ) (hz : z.2 ≠ 0) :
    (m.force e i t z : ℂ) = ∑ j, m.connect e t z i j * m.atom e j t z := by
  rw [← (m.exists_connect e i).choose_spec.2.1 t z hz, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [smul_eq_mul, Complex.ofReal_mul, mul_comm]; rfl

lemma connect_col (i : Gen) (t : ℝ) {x} (hx : x ≠ 0) :
    m.connect e t (m.Z e t x) i none = 0 := by
  rw [connect, Matrix.of_apply, (m.exists_connect e i).choose_spec.2.2 t x hx]
  simp

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
