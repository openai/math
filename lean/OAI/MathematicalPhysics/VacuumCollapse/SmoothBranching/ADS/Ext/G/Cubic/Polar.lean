module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Ruling
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Screen polarizations

At a null frequency whose dual crosses the boundary transversely,
the tangential frequency is timelike. The TT symbol constraints
leave two polarizations. We can equivalently specify them by a
trace-free tensor in a two-dimensional screen, and can achieve them
using the hard TT operator.

This includes a uniform spanning result using just a finite set of
potential directions. Everything is by explicit formulas and
inequalities. Provides `PolarTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open ZoomCalc AxK
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
open Drums (FrameTheory)

/-! ## Screen linear algebra -/

section
variable [Zoom]

open Matrix

/-- A two-dimensional screen in a four-dimensional space with
metric g. Two normals: unit r and null n, transverse. -/
structure Cell (g : Sq 4 K) (J : KMat 4 2) (r n : KV 4) : Prop where
  det : g.det ≠ 0
  symm : g.IsSymm
  area : Matrix.det (Jᵀ * g * J) ≠ 0
  fix : g *ᵥ r = r
  null : (g *ᵥ n) ⬝ᵥ n = 0
  gap : r ⬝ᵥ n ≠ 0
  tangent : Jᵀ *ᵥ r = 0
  vanish : Jᵀ *ᵥ (g *ᵥ n) = 0

def form (g : Sq 4 K) (J : KMat 4 2) := Jᵀ * g * J

def dual (g : Sq 4 K) (J : KMat 4 2) := (form g J)⁻¹ * Jᵀ * g

def send (g : Sq 4 K) (J : KMat 4 2) (X : Sq 2 K) :=
  (dual g J)ᵀ * X * dual g J

theorem sandwich {m n : ℕ} {A : Sq m K} (h : A.IsSymm) (B : KMat m n) :
    (Bᵀ * A * B).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
namespace Cell
variable {g : Sq 4 K} {J : KMat 4 2} {r n : KV 4} (h : Cell g J r n)
include h

theorem symmetric : (form g J).IsSymm := sandwich h.symm J

theorem dual_J : dual g J * J = 1 := by
  rw [dual, Matrix.mul_assoc _ _ g, Matrix.mul_assoc]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.area)

theorem dual_r : dual g J *ᵥ r = 0 := by
  rw [dual, ← mulVec_mulVec, h.fix, ← mulVec_mulVec, h.tangent, mulVec_zero]

theorem dual_n : dual g J *ᵥ n = 0 := by
  rw [dual, ← mulVec_mulVec, ← mulVec_mulVec, h.vanish, mulVec_zero]

theorem span (v : KV 4) : ∃ x, ∃ a b : K, J *ᵥ x + a • r + b • n = v := by
  let p : KV 2 × K × K →ₗ[K] KV 4 :=
    { toFun := fun t => J *ᵥ t.1 + t.2.1 • r + t.2.2 • n
      map_add' := by intros; simp [mulVec_add, add_smul]; abel
      map_smul' := by intros; simp [mulVec_smul, smul_add, mul_smul] }
  have hi : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, a, b⟩ (k : J *ᵥ x + a • r + b • n = 0)
    have e := congrArg (fun u => dual g J *ᵥ u) k
    simp only [mulVec_add, mulVec_mulVec, h.dual_J, one_mulVec, mulVec_smul, mulVec_zero,
      h.dual_r, h.dual_n, smul_zero, add_zero] at e
    subst x
    rw [mulVec_zero, zero_add] at k
    have cross : (g *ᵥ n) ⬝ᵥ r = r ⬝ᵥ n := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, h.symm, h.fix]
    have e := congrArg (dotProduct (g *ᵥ n)) k
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h.null, smul_zero, add_zero,
      cross, dotProduct_zero] at e
    obtain rfl := (smul_eq_zero.mp e).resolve_right h.gap
    rw [zero_smul, zero_add] at k
    obtain rfl := (smul_eq_zero.mp k).resolve_right (fun e => h.gap (by rw [e, dotProduct_zero]))
    rfl
  obtain ⟨⟨x, a, b⟩, k⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [KV])).mp hi v
  exact ⟨x, a, b, k⟩

theorem back {σ : Sq 4 K} (hr : σ *ᵥ r = 0) (hn : σ *ᵥ n = 0) :
    σ * J * dual g J = σ := by
  refine ext_of_mulVec_single (fun i => ?_)
  obtain ⟨x, a, b, e⟩ := h.span (Pi.single i 1)
  rw [← e, ← mulVec_mulVec]
  simp only [mulVec_add, mulVec_mulVec, mulVec_smul, hr, hn, h.dual_J, h.dual_r, h.dual_n,
    smul_zero, add_zero, one_mulVec]

theorem trace {σ : Sq 4 K} (hr : σ *ᵥ r = 0) (hn : σ *ᵥ n = 0) :
    ((form g J)⁻¹ * (Jᵀ * σ * J)).trace = (g⁻¹ * σ).trace := by
  have e : dual g J * g⁻¹ = (form g J)⁻¹ * Jᵀ := by
    rw [dual, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det), Matrix.mul_one]
  rw [Matrix.mul_assoc Jᵀ, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, h.back hr hn]

theorem send_r (X) : send g J X *ᵥ r = 0 := by
  rw [send, ← mulVec_mulVec, h.dual_r, mulVec_zero]

theorem send_n (X) : send g J X *ᵥ n = 0 := by
  rw [send, ← mulVec_mulVec, h.dual_n, mulVec_zero]

theorem send_screen (X) : Jᵀ * send g J X * J = X := by
  rw [send, Matrix.mul_assoc, Matrix.mul_assoc _ _ J, h.dual_J, Matrix.mul_one,
    ← Matrix.mul_assoc, ← transpose_mul, h.dual_J, transpose_one, one_mul]

end Cell
end

/-! ## Application to a crossing -/

section
variable [Zoom] {d : Drum K} {x ξ : KV 4} {J : KMat 4 2}

open Silk Matrix

def normal (d : Drum K) (x ξ) := (d.blank x)⁻¹ *ᵥ ξ

def G (d : Drum K) (x : KV 4) (J : KMat 4 2) := form (d.blank x) J

def source (d : Drum K) (x ξ : KV 4) (J : KMat 4 2) (X : Sq 2 K) :=
  polarSource d x ξ (send (d.blank x) J X)

theorem dotProduct_self_nonneg (v : KV 3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
theorem chi_ge : 1 ≤ chi 0 := by
  have : 2 ≤ K.pi := by simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
  unfold chi; linarith

theorem scalar_pos {n : ℕ} {a : K} (h : 1 ≤ n * a) : 0 < a :=
  pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)

namespace Crossing
variable {C : ℕ} [FrameTheory] (u : Crossing d x ξ J C)
include u

theorem empty : d.EmptyFrame x :=
  (Drums.FrameTheory.wall u.wall u.framed.ne).frame

theorem normal_eq : d.blank x *ᵥ normal d x ξ = ξ := by
  rw [normal, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr u.empty.det), one_mulVec]

omit [FrameTheory] in
theorem det_lb : 1 ≤ C * (G d x J).det := by
  have c : 1 ≤ chi 0 ^ 2 := one_le_pow₀ chi_ge
  have e : G d x J = (chi 0 ^ 2) • H d x J := by rw [H, smul_inv_smul₀ (by positivity)]; rfl
  rw [e, det_smul, mul_left_comm]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c) u.area

theorem cell : Cell (d.blank x) J (dr x) (normal d x ξ) where
  det := u.empty.det
  symm := u.empty.symm
  area := (scalar_pos u.det_lb).ne'
  fix := u.empty.blank_dr
  null := by rw [u.normal_eq]; exact u.null
  gap := abs_pos.mp (scalar_pos u.speed)
  tangent := u.tangent
  vanish := by rw [u.normal_eq, u.vanish]

omit [FrameTheory] in
theorem radius : srad x = K.pi / 2 := (sub_eq_zero.mp u.wall).symm

theorem speed_eq : dr x ⬝ᵥ normal d x ξ = dr x ⬝ᵥ ξ := by
  conv_rhs =>
    rw [← u.normal_eq, dotProduct_mulVec, ← mulVec_transpose, u.empty.symm, u.cell.fix]
/-- Tangential frequency timelike. -/
theorem timelike :
    (dr x ⬝ᵥ normal d x ξ)^2 + (Silk.freq x ξ ⬝ᵥ Silk.freq x ξ) =
      tau d x ξ ^ 2 := by
  rw [u.speed_eq]
  have h := u.null
  rw [u.empty.blank_inv, u.radius, K.sin_pi_div_two, inv_one, one_pow, one_smul,
    add_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    op_smul_eq_mul, op_smul_eq_mul,
    dotProduct_comm ξ (dr x), dotProduct_comm ξ (Wall.tick d x),
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h
  unfold tau Silk.freq
  linarith only [h]

theorem tau_lb : 1 ≤ C * |tau d x ξ| := by
  refine u.speed.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sq_le_sq]
  rw [← u.timelike]
  exact le_add_of_nonneg_right (dotProduct_self_nonneg _)

theorem pitch_lb : 1 ≤ (C^2 : ℕ) * pitch d x ξ := by
  have h : 1 ≤ (C * |dr x ⬝ᵥ normal d x ξ|)^2 := one_le_pow₀ u.speed
  rw [mul_pow, sq_abs] at h
  push_cast
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [pitch, ← u.timelike]
  linarith only [dotProduct_self_nonneg (Silk.freq x ξ)]

variable [Ward]

theorem onto (X) (symm : X.IsSymm) (trace : ((G d x J)⁻¹ * X).trace = 0) :
    screen d x ξ J (source d x ξ J X) = X := by
  have hp : Polarization d x ξ (send (d.blank x) J X) :=
    { symm := sandwich symm _
      tangent := u.cell.send_r X
      div := u.cell.send_n X
      trace := by
        rw [← u.cell.trace (u.cell.send_r X) (u.cell.send_n X), u.cell.send_screen]
        exact trace }
  rw [screen, source, Ward.symbol_onto u.framed u.wall hp
    (abs_pos.mp (scalar_pos u.tau_lb)) (scalar_pos u.pitch_lb).ne']
  exact u.cell.send_screen X

omit [FrameTheory] in
theorem symm (M) : (screen d x ξ J M).IsSymm :=
  sandwich (Ward.symbol_polar u.framed u.wall ξ M).symm _

theorem trace (M) : ((H d x J)⁻¹ * screen d x ξ J M).trace = 0 := by
  have h := Ward.symbol_polar u.framed u.wall ξ M
  change (((chi 0 ^ 2)⁻¹ • form (d.blank x) J)⁻¹ * _).trace = 0
  let := invertibleOfNonzero (show (chi 0 ^ 2)⁻¹ ≠ 0 by have := chi_ge; positivity)
  rw [inv_smul, Matrix.smul_mul, trace_smul, screen,
    u.cell.trace h.tangent h.div, h.trace, smul_zero]
  exact isUnit_iff_ne_zero.mpr u.cell.area

end Crossing
end

/-! ## Linearity and regularity from the stencil -/

section
variable [Zoom]
open Silk Matrix

variable {d : Drum K} [Ward]

theorem linear (hd : d.Framed) {x} (hx : x ∈ Around) (ξ J) :
    IsLinearMap K (screen d x ξ J) := by
  obtain ⟨s, _, hs⟩ := Ward.stress hd
  have e (o : Stroke) : IsLinearMap K (o.symbol d x ξ) := by
    let L := (Leaf.readLinear o.leaf (A := K)).comp
      (LinearMap.prod 0 (LinearMap.prod 0 LinearMap.id))
    change IsLinearMap K (fun m => _ * L m)
    exact ⟨fun _ _ => by rw [map_add, mul_add], fun t m => by rw [map_smul, mul_smul_comm]⟩
  have f : IsLinearMap K (Silk.symbol d x ξ) := by
    constructor
    · intro a b
      simp only [← hs _ hx, Stencil.symbol, ← Finset.sum_add_distrib, ← add_smul]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rw [(e _).map_add]
      · rw [zero_add]
    · intro t a
      simp only [← hs _ hx, Stencil.symbol, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rw [(e _).map_smul]; rfl
      · rw [mul_zero]
  unfold screen
  constructor
  · intro a b; rw [f.map_add, Matrix.mul_add, Matrix.add_mul]
  · intro t a; rw [f.map_smul, Matrix.mul_smul, Matrix.smul_mul]

omit [Ward] in
theorem mesh {A R : Type} [Prices A] [Arcs A] [Reps A R] {f : KV 4 → A} (h : Velvet f) :
    Fringe (Mesh.disc 0 Around).pad 0 f :=
  .mesh h.lift (fun _ => h.price) (fun _ => h.hol)

theorem fringe [FrameTheory] (hd : d.Framed) {A R : Type} [Reps A R] {P : Pad A}
    {x ξ : A → KV 4} {M : A → Sq 3 K}
    (hx : P.Map (Mesh.disc 0 Around).pad x) (hf : Fringe P 0 ξ) (hm : Fringe P 0 M) :
    Fringe P 0 (fun t => Silk.symbol d (x t) (ξ t) (M t)) := by
  obtain ⟨s, h, hs⟩ := Ward.stress hd
  suffices k : Fringe P 0 (fun t => s.symbol d 4 (x t) (ξ t) (M t)) from
    k.congr (fun _ ht => hs _ (hx.maps ht) _ _)
  have e (l : List Silk.Letter) :
      Fringe P 0 (fun t => (l.map (fun a => a.dir d (x t) ⬝ᵥ ξ t)).prod) := by
    induction l with
    | nil => exact Fringe.const Price.one
    | cons a _ ih =>
      have g := (((mesh (a.velvet hd)).comp hx).dot hf).mul ih
      simpa only [List.map_cons, List.prod_cons, zero_add] using g
  have read (a : Leaf) : Fringe P 0 (fun t => a.read 0 (0, M t)) := by
    cases a <;> first | exact Fringe.zero | exact hm.entry _ _
  refine Fringe.sum (fun i _ => ?_)
  have c := (mesh (h.cheap i).toVelvet).comp hx
  split_ifs
  · simpa only [Stroke.symbol, zero_add] using
      (((e (s.stroke i).letters).mul (read (s.stroke i).leaf)).smul c)
  · simp only [zero_smul]; exact Fringe.zero

end

/-! ## Finite spanning test -/

section
variable [Zoom]
open Matrix

def sq (v : KV 3) := vecMulVec v v

def unit (i : Fin 3) : Tilt :=
  fun k => if k=i then some true else none

def diff (i j : Fin 3) : Tilt :=
  if i=j then .flat else fun k => if k=i then some true else if k=j then some false else none

theorem ell_unit (i) : (unit i).ell = Pi.single i 1 := by
  ext k
  simp only [Tilt.ell, unit, Pi.single_apply]
  split_ifs <;> rfl

theorem ell_diff (i j) : (diff i j).ell = Pi.single i 1 - Pi.single j 1 := by
  unfold diff
  split
  next e => rw [e, sub_self]; rfl
  next e =>
    ext k
    simp only [Tilt.ell, Pi.sub_apply, Pi.single_apply]
    by_cases h : k=i
    · subst k; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right e, sub_zero]; rfl
    rw [ite_eq_right h, ite_eq_right h]
    split_ifs
    · rw [zero_sub]; rfl
    · rw [sub_zero]

def δ (a b : Tilt) : K :=
  if a=b then 1 else 0

def mix (M : Sq 3 K) (v : Tilt) :=
  ∑ i, ∑ j, M i j / 2 * (δ v (unit i) + δ v (unit j) - δ v (diff i j))

theorem compose {M : Sq 3 K} (h : M.IsSymm) :
    ∑ v, mix M v • sq v.ell = M := by
  unfold mix
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  simp only [mul_smul, ← Finset.smul_sum, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, δ, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ell_unit, ell_diff]
  ext k l
  have e (a b c d : K) : a*c + b*d - (a-b)*(c-d) = a*d + b*c := by ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, sq,
    vecMulVec_apply,
    Pi.sub_apply, e, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp [Pi.single_apply, h.apply l k]

def aim (θ : K) := (Rigid.yaw θ).ortho

def weights (θ : K) (M : Sq 3 K) := mix ((aim θ)ᵀ * M * aim θ)

theorem test_eq (θ v) : test θ v = aim θ * sq v.ell * (aim θ)ᵀ := by
  simp only [test, ← Rigid.φ_yaw, Rigid.ksp_φ]
  rw [sq, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  rfl

theorem cover (θ) {M} (h : M.IsSymm) :
    ∑ v, weights θ M v • test θ v = M := by
  let R := aim θ
  have hr : R * Rᵀ = 1 := (Rigid.yaw θ).ortho_mul
  calc
    _ = R * (∑ v, weights θ M v • sq v.ell) * Rᵀ := by
      simp only [R, test_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = R * (Rᵀ * M * R) * Rᵀ := by unfold weights; rw [compose (sandwich h R)]
    _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hr, Matrix.mul_one,
      ← Matrix.mul_assoc, hr, Matrix.one_mul]

end

/-! ## Choosing the two polarizations -/

section
variable [Zoom]
open Silk Matrix

/-- Trace-free screens, normalized to give the two coordinate
vectors in the first row. -/
def red (g : Sq 2 K) := !![1, 0; 0, -g 1 1 * (g 0 0)⁻¹]
def blue (g : Sq 2 K) := !![0, 1; 1, 2 * g 0 1 * (g 0 0)⁻¹]

theorem trace_colors (g : Sq 2 K) (h : g.IsSymm) (ne : g 0 0 ≠ 0) :
    (g⁻¹ * red g).trace = 0 ∧ (g⁻¹ * blue g).trace = 0 := by
  rw [inv_def, adjugate_fin_two]
  constructor <;>
    simp [red, blue, trace_fin_two, h.apply 0 1] <;>
    field_simp <;> ring

/-- Crossing plus size/angle. -/
structure Input (C : ℕ) where
  d : Drum K
  x : KV 4
  ξ : KV 4
  J : KMat 4 2
  cross : Crossing d x ξ J C
  θ : K
  s : K
  bound : |s| ≤ C
  speed : 1 ≤ C * |s|

namespace Input
variable {C : ℕ} (p : Input C)

def palette (v) := p.s • screen p.d p.x p.ξ p.J (test p.θ v)
def g := G p.d p.x p.J
def coeff (X) (v) := weights p.θ (source p.d p.x p.ξ p.J X) v * p.s⁻¹

variable [FrameTheory]

theorem symm : p.g.IsSymm := p.cross.cell.symmetric

theorem entry : 1 ≤ (C * |p.g 1 1|) * |p.g 0 0| := by
  rw [mul_assoc, ← abs_mul, mul_comm (p.g 1 1)]
  apply p.cross.det_lb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change p.g.det ≤ _
  rw [det_fin_two, p.symm.apply 0 1]
  exact (sub_le_self _ (mul_self_nonneg _)).trans (le_abs_self _)

variable [Ward]

theorem result (X : Sq 2 K) (h : X.IsSymm) (tr : (p.g⁻¹ * X).trace = 0) :
    ∑ v, p.coeff X v • p.palette v = X := by
  have sn := abs_pos.mp (scalar_pos p.speed)
  have t : (source p.d p.x p.ξ p.J X).IsSymm := by
    have := sandwich (sandwich h (dual (p.d.blank p.x) p.J)) (Drum.angularBasis p.x)ᵀ
    rw [transpose_transpose] at this
    exact this.smul _
  let L := (linear p.cross.framed (Silk.around_of_wall p.cross.wall) p.ξ p.J).mk' _
  calc
    _ = L (∑ v, weights p.θ (source p.d p.x p.ξ p.J X) v • test p.θ v) := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [coeff, palette, mul_smul, inv_smul_smul₀ sn, map_smul]
      rfl
    _ = X := by rw [cover _ t]; exact p.cross.onto X h tr

end Input

/-! ## Quantitative spanning implies Gram determinant lower bound -/

variable {ι : Type} [Fintype ι]

def minors (a b : ι → K) (v : ι × ι) := a v.1 * b v.2 - a v.2 * b v.1

theorem minors_pair (a b r t : ι → K) :
    minors a b ⬝ᵥ minors r t = 2 * ((a ⬝ᵥ r) * (b ⬝ᵥ t) - (a ⬝ᵥ t) * (b ⬝ᵥ r)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  have e (i j) : minors a b (i, j) * minors r t (i, j) =
      (a i * r i * (b j * t j) - a i * t i * (b j * r j)) +
      (b i * t i * (a j * r j) - b i * r i * (a j * t j)) := by unfold minors; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, dotProduct]
  ring

def area (a b : ι → K) := (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) * (b ⬝ᵥ a)

theorem span_area {a b r t : ι → K}
    (h₁ : a ⬝ᵥ r = 1) (h₂ : a ⬝ᵥ t = 0)
    (h₃ : b ⬝ᵥ r = 0) (h₄ : b ⬝ᵥ t = 1) :
    0 ≤ area r t ∧ 1 ≤ area a b * area r t := by
  constructor
  · have h : 0 ≤ minors r t ⬝ᵥ minors r t := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
    rw [minors_pair] at h
    unfold area; linarith only [h]
  · have cs (x y : ι × ι → K) : (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
      simpa only [pow_two] using! Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have h := cs (minors a b) (minors r t)
    rw [minors_pair, minors_pair, minors_pair, h₁, h₂, h₃, h₄] at h
    change _ ≤ 2 * area a b * (2 * area r t) at h
    linarith only [h]

namespace Input
variable {C : ℕ} (p : Input C)

def cost := area (p.coeff (red p.g)) (p.coeff (blue p.g))

theorem span [FrameTheory] [Ward] :
    0 ≤ (Plane.gram p.palette).det ∧ 1 ≤ p.cost * (Plane.gram p.palette).det := by
  let r (i : Fin 2) (v) := p.palette v 0 i
  have ne := abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le p.entry) (by positivity))
  obtain ⟨h, k⟩ := trace_colors p.g p.symm ne
  have h := p.result _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl) h
  have k := p.result _ (by ext i j; fin_cases i <;> fin_cases j <;> rfl) k
  have e (X) (h : ∑ v, p.coeff X v • p.palette v = X) (i) : p.coeff X ⬝ᵥ r i = X 0 i :=
    by simpa only [Matrix.sum_apply] using! congrArg (· 0 i) h
  rw [det_fin_two]
  exact span_area (e _ h 0) (e _ h 1) (e _ k 0) (e _ k 1)

end Input
end

/-! ## Uniformity

For fixed C work with functions of the whole input (including zoom).
`B` means bounded in absolute value by a fixed natural across all inputs.
-/

namespace Uniform
open Silk Matrix

variable {C : ℕ}

def B (x : ∀ [Zoom], Input C → K) := ∃ N : ℕ, ∀ [Zoom] (p : Input C), |x p| ≤ N

def V {ι : Type} (x : ∀ [Zoom], Input C → ι → K) := ∀ i, B (fun p => x p i)

def M {m n : ℕ} (x : ∀ [Zoom], Input C → KMat m n) := ∀ i j, B (fun p => x p i j)

variable {x y : ∀ [Zoom], Input C → K}

namespace B

theorem add (hx : B x) (hy : B y) : B (fun p => x p + y p) := by
  obtain ⟨n, h⟩ := hx
  obtain ⟨m, k⟩ := hy
  exact ⟨n+m, fun p => (abs_add_le _ _).trans ((add_le_add (h p) (k p)).trans_eq
    (Nat.cast_add ..).symm)⟩

theorem mul (hx : B x) (hy : B y) : B (fun p => x p * y p) := by
  obtain ⟨n, h⟩ := hx
  obtain ⟨m, k⟩ := hy
  refine ⟨n*m, fun p => ?_⟩
  rw [abs_mul, Nat.cast_mul]
  exact mul_le_mul (h p) (k p) (abs_nonneg _) (by positivity)

theorem neg (hx : B x) : B (fun p => -x p) := by simpa only [B, abs_neg] using hx

theorem sub (hx : B x) (hy : B y) : B (fun p => x p - y p) := by
  simp only [sub_eq_add_neg]; exact hx.add hy.neg

theorem abs (hx : B x) : B (fun p => |x p|) := by simpa only [B, abs_abs] using hx

theorem inv_of (hy : B y) (h : ∀ [Zoom] (p : Input C), 1 ≤ y p * |x p|) :
    B (fun p => (x p)⁻¹) := by
  obtain ⟨n, k⟩ := hy
  refine ⟨n, fun p => ?_⟩
  rw [abs_inv, ← one_div]
  have hp := zero_lt_one.trans_le (h p)
  have yp := pos_of_mul_pos_left hp (abs_nonneg _)
  rw [div_le_iff₀ (pos_of_mul_pos_right hp yp.le)]
  exact (h p).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (k p)) (abs_nonneg _))

theorem nat (n : ℕ) : B (fun _ : Input C => (n:K)) := ⟨n, by simp⟩
theorem zero : B (fun _ : Input C => 0) := ⟨0, by simp⟩
theorem one : B (fun _ : Input C => 1) := ⟨1, by simp⟩
theorem two : B (fun _ : Input C => 2) := ⟨2, by norm_num⟩

theorem half (hx : B x) : B (fun p => x p / 2) := by
  simp only [div_eq_mul_inv]
  exact hx.mul ⟨1, by norm_num⟩

theorem sum {ι : Type} [Fintype ι] {f : ∀ [Zoom], Input C → ι → K}
    (h : ∀ i, B (fun p => f p i)) : B (fun p => ∑ i, f p i) := by
  choose n hn using h
  refine ⟨∑ i, n i, fun p => (Finset.abs_sum_le_sum_abs ..).trans ?_⟩
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => hn i p)

end B

variable {m n l : ℕ}
variable {a b : ∀ [Zoom], Input C → KMat m n}
  {c : ∀ [Zoom], Input C → KMat n l}
  {v : ∀ [Zoom], Input C → KV m}
  {w z : ∀ [Zoom], Input C → KV n}

theorem V.dot {ι : Type} [Fintype ι] {u v : ∀ [Zoom], Input C → ι → K}
    (h : V u) (k : V v) : B (fun p => u p ⬝ᵥ v p) :=
  B.sum (fun i => (h i).mul (k i))

theorem M.mul (h : M a) (k : M c) : M (fun p => a p * c p) :=
  fun i j => B.sum (fun l => (h i l).mul (k l j))

theorem M.vec (h : M a) (k : V w) : V (fun p => a p *ᵥ w p) :=
  fun i => B.sum (fun l => (h i l).mul (k l))

theorem M.tr (h : M a) : M (fun p => (a p)ᵀ) := fun i j => h j i

theorem M.add (h : M a) (k : M b) : M (fun p => a p + b p) :=
  fun i j => (h i j).add (k i j)

theorem M.sub (h : M a) (k : M b) : M (fun p => a p - b p) :=
  fun i j => (h i j).sub (k i j)

theorem V.add (h : V w) (k : V z) : V (fun p => w p + z p) :=
  fun i => (h i).add (k i)

theorem V.outer (h : V v) (k : V w) : M (fun p => vecMulVec (v p) (w p)) :=
  fun i j => (h i).mul (k j)

theorem B.ms (h : B x) (k : M a) : M (fun p => x p • a p) :=
  fun i j => h.mul (k i j)

theorem B.vs (h : B x) (k : V w) : V (fun p => x p • w p) :=
  fun i => h.mul (k i)

variable (C)

/-! ### Input and wall bounds -/

local notation "I" => Input C

theorem size : B (fun p : I => p.s) := ⟨C, fun p => p.bound⟩
theorem size' : B (fun p : I => p.s⁻¹) := (B.nat C).inv_of (fun p => p.speed)
theorem frame : M (fun p : I => p.J) := fun i j => ⟨C, fun p => p.cross.frame i j⟩
theorem wave : V (fun p : I => p.ξ) := fun i => ⟨C, fun p => p.cross.freq i⟩

theorem rad : B (fun p : I => srad p.x) := by
  refine ⟨2, fun p => ?_⟩
  have h : K.pi ≤ 4 := by
    simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
  simp only [p.cross.radius, abs_of_pos (half_pos K.pi_pos)]
  push_cast
  linarith

theorem rad' : B (fun p : I => (srad p.x)⁻¹) := by
  apply B.one.inv_of
  intro _ p
  rw [p.cross.radius, abs_of_pos (half_pos K.pi_pos), one_mul]
  simpa [chi] using chi_ge

theorem dtime : V (fun p : I => p.d.dtime) := by
  intro i
  fin_cases i
  · refine ⟨2, fun p => ?_⟩
    change |p.d.rate| ≤ _
    push_cast
    obtain ⟨lo, hi⟩ := p.cross.rate
    rw [abs_le]; constructor <;> linarith
  all_goals exact B.zero

theorem turn : M (fun p : I => p.d.turn) := by
  have h : B (fun p : I => p.d.spin) := ⟨1, fun p => by rw [Nat.cast_one]; exact p.cross.spin⟩
  unfold Drum.turn
  refine h.ms ?_
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact B.zero | exact B.one | exact B.one.neg

theorem coord_unit [Zoom] {v : KV n} (h : v ⬝ᵥ v = 1) (i) : |v i| ≤ 1 := by
  have a : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [h] at a
  rw [abs_le]
  constructor <;> nlinarith

variable [FrameTheory]
open Wall

theorem dr_bound : V (fun p : I => dr p.x) :=
  fun i => ⟨1, fun p => by rw [Nat.cast_one]; exact coord_unit p.cross.empty.dr_dr i⟩

theorem direction : V (fun p : I => sdir p.x) :=
  fun i => ⟨1, fun p => by
    rw [Nat.cast_one]
    exact coord_unit (sdir_unit (around_of_wall p.cross.wall)) i⟩

theorem project : M (fun p : I => roundQ p.x) := by
  unfold roundQ
  refine M.sub ?_ ((direction C).outer (direction C))
  intro i j
  simp only [Matrix.one_apply]
  split_ifs
  · exact B.one
  · exact B.zero

theorem angular : M (fun p : I => Drum.angularBasis p.x) := by
  intro i j
  cases j using Fin.cases with
  | zero => exact B.zero
  | succ j => exact (rad C).mul (project C i j)

theorem dangle : M (fun p : I => p.d.dangle p.x) := by
  intro i j
  cases j using Fin.cases with
  | zero => exact (turn C).vec (direction C) i
  | succ j =>
    change B (fun p : I => roundQ p.x i j / srad p.x)
    simp only [div_eq_mul_inv]
    exact (project C i j).mul (rad' C)

theorem blank : M (fun p : I => p.d.blank p.x) := by
  unfold Drum.blank Drum.reference
  have e [Zoom] (p : I) : K.sin (srad p.x) = 1 := by rw [p.cross.radius, K.sin_pi_div_two]
  simp only [e, one_pow, one_smul]
  exact (((dr_bound C).outer (dr_bound C)).sub ((dtime C).outer (dtime C))).add
    ((dangle C).tr.mul (dangle C))

theorem waveFreq : V (fun p : I => Silk.freq p.x p.ξ) :=
  (angular C).vec (wave C)

theorem time : B (fun p : I => tau p.d p.x p.ξ) := by
  have u := (dr_bound C).dot (wave C)
  obtain ⟨n, k⟩ := (u.mul u).add ((waveFreq C).dot (waveFreq C))
  refine ⟨n+1, fun p => ?_⟩
  have h : tau p.d p.x p.ξ ^ 2 ≤ n := by
    rw [← p.cross.timelike, p.cross.speed_eq, pow_two]; exact (le_abs_self _).trans (k p)
  push_cast
  rw [abs_le]
  constructor <;> nlinarith only [h]

theorem slope : B (fun p : I => pitch p.d p.x p.ξ) := by
  simp only [pitch, pow_two]
  exact ((time C).mul (time C)).sub ((waveFreq C).dot (waveFreq C)).half

theorem basis : M (fun p : I => p.g) :=
  ((frame C).tr.mul (blank C)).mul (frame C)

/-! ### Symbol tests -/

omit [FrameTheory] in
theorem aim_bound : M (fun p : I => aim p.θ) := by
  intro i j
  refine ⟨1, fun p => ?_⟩
  have h := congrArg (fun m => m i i) (Rigid.yaw p.θ).ortho_mul
  rw [Nat.cast_one]
  exact coord_unit (v := aim p.θ i) (h.trans (Matrix.one_apply_eq ..)) j

omit [FrameTheory] in
theorem test_bound (v) : M (fun p : I => test p.θ v) := by
  have h : V (fun _ : I => v.ell) := by
    intro i
    simp only [Tilt.ell]
    cases v i with
    | none => exact B.zero
    | some b =>
      cases b
      · exact B.one.neg
      · exact B.one
  simp only [test_eq]
  exact ((aim_bound C).mul (h.outer h)).mul (aim_bound C).tr

theorem symbol {Y : ∀ [Zoom], I → Sq 3 K} (h : M Y) :
    M (fun p : I => Silk.symbol p.d p.x p.ξ (Y p)) := by
  have ht : M (fun p : I => tf p.x (Y p)) := by
    have q := ((project C).mul h).mul (project C)
    have r : B (fun _ : I => (2:K)⁻¹) := ⟨1, by norm_num⟩
    have e := r.ms (q.add q.tr)
    exact e.sub ((B.sum (fun i => e i i)).half.ms (project C))
  have u := ht.vec (waveFreq C)
  have j := (waveFreq C).dot u
  have a := (time C).mul j
  have W := ((time C).mul (slope C)).ms ht
  have v := (dangle C).tr.vec (((slope C).vs u).add (j.half.vs (waveFreq C)))
  exact (((a.ms ((dtime C).outer (dtime C))).add ((dtime C).outer v)).add
    (v.outer (dtime C))).add (((dangle C).tr.mul (W.add (a.half.ms (project C)))).mul (dangle C))

theorem palette (v) : M (fun p : I => p.palette v) :=
  (size C).ms (((frame C).tr.mul (symbol C (test_bound C v))).mul (frame C))

/-! ### Inverse cost -/

theorem time' : B (fun p : I => (tau p.d p.x p.ξ)⁻¹) :=
  (B.nat C).inv_of (fun p => p.cross.tau_lb)

theorem slope' : B (fun p : I => (pitch p.d p.x p.ξ)⁻¹) :=
  (B.nat (C^2)).inv_of (fun p =>
    p.cross.pitch_lb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))

theorem basis_inv : M (fun p : I => p.g⁻¹) := by
  have d : B (fun p : I => p.g.det⁻¹) := (B.nat C).inv_of
    (fun p => p.cross.det_lb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)))
  simp only [inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
  refine d.ms ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact basis C 1 1
  · exact (basis C 0 1).neg
  · exact (basis C 1 0).neg
  · exact basis C 0 0

theorem colors :
    M (fun p : I => red p.g) ∧ M (fun p : I => blue p.g) := by
  have ih : B (fun p : I => (p.g 0 0)⁻¹) :=
    ((B.nat C).mul (basis C 1 1).abs).inv_of (fun p => p.entry)
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    first | exact B.one | exact B.zero | skip
  · exact (basis C 1 1).neg.mul ih
  · exact (B.two.mul (basis C 0 1)).mul ih

theorem coeff {X : ∀ [Zoom], I → Sq 2 K} (h : M X) :
    V (fun p : I => p.coeff (X p)) := by
  have inp : M (fun p : I => source p.d p.x p.ξ p.J (X p)) := by
    have d := ((basis_inv C).mul (frame C).tr).mul (blank C)
    have r := ((angular C).mul ((d.tr.mul h).mul d)).mul (angular C).tr
    unfold source polarSource
    simp only [mul_inv]
    exact ((time' C).mul (slope' C)).ms r
  intro v
  have e := ((aim_bound C).tr.mul inp).mul (aim_bound C)
  have k (u) : B (fun _ : I => δ v u) := by
    unfold δ
    split_ifs
    · exact B.one
    · exact B.zero
  exact (B.sum (fun i => B.sum (fun j => (e i j).half.mul
    (((k (unit i)).add (k (unit j))).sub (k (diff i j)))))).mul (size' C)

theorem cost : B (fun p : I => p.cost) := by
  have r := coeff C (colors C).1
  have b := coeff C (colors C).2
  exact ((r.dot r).mul (b.dot b)).sub ((r.dot b).mul (b.dot r))

/-! ### Final constant -/

variable [GenericAPI.SizeTheory] [Ward]

theorem get : ∃ N : ℕ, ∀ [Zoom] (p : I), Plane.Polar N (H p.d p.x p.J) p.palette := by
  choose n hn using fun a : Tilt × Fin 2 × Fin 2 => palette C a.1 a.2.1 a.2.2
  obtain ⟨k, hk⟩ := (Set.finite_range n).bddAbove
  obtain ⟨j, hj⟩ := cost C
  refine ⟨max j k, fun p => ?_⟩
  refine ⟨fun v => (p.cross.symm _).smul _, fun v => ?_, fun v => ?_, ?_⟩
  · rw [Input.palette, Matrix.mul_smul, trace_smul, p.cross.trace, smul_zero]
  · refine Cart.size_le_iff.mpr ⟨by positivity, ?_⟩
    rintro ⟨a, b, _⟩
    exact (hn (v, a, b) p).trans (Nat.cast_le.mpr
      ((hk (Set.mem_range_self _)).trans (le_max_right ..)))
  · obtain ⟨h₀, h₁⟩ := p.span
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (((le_abs_self _).trans (hj p)).trans (Nat.cast_le.mpr (le_max_left ..))) h₀)

theorem strong : ∃ N : ℕ, ∀ [Zoom] {d x ξ J},
    Crossing d x ξ J C → Strong d x ξ J C N := by
  obtain ⟨N, h⟩ := get C
  exact ⟨N, fun u => ⟨u.symm, u.trace, fun θ s hs k => h ⟨_, _, _, _, u, θ, s, hs, k⟩⟩⟩

end Uniform

public section

theorem make [Silk.Ward] [FrameTheory] [GenericAPI.SizeTheory] : PolarTheory where
  strong C := Uniform.strong C
  fringe hd := fringe hd

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.Polar.make

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Polar
