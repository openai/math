module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

open Euler Triple Set Filter Topology
open scoped ComplexConjugate RealInnerProductSpace

structure Frame (E : PFrame) extends E.Good where
  real : E.IsReal

abbrev Z := ℂ × ℂ

variable {E : PFrame} {q p : Z}

lemma Frame.pos (hE : Frame E) : E.m.Pos := hE.central.pos
lemma Frame.un (hE : Frame E) : E.Unitary := hE.central.unitary

def dot (q p : Z) : ℝ := (herm q p).re
def inertia (q : Z) : ℝ := dot q q
def area (q : Z) : ℝ := (conj q.1 * q.2).im
def cross (q p : Z) : ℝ := (conj q.1 * p.2 + conj p.1 * q.2).im

lemma inertia_eq (q) : inertia q = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [inertia, dot, re_herm, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

lemma inertia_nonneg (q) : 0 ≤ inertia q := by
  rw [inertia_eq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma inertia_pos (hq : q ≠ 0) : 0 < inertia q := by
  rw [inertia_eq]
  rcases ne_or_eq q.1 0 with h|h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (norm_pos_iff.mpr (fun e => hq (Prod.ext h e))))

lemma dot_comm (q p) : dot q p = dot p q := by
  rw [dot, ← herm_conj, Complex.conj_re, dot]

lemma dot_smul (q) (a : ℝ) (p) : dot q (a • p) = a * dot q p := by
  rw [← Complex.coe_smul, dot, herm_smul, Complex.re_ofReal_mul, dot]

lemma dot_sub (x q p) : dot x (q - p) = dot x q - dot x p := by
  unfold dot herm
  vector

lemma dot_ext (h : ∀ x, dot x q = dot x p) : q = p := by
  by_contra hn
  apply (inertia_pos (sub_ne_zero.mpr hn)).ne'
  rw [inertia, dot_sub, h, sub_self]

lemma inertia_sub (q p) : inertia (q - p) = inertia q - 2 * dot q p + inertia p := by
  rw [inertia, dot_sub, dot_comm, dot_sub, dot_comm (q - p) p, dot_sub, dot_comm p q]
  unfold inertia
  vector

lemma inertia_smul (a : ℝ) (q) : inertia (a • q) = a ^ 2 * inertia q := by
  rw [inertia, dot_smul, dot_comm, dot_smul, inertia, sq, mul_assoc]

lemma inertia_cmul (u : ℂ) (q) : inertia (u • q) = ‖u‖ ^ 2 * inertia q := by
  simp only [inertia_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, mul_add]

lemma Frame.pairing (hE : Frame E) (q p) : Triple.pairing 2 (E.push q) (E.push p) = dot q p := by
  rw [hE.un.pairing_push, dot, re_herm]

/-! ## Area identities and reflection -/

lemma area_orthogonal (hq : inertia q = 1) (hp : herm q p = 0) :
    area p = - inertia p * area q := by
  unfold inertia dot herm at hq
  unfold herm at hp
  unfold area inertia dot herm
  vector [hq, hp]

def mirror (μ : ℂ) (q : Z) : Z := (μ * conj q.1, μ * conj q.2)

lemma area_zero_mirror {μ : ℂ} (h : mirror μ q = q) : area q = 0 := by
  unfold area
  unfold mirror at h
  vector [h]

lemma mirror_phase (hq : inertia q = 1) (h : area q = 0)
    (hp : cross q p = 0) (hj : (herm q p).im = 0) :
    ∃ μ, ‖μ‖ = 1 ∧ mirror μ q = q ∧ mirror μ p = p := by
  unfold area at h
  unfold inertia dot herm at hq
  refine ⟨q.1 ^ 2 + q.2 ^ 2, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← Complex.normSq_eq_norm_sq]
    vector [hq, h]
  · unfold mirror
    vector [hq, h]
  · unfold mirror
    unfold cross at hp
    unfold herm at hj
    vector [hq, h, hp, hj]

@[no_expose] private def mirror0 : V 2 →L[ℝ] V 2 :=
  cart.toLinearIsometry.toContinuousLinearMap.comp
    (Complex.conjCLE.toContinuousLinearMap.comp
      cart.symm.toLinearIsometry.toContinuousLinearMap)

private lemma mirror0_cart (x) : mirror0 (cart x) = cart (conj x) := by
  change cart (conj (cart.symm (cart x))) = _
  rw [cart.symm_apply_apply]

@[no_expose] def mirrorV (μ : ℂ) : V 2 →L[ℝ] V 2 :=
  (cmul μ).comp mirror0

lemma mirrorV_cart (μ x) : mirrorV μ (cart x) = cart (μ * conj x) := by
  rw [mirrorV, ContinuousLinearMap.comp_apply, mirror0_cart, cmul_cart]

lemma mirrorV_cartQ (μ q) : mapQ (mirrorV μ) (cartQ q) = cartQ (mirror μ q) := by
  rw [cartQ_apply, mapQ_apply, cartQ_apply, mirrorV_cart, mirrorV_cart]
  rfl

lemma norm_mirrorV {μ : ℂ} (hμ : ‖μ‖ = 1) (x) : ‖mirrorV μ x‖ = ‖x‖ := by
  obtain ⟨z, rfl⟩ := cart.surjective x
  rw [mirrorV_cart, cart.norm_map, cart.norm_map, norm_mul, hμ, one_mul, Complex.norm_conj]

lemma Frame.mirror_push (hE : Frame E) (μ q) :
    mapQ (mirrorV μ) (E.push q) = E.push (mirror μ q) := by
  change mapQ (cmul μ) (mapQ mirror0 _) = _
  rw [hE.real.map_star _ mirror0_cart, E.cmul_push]
  rfl

/-! ## Symmetric attraction matrix -/

structure Mat where
  a : ℝ
  b : ℝ
  d : ℝ

namespace Mat

variable (k : Mat)

def act (q : Z) : Z := (k.a • q.1 + k.b • q.2, k.b • q.1 + k.d • q.2)
def tr : ℝ := k.a + k.d
private def det : ℝ := k.a * k.d - k.b * k.b

lemma cross_act (q) : cross q (k.act q) = k.tr * area q := by
  unfold cross act tr area
  vector

lemma scalar_of_area {u : ℝ} (h : area q ≠ 0) (hk : k.act q = u • q) (p) :
    k.act p = u • p := by
  unfold area at h
  unfold act at hk ⊢
  vector [h, hk]

private lemma rank_one (hne : inertia q = 1) (hk : k.act q = 0)
    (hp : 0 < dot p (k.act p)) : 0 < k.tr := by
  have hd : k.det = 0 := by
    unfold act at hk
    unfold inertia dot herm at hne
    unfold det
    vector [hk, hne]
  have hi : inertia (k.act p) = k.tr * dot p (k.act p) := by
    unfold inertia dot herm tr act
    unfold det at hd
    vector [hd]
  have hn : k.act p ≠ 0 := by
    intro he
    apply hp.ne'
    rw [he, dot, herm]
    vector
  exact pos_of_mul_pos_left (hi ▸ inertia_pos hn) hp.le

lemma excess {u : ℝ} (hne : inertia q = 1) (hk : k.act q = u • q)
    (hp : u * inertia p < dot p (k.act p)) : 2 * u < k.tr := by
  let s : Mat := ⟨k.a - u, k.b, k.d - u⟩
  have hs (x) : s.act x = k.act x - u • x := by
    change ((k.a - u) • x.1 + k.b • x.2, k.b • x.1 + (k.d - u) • x.2) = _
    unfold act
    vector
  rw [← sub_pos, show k.tr - 2 * u = s.tr by
    change k.a + k.d - 2 * u = k.a - u + (k.d - u)
    vector]
  apply rank_one s (p := p) hne
  · rw [hs, hk, sub_self]
  · rw [hs, dot_sub, dot_smul]
    exact sub_pos.mpr hp

end Mat

variable (E)

/-- Inner Jacobi vector (pair displacement), in complex coordinates. -/
@[no_expose] def sep (i : Split) : Z →L[ℝ] ℂ :=
  cart.symm.toLinearIsometry.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.snd ..).comp <| (Split.A.changeQ i E.m).comp E.push

lemma cart_sep (i q) :
    cart (sep E i q) = (Split.A.changeQ i E.m (E.push q)).2 :=
  cart.apply_symm_apply _

lemma sep_cmul (i) (u : ℂ) (q) : sep E i (u • q) = u * sep E i q := by
  apply cart.injective
  rw [cart_sep, ← E.cmul_push, Split.changeQ_mapQ, ← cmul_cart, cart_sep]
  rfl

def Free (q : Z) : Prop := ∀ i, sep E i q ≠ 0

lemma free_iff (q) : Free E q ↔ E.push q ∈ Split.A.domQ E.m := by
  simp only [Free, Split.domQ, mem_ofPred_eq, ← cart_sep, ne_eq, EmbeddingLike.map_eq_zero_iff]

def α (i) := (sep E i (1, 0)).re
def β (i) := (sep E i (0, 1)).re

variable {E}

lemma Frame.sep_mirror (hE : Frame E) (i μ q) :
    sep E i (mirror μ q) = μ * conj (sep E i q) := by
  apply cart.injective
  rw [cart_sep, ← hE.mirror_push, Split.changeQ_mapQ, ← mirrorV_cart, cart_sep]
  rfl

lemma Frame.sep_eq (hE : Frame E) (i q) :
    sep E i q = α E i • q.1 + β E i • q.2 := by
  have real (x) (hx : mirror 1 x = x) : ((sep E i x).re : ℂ) = sep E i x := by
    have h := hE.sep_mirror i 1 x
    rw [hx, one_mul] at h
    exact Complex.conj_eq_iff_re.mp h.symm
  unfold α β
  rw [Complex.real_smul, Complex.real_smul, real _ (by unfold mirror; vector),
    real _ (by unfold mirror; vector)]
  rw [mul_comm, mul_comm _ q.2, ← sep_cmul, ← sep_cmul, ← map_add]
  congr 1
  exact (Prod.ext (by simp) (by simp))

lemma Free.pos (h : Free E q) (i) : 0 < ‖sep E i q‖ :=
  norm_pos_iff.mpr (h i)

variable (E)

def pot (q : Z) := ∑ i : Split, i.k E.m / ‖sep E i q‖

lemma pot_eq (q) : pot E q = Split.A.U E.m (E.push q) := by
  simp only [pot, Split.U, ← cart_sep, cart.norm_map]

def wgt (q : Z) (i : Split) := i.k E.m / ‖sep E i q‖ ^ 3

def attraction (q : Z) : Mat where
  a := ∑ i, wgt E q i * α E i ^ 2
  b := ∑ i, wgt E q i * α E i * β E i
  d := ∑ i, wgt E q i * β E i ^ 2

def pullK (q : Z) : Z := (attraction E q).act q

variable {E}

lemma Frame.dot_attraction (hE : Frame E) (q p z) :
    dot p ((attraction E q).act z) = ∑ i, wgt E q i * ⟪sep E i p, sep E i z⟫ := by
  rw [dot, re_herm]
  simp only [Mat.act, attraction, inner_add_right, real_inner_smul_right, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hE.sep_eq i p, hE.sep_eq i z]
  vector

lemma Frame.pullK_eq (hE : Frame E) (q) :
    pullK E q = E.pull (-Split.A.accel E.m (E.push q)) := by
  apply dot_ext
  intro p
  rw [pullK, hE.dot_attraction, ← hE.pairing, hE.un.push_pull, map_neg,
    Split.accel, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Split.A.pairing_changeQ i hE.pos, Split.changeQ_changeQ _ _ _ hE.pos,
    Split.changeQ_self _ hE.pos, Triple.pairing_apply, inner_zero_right,
    real_inner_smul_right, ← cart_sep, ← cart_sep, cart.inner_map_map, cart.norm_map,
    zero_add, neg_div, neg_mul, neg_neg, wgt]

lemma wgt_mul_sq (E : PFrame) (q) (i) :
    wgt E q i * ‖sep E i q‖ ^ 2 = i.k E.m / ‖sep E i q‖ := by
  unfold wgt
  vector

lemma Frame.dot_pullK (hE : Frame E) (q) :
    dot q (pullK E q) = pot E q := by
  simp only [pullK, hE.dot_attraction, real_inner_self_eq_norm_sq, wgt_mul_sq, pot]

structure Center (E : PFrame) (q : Z) : Prop where
  unit : inertia q = 1
  free : Free E q
  eig : pullK E q = pot E q • q

/-! ## Central configurations and Gram convexity -/

private lemma tangent_one {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    3 * (k / x) ≤ 2 * (k / y) + k / x ^ 3 * y ^ 2 := by
  rw [← sub_nonneg, show 2 * (k / y) + k / x ^ 3 * y ^ 2 - 3 * (k / x) =
    k / y / x ^ 3 * (y + 2 * x) * (y - x) ^ 2 by vector [hx, hy]]
  positivity

lemma Frame.tangent (hE : Frame E) (hq : Free E q) (hp : Free E p) :
    3 * pot E q ≤ 2 * pot E p + dot p ((attraction E q).act p) := by
  simp only [pot, hE.dot_attraction, real_inner_self_eq_norm_sq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => tangent_one (i.k_pos hE.pos) (hq.pos i) (hp.pos i)

lemma Frame.gram_convex (hE : Frame E) (hq : Free E q) (hp : Free E p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : Z}
    (hz : ∀ i, ‖sep E i z‖ ^ 2 = (1 - t) * ‖sep E i q‖ ^ 2 + t * ‖sep E i p‖ ^ 2) :
    Free E z ∧ pot E z ≤ (1 - t) * pot E q + t * pot E p := by
  have hf : Free E z := by
    intro i
    apply norm_pos_iff.mp
    est [hz i, hq.pos i, hp.pos i, ht.1, ht.2]
  refine ⟨hf, ?_⟩
  have hd : (1 - t) * dot q ((attraction E z).act q) +
      t * dot p ((attraction E z).act p) = pot E z := by
    simp only [hE.dot_attraction, real_inner_self_eq_norm_sq, Finset.mul_sum,
      ← Finset.sum_add_distrib, pot]
    apply Finset.sum_congr rfl
    intro i _
    vector [hz i, wgt_mul_sq E z i]
  est [hE.tangent hf hq, hE.tangent hf hp, ht.1, ht.2, hd]

lemma Frame.pot_min (hE : Frame E) (hq : Center E q) (h : area q ≠ 0) (hp : Free E p)
    (hunit : inertia p = 1) : pot E q ≤ pot E p := by
  have ht := hE.tangent hq.free hp
  rw [Mat.scalar_of_area _ h hq.eig, dot_smul, ← inertia, hunit] at ht
  est [ht]

lemma Frame.excess (hE : Frame E) (hq : Center E q) (hp : Free E p)
    (hunit : inertia p = 1) (hlt : pot E p < pot E q) :
    area q = 0 ∧ 2 * pot E q < (attraction E q).tr := by
  constructor
  · by_contra hn
    exact not_le.mpr hlt (hE.pot_min hq hn hp hunit)
  · apply Mat.excess _ (p := p) hq.unit hq.eig
    rw [hunit]
    est [hE.tangent hq.free hp, hlt]

private lemma aligned_one {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) :
    2 * (k / x) ≤ k / y + k / x ^ 3 * (y * x) := by
  rw [← sub_nonneg, show k / y + k / x ^ 3 * (y * x) - 2 * (k / x) =
    k / y / x ^ 2 * (y - x) ^ 2 by vector [hx, hy]]
  positivity

lemma Frame.pot_min_aligned (hE : Frame E) (hq : Center E q) (hp : Free E p)
    (hu : inertia p = 1)
    (ha : ∀ i, ⟪sep E i p, sep E i q⟫ = ‖sep E i p‖ * ‖sep E i q‖) :
    pot E q ≤ pot E p := by
  have ht : 2 * pot E q ≤ pot E p + dot p (pullK E q) := by
    simp only [pot, pullK, hE.dot_attraction, ha, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => aligned_one (i.k_pos hE.pos) (hq.free.pos i) (hp.pos i)
  have hpos : 0 < pot E q := by
    rw [pot_eq]
    exact Split.U_pos _ hE.pos ((free_iff ..).mp hq.free)
  rw [hq.eig, dot_smul] at ht
  have hn := inertia_nonneg (p - q)
  rw [inertia_sub, hu, hq.unit] at hn
  est [hn, hpos, ht]

lemma Center.rotate (hq : Center E q) {u : ℂ} (hu : ‖u‖ = 1) :
    Center E (u • q) ∧ pot E (u • q) = pot E q := by
  have hp : pot E (u • q) = pot E q := by
    simp only [pot, sep_cmul, norm_mul, hu, one_mul]
  refine ⟨⟨?_, ?_, ?_⟩, hp⟩
  · rw [inertia_cmul, hu, hq.unit, one_pow, one_mul]
  · intro i
    rw [← norm_pos_iff, sep_cmul, norm_mul, hu, one_mul]
    exact hq.free.pos i
  · have hk : attraction E (u • q) = attraction E q := by
      simp only [attraction, wgt, sep_cmul, norm_mul, hu, one_mul]
    rw [pullK, hk, hp, smul_comm, ← hq.eig]
    simp only [pullK, Mat.act, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]
    vector

/-! ## The two frames -/

lemma Frame.inertia_pull (hE : Frame E) (x) :
    inertia (E.pull x) = Triple.pairing 2 x x := by
  rw [inertia, ← hE.pairing, hE.un.push_pull]

lemma Frame.center_pull (hE : Frame E) {o : PFrame} (ho : o.Good) (hm : o.m = E.m) :
    Center E (E.pull o.full) ∧ pot E (E.pull o.full) = o.U := by
  have hp : pot E (E.pull o.full) = o.U := by
    rw [pot_eq, hE.un.push_pull, ← hm, PFrame.U]
  refine ⟨⟨?_, ?_, ?_⟩, hp⟩
  · rw [hE.inertia_pull, o.full_eq, pairing_cartQ, ho.central.unitary.ee, Complex.one_re]
  · rw [free_iff, hE.un.push_pull, ← hm]
    exact ho.central.dom
  · rw [hp, hE.pullK_eq, hE.un.push_pull, ← hm, ho.central.accel, neg_smul,
      neg_neg, map_smul]

lemma Frame.center (hE : Frame E) :
    Center E (1, 0) ∧ pot E (1, 0) = E.U := by
  simpa only [PFrame.full, hE.un.pull_push] using hE.center_pull hE.toGood rfl

lemma Frame.center_rot (hE : Frame E) {u : ℂ} (hu : ‖u‖ = 1) :
    Center E (u, 0) ∧ pot E (u, 0) = E.U := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, hE.center.2]
    using hE.center.1.rotate hu

structure Duo (L E : PFrame) : Prop where
  lag : L.Good
  frame : Frame E
  mass : L.m = E.m
  rank : area L.e ≠ 0

variable {L : PFrame}

def lagQ (L E : PFrame) := E.pull L.full

namespace Duo

lemma lagCenter (d : Duo L E) :
    Center E (lagQ L E) ∧ pot E (lagQ L E) = L.U :=
  d.frame.center_pull d.lag d.mass

lemma area_lag (d : Duo L E) : area (lagQ L E) ≠ 0 := by
  intro h
  obtain ⟨μ, _, hm, _⟩ := mirror_phase (p := 0) d.lagCenter.1.unit h
    (by unfold cross; vector) (by unfold herm; vector)
  apply d.rank
  have hm' := congrArg E.push hm
  rw [← d.frame.mirror_push, lagQ, d.frame.un.push_pull, L.full_eq, mirrorV_cartQ] at hm'
  exact area_zero_mirror (cartQ.injective hm')

lemma U_le (d : Duo L E) : L.U ≤ E.U := by
  rw [← d.lagCenter.2, ← d.frame.center.2]
  exact d.frame.pot_min d.lagCenter.1 d.area_lag d.frame.center.1.free d.frame.center.1.unit

lemma b_le (d : Duo L E) : L.b ≤ E.b := by
  unfold PFrame.b
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left d.U_le zero_le_two)

lemma excess (d : Duo L E) (hq : Center E q) (hlt : L.U < pot E q) :
    area q = 0 ∧ 2 * pot E q < (attraction E q).tr :=
  d.frame.excess hq d.lagCenter.1.free d.lagCenter.1.unit (d.lagCenter.2.trans_lt hlt)

end Duo

/-! ## The Gram displacement -/

def Y (q : Z) : ℝ := (conj q.2 * q.2).re
def X (q : Z) : ℝ := (conj q.1 * q.2).re

lemma Y_eq (q) : Y q = ‖q.2‖ ^ 2 := by
  rw [Y, re_conj_mul, real_inner_self_eq_norm_sq]

lemma Y_nonneg (q) : 0 ≤ Y q := by rw [Y_eq]; exact sq_nonneg _

lemma gram_det (q) : area q ^ 2 = (inertia q - Y q) * Y q - X q ^ 2 := by
  unfold area inertia Y X dot herm
  vector

lemma Duo.Y_pos (d : Duo L E) : 0 < Y (lagQ L E) := by
  est [Y_nonneg (lagQ L E), gram_det (lagQ L E), d.area_lag]

lemma Frame.sep_sq (hE : Frame E) (i q) :
    ‖sep E i q‖ ^ 2 = α E i ^ 2 * (inertia q - Y q) +
      β E i ^ 2 * Y q + 2 * α E i * β E i * X q := by
  rw [← Complex.normSq_eq_norm_sq, hE.sep_eq]
  unfold inertia Y X dot herm
  vector

/-- Affine test of normalized Gram matrix coordinates. -/
def test (L E : PFrame) (q : Z) : ℂ :=
  let e := lagQ L E
  ⟨Y e - Y q / inertia q,
    (Y e * X q - X e * Y q) / inertia q⟩

lemma test_cmul (L E : PFrame) {u : ℂ} (hu : u ≠ 0) (q) :
    test L E (u • q) = test L E q := by
  have hY : Y (u • q) = ‖u‖ ^ 2 * Y q := by
    simp only [Y_eq, Prod.smul_snd, norm_smul, mul_pow]
  have hX : X (u • q) = ‖u‖ ^ 2 * X q := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [X, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    vector
  simp only [test, hX, hY, inertia_cmul]
  vector [norm_pos_iff.mpr hu]

lemma test_smul (L E : PFrame) {a : ℝ} (ha : a ≠ 0) (q) :
    test L E (a • q) = test L E q := by
  rw [← Complex.coe_smul]
  exact test_cmul L E (Complex.ofReal_ne_zero.mpr ha) q

namespace Duo

lemma test_zero (d : Duo L E) : test L E (lagQ L E) = 0 := by
  simp only [test, d.lagCenter.1.unit, div_one]
  vector

lemma gate (d : Duo L E) (hq : inertia q = 1) (hr : 0 ≤ (test L E q).re)
    (hi : (test L E q).im = 0) :
    Free E q ∧ pot E q ≤ E.U ∧
    ((test L E q).re = 0 → pot E q ≤ L.U) ∧
    (area q = 0 → ∃ u : ℂ, ‖u‖ = 1 ∧ q = (u, 0)) := by
  simp only [test, hq, div_one] at hr hi ⊢
  let e := lagQ L E
  let t := Y q / Y e
  have yp : 0 < Y e := d.Y_pos
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Y_nonneg _) yp.le, (div_le_one yp).mpr (sub_nonneg.mp hr)⟩
  have hy : Y q = t * Y e := (div_mul_cancel₀ _ yp.ne').symm
  have hx : X q = t * X e := by
    change Y e * X q - X e * Y q = 0 at hi
    vector [hi, hy, yp]
  have he : inertia e = 1 := d.lagCenter.1.unit
  obtain ⟨hf, hb⟩ := d.frame.gram_convex d.frame.center.1.free
      (show Free E e from d.lagCenter.1.free) ht (z := q) (by
    intro i
    rw [d.frame.sep_sq, d.frame.sep_sq, d.frame.sep_sq, hq, he, d.frame.center.1.unit,
      show Y (1, 0) = 0 by unfold Y; vector,
      show X (1, 0) = 0 by unfold X; vector, hy, hx]
    vector)
  rw [d.frame.center.2, show pot E e = L.U from d.lagCenter.2] at hb
  refine ⟨hf, by est [hb, ht.1, d.U_le], ?_, ?_⟩
  · intro hz
    change Y e - Y q = 0 at hz
    est [hb, hz, hy, yp]
  · intro ha
    have det : area q ^ 2 = t ^ 2 * area e ^ 2 + t * (1 - t) * Y e := by
      rw [gram_det, gram_det, hq, he, hx, hy]
      vector
    have tz : t = 0 := by
      est [ha, det, ht.1, ht.2, yp, show area e ≠ 0 from d.area_lag]
    have hy0 : q.2 = 0 := by
      rw [tz, zero_mul, Y_eq] at hy
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
    refine ⟨q.1, ?_, Prod.ext rfl hy0⟩
    rw [inertia_eq, hy0, norm_zero] at hq
    est [hq]

lemma sign_test (d : Duo L E) :
    ∀ᶠ x : ℝ in 𝓝 0, ∃ a : ℝ, 0 < a ∧ (test L E (1, (x : ℂ))).im = a * x := by
  have hc : ContinuousAt (fun x : ℝ => Y (lagQ L E) - X (lagQ L E) * x) 0 :=
    continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
  filter_upwards [hc.eventually (lt_mem_nhds (by simpa only [mul_zero, sub_zero] using d.Y_pos))]
    with x hx
  refine ⟨_ / inertia (1, (x : ℂ)), div_pos hx (inertia_pos ?_), ?_⟩
  · exact fun he => one_ne_zero (congrArg Prod.fst he)
  · simp only [test]
    have h : Y (1, (x : ℂ)) = x ^ 2 := by unfold Y; vector
    rw [h, show X (1, (x : ℂ)) = x by unfold X; vector]
    vector

end Duo

/-! ## Analyticity and rank for departure -/

lemma analytic_inertia (q) : AnalyticAt ℝ inertia q := by
  unfold inertia dot herm
  cd

lemma analytic_test (L E : PFrame) (hq : inertia q ≠ 0) :
    AnalyticAt ℝ (test L E) q := by
  unfold test
  simp only [Y, X, Complex.mk_eq_add_mul_I]
  cd [analytic_inertia]
  exact hq

private lemma rank_test (d : Duo L E) (hu : inertia q = 1) (ha : area q ≠ 0)
    (hp : herm q p = 0) (hf : fderiv ℝ (test L E) q p = 0) : p = 0 := by
  have hY : AnalyticAt ℝ Y q := by unfold Y; cd
  have hX : AnalyticAt ℝ X q := by unfold X; cd
  have hI : fderiv ℝ inertia q p = 0 := by
    unfold inertia dot herm
    unfold herm at hp
    fd
    vector [hp]
  unfold test at hf
  simp only [Complex.mk_eq_add_mul_I] at hf
  fd [hY, hX, analytic_inertia] at hf
  · simp only [hu, hI, mul_zero, sub_zero, mul_one, one_pow, div_one] at hf
    have hy : fderiv ℝ Y q p = 0 := by vector [hf]
    have hx : fderiv ℝ X q p = 0 := by vector [hf, d.Y_pos]
    unfold Y at hy
    unfold X at hx
    fd at hy
    fd at hx
    unfold herm at hp
    unfold area at ha
    unfold inertia dot herm at hu
    vector [hy, hx, hp, hu, ha]
  · exact hu.symm ▸ one_ne_zero

def lagTest (L E : PFrame) (w : ℂ) := test L E (E.pull (L.push (1, w)))

lemma Duo.lagTest_zero (d : Duo L E) : lagTest L E 0 = 0 := d.test_zero

lemma Duo.lagTest_reg (d : Duo L E) :
    AnalyticAt ℝ (lagTest L E) 0 ∧ Function.Bijective (fderiv ℝ (lagTest L E) 0) := by
  have ha : AnalyticAt ℝ (test L E) (E.pull (L.push (1, 0))) :=
    analytic_test _ _ (ne_of_eq_of_ne d.lagCenter.1.unit one_ne_zero)
  refine ⟨by unfold lagTest; cd [ha], ?_⟩
  suffices hi : Function.Injective (fderiv ℝ (lagTest L E) 0) from
    ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (lagTest L E) 0).toLinearMap)).mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  unfold lagTest at hv
  fd [ha] at hv
  have hu := d.lag.central.unitary
  have hp : herm (lagQ L E) (E.pull (L.push (0, v))) = 0 := by
    rw [lagQ, ← d.frame.un.herm_push, d.frame.un.push_pull, d.frame.un.push_pull,
      PFrame.full, hu.herm_push]
    unfold herm
    vector
  have h := rank_test d d.lagCenter.1.unit d.area_lag hp hv
  replace h := d.frame.un.pull_injective (h.trans (map_zero E.pull).symm)
  exact congrArg Prod.snd (hu.push_injective (h.trans (map_zero L.push).symm))

/-! ## Other regularity -/

lemma analytic_area (q) : AnalyticAt ℝ area q := by
  unfold area
  cd

lemma analytic_cross (x) : AnalyticAt ℝ (fun x : Z × Z => cross x.1 x.2) x := by
  unfold cross
  cd

lemma Free.analytic_pot (hq : Free E q) : AnalyticAt ℝ (pot E) q := by
  unfold pot
  cd
  · exact hq _
  · exact (hq.pos _).ne'

private lemma Free.analytic_wgt (hq : Free E q) (i) : AnalyticAt ℝ (fun x => wgt E x i) q := by
  unfold wgt
  cd
  · exact hq _
  · exact pow_ne_zero _ (hq.pos _).ne'

lemma Free.analytic_tr (hq : Free E q) :
    AnalyticAt ℝ (fun x => (attraction E x).tr) q := by
  simp only [Mat.tr, attraction]
  cd [hq.analytic_wgt]

lemma Free.analytic_pullK (hq : Free E q) : AnalyticAt ℝ (pullK E) q := by
  unfold pullK
  simp only [Mat.act, attraction]
  cd [hq.analytic_wgt]

end OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global
