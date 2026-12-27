module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit.Adjoint
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Listener
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Group

/-!
# Polar decomposition and the unitary subgroup

In an adjoint-stable closed group, we have polar decomposition
with both factors still in the group. In fact we have complex
powers of the Gram matrix, using multiplicative Jordan calculus.
This gives Zariski density and conjugacy reflection for the unitary
subgroup. A midpoint argument gives conjugacy of compact subgroups
into it.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]
  {M : Subgroup (GL n ℂ)} {x : GL n ℂ}

@[expose] public section

/-- Unitary matrices in `M`. -/
def axis (M : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) where
  carrier := {x | x ∈ M ∧ star x = x⁻¹}
  one_mem' := ⟨M.one_mem, by simp⟩
  mul_mem' {x y} h k := ⟨M.mul_mem h.1 k.1, by rw [star_mul, h.2, k.2, _root_.mul_inv_rev]⟩
  inv_mem' {x} h := ⟨M.inv_mem h.1, by rw [star_inv, h.2]⟩

lemma mem_axis : x ∈ axis M ↔ x ∈ M ∧ star x = x⁻¹ := Iff.rfl

lemma axis_le : axis M ≤ M := fun _ h => h.1

lemma unitary_iff : x.val ∈ Uni n ↔ star x = x⁻¹ := by
  rw [mem_unitaryGroup_iff', ← mul_eq_one_iff_eq_inv, Units.ext_iff]
  rfl

lemma compact_unitary : IsCompact {x : GL n ℂ | star x = x⁻¹} := by
  have e : {x : GL n ℂ | star x = x⁻¹} = Set.range (Unitary.toUnits : Uni n → GL n ℂ) :=
    Set.ext fun x => by
      constructor
      · intro h
        exact ⟨⟨x.val, unitary_iff.mpr h⟩, Units.ext rfl⟩
      · rintro ⟨y,rfl⟩
        exact unitary_iff.mp y.property
  rw [e]
  let : CompactSpace (Uni n) := compact_uni
  apply isCompact_range
  exact Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.star⟩

lemma SelfDual.compact (h : SelfDual M) :
    IsCompact (axis M : Set (GL n ℂ)) :=
  compact_unitary.inter_left h.closed.isClosed

end

namespace SVD

open scoped ComplexConjugate

variable (s : SVD n)

/-- Eigenvalues on the polar curve. -/
def w (z : ℂ) (i) := Complex.exp (z * s.y i)

def path (z : ℂ) : Mat n := s.r.val * diagonal (s.w z) * s.r.valᴴ

lemma path_zero : s.path 0 = 1 := by
  unfold path w
  simpa using urinv s.r

lemma path_add (z t : ℂ) : s.path (z+t) = s.path z * s.path t := by
  simp only [path, Matrix.mul_assoc, uleft]
  rw [← Matrix.mul_assoc (diagonal (s.w z)), diagonal_mul_diagonal]
  unfold w
  simp only [add_mul, Complex.exp_add]

def polar (z : ℂ) : GL n ℂ :=
  ⟨s.path z, s.path (-z),
    by rw [← path_add, add_neg_cancel, path_zero],
    by rw [← path_add, neg_add_cancel, path_zero]⟩

lemma polar_add (z t : ℂ) : s.polar (z+t) = s.polar z * s.polar t :=
  Units.ext (s.path_add z t)

lemma polar_neg (z : ℂ) : s.polar (-z) = (s.polar z)⁻¹ := Units.ext rfl

lemma polar_star (z : ℂ) : star (s.polar z) = s.polar (conj z) := by
  apply Units.ext
  change (s.path z)ᴴ = s.path _
  have d : (diagonal (s.w z))ᴴ = diagonal (s.w (conj z)) := by
    ext i j
    by_cases h : i = j
    · simp [h, w, ← Complex.exp_conj]
    · simp [h, Ne.symm h]
  simp only [path, conjTranspose_mul, conjTranspose_conjTranspose, d, Matrix.mul_assoc]

lemma polar_two : s.polar 2 = star s.mat * s.mat := by
  apply Units.ext
  change s.path 2 = s.mat.valᴴ * s.mat.val
  simp only [svd, conjTranspose_mul, conjTranspose_conjTranspose, ex_adj,
    Matrix.mul_assoc, uleft]
  rw [← Matrix.mul_assoc (ex _), ex_mul, path, Matrix.mul_assoc]
  unfold w ex D
  simp only [two_mul, Pi.add_apply, Complex.ofReal_exp, Complex.ofReal_add]

open Classical in
def powMap (z : ℂ) : ℂ →* ℂ where
  toFun t := if t = 0 then 0 else Complex.exp (z * (Real.log ‖t‖ / 2 : ℂ))
  map_one' := by simp
  map_mul' u v := by
    by_cases hu : u = 0
    · simp [hu]
    by_cases hv : v = 0
    · simp [hv]
    rw [_root_.ite_eq_right (mul_ne_zero hu hv), _root_.ite_eq_right hu, _root_.ite_eq_right hv,
      norm_mul, Real.log_mul (by simpa) (by simpa),
      Complex.ofReal_add, add_div, mul_add, Complex.exp_add]

lemma powMap_w (z : ℂ) (i) : powMap z (s.w 2 i) = s.w z i := by
  unfold w
  change (if _ then _ else _) = _
  rw [_root_.ite_eq_right (Complex.exp_ne_zero _), Complex.norm_exp, Real.log_exp]
  simp

lemma eigen_col (z : ℂ) (j : n) :
    toLin' (s.polar z).val (s.r.val.col j) = s.w z j • s.r.val.col j := by
  funext i
  change (s.path z * s.r.val) i j = s.w z j * s.r.val i j
  rw [path, Matrix.mul_assoc, ulinv, Matrix.mul_one, Matrix.mul_diagonal, mul_comm]

open Module

lemma identify (z : ℂ) (y : GL n ℂ)
    (h : ∀ u, End.maxGenEigenspace (toLin' (s.polar 2).val) u ≤
      End.eigenspace (toLin' y.val) (powMap z u)) :
    y = s.polar z := by
  have e : y.val * s.r.val = (s.polar z).val * s.r.val := by
    ext i j
    have hv := h _ (End.eigenspace_le_maxGenEigenspace
      (End.mem_eigenspace_iff.mpr (s.eigen_col 2 j)))
    rw [powMap_w, End.mem_eigenspace_iff, ← eigen_col] at hv
    exact congrFun hv i
  apply Units.ext
  simpa only [Matrix.mul_assoc, urinv, Matrix.mul_one] using congrArg (· * s.r.valᴴ) e

lemma commute_lin (a b : GL n ℂ) :
    Commute (toLin' a.val) (toLin' b.val) ↔ Commute a b := by
  unfold Commute SemiconjBy
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, ← toLin'.injective.eq_iff,
    toLin'_mul, toLin'_mul]
  rfl

lemma polar_props (h : SelfDual M) (hx : s.mat ∈ M) (z : ℂ) :
    s.polar z ∈ M ∧ ∀ a, Commute (star s.mat * s.mat) a → Commute (s.polar z) a := by
  rw [← s.polar_two]
  have h2 : s.polar 2 ∈ M := s.polar_two.symm ▸ M.mul_mem (h.adjoint hx) hx
  obtain ⟨y, hy⟩ := h.closed.listener ⟨_, h2⟩ (powMap z)
  have f : ∀ u, End.maxGenEigenspace (toLin' (s.polar 2).val) u ≤
      End.eigenspace (toLin' y.val.val) (powMap z u) :=
    hy _ (Rho.regular_ofGL M)
  rw [← s.identify z y.val f]
  exact ⟨y.property, fun a ha =>
    (commute_lin _ _).mp (commute_of_maxGen_le f ((commute_lin _ _).mpr ha))⟩

lemma analytic_entry (z : ℂ) (i j : n) :
    AnalyticAt ℂ (fun t => (s.polar t).val i j) z := by
  change AnalyticAt ℂ (fun t => s.path t i j) z
  have e t : s.path t i j = ∑ k, s.r.val i k * s.w t k * s.r.valᴴ k j := by
    rw [path, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp only [e, w]
  fun_prop

lemma analytic {f} (hf : f ∈ regGL n) (z : ℂ) :
    AnalyticAt ℂ (fun t => f (s.polar t)) z := by
  change f ∈ regAlong id at hf
  induction hf using regAlong_induction with
  | entry i j => exact s.analytic_entry z i j
  | invEntry i j =>
    simp only [id_eq, ← polar_neg]
    exact (s.analytic_entry (-z) i j).comp (analyticAt_id.neg)
  | const => exact analyticAt_const
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact h.mul k

open Filter Topology

lemma polar_zcl (h : SelfDual M) (hx : s.mat ∈ M) (z : ℂ) : s.polar z ∈ zcl (axis M) := by
  apply mem_zcl.mpr
  intro f hf vanish
  have hi : Tendsto (fun r : ℝ => r * Complex.I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mul_const Complex.I).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero (by exact_mod_cast (show r ≠ 0 from hr)) Complex.I_ne_zero
  have eq : (fun t => f (s.polar t)) = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (fun t _ => s.analytic hf t) analyticOnNhd_const
      (hi.frequently (Frequently.of_forall fun r => ?_))
    apply vanish
    refine mem_axis.mpr ⟨(s.polar_props h hx _).1, ?_⟩
    rw [polar_star, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, polar_neg]
  exact congrFun eq z

end SVD

public section

namespace SelfDual

/-- Polar decomposition with a self-adjoint midpoint and commutation. -/
lemma split (h : SelfDual M) (hx : x ∈ M) :
    ∃ d ∈ M, star d = d ∧ d ∈ zcl (axis M) ∧
      (∀ a, Commute (star x * x) a → Commute (d * d) a) ∧
      ∃ u ∈ axis M, x = u * (d * d) := by
  obtain ⟨s,rfl⟩ := exists_svd x
  have d2 : s.polar (1/2) * s.polar (1/2) = s.polar 1 := by
    rw [← SVD.polar_add, add_halves]
  refine ⟨_, (s.polar_props h hx (1/2)).1, by rw [SVD.polar_star, map_div₀,
    map_one, map_ofNat],
    s.polar_zcl h hx _, ?_⟩
  rw [d2]
  refine ⟨(s.polar_props h hx _).2, s.mat * (s.polar 1)⁻¹,
    ⟨M.mul_mem hx (M.inv_mem (s.polar_props h hx _).1), ?_⟩, by group⟩
  rw [← mul_eq_one_iff_eq_inv, star_mul, star_inv, SVD.polar_star, map_one, mul_assoc,
    ← mul_assoc (star s.mat), ← s.polar_two, show (2 : ℂ) = 1+1 by norm_num, SVD.polar_add]
  group

lemma dense (h : SelfDual M) : M ≤ zcl (axis M) := by
  intro x hx
  obtain ⟨d, _, _, hd, _, u, hu, rfl⟩ := h.split hx
  exact (zcl _).mul_mem (le_zcl hu) ((zcl _).mul_mem hd hd)

lemma reflect_subset (h : SelfDual M) (hx : x ∈ M) :
    ∃ u ∈ axis M, ∀ a ∈ axis M, twist x a ∈ axis M → twist x a = twist u a := by
  obtain ⟨d, _, _, _, comm, u, hu, eq⟩ := h.split hx
  refine ⟨u, hu, fun a ha hb => ?_⟩
  let b := twist x a
  have he : x * a = b * x := by change _ = x * a * x⁻¹ * x; group
  have hinv : x * a⁻¹ = b⁻¹ * x := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← he, mul_inv_cancel_right]
  have hs := congrArg star hinv
  rw [star_mul, star_mul, star_inv, star_inv, ha.2,
    show star b = b⁻¹ from hb.2, inv_inv, inv_inv] at hs
  have hc := comm a (by
    change star x * x * a = a * (star x * x)
    rw [mul_assoc, he, ← mul_assoc, ← hs, mul_assoc])
  rw [eq]
  change u * (d*d) * a * _ = u * a * _
  rw [mul_assoc u _ a, hc.eq]
  group

end SelfDual

end

/-! ## Compact subgroups -/

open scoped Matrix.Norms.Frobenius

def mass (x : GL n ℂ) := ‖x.val‖ ^ 2

lemma mass_nonneg (x : GL n ℂ) : 0 ≤ mass x := sq_nonneg _

lemma mass_star (x : GL n ℂ) : mass (star x) = mass x := by
  rw [mass, mass, ← tr_sq, ← tr_sq, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_conjTranspose, tr_comm]

def radius (x : GL n ℂ) := mass x + mass x⁻¹

lemma continuous_radius : Continuous (radius (n := n)) := by
  unfold radius mass
  fun_prop

lemma radius_nonneg (x : GL n ℂ) : 0 ≤ radius x := add_nonneg (mass_nonneg _) (mass_nonneg _)

lemma compact_radius (c : ℝ) : IsCompact {x : GL n ℂ | radius x ≤ c} := by
  have ball := isCompact_closedBall (0 : Mat n) (Real.sqrt c)
  have pair := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (ball.prod (ball.image MulOpposite.continuous_op))
  have bound (x : GL n ℂ) (h : mass x ≤ c) : x.val ∈ Metric.closedBall 0 (Real.sqrt c) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le h
  refine pair.of_isClosed_subset (isClosed_le continuous_radius continuous_const) ?_
  intro x h
  exact ⟨bound x ((le_add_of_nonneg_right (mass_nonneg _)).trans h),
    ⟨_, bound x⁻¹ ((le_add_of_nonneg_left (mass_nonneg _)).trans h), rfl⟩⟩

variable {K : Subgroup (GL n ℂ)}

def Bound (K : Subgroup (GL n ℂ)) (x : GL n ℂ) (b : ℝ) :=
  ∀ k ∈ K, radius (x * k) ≤ b

lemma max_radius (hc : IsCompact (K : Set (GL n ℂ))) (x : GL n ℂ) :
    ∃ k ∈ K, Bound K x (radius (x * k)) := by
  obtain ⟨k,hk,h⟩ := hc.exists_isMaxOn ⟨1,K.one_mem⟩
    (continuous_radius.comp (continuous_const (y := x) |>.mul continuous_id)).continuousOn
  exact ⟨k,hk,fun _ ha => h ha⟩

lemma min_radius (hc : IsCompact (K : Set (GL n ℂ))) (hm : IsClosed (M : Set (GL n ℂ))) :
    ∃ x ∈ M, ∃ b, Bound K x b ∧ ∀ y ∈ M, ∃ k ∈ K, b ≤ radius (y * k) := by
  obtain ⟨a, _, ha⟩ := max_radius hc 1
  let c := radius (1*a)
  let E : Set (GL n ℂ × ℝ) := {p | p.1 ∈ M ∧ p.2 ≤ c ∧ Bound K p.1 p.2}
  have cl : IsClosed E := by
    refine (hm.preimage continuous_fst).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (show IsClosed {p : GL n ℂ × ℝ | Bound K p.1 p.2} from ?_))
    simp only [Bound, _root_.Set.ofPred_forall]
    refine isClosed_iInter (fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_radius.comp (continuous_fst.mul continuous_const)) continuous_snd)
  have comp : IsCompact E := by
    refine ((compact_radius c).prod (isCompact_Icc (a := 0) (b := c))).of_isClosed_subset cl ?_
    rintro ⟨x,b⟩ ⟨_, h, ht⟩
    have he : radius x ≤ b := by simpa using ht 1 K.one_mem
    exact ⟨he.trans h, (radius_nonneg _).trans he, h⟩
  obtain ⟨p, hp, min⟩ := comp.exists_isMinOn ⟨(1,c), M.one_mem, le_refl c, ha⟩
    continuous_snd.continuousOn
  refine ⟨_, hp.1, _, hp.2.2, fun y hy => ?_⟩
  obtain ⟨k,hk,h⟩ := max_radius hc y
  refine ⟨k,hk,?_⟩
  rcases le_total (radius (y*k)) c with hle|hle
  · exact min (show (y,radius (y*k)) ∈ E from ⟨hy,hle,h⟩)
  · exact hp.2.1.trans hle

lemma mass_unit {u : GL n ℂ} (hu : star u = u⁻¹) (x : GL n ℂ) :
    mass (u * x) = mass x := by
  rw [mass, mass, ← tr_sq, ← tr_sq]
  have e : star (u*x) * (u*x) = star x * x := by rw [star_mul, hu]; group
  exact congrArg (fun y : GL n ℂ => tr y.val) e

lemma radius_unit {u : GL n ℂ} (hu : star u = u⁻¹) (x : GL n ℂ) :
    radius (u * x) = radius x := by
  rw [radius, radius, mass_unit hu, ← mass_star (u*x)⁻¹, _root_.mul_inv_rev, star_mul,
    star_inv, hu, inv_inv, mass_unit hu, mass_star]

variable {d : GL n ℂ}

/-- Strict midpoint convexity, one term. -/
lemma mass_mid (hd : star d = d) (t : GL n ℂ) :
    mass t + mass (d * d * t) - 2 * mass (d * t) = ‖t.val - (d*d*t).val‖ ^ 2 := by
  have e : t.valᴴ * (d*d*t).val = (d*t).valᴴ * (d*t).val := by
    have : star t * (d*d*t) = star (d*t) * (d*t) := by rw [star_mul, hd]; group
    exact congrArg Units.val this
  have e' := congrArg Matrix.conjTranspose e
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at e'
  unfold mass
  rw [← tr_sq, ← tr_sq, ← tr_sq, ← tr_sq, conjTranspose_sub,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e, e']
  simp only [map_sub]
  ring

lemma strict_mid (hd : star d = d) (t : GL n ℂ)
    (h : radius t + radius (d * d * t) ≤ 2 * radius (d * t)) :
    d * d = 1 := by
  have inv : 0 ≤ mass t⁻¹ + mass (d*d*t)⁻¹ - 2 * mass (d*t)⁻¹ := by
    rw [← mass_star t⁻¹, ← mass_star (d*d*t)⁻¹, ← mass_star (d*t)⁻¹]
    simp only [_root_.mul_inv_rev, star_mul, star_inv, hd]
    rw [mass_mid (by rw [star_inv,hd])]
    exact sq_nonneg _
  have le : ‖t.val - (d*d*t).val‖ ^ 2 ≤ 0 := by
    rw [← mass_mid hd]
    unfold radius at h
    linarith only [inv, h]
  have e : t = d*d*t := Units.ext (by simpa [sub_eq_zero] using le.antisymm (sq_nonneg _))
  exact mul_right_cancel (e.symm.trans (one_mul _).symm)

/-- Minimize the radius of the coset. A polar midpoint cannot decrease
the radius, forcing the polar factor trivial. -/
public lemma SelfDual.absorb (h : SelfDual M) (hk : K ≤ M)
    (hc : IsCompact (K : Set (GL n ℂ))) :
    ∃ x ∈ M, ∀ a ∈ K, twist x a ∈ axis M := by
  obtain ⟨x,hx,b,upper,lower⟩ := min_radius hc h.closed.isClosed
  refine ⟨x,hx,fun a ha => ?_⟩
  obtain ⟨d,hd,star,_,_,u,hu,e⟩ :=
    h.split (M.mul_mem (M.mul_mem hx (hk ha)) (M.inv_mem hx))
  obtain ⟨k,hk',low⟩ := lower _ (M.mul_mem hd hx)
  rw [mul_assoc] at low
  have trivial : d * d = 1 := by
    apply strict_mid star (x*k)
    rw [← radius_unit hu.2 (d*d*(x*k)), ← mul_assoc u, ← e,
      mul_assoc (x*a), inv_mul_cancel_left, mul_assoc, two_mul]
    exact add_le_add ((upper k hk').trans low) ((upper _ (K.mul_mem ha hk')).trans low)
  rw [twist, MulAut.conj_apply, e, trivial, mul_one]
  exact hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactKit
