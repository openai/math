module
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.OpenSubgroup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Roots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Mean
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Complex.Tietze

/-!
# Compact: Weyl distribution identity via a divergence calculation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix RealInnerProductSpace

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

scoped instance (K : Subgroup (G n)) : SecondCountableTopology K :=
  inferInstanceAs (SecondCountableTopology ↥(K : Set (G n)))

/-- A generic element tests any countable family of closed subgroups. -/
lemma probing {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [ConnectedSpace A] [CompactSpace A] [T2Space A]
    {ι : Type*} [Countable ι] (H : ι → Subgroup A) (hc : ∀ i, IsClosed (H i : Set A)) :
    Dense {a | ∀ i, a ∈ H i → ∀ x, x ∈ H i} := by
  rw [_root_.Set.ofPred_forall]
  apply dense_iInter_of_isOpen
  · intro i
    by_cases h : ∀ x, x ∈ H i
    · simp [h]
    · simp only [h, imp_false]; exact (hc i).isOpen_compl
  · intro i a
    by_cases h : ∀ x, x ∈ H i
    · exact subset_closure (fun _ => h)
    · simp only [h, imp_false]
      change a ∈ closure (H i : Set A)ᶜ
      rw [closure_compl]
      intro e
      have op := (H i).isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp e)
      have top : (H i : Set A) = Set.univ :=
        IsClopen.eq_univ ⟨hc i, op⟩ ⟨1, (H i).one_mem⟩
      exact h (fun x => top.ge (Set.mem_univ x))

namespace Model

variable {E : Submodule ℝ (V n)} (m : Model E)

def ch (α : V n) (t : T E) : ℂ := m.c α (adj t (m.e α))

@[fun_prop] lemma continuous_ch (α : V n) : Continuous (m.ch α) := by unfold ch; fun_prop

def weight (t : T E) : ℂ := ∏ α ∈ m.roots, (1 - m.ch α t)

open scoped Classical

def rest (α : V n) (t : T E) : ℂ := ∏ β ∈ m.roots.erase α, (1 - m.ch β t)

@[fun_prop] lemma continuous_weight : Continuous m.weight := by unfold weight; fun_prop
@[fun_prop] lemma continuous_rest (α : V n) : Continuous (m.rest α) := by unfold rest; fun_prop

variable {m} {α a : V n}

lemma factor (hr : α ∈ m.roots) (t : T E) :
    m.rest α t * (1 - m.ch α t) = m.weight t :=
  Finset.prod_erase_mul _ _ hr

lemma ch_tOf (hr : α ∈ m.roots) (ha : a ∈ E) : m.ch α (tOf ha) = cis ⟪α, a⟫ := by
  rw [ch, tOf, (eb hr).tor_action ha, map_smul, ce hr, smul_eq_mul, mul_one]

lemma weight_tOf (ha : a ∈ E) :
    m.weight (tOf ha) = ∏ α ∈ m.roots, (1 - cis ⟪α, a⟫) :=
  Finset.prod_congr rfl (fun α hr => by rw [ch_tOf hr ha])

lemma ch_adj (hr : α ∈ m.roots) (t : T E) : adj t (m.e α) = m.ch α t • m.e α := by
  induction t using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [ch_tOf hr]
    exact (eb hr).tor_action ‹_›

lemma ch_mul (hr : α ∈ m.roots) (s t : T E) : m.ch α (s * t) = m.ch α s * m.ch α t := by
  rw [ch, Subgroup.coe_mul, adj_mul, ch_adj hr t, map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

def char (hr : α ∈ m.roots) : T E →ₜ* ℂ where
  toFun := m.ch α
  continuous_toFun := m.continuous_ch α
  map_one' := by rw [ch, Subgroup.coe_one, adj_one, ce hr]
  map_mul' := ch_mul hr

lemma ch_neg (hr : α ∈ m.roots) (t : T E) : m.ch (-α) t = star (m.ch α t) := by
  induction t using tor_ind'
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [ch_tOf (root_neg hr), ch_tOf hr, inner_neg_left, cis_conj]

variable (m)

lemma exists_weight_ne : ∃ t, m.weight t ≠ 0 := by
  obtain ⟨t, ht⟩ := (probing (fun α : ↥m.roots => (char α.property).ker)
    (fun a => isClosed_eq (map_continuous (char a.property)) continuous_const)).nonempty
  refine ⟨t, Finset.prod_ne_zero_iff.mpr (fun α hr => sub_ne_zero.mpr (fun e => ?_))⟩
  have h := ht ⟨α, hr⟩ e.symm (tOf (E.smul_mem (Real.pi / ⟪α, α⟫) (root_mem hr)))
  change m.ch α _ = 1 at h
  rw [ch_tOf hr, real_inner_smul_right, div_mul_cancel₀ _
    (real_inner_self_pos.mpr (nz hr)).ne', cis_pi] at h
  norm_num at h

lemma weight_square (t : T E) : ∃ r : ℝ, m.weight t = (r^2 : ℝ) := by
  obtain ⟨v, -, h⟩ := m.exists_regular
  let P (α : V n) := 0 < ⟪α, v⟫
  rw [weight, ← m.roots.prod_filter_mul_prod_filter_not P]
  refine ⟨‖∏ α ∈ m.roots.filter P, (1 - m.ch α t)‖, ?_⟩
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_prod]
  congr 1
  refine Finset.prod_bij' (fun α _ => -α) (fun α _ => -α) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_filter, P, inner_neg_left]
    rintro α ⟨hr, hn⟩
    exact ⟨root_neg hr, neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hn) (h α hr))⟩
  · simp only [Finset.mem_filter, P, inner_neg_left]
    rintro α ⟨hr, hp⟩
    exact ⟨root_neg hr, (neg_neg_of_pos hp).not_gt⟩
  · exact fun _ _ => neg_neg _
  · exact fun _ _ => neg_neg _
  · intro α ha; rw [ch_neg (Finset.mem_filter.mp ha).1]; simp

lemma weight_real (t : T E) : ((m.weight t).re : ℂ) = m.weight t := by
  obtain ⟨r, e⟩ := m.weight_square t
  rw [e, Complex.ofReal_re]

def mass : ℝ := mean (fun t => (m.weight t).re)

lemma mean_weight : mean m.weight = m.mass :=
  (mean_congr (fun t => (m.weight_real t).symm)).trans (mean_ofReal _)

lemma mass_pos : 0 < m.mass := by
  have nn (t) : 0 ≤ (m.weight t).re := by
    obtain ⟨r, e⟩ := m.weight_square t
    rw [e, Complex.ofReal_re]
    positivity
  obtain ⟨t, ht⟩ := m.exists_weight_ne
  exact mean_pos (by fun_prop) nn (lt_of_le_of_ne (nn t) (fun e =>
    ht (by rw [← m.weight_real, ← e, Complex.ofReal_zero])))

private def path (ha : a ∈ E) (s : ℝ) : T E := tOf (E.smul_mem s ha)

private lemma path_zero (ha : a ∈ E) : path ha 0 = 1 :=
  Subtype.ext (show tor _ = 1 by rw [zero_smul, tor_zero])

private lemma sum_trace (x : M n) :
    ∑ α ∈ m.roots, Matrix.trace (D α * x) = 0 := by
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_bij' (fun α _ => -α) (fun α _ => -α)
    (fun _ => root_neg) (fun _ => root_neg)
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    (fun α _ => by rw [map_neg, neg_mul, Matrix.trace_neg])

private def flux (t : T E) (x : M n) :=
  ∑ α ∈ m.roots, m.rest α t * Matrix.trace (D α * x)

private lemma deriv_weight (t : T E) (ha : a ∈ E) {x : M n}
    (h : part E 0 x = Complex.I • D a) :
    HasDerivAt (fun s => m.weight (t * path ha s)) (-flux m t x) 0 := by
  have d (α) (hr : α ∈ m.roots) :
      HasDerivAt (fun s => 1 - m.ch α (t * path ha s))
        (-(m.ch α t * Matrix.trace (D α * x))) 0 := by
    simp_rw [ch_mul hr, path, ch_tOf hr, real_inner_smul_right, cis]
    refine (( (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪α,a⟫).ofReal_comp.const_mul
      Complex.I).cexp.const_mul (m.ch α t)).const_sub 1).congr_deriv ?_
    simp [trace_cartan hr h]
  refine (HasDerivAt.fun_finsetProd d).congr_deriv ?_
  simp only [smul_eq_mul, path_zero, mul_one]
  rw [show -flux m t x = m.weight t * (∑ α ∈ m.roots, Matrix.trace (D α * x))
    - flux m t x by rw [sum_trace]; ring, Finset.mul_sum, flux, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun α hr => ?_)
  rw [← factor hr]
  change m.rest α t * _ = _
  ring

end Model

/-! ### Complexifying infinitesimal derivatives -/

structure Test (n : Type) [Fintype n] where
  f : M n → ℂ
  smooth : ContDiff ℝ 1 f

namespace Test

variable (F : Test n)

omit [DecidableEq n] in
@[fun_prop] lemma continuous_f : Continuous F.f := F.smooth.continuous

def raw (z x : M n) : ℂ := fderiv ℝ F.f z (sk x * z)

private lemma raw_add (z x y : M n) :
    raw F z (x + y) = raw F z x + raw F z y := by
  rw [raw, raw, raw, ← map_add, ← add_mul]
  congr 2
  unfold sk
  rw [star_add]
  module

private lemma raw_smul (z x : M n) (r : ℝ) :
    raw F z (r • x) = r • raw F z x := by
  rw [raw, raw, ← map_smul, ← smul_mul_assoc]
  congr 2
  rw [sk, star_smul, star_trivial, ← smul_sub, smul_comm, sk]

def jet (z : M n) : M n →ₗ[ℂ] ℂ where
  toFun x := raw F z x - Complex.I * raw F z (Complex.I • x)
  map_add' x y := by rw [smul_add, raw_add, raw_add]; ring
  map_smul' c x := by
    change _ = c * _
    rw [← Complex.re_add_im c, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
      smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im,
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul]
    simp only [raw_add, raw_smul]
    simp only [Complex.real_smul, Complex.ofReal_neg]
    linear_combination ((c.im : ℂ) * raw F z (Complex.I • x)) * Complex.I_sq

lemma jet_skew (z : M n) {x : M n} (hx : Skew x) :
    F.jet z x = fderiv ℝ F.f z (x * z) := by
  change raw F z x - _ = _
  rw [raw, hx.sk_eq, raw, sk, star_smul, Complex.star_def, Complex.conj_I, hx,
    neg_smul_neg, sub_self, smul_zero, zero_mul, map_zero, mul_zero, sub_zero]

lemma along {z : ℝ → M n} {s : ℝ} {x : M n}
    (hx : Skew x) (dz : HasDerivAt z (x * z s) s) :
    HasDerivAt (fun t => F.f (z t)) (F.jet (z s) x) s := by
  rw [F.jet_skew _ hx]
  exact ((F.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _ dz

@[fun_prop] lemma continuous_jet {X : Type*} [TopologicalSpace X] {z x : X → M n}
    (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun t => F.jet (z t) (x t)) := by
  have hd := (F.smooth.continuous_fderiv (by simp)).comp hz
  change Continuous (fun t => F.raw (z t) (x t) - _)
  unfold raw sk
  exact (hd.clm_apply (by fun_prop)).sub
    (continuous_const.mul (hd.clm_apply (by fun_prop)))

end Test

namespace Model

variable {E : Submodule ℝ (V n)} (m : Model E)

/-- Torus inclusion and flag conjugation map. -/
def inc (t : T E) : m.K := ⟨t, m.T_le t.property⟩

def rad (k : m.K) (t : T E) : m.K := k * m.inc t * k⁻¹

def z (k : m.K) (t : T E) : M n := (m.rad k t).val.val

lemma z_adj (k : m.K) (t : T E) : m.z k t = adj k t.val.val := rfl

@[fun_prop] lemma cont_inc : Continuous m.inc := by unfold inc; fun_prop

variable {X : Type*} [TopologicalSpace X]

@[fun_prop] lemma cont_rad {k : X → m.K} {t : X → T E}
    (hk : Continuous k) (ht : Continuous t) :
    Continuous (fun x => m.rad (k x) (t x)) := by unfold rad; fun_prop

@[fun_prop] lemma cont_z {k : X → m.K} {t : X → T E}
    (hk : Continuous k) (ht : Continuous t) :
    Continuous (fun x => m.z (k x) (t x)) := by unfold z; fun_prop

private def Y (x : M n) (k : m.K) : M n := adj k.val⁻¹ x

@[fun_prop] private lemma cont_Y (x : M n) : Continuous (Y m x) := by unfold Y; fun_prop

private lemma ymem {x : M n} (hx : x ∈ m.L) (k : m.K) : Y m x k ∈ m.L :=
  m.adj_mem (m.K.inv_mem k.property) hx

private lemma dadj (u : G n) {f : ℝ → M n} {x : M n} {s : ℝ}
    (h : HasDerivAt f x s) : HasDerivAt (fun t => adj u (f t)) (adj u x) s :=
  (h.const_mul _).mul_const _

variable (F : Test n) {x v : M n}

private lemma torus_null (hx : x ∈ m.L) (sx : Skew x) :
    Null (fun k t =>
      -flux m t (Y m x k) * F.f (m.z k t) +
      m.weight t * F.jet (m.z k t) (adj k (part E 0 (Y m x k)))) := by
  apply Null.of_right
  · unfold flux; fun_prop
  intro k
  have sy : Skew (Y m x k) := sx.adj_mem (m.KU (m.K.inv_mem k.property))
  have hb := m.part_block (ymem m hx k) 0
  obtain ⟨a, ha, e⟩ := m.diag_skew hb.mem hb.diag sy.part_zero
  refine mean_deriv_zero (path ha)
    (fun _ _ => Subtype.ext (show tor _ = tor _ * tor _ by rw [add_smul, tor_add]))
    (by unfold path tOf; fun_prop)
    (fun t => m.weight t * F.f (m.z k t)) (by fun_prop) (by unfold flux; fun_prop) ?_
  intro t
  have dz : HasDerivAt (fun s => m.z k (t * path ha s))
      (adj k (part E 0 (Y m x k)) * m.z k (t * path ha 0)) 0 := by
    rw [path_zero, mul_one, e, z_adj, ← map_mul]
    apply dadj
    simp_rw [fun s => (T_commute t (path ha s)).eq]
    have d := (deriv_ex_zero (Complex.I • D a)).mul_const t.val.val
    simp_rw [smul_comm _ Complex.I, ← D.map_smul] at d
    exact d
  refine ((deriv_weight m t ha e).mul
    (F.along (sy.part_zero.adj_mem (m.KU k.property)) dz)).congr_deriv ?_
  rw [path_zero, mul_one]

private def orbitTerm (x : M n) (α : V n) (v : M n) (k : m.K) (t : T E) :=
  m.rest α t *
    (m.c α ⁅Y m x k, v⁆ * F.f (m.z k t) +
      m.c α (Y m x k) * F.jet (m.z k t) (adj k (v - adj t v)))

private lemma orbit_skew (x : M n) (α : V n) (hv : v ∈ m.L) (sv : Skew v) :
    Null (orbitTerm m F x α v) := by
  refine Null.of_left ?_ (fun t => ?_)
  · unfold orbitTerm; simp only [Ring.lie_def]; fun_prop
  let p (s : ℝ) : m.K :=
    ⟨_, m.ex_mem (m.L.smul_of_tower_mem s hv) (sv.real_smul s)⟩
  have padd (s r : ℝ) : p (s+r) = p s * p r :=
    Subtype.ext (show ex _ = ex _ * ex _ by
      rw [add_smul]; exact ex_add (((Commute.refl v).smul_left _).smul_right _))
  have p0 : p 0 = 1 := Subtype.ext (show ex _ = 1 by simp)
  refine mean_deriv_zero p padd (by unfold p; fun_prop)
    (fun k => m.rest α t * (m.c α (Y m x k) * F.f (m.z k t))) (by fun_prop)
    (by unfold orbitTerm; simp only [Ring.lie_def]; fun_prop) ?_
  intro k
  have dy : HasDerivAt (fun s => Y m x (k * p s)) ⁅Y m x k, v⁆ 0 := by
    simp only [Y, Subgroup.coe_mul, mul_inv_rev, adj_mul]
    have h := deriv_adj (-v) (Y m x k)
    simp_rw [smul_neg, ex_neg, neg_lie, lie_skew] at h
    exact h
  have dc : HasDerivAt (fun s => m.c α (Y m x (k * p s))) (m.c α ⁅Y m x k, v⁆) 0 :=
    ((m.c α).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dy
  have dz : HasDerivAt (fun s => m.z (k * p s) t)
      (adj k (v - adj t v) * m.z (k * p 0) t) 0 := by
    rw [p0, mul_one, z_adj, ← map_mul, sub_mul, adj_apply t.val v,
      Units.inv_mul_cancel_right, ← Ring.lie_def]
    simp only [z_adj, Subgroup.coe_mul, adj_mul]
    exact dadj _ (deriv_adj v t.val.val)
  have sk : Skew (v - adj t v) := sv.add (sv.adj_mem (TU E t.property)).neg
  refine ((dc.mul (F.along (sk.adj_mem (m.KU k.property)) dz)).const_mul _).congr_deriv ?_
  rw [p0, mul_one]
  rfl

private lemma orbit_complex (x : M n) (α : V n) (hv : v ∈ m.L) :
    Null (orbitTerm m F x α v) := by
  let v₁ := sk v
  let v₂ := sk (Complex.I • v)
  have h₁ : Null (orbitTerm m F x α v₁) :=
    orbit_skew m F x α (m.Lsk hv) (skew_sk _)
  have h₂ : Null (orbitTerm m F x α v₂) :=
    orbit_skew m F x α (m.Lsk (m.L.smul_mem _ hv)) (skew_sk _)
  refine (h₁.add (h₂.mul (-Complex.I))).congr ?_
  intro k t
  rw [show v = v₁ - Complex.I • v₂ from (sk_split v).symm]
  simp only [orbitTerm, lie_sub, lie_smul, map_sub, map_smul, smul_eq_mul]
  ring

private lemma orbit_root (x : M n) (α : V n) (hr : α ∈ m.roots) :
    Null (fun k t =>
      (m.rest α t * Matrix.trace (D α * Y m x k)) * F.f (m.z k t) +
      m.weight t * F.jet (m.z k t) (adj k (m.c α (Y m x k) • m.e α))) := by
  refine (orbit_complex m F x α (eb hr).mem).congr ?_
  intro k t
  rw [orbitTerm, c_br hr, ch_adj hr, ← factor hr]
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

lemma stationarity (hx : x ∈ m.L) (sx : Skew x) :
    Null (fun k t => m.weight t * F.jet (m.z k t) x) := by
  refine ((torus_null m F hx sx).add (Null.sum (orbit_root m F x))).congr ?_
  intro k t
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
    ← map_sum, add_add_add_comm, flux, neg_mul, neg_add_cancel, zero_add,
    ← mul_add, ← map_add, ← map_add, expansion (ymem m hx k), Y, adj_adj_inv]

private def shift (u : M n) : Test n where
  f z := F.f (u * z)
  smooth := F.smooth.comp (by fun_prop)

private lemma shift_jet (u z : M n) (sx : Skew x) :
    (shift F u).jet z x = fderiv ℝ F.f (u * z) (u * x * z) := by
  rw [Test.jet_skew _ _ sx]
  let L := ContinuousLinearMap.mul ℝ (M n) u
  rw [show (shift F u).f = F.f ∘ L from rfl]
  erw [(((F.smooth.differentiable (by simp)) (L z)).hasFDerivAt.comp
      z L.hasFDerivAt).fderiv, mul_assoc]
  rfl

private def law (f : M n → ℂ) :=
  mean (fun k => mean (fun t => m.weight t * f (m.z k t)))

@[fun_prop] private lemma cont_law {f : X → M n → ℂ}
    (hf : Continuous (fun p : X × M n => f p.1 p.2)) :
    Continuous (fun x => law m (f x)) := by
  unfold law
  refine continuous_mean (continuous_mean ?_)
  exact Continuous.mul (by fun_prop)
    (hf.comp (f := fun p : (X × m.K) × T E => (p.1.1, m.z p.1.2 p.2)) (by fun_prop))

private lemma left_exp (hx : x ∈ m.L) (sx : Skew x) :
    law m (fun z => F.f ((ex x).val * z)) = law m F.f := by
  let u (s : ℝ) := (ex (s • x)).val
  have cu : Continuous u := by unfold u; fun_prop
  let d s k t := m.weight t *
    fderiv ℝ F.f (u s * m.z k t) (u s * x * m.z k t)
  have cd : Continuous (fun p : (ℝ × m.K) × (T E) => d p.1.1 p.1.2 p.2) :=
    Continuous.mul (by fun_prop)
      (((F.smooth.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply (by fun_prop))
  have h (s : ℝ) :
      HasDerivAt (fun r => law m (fun z => F.f (u r * z))) 0 s := by
    have null : Null (d s) :=
      (stationarity m (shift F (u s)) hx sx).congr
        (fun k t => by rw [shift_jet _ _ _ sx])
    rw [← null.zero]
    refine mean_deriv (fun r k => mean (fun t => m.weight t * F.f (u r * m.z k t)))
      (fun r k => mean (d r k)) (fun _ => by fun_prop) (continuous_mean cd) ?_ s
    intro r k
    refine mean_deriv (fun s t => m.weight t * F.f (u s * m.z k t)) (fun s => d s k)
      (fun _ => by fun_prop)
      (cd.comp (f := fun p : ℝ × T E => ((p.1,k),p.2)) (by fun_prop)) ?_ r
    intro b t
    exact (((F.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt b
      ((deriv_ex x b).mul_const _)).const_mul (m.weight t)
  simpa [u] using static h 1

private lemma left_law (k : m.K) :
    law m (fun z => F.f (k.val.val * z)) = law m F.f := by
  refine m.K_ind (p := fun g => ∀ H : Test n,
    law m (fun z => H.f (g.val * z)) = law m H.f) k.property ?_ ?_ ?_ F
  · rw [_root_.Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (by fun_prop) continuous_const)
  · simp
  · intro x hx sx g _ ih H
    simp only [Units.val_mul, mul_assoc]
    exact (ih (shift H (ex x).val)).trans (left_exp m H hx sx)

/-- Weyl integration formula on the model for smooth tests. -/
private lemma smooth_law :
    law m F.f = m.mass * mean (fun k : m.K => F.f k.val.val) := by
  rw [← mean_const (A := m.K) (law m F.f), mean_congr (fun k => (left_law m F k).symm)]
  let f (k g : m.K) (t : T E) := m.weight t * F.f (k.val.val * m.z g t)
  change mean (fun k => mean (fun g => mean (f k g))) = _
  rw [mean_swap (by unfold Function.uncurry f; fun_prop)]
  refine (mean_congr ?_).trans (mean_const _)
  intro g
  rw [mean_swap (by unfold Function.uncurry f; fun_prop),
    ← mean_weight, ← mean_mul']
  apply mean_congr
  intro t
  unfold f
  rw [mean_mul]
  exact congrArg _ (mean_right (fun k : m.K => F.f k.val.val) (m.rad g t))

private lemma full_law (f : C(M n, ℂ)) :
    law m f = m.mass * mean (fun k : m.K => f k.val.val) := by
  refine _root_.ContinuousMap.dense_setOfPred_contDiff.induction ?_ ?_ f
  · intro h hh
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (h : M n → ℂ) at hh
    exact smooth_law m ⟨h, hh.of_le (by simp)⟩
  · exact isClosed_eq (cont_law m continuous_eval) (continuous_const.mul
      (continuous_mean (continuous_fst.eval (by fun_prop))))

/-- Weyl integration formula on a compact group generated by a model.
The torus is also defined by topological closure. -/
lemma weyl {f : m.K → ℂ} (hf : Continuous f) :
    mean (fun k => mean (fun t => m.weight t * f (m.rad k t))) =
      m.mass * mean f := by
  have e : IsClosedEmbedding (fun k : m.K => k.val.val) :=
    Continuous.isClosedEmbedding (by fun_prop) (fun _ _ h => Subtype.ext (Units.ext h))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' e ⟨f, hf⟩
  change _ = f at hg
  rw [← hg]
  exact full_law m g

lemma weyl_class {f : m.K → ℂ} (hf : Continuous f)
    (hc : ∀ k l, f (k * l * k⁻¹) = f l) :
    mean (fun t => m.weight t * f (m.inc t)) = m.mass * mean f := by
  rw [← weyl m hf]
  simp_rw [rad, hc, mean_const]

lemma conjugate (u : m.K) : ∃ k t, m.rad k t = u := by
  let S := Set.range (fun p : m.K × T E => m.rad p.1 p.2)
  suffices u ∈ S by
    obtain ⟨p, hp⟩ := this
    exact ⟨p.1, p.2, hp⟩
  by_contra h
  have hs : IsClosed S := (isCompact_range (by fun_prop)).isClosed
  obtain ⟨f, zero, one, b⟩ := exists_continuous_zero_one_of_isClosed hs isClosed_singleton
    (Set.disjoint_singleton_right.mpr h)
  have pos : 0 < mean f :=
    mean_pos f.continuous (fun x => (b x).1) (x := u) (by rw [one rfl]; exact zero_lt_one)
  apply (mul_pos m.mass_pos pos).ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_zero, ← mean_ofReal, ← weyl m (by fun_prop)]
  have s (k t) : f (m.rad k t) = 0 := zero ⟨(k,t), rfl⟩
  simp only [s, Complex.ofReal_zero, mul_zero, mean_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Model
