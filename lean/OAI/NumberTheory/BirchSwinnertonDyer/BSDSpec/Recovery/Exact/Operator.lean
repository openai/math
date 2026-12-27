module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact.Sound
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# From algebraic to holonomic

An Euler-operator ODE for our branch, over ℚ.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact

open Filter Topology Polynomial IntermediateField

namespace Holonomic

section Field

variable {F : Type*} [Field F] [CharZero F] (D : Derivation ℚ F F) {z f : F}

lemma stable (hz : D z = z) {x} (hx : x ∈ ℚ⟮z⟯) : D x ∈ ℚ⟮z⟯ := by
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain rfl : x = z := hx
    rw [hz]
    exact mem_adjoin_simple_self ℚ _
  | algebraMap => rw [D.map_algebraMap]; exact zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact add_mem ih jh
  | inv _ hx ih =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) _)) ih
  | mul _ _ hx hy ih jh =>
    rw [D.leibniz]
    exact add_mem (mul_mem hx jh) (mul_mem hy ih)

lemma stable_ext (K : IntermediateField ℚ F)
    (hK : ∀ x ∈ K, D x ∈ K) (L : IntermediateField K F)
    [FiniteDimensional K L] {x} (hx : x ∈ L) : D x ∈ L := by
  have alg : IsAlgebraic K x :=
    (Algebra.IsAlgebraic.isAlgebraic (⟨x,hx⟩:L)).algHom L.val
  have emp (p : Polynomial K) : aeval x p ∈ L := by
    change aeval (L.val ⟨x,hx⟩) p ∈ L
    rw [aeval_algHom_apply]
    exact Subtype.property _
  have diff (p : Polynomial K) : aeval x (derivative p) * D x - D (aeval x p) ∈ L := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [derivative_C, map_zero, aeval_C, zero_mul, zero_sub]
      exact neg_mem (L.algebraMap_mem (⟨_, hK _ a.property⟩:K))
    | add _ _ ih jh =>
      rw [map_add, map_add, add_mul, map_add, map_add, add_sub_add_comm]
      exact add_mem ih jh
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
          map_add, map_mul, map_mul (aeval x) _ X, aeval_X, D.leibniz, smul_eq_mul, smul_eq_mul]
      convert mul_mem ih hx using 1
      ring
  specialize diff (minpoly K x)
  rw [minpoly.aeval, map_zero, sub_zero] at diff
  have ne := (minpoly.irreducible alg.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x)
  rw [← inv_mul_cancel_left₀ ne (D x)]
  exact mul_mem (inv_mem (emp _)) diff

open scoped algebraAdjoinAdjoin

lemma dep (hz : D z = z) (hf : IsAlgebraic ℚ⟮z⟯ f) :
    ¬ LinearIndependent (Algebra.adjoin ℚ {z}) (fun n : ℕ => D^[n] f) := by
  let K := ℚ⟮z⟯
  rw [LinearIndependent.iff_fractionRing _ K]
  let L := K⟮f⟯
  have : FiniteDimensional K L := adjoin.finiteDimensional hf.isIntegral
  let v (n : ℕ) : L := ⟨D^[n] f, by
    induction n with
    | zero => exact mem_adjoin_simple_self K f
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact stable_ext D K (fun _ => stable D hz) L ih⟩
  intro h
  have h' : LinearIndependent K v := .of_comp L.val.toLinearMap h
  have := h'.finite
  exact _root_.not_finite ℕ

lemma ode (hz : D z = z) (hf : IsAlgebraic ℚ⟮z⟯ f) :
    ∃ m, ∃ q : Fin m → Fin m → ℚ, q ≠ 0 ∧
      ∑ i, z^i.val * ∑ j, (q i j : F) * D^[j.val] f = 0 := by
  obtain ⟨s,g,h,j₀,hj₀,hg₀⟩ := not_linearIndependent_iff.mp (dep D hz hf)
  have (j : ℕ) : ∃ p : ℚ[X], aeval z p = (g j : F) := by
    have ht := (g j).property
    exact (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval ℚ z) _).mp ht
  choose p hp using this
  let d j := max j (p j).natDegree
  let m := s.sup d + 1
  have hm j (hj : j ∈ s) : j < m ∧ (p j).natDegree < m :=
    max_lt_iff.mp (Nat.lt_succ_of_le (Finset.le_sup (f := d) hj))
  let r (i j : ℕ) : ℚ := if j ∈ s then (p j).coeff i else 0
  let q (i j : Fin m) := r i j
  let c (j : ℕ) := ∑ i : Fin m, (r i j : F) * z^i.val
  have hc j (hj : j ∈ s) : c j = (g j : F) := by
    rw [← hp j, aeval_eq_sum_range' (hm j hj).2, ← Fin.sum_univ_eq_sum_range]
    simp [c, r, hj, Rat.smul_def]
  refine ⟨m,q, ?_, ?_⟩
  · intro hq
    apply hg₀
    apply Subtype.ext
    change (g j₀ : F) = 0
    rw [← hc j₀ hj₀]
    have hr (i : Fin m) : r i j₀ = 0 := congrFun (congrFun hq i) ⟨j₀,(hm _ hj₀).1⟩
    simp [c, hr]
  · calc
      _ = ∑ j : Fin m, c j * D^[j.val] f := by
        simp only [c, q, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intros; ring
      _ = ∑ j ∈ s, c j * D^[j] f := by
        rw [Fin.sum_univ_eq_sum_range (f := fun j => c j * D^[j] f)]
        refine Eq.symm <| Finset.sum_subset (fun j hj => Finset.mem_range.mpr (hm j hj).1) ?_
        intro j _ hj
        simp [c, r, hj]
      _ = 0 := (Finset.sum_congr rfl fun j hj => by rw [hc j hj]; rfl).trans h

end Field

/-! Apply this in the meromorphic germ field. -/

abbrev L := 𝓝[≠] (0:ℂ)

def R : Subring (Germ L ℂ) where
  carrier := {u | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ u = f}
  zero_mem' := ⟨_,MeromorphicAt.const 0 _,rfl⟩
  one_mem' := ⟨_,MeromorphicAt.const 1 _,rfl⟩
  add_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩; exact ⟨_,h.add k,rfl⟩
  mul_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩; exact ⟨_,h.mul k,rfl⟩
  neg_mem' := by rintro _ ⟨_,h,rfl⟩; exact ⟨_,h.neg,rfl⟩

def M : Type := R
  deriving CommRing, Nontrivial

variable {f g : ℂ → ℂ} {a b : M}

def mk {f : ℂ → ℂ} (h : MeromorphicAt f 0) : M := ⟨f,_,h,rfl⟩
def Shows (a : M) (f : ℂ → ℂ) : Prop := a.val = f

namespace Shows

lemma mk (h : MeromorphicAt f 0) : Shows (Holonomic.mk h) f := rfl

lemma some (a : M) : ∃ f, MeromorphicAt f 0 ∧ Shows a f := a.property

lemma eq_iff (h : Shows a f) (k : Shows b g) : a = b ↔ f =ᶠ[L] g := by
  rw [← Germ.coe_eq, ← h, ← k]
  exact Subtype.ext_iff

lemma congr (h : Shows a f) (e : f =ᶠ[L] g) : Shows a g :=
  h.trans (Germ.coe_eq.mpr e)

lemma add (h : Shows a f) (k : Shows b g) : Shows (a+b) (fun t => f t + g t) :=
  congrArg₂ (· + ·) h k

lemma mul (h : Shows a f) (k : Shows b g) : Shows (a*b) (fun t => f t * g t) :=
  congrArg₂ (· * ·) h k

lemma zero : Shows 0 (fun _ => 0) := rfl
lemma one : Shows 1 (fun _ => 1) := rfl

lemma mer (h : Shows a f) : MeromorphicAt f 0 := by
  obtain ⟨_,hg,k⟩ := some a
  exact hg.congr ((k.eq_iff h).mp rfl)

lemma inv_aux (h : Shows a f) (ha : a ≠ 0) : a * Holonomic.mk h.mer.inv = 1 := by
  have : ∀ᶠ t in L, f t ≠ 0 :=
    h.mer.eventually_eq_zero_or_eventually_ne_zero.resolve_left (ha ∘ (h.eq_iff zero).mpr)
  exact ((h.mul (mk _)).eq_iff one).mpr <| this.mono (fun _ => mul_inv_cancel₀)

end Shows

lemma fieldM : IsField M where
  exists_pair_ne := ⟨0,1,zero_ne_one⟩
  mul_comm := mul_comm
  mul_inv_cancel {a} ha := by
    obtain ⟨_,_,h⟩ := Shows.some a
    exact ⟨_,h.inv_aux ha⟩

instance : Field M := fieldM.toField

def constant : ℂ →+* M where
  toFun c := mk (MeromorphicAt.const c _)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : CharZero M := ⟨fun _ _ h => Nat.cast_injective (constant.injective (by simpa))⟩

def z : M := mk (MeromorphicAt.id _)
abbrev K := ℚ⟮z⟯

namespace Shows

lemma inv (h : Shows a f) : Shows (a⁻¹) (fun t => (f t)⁻¹) := by
  by_cases ha : a = 0
  · rw [ha, inv_zero]
    exact zero.congr (((h.eq_iff zero).mp ha).mono (by simp; grind))
  · rw [inv_eq_of_mul_eq_one_right (h.inv_aux ha)]
    exact mk _

lemma div (h : Shows a f) (k : Shows b g) : Shows (a/b) (fun t => f t / g t) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma const (c : ℂ) : Shows (constant c) (fun _ => c) := rfl

lemma rat (q : ℚ) : Shows q (fun _ => q) := by
  simpa using const (q:ℂ)

lemma zed : Shows z id := rfl

lemma pow (h : Shows a f) (n : ℕ) : Shows (a^n) (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using one
  | succ _ ih => simpa only [pow_succ] using ih.mul h

lemma sum {ι : Type*} (s : Finset ι) {a : ι → M} {f : ι → ℂ → ℂ}
    (h : ∀ i, Shows (a i) (f i)) : Shows (∑ i ∈ s, a i) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | @insert i _ hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Shows

lemma exists_d (a : M) : ∃ b, ∀ f, Shows a f → Shows b (deriv f) := by
  obtain ⟨_,hg,k⟩ := Shows.some a
  exact ⟨_, fun _ h => (Shows.mk hg.deriv).congr (((k.eq_iff h).mp rfl).nhdsNE_deriv)⟩

def d (a : M) := (exists_d a).choose

lemma Shows.diff (h : Shows a f) : Shows (d a) (deriv f) := (exists_d a).choose_spec _ h

def dAdd : M →+ M where
  toFun := d
  map_zero' := (Shows.zero.diff.eq_iff Shows.zero).mpr (by simp)
  map_add' a b := by
    obtain ⟨f,hf,h⟩ := Shows.some a
    obtain ⟨g,hg,k⟩ := Shows.some b
    refine ((h.add k).diff.eq_iff (h.diff.add k.diff)).mpr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t u v
    exact deriv_add u.differentiableAt v.differentiableAt

def dDeriv : Derivation ℚ M M :=
  .mk' dAdd.toRatLinearMap fun a b => by
    obtain ⟨f,hf,h⟩ := Shows.some a
    obtain ⟨g,hg,k⟩ := Shows.some b
    refine ((h.mul k).diff.eq_iff ((h.mul k.diff).add (k.mul h.diff))).mpr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with t u v
    rw [deriv_fun_mul u.differentiableAt v.differentiableAt]
    ring

def D : Derivation ℚ M M := z • dDeriv

lemma Shows.euler (h : Shows a f) : Shows (D a) (theta f) := Shows.zed.mul h.diff

lemma Shows.iter (h : Shows a f) (n : ℕ) : Shows (D^[n] a) (theta^[n] f) := by
  induction n with
  | zero => exact h
  | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.euler

lemma Dz : D z = z :=
  (Shows.zed.euler.eq_iff Shows.zed).mpr (by filter_upwards; simp [theta])

end Holonomic

lemma analytic_theta {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (theta^[n] f) 0 := by
  induction n with
  | zero => exact hf
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact analyticAt_id.mul ih.deriv

namespace Holonomic

lemma operator_of {b : Branch} {a : M} (ha : IsAlgebraic K a) (h : Shows a b.fn) :
    ∃ m, ∃ q : Fin m → Fin m → ℚ, q ≠ 0 ∧ b.Test q := by
  obtain ⟨m,q,hq,e⟩ := ode D Dz ha
  let F := fun t : ℂ => ∑ i, t^i.val * ∑ j, q i j * (theta^[j.val] b.fn t)
  have hf : AnalyticAt ℂ F 0 :=
    Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_id.pow _).mul <| Finset.analyticAt_fun_sum _ fun j _ =>
        analyticAt_const.mul (analytic_theta (b.analytic_fn (by simp)) _)
  have g : Shows 0 F := by
    rw [← e]
    exact Shows.sum _ fun i => (Shows.zed.pow _).mul <| Shows.sum _ fun j =>
      (Shows.rat _).mul (h.iter _)
  exact ⟨m,q,hq,hf.frequently_zero_iff_eventually_zero.mp
    (((g.eq_iff Shows.zero).mp rfl).frequently)⟩

abbrev E := algebraicClosure K M

lemma pol (P : Poly) : ∃ p : Polynomial E, ∀ {y u}, Shows u y →
    Shows (aeval u p) (fun t => P.eval t (y t)) := by
  induction P with
  | nil =>
    refine ⟨0, fun _ => ?_⟩
    rw [map_zero]
    exact Shows.zero
  | cons e l ih =>
    obtain ⟨i,j,s⟩ := e
    obtain ⟨p,hp⟩ := ih
    let z' : E := ⟨z, E.algebraMap_mem (⟨z, mem_adjoin_simple_self ℚ z⟩ : K)⟩
    let c : E := ⟨constant s.value, mem_algebraicClosure_iff.mpr
      ((s.algebraic.algHom (constant.comp Complex.ofRealHom).toRatAlgHom).tower_top K)⟩
    refine ⟨C z'^i * X^j * C c + p, fun h => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_C, aeval_C]
    exact (((Shows.zed.pow i).mul (h.pow j)).mul (Shows.const s.value)).add (hp h)

lemma small (P : Poly) : ∃ p : Polynomial E, ∀ {y u}, Shows u y →
    Shows (aeval u p) (fun t => P.small t (y t)) := by
  obtain ⟨p,hp⟩ := pol P
  refine ⟨p * C (P.scale : E)⁻¹, fun h => ?_⟩
  rw [map_mul, aeval_C, map_inv₀, map_ratCast, ← div_eq_mul_inv]
  exact (hp h).div (Shows.rat _)

lemma y_alg (b : Branch) : ∃ a ∈ E, Shows a b.y := by
  let a := mk (b.analytic_y (by simp)).meromorphicAt
  have h : Shows a b.y := Shows.mk _
  refine ⟨a, mem_algebraicClosure_iff.mpr
    (IsAlgebraic.restrictScalars K (S := E) ?_), h⟩
  obtain ⟨p,hp⟩ := small b.1
  have ev : ∀ᶠ t in L, ‖t‖ ≤ 32 :=
    nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_le_const (by simp))
  refine ⟨p - X, sub_ne_zero.mpr ?_, ?_⟩
  · intro e
    have he := ((hp Shows.one).eq_iff Shows.one).mp (by rw [e, aeval_X])
    obtain ⟨t,ht,he⟩ := (ev.and he).exists
    change b.step t 1 = 1 at he
    have := (b.holds ht).small 1 (by simp)
    rw [he, norm_one] at this
    norm_num at this
  · rw [map_sub, aeval_X, sub_eq_zero]
    exact ((hp h).eq_iff h).mpr (ev.mono fun _ ht => (b.fixed ht).2)

lemma fn_alg (b : Branch) : ∃ u, IsAlgebraic K u ∧ Shows u b.fn := by
  obtain ⟨a,ha,h⟩ := y_alg b
  have ev (p : Polynomial E) : aeval a p ∈ E := by
    change aeval (algebraMap E M ⟨a,ha⟩) p ∈ E
    rw [aeval_algebraMap_apply]
    exact Subtype.property _
  obtain ⟨p,hp⟩ := pol b.2.2
  obtain ⟨q,hq⟩ := small b.2.1
  refine ⟨_, mem_algebraicClosure_iff.mp ?_, (hp h).div (Shows.one.add (hq h))⟩
  exact div_mem (ev p) (add_mem (one_mem _) (ev q))

end Holonomic

lemma Branch.operator (b : Branch) : ∃ m, ∃ q : Fin m → Fin m → ℚ, q ≠ 0 ∧ b.Test q := by
  obtain ⟨_,h,k⟩ := Holonomic.fn_alg b
  exact Holonomic.operator_of h k

/-! Extract the recurrence and bound the tail by Cauchy's estimates. -/

namespace Coefficient

def c (n : ℕ) (f : ℂ → ℂ) : ℝ := (iteratedDeriv n f 0).re / n.factorial

variable {f : ℂ → ℂ}

lemma vanishes (h : f =ᶠ[𝓝 0] 0) (n) : c n f = 0 := by
  rw [c, h.iteratedDeriv_eq n]
  simp

lemma sum {ι : Type*} [Fintype ι] (F : ι → ℂ → ℂ) (h : ∀ i, AnalyticAt ℂ (F i) 0) (n) :
    c n (fun t => ∑ i, F i t) = ∑ i, c n (F i) := by
  simp only [c, iteratedDeriv_fun_sum (f := F) (fun i _ => (h i).contDiffAt),
    Complex.re_sum, Finset.sum_div]

lemma rat (q : ℚ) (n : ℕ) :
    c n (fun t => q * f t) = q * c n f := by
  simp [c, iteratedDeriv_const_mul_field, mul_div_assoc]

lemma shift (hf : AnalyticAt ℂ f 0) (n) : c (n+1) (fun t => t * f t) = c n f := by
  change c (n+1) (fun t => id t * f t) = _
  rw [c, iteratedDeriv_fun_mul contDiffAt_id hf.contDiffAt,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_id, Nat.factorial_succ, c]
    field_simp
  · intro i _ hi
    simp [iteratedDeriv_id, hi]

lemma shift_pow (hf : AnalyticAt ℂ f 0) {i n : ℕ} (h : i ≤ n) :
    c n (fun t => t^i * f t) = c (n-i) f := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp_rw [pow_succ', mul_assoc]
      rw [shift (f := fun t => t^i * f t) ((analyticAt_id.pow _).mul hf), ih (n := n) (by omega), Nat.succ_sub_succ]

lemma euler (hf : AnalyticAt ℂ f 0) (n) : c n (theta f) = n * c n f := by
  cases n with
  | zero => simp [c, theta]
  | succ n =>
    unfold theta
    rw [shift hf.deriv, c, c, iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp

lemma iter (hf : AnalyticAt ℂ f 0) (n j) :
    c n (theta^[j] f) = (n:ℝ)^j * c n f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', euler (analytic_theta hf j), ih, pow_succ', mul_assoc]

end Coefficient

namespace Branch

open Coefficient

variable (b : Branch)

lemma recurrence {m} (q : Fin m → Fin m → ℚ) (h : b.Test q) (n : ℕ) (hn : m ≤ n) :
    ∑ i, (∑ j, (q i j : ℝ) * ((n-i.val : ℕ) : ℝ)^j.val) * b.taylor (n-i.val) = 0 := by
  have hf := b.analytic_fn (t := 0) (by simp)
  let G i j t := q i j * theta^[j.val] b.fn t
  have hg i j : AnalyticAt ℂ (G i j) 0 :=
    analyticAt_const.mul (analytic_theta hf j.val)
  let F i t := ∑ j, G i j t
  have hF i : AnalyticAt ℂ (F i) 0 := Finset.analyticAt_fun_sum _ fun j _ => hg i j
  let H (i : Fin m) t := t^i.val * F i t
  have h0 : c n (fun t => ∑ i, H i t) = 0 := vanishes h n
  rw [Coefficient.sum H (fun i => (analyticAt_id.pow _).mul (hF i))] at h0
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
  rw [show c n (H i) = _ from shift_pow (hF i) (i.isLt.le.trans hn), Finset.sum_mul]
  unfold F
  rw [Coefficient.sum _ (hg i)]
  simp only [G, rat, iter hf, mul_assoc]
  rfl

lemma disk : DiffContOnCl ℂ b.fn (Metric.ball 0 2) := by
  apply DifferentiableOn.diffContOnCl
  intro x hx
  have := Metric.closure_ball_subset_closedBall hx
  rw [Metric.mem_closedBall, dist_zero_right] at this
  exact (b.analytic_fn (this.trans_lt (by norm_num))).differentiableAt.differentiableWithinAt

lemma coeff_bound (n) : |b.taylor n| ≤ (b.bound : ℝ) / 2^n := by
  rw [taylor, abs_div, abs_of_pos (by positivity : (0:ℝ) < n.factorial),
    div_le_iff₀ (by positivity), div_mul_eq_mul_div, mul_comm]
  apply (Complex.abs_re_le_norm _).trans
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ (by norm_num) b.disk
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  exact b.fn_bound (by rw [hz]; norm_num)

lemma series {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n => b.taylor n * x^n) (b.fn x).re := by
  have hx' : (x:ℂ) ∈ Metric.ball 0 2 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real]
    exact hx.trans_lt (by norm_num)
  convert Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball b.disk.1 hx') using 1
  ext n
  rw [taylor, smul_eq_mul, smul_eq_mul, sub_zero, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma tail {x : ℝ} (hx : |x| ≤ 1) (n) :
    |(b.fn x).re - ∑ k ∈ Finset.range (n+1), b.taylor k * x^k| ≤ (b.bound : ℝ) / 2^n := by
  let f k := b.taylor k * x^k
  let g (k : ℕ) := (b.bound : ℝ) / 2^k
  have hf : HasSum (fun k => f (k+(n+1)))
      ((b.fn x).re - ∑ k ∈ Finset.range (n+1), f k) := by
    rw [hasSum_nat_add_iff, sub_add_cancel]
    exact b.series hx
  have hg : HasSum (fun k => g (k+(n+1))) (g n) := by
    have h : HasSum (fun k : ℕ => (1/2 : ℝ)^k) 2 := by
      convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
      norm_num
    convert! h.mul_right (g (n+1)) using 1
    · ext k; simp [g, pow_add]; ring
    · simp [g, pow_succ]; field_simp
  have h k : |f k| ≤ g k := by
    rw [show |f k| = |b.taylor k| * |x|^k by simp [f, abs_mul]]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans
      (b.coeff_bound _)
  exact abs_le.mpr ⟨hasSum_le (fun _ => (abs_le.mp (h _)).1) hg.neg hf,
    hasSum_le (fun _ => (abs_le.mp (h _)).2) hf hg⟩

open MeasureTheory

lemma integrable_fn :
    IntervalIntegrable (fun x : ℝ => (b.fn x).re) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have : ‖(x:ℂ)‖ < 32 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt (by norm_num)
  exact (Complex.continuous_re.continuousAt.comp ((b.analytic_fn this).continuousAt.comp
    Complex.continuous_ofReal.continuousAt)).continuousWithinAt

lemma precision (n) :
    |b.integral - ∑ k ∈ Finset.range (n+1), b.taylor k / (k+1)| ≤ (b.bound : ℝ) / 2^n := by
  let P (x : ℝ) := ∑ k ∈ Finset.range (n+1), b.taylor k * x^k
  have hP : (∫ x : ℝ in 0..1, P x) =
      ∑ k ∈ Finset.range (n+1), b.taylor k / (k+1) := by
    unfold P
    rw [intervalIntegral.integral_finsetSum]
    · simp [intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]
    · intros; apply Continuous.intervalIntegrable; fun_prop
  have hc : Continuous P := by unfold P; fun_prop
  rw [← hP, integral, ← intervalIntegral.integral_sub b.integrable_fn (hc.intervalIntegrable _ _)]
  have h (x) (hx : x ∈ Set.uIoc (0:ℝ) 1) :
      ‖(b.fn x).re - P x‖ ≤ (b.bound : ℝ) / 2^n := by
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact b.tail (by rw [abs_of_pos hx.1]; exact hx.2) n
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

lemma fast : b.Fast := ⟨b.operator, b.recurrence, b.precision⟩

end Branch

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Exact
