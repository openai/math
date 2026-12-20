module

public import OAI.NumberTheory.BSD.C04.B.Complete.JetRows

import OAI.NumberTheory.BSD.C04.B.Complete.Roots
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.ShaFiniteness.Adelic.Covariant
import OAI.NumberTheory.BSD.C04.Pivot
import OAI.NumberTheory.RankCircuits.Place.Complete

/-!
## Small columns in unary jet kernels

We need integral spanning sets of at-most-exponential size in *every*
kernel of a prefix of the jet matrix, uniformly away from the top
(where the ratio of prefix length to degree is bounded by some constant less than 1).

Use adjugates of jet matrices in bounded degrees only. For arbitrary
degrees use products of such sections; these span by a pencil trick
after removal of the assigned zeros.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C04.Additivity.Pencil

open RankCircuits RankCircuits.EC ShaFiniteness AG Filter
open scoped Topology

variable {E : Geo} {P : Pt} {T : Theta} {n k : ℕ}

section

private def has (T : Theta) (d : ℤ) (z a : Z) (k : ℕ) (f : Z → ℂ) : Prop :=
  T.Sec d z f ∧ k ≤ analyticOrderAt (T.trace d z f a) 0

variable {d : ℤ} {z a : Z} {f g : Z → ℂ}

variable {l : ℕ} {e : ℤ} {u : Z}

private lemma trace_mul (hf : T.Sec d z f) (hg : T.Sec e u g) :
    analyticOrderAt (T.trace (d+e) (z+u) (f*g) a) 0 =
      analyticOrderAt (T.trace d z f a) 0 + analyticOrderAt (T.trace e u g a) 0 := by
  rw [show f*g = fun x => f x * g x from rfl, T.trace_mul]
  exact analyticOrderAt_mul (hf.hol a).ana (hg.hol a).ana

private lemma has.mul (hf : has T d z a k f) (hg : has T e u a l g) :
    has T (d+e) (z+u) a (k+l) (f*g) :=
  ⟨hf.1.mul hg.1, by rw [Nat.cast_add, trace_mul hf.1 hg.1]; exact add_le_add hf.2 hg.2⟩

private lemma has_psi : has T 1 (-a) a 1 (T.psi (-a)) :=
  ⟨T.sec_psi _, by simp [analyticOrderAt_trace_psi]⟩

private lemma has.divide (hf : has T d z a (k+1) f) :
    ∃ g, has T (d-1) (z+a) a k g ∧ f = T.psi (-a) * g := by
  have h := hf.2
  have h0 : f a = 0 := by
    rw [← T.trace_zero d z f a]
    apply not_ne_iff.mp
    rw [← (hf.1.hol a).ana.analyticOrderAt_eq_zero]
    exact ne_of_gt ((by positivity : (0:ℕ∞) < ↑(k+1)).trans_le h)
  obtain ⟨g,hg,eq⟩ := hf.1.divide_psi (a := -a) (by rwa [neg_neg])
  rw [sub_neg_eq_add] at hg
  have eq' : f = T.psi (-a) * g := funext eq
  refine ⟨g,⟨hg,?_⟩,eq'⟩
  have t := trace_mul (a := a) (T.sec_psi (-a)) hg
  rw [show -a+(z+a) = z by abel, show 1+(d-1) = d by omega, ← eq',
    analyticOrderAt_trace_psi, ite_eq_left (by simp)] at t
  rw [t, Nat.cast_add, Nat.cast_one, add_comm 1] at h
  exact (ENat.add_le_add_iff_right (by decide : (1:ℕ∞) ≠ ⊤)).mp h

private lemma has.times (hf : has T (d-1) (z+a) a k f) :
    has T d z a (k+1) (T.psi (-a) * f) := by
  simpa only [sub_add_cancel, add_neg_cancel_right, mul_comm f] using hf.mul has_psi

private lemma cover_two (T : Theta) (z : Z) :
    ∃ s t, T.Sec 2 z s ∧ T.Sec 2 z t ∧ ∀ x, s x ≠ 0 ∨ t x ≠ 0 := by
  obtain ⟨p,h0,h1⟩ := ((eventually_cofinite_ne 0).and (eventually_cofinite_ne (pr z))).exists
  refine ⟨_,_, ((T.sec_psi 0).mul (T.sec_psi z)).adjust rfl (zero_add z),
    ((T.sec_psi (z-p.up)).mul (T.sec_psi p.up)).adjust rfl (sub_add_cancel ..), fun x => ?_⟩
  simp only [ne_eq, mul_eq_zero, Theta.psi_eq_zero, map_zero, add_zero, map_sub,
    pr_up, not_or, add_eq_zero_iff_eq_neg]
  apply or_iff_not_imp_left.mpr
  intro h
  rw [← not_or, not_not] at h
  rcases h with h|h <;> rw [h]
  · rw [← neg_zero, neg_inj, neg_inj, eq_comm (a := 0), sub_eq_zero]
    exact ⟨Ne.symm h1,Ne.symm h0⟩
  · rw [neg_inj, neg_inj]
    exact ⟨fun e => h0 ((sub_self _).symm.trans (congrArg (pr z - ·) e) |>.trans
      (sub_sub_cancel ..) |>.symm), Ne.symm h1⟩

-- Removing k+l assigned zeros and solving with pencil trick on residual systems
-- of degree 2 and larger than 2 respectively.
private lemma has.split (hf : has T (d+e) (z+u) a (k+l) f)
    (hd : d - k = 2) (he : 2 < e - l) :
    ∃ s t g h, has T d z a k s ∧ has T d z a k t ∧
      has T e u a l g ∧ has T e u a l h ∧ f = s*g + t*h := by
  induction k generalizing d z f with
  | succ k ih =>
    rw [Nat.succ_add] at hf
    obtain ⟨f,hf',rfl⟩ := hf.divide
    rw [show d+e-1 = d-1+e by omega, add_right_comm z] at hf'
    obtain ⟨s,t,g,h,hs,ht,hg,hh,rfl⟩ := ih hf' (by omega)
    exact ⟨_,_,_,_, hs.times,ht.times,hg,hh, by rw [mul_add,mul_assoc,mul_assoc]⟩
  | zero =>
    induction l generalizing e u f with
    | succ l ih =>
      obtain ⟨f,hf',rfl⟩ := hf.divide
      rw [add_sub_assoc, add_assoc] at hf'
      obtain ⟨s,t,g,h,hs,ht,hg,hh,rfl⟩ := ih (by omega) hf'
      exact ⟨_,_,_,_, hs,ht,hg.times,hh.times, by
        rw [mul_add, mul_left_comm _ s, mul_left_comm _ t]⟩
    | zero =>
      have : d = 2 := by omega
      subst d
      obtain ⟨s,t,hs,ht,c⟩ := cover_two T z
      obtain ⟨g,h,hg,hh,eq⟩ := Theta.pencil_trick hs ht c (by decide) (by omega)
        (by omega) hf.1
      exact ⟨s,t,g,h,⟨hs,by simp⟩,⟨ht,by simp⟩,⟨hg,by simp⟩,⟨hh,by simp⟩,funext eq⟩

end

private def van (E : Geo) (P : Pt) (n k : ℕ) (f : Pt → ℂ) : Prop :=
  has E.T n 0 P.up k (raiseS E 1 n f)

variable {m l : ℕ} {f g : Pt → ℂ}

private lemma van_iff :
    van E P n k f ↔ f ∈ Sects E 1 n ∧ k ≤ unaryOrder E n P f := by
  simp only [van, has, mem_Sects, one_pow, one_mul, unaryOrder]

private lemma van.mem (h : van E P n k f) : f ∈ Sects E 1 n := (van_iff.mp h).1

private lemma van.mul (hf : van E P n k f) (hg : van E P m l g) :
    van E P (n+m) (k+l) (f*g) := by
  rw [van, Nat.cast_add, raiseS_mul, ← zero_add (0 : Z)]
  exact has.mul hf hg

private lemma van.split (hf : van E P (n+m) (k+l) f) (hn : n = k+2) (hm : l+2 < m) :
    ∃ s t g h, van E P n k s ∧ van E P n k t ∧ van E P m l g ∧ van E P m l h ∧
      f = s*g + t*h := by
  have up {a b : ℕ} {s} (hs : has E.T a 0 P.up b s) :
      raiseS E 1 a (lowerS E 1 a s) = s :=
    raiseS_lowerS (by simpa using hs.1)
  have ok {a b : ℕ} {s} (hs : has E.T a 0 P.up b s) :
      van E P a b (lowerS E 1 a s) := by rwa [van, up hs]
  rw [van, Nat.cast_add, ← zero_add (0 : Z)] at hf
  obtain ⟨s,t,g,h,hs,ht,hg,hh,eq⟩ := hf.split (by omega) (by omega)
  refine ⟨_,_,_,_,ok hs,ok ht,ok hg,ok hh,raiseS_injective E 1 (n+m) ?_⟩
  rw [eq, map_add, raiseS_mul, raiseS_mul, up hs, up ht, up hg, up hh]

private structure Good (E : Geo) (P : Pt) (K : Amb) (n k : ℕ) (C : ℝ) (f : Pt → ℂ) : Prop where
  v : van E P n k f
  cov : Covariant (fun a => E.auto a) K f
  fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) : supS E n (.fin e) f ≤ 1
  arch (g : AutC) : supS E n (.inf g) f ≤ Real.exp (C * n)

private def Sp (E : Geo) (P : Pt) (K : Amb) (n k : ℕ) (C : ℝ) : Prop :=
  ∀ f, van E P n k f → f ∈ Submodule.span ℂ {g | Good E P K n k C g}

variable {K : Amb} {C : ℝ}

private lemma Sp.mono {D : ℝ} (h : Sp E P K n k C) (le : C ≤ D) : Sp E P K n k D := by
  intro f hf
  refine Submodule.span_mono ?_ (h f hf)
  intro g (hg : Good _ _ _ _ _ _ _)
  exact {hg with arch := fun a => (hg.arch a).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)))}

private lemma Good.mul (hf : Good E P K n k C f) (hg : Good E P K m l C g) :
    Good E P K (n+m) (k+l) C (f*g) where
  v := hf.v.mul hg.v
  cov := hf.cov.mul hg.cov
  fin e := (supS_mul_le _ hf.v.mem hg.v.mem).trans
    ((mul_le_of_le_one_left (supS_nonneg ..) (hf.fin e)).trans (hg.fin e))
  arch a := by
    rw [Nat.cast_add, mul_add, Real.exp_add]
    exact (supS_mul_le _ hf.v.mem hg.v.mem).trans
      (mul_le_mul (hf.arch a) (hg.arch a) (supS_nonneg ..) (Real.exp_pos _).le)

private lemma Sp.mul (h : Sp E P K n k C) (h' : Sp E P K m l C)
    (hn : n = k+2) (hm : l+2 < m) : Sp E P K (n+m) (k+l) C := by
  intro f hf
  obtain ⟨s,t,x,y,hs,ht,hx,hy,rfl⟩ := hf.split hn hm
  have hprod := Submodule.add_mem _
    (Submodule.mul_mem_mul (h s hs) (h' x hx))
    (Submodule.mul_mem_mul (h t ht) (h' y hy))
  rw [Submodule.span_mul_span] at hprod
  refine Submodule.span_mono ?_ hprod
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact Good.mul ha hb

private def un (E : Geo) (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Pt → ℂ) :=
  (Sects E 1 n).subtype.comp (unaryBasis E n).equivFun.symm.toLinearMap

private lemma van.repr [NeZero n] (h : van E P n k f) : ∃ x, un E n x = f :=
  ⟨(unaryBasis E n).equivFun ⟨f,h.mem⟩,
    congrArg Subtype.val ((unaryBasis E n).equivFun.symm_apply_apply _)⟩

private lemma van_un [NeZero n] [NumberField K] [JetMatAPI] (hP : P ∈ Defined E K)
    (p : Nat.Primes) (hk : k < n) (x : Fin n → ℂ) :
    van E P n k (un E n x) ↔
      ∀ i : Fin n, i.val < k → (jetMat E n K P p).mulVec x i = 0 := by
  rw [van_iff, (jetMat_spec hP n p).flag hk]
  dsimp only [un, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, Submodule.coe_subtype]
  rw [Module.Basis.equivFun_symm_apply]
  rw [and_iff_right (Submodule.coe_mem _), Submodule.coe_sum]
  rfl

private lemma cov_un [NeZero n] [UnaryBasisAPI] (x : Fin n → ℂ) :
    Covariant (fun a => E.auto a) K (un E n x) ↔ ∀ i, x i ∈ K :=
  covariant_iff (unaryBasis E n) (fun i g _ => UnaryBasisAPI.cov E n i g) x

private lemma fin_un [NeZero n] [UnaryBasisAPI] {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    (x : Fin n → ℂ) (h : ∀ i, ‖e (x i)‖ ≤ 1) :
    supS E n (.fin e) (un E n x) ≤ 1 := by
  have g := supS_comb_le_loss (.fin e) Finset.univ (unaryBasis E n) x
    zero_le_one (fun i _ => (mul_le_of_le_one_left (supS_nonneg ..) (h i)).trans (UnaryBasisAPI.fin E n e i))
  rw [World.loss_fin, mul_one, ← Module.Basis.equivFun_symm_apply] at g
  exact g

section

variable [NumberField K] [UnaryBasisAPI] [JetMatAPI]

private lemma sp_one (hP : P ∈ Defined E K) (hk : k < n) : ∃ C, Sp E P K n k C := by
  have : NeZero n := ⟨by omega⟩
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let J := jetMat E n K P p
  let x := J.adjugate.col
  obtain ⟨C,hC⟩ := (Set.finite_range (fun q : Fin n × Arch K => supS E n
    (liftWorld (.arch q.2)) (un E n (x q.1)))).bddAbove
  refine ⟨C / n, ?_⟩
  intro f hf
  obtain ⟨y,rfl⟩ := hf.repr
  apply (Submodule.smul_mem_iff _ (det_jetMat_ne hP n p)).mp
  have eq : J.det • y = ∑ i, J.mulVec y i • x i := by
    calc
      _ = J.adjugate.mulVec (J.mulVec y) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = _ := by
        funext j
        rw [Finset.sum_apply]
        change ∑ i, x i j * J.mulVec y i = _
        apply Finset.sum_congr rfl
        intro i _
        exact mul_comm (x i j) _
  rw [← map_smul, eq, map_sum]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [map_smul]
  rcases lt_or_ge i.val k with hi|hi
  · rw [(van_un hP p hk y).mp hf i hi, zero_smul]
    exact Submodule.zero_mem _
  have cov := (cov_un (E := E) (K := K) (x i)).mpr
    (fun j => adjugate_mem_subring K.toSubring (jetMat_mem hP n p) j i)
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_,cov,?_,?_⟩)
  · apply (van_un hP p hk _).mpr
    intro j hj
    change (J * J.adjugate) j i = 0
    rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne
      (ne_of_lt (show j < i from hj.trans_le hi)), smul_zero]
  · intro q e
    exact fin_un e _ (fun j => adjugate_mem_subring
      ((cpInt q).toSubring.comap e.toRingHom) (jetMat_fin hP n p e) j i)
  · intro g
    rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne n), ← (over_supS cov n).lift_place (.inf g)]
    exact le_trans (hC ⟨(i,_),rfl⟩) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

-- Bounded-degree products span. Peel off degree j+2 with j assigned zeros,
-- j taken as large as possible in [0,R] to preserve the slope bound.
private lemma sp (hP : P ∈ Defined E K) (R : ℕ) :
    ∃ C, ∀ n k, k < n → 2*k ≤ R*(n-k) → Sp E P K n k C := by
  choose! c hc using fun n k h => sp_one hP (k := k) (n := n) h
  obtain ⟨C,hC⟩ := (((Set.finite_Iic (2*R+4)).prod
    (Set.finite_Iic (2*R+4))).image (Function.uncurry c)).bddAbove
  have base {n k} (h : k < n) (hn : n ≤ 2*R+4) : Sp E P K n k C :=
    (hc n k h).mono (hC ⟨(n,k),⟨hn,h.le.trans hn⟩,rfl⟩)
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk hr
    by_cases h : n-k ≤ 4
    · have := Nat.mul_le_mul_left R h
      exact base hk (by omega)
    let j := min k R
    let m := n - (j+2)
    have step : 2*(k-j) ≤ R*(m-(k-j)) := by
      rcases le_total k R with le|ge
      · simp [j,le]
      rw [show n-k = m-(k-j)+2 by omega, Nat.mul_add] at hr
      omega
    have a := ih m (by omega) (k-j) (by omega) step
    have b : Sp E P K (j+2) j C := base (by omega) (by omega)
    have := b.mul a rfl (by omega)
    rwa [show j+2+m = n by omega, show j+(k-j) = k by omega] at this

end

-- As in ShaFiniteness.Green.Clear.
private lemma clearBad (E : Geo) (D : ℝ) :
    ∃ a : ℕ, 0 < a ∧ ∀ p : Nat.Primes, ¬ E.Good p → ∀ e : ℂ ≃+* Cp p,
      ‖e (a : ℂ)‖ * Real.exp D ≤ 1 := by
  have h : {p | ¬ E.Good p}.Finite := cofinite_good E
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp D) (show (1:ℝ) < 2 by norm_num)
  let a := ∏ p ∈ h.toFinset, p.val ^ n
  refine ⟨a, Finset.prod_pos (fun p _ => pow_pos p.prop.pos _), fun p hp e => ?_⟩
  obtain ⟨b,hb⟩ : p.val^n ∣ a := Finset.dvd_prod_of_mem _ (h.mem_toFinset.mpr hp)
  have ep : ‖e ↑p.val‖ = (p.val : ℝ)⁻¹ := World.v_p e
  have pos : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  rw [hb, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, norm_mul, norm_pow, ep,
    map_natCast, inv_pow, mul_assoc, inv_mul_le_iff₀ (pow_pos pos _), mul_one]
  exact (mul_le_of_le_one_left (Real.exp_pos D).le
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans (hn.le.trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p.prop.two_le) _))

private lemma ker_un [NeZero n] [NumberField K] [JetMatAPI]
    (hP : P ∈ Defined E K) (p : Nat.Primes) (hk : k < n) (x : Fin n → ℂ) :
    x ∈ LinearMap.ker (jetRows E n K P p hk.le).mulVecLin ↔ van E P n k (un E n x) := by
  rw [LinearMap.mem_ker, van_un hP p hk]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i =>
    h (Fin.castLE hk.le i) i.isLt⟩

/-- Arithmetic size control for individual entries. -/
public structure Small (K : Amb) (S : ℝ) (x : ℂ) : Prop where
  mem : x ∈ K
  fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) : ‖e x‖ ≤ 1
  arch (g : AutC) : ‖g x‖ ≤ S

private lemma small [UnaryBasisAPI] (E : Geo) (P : Pt) (K : Amb) (C : ℝ) :
    ∃ S, ∀ n k [NeZero n] (x : Fin n → ℂ), Good E P K n k C (un E n x) →
      ∃ a : ℂ, a ≠ 0 ∧ ∀ i, Small K (Real.exp (S * n)) (a * x i) := by
  obtain ⟨D,hD⟩ := (UnaryBasisAPI.err_lim E).bddAbove_range
  obtain ⟨a,ha,hclear⟩ := clearBad E D
  refine ⟨Real.log a + (D+C), fun n k _ x hx =>
    ⟨(a : ℂ)^n, pow_ne_zero _ (by exact_mod_cast ha.ne'), fun i => ?_⟩⟩
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
  have he := Real.exp_le_exp.mpr ((div_le_iff₀ pos).mp (hD ⟨n,rfl⟩))
  let f := (unaryBasis E n).equivFun.symm x
  have eq : (unaryBasis E n).repr f i = x i := congrFun
    ((unaryBasis E n).equivFun.apply_symm_apply x) i
  have b (w : World) := Eq.mp (congrArg (fun z => w.v z ≤ Real.exp _ * supS E n w f) eq)
    (UnaryBasisAPI.coord E n w f i)
  constructor
  · exact K.mul_mem (K.pow_mem (K.natCast_mem a) n) ((cov_un x).mp hx.cov i)
  · intro p e
    rw [map_mul, norm_mul, map_pow, norm_pow]
    by_cases good : E.Good p
    · rw [map_natCast, ← eq]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _))).trans ((UnaryBasisAPI.good E n good e f i).trans (hx.fin e))
    apply le_trans (mul_le_mul_of_nonneg_left ((b (.fin e)).trans
      (mul_le_mul he (hx.fin e) (supS_nonneg ..) (Real.exp_pos _).le)) (by positivity))
    rw [mul_one, mul_comm D, Real.exp_nat_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (hclear p good e)
  · intro g
    rw [map_mul, norm_mul, map_pow, norm_pow, map_natCast, Complex.norm_natCast,
      add_mul, add_mul, Real.exp_add, Real.exp_add, Real.exp_mul, Real.exp_log (by positivity),
      Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left ((b (.inf g)).trans
      (mul_le_mul he (hx.arch g) (supS_nonneg ..) (Real.exp_pos _).le)) (by positivity)

/-- Small spanning columns, uniformly for kernels of proper prefixes. -/
public theorem columns [UnaryBasisAPI] [JetMatAPI] [NumberField K]
    (hP : P ∈ Defined E K) (R : ℕ) :
    ∃ S, ∀ (n k : ℕ) (hk : k < n) (p : Nat.Primes), 2*k ≤ R*(n-k) →
      let D := LinearMap.ker (jetRows E n K P p hk.le).mulVecLin
      ∃ b : Module.Basis (Fin (Module.finrank ℂ D)) ℂ D,
        ∀ i j, Small K (Real.exp (S * n)) ((b i).val j) := by
  obtain ⟨C,hC⟩ := sp hP R
  obtain ⟨S,hS⟩ := small E P K C
  refine ⟨S, fun n k hk p h => ?_⟩
  intro D
  have : NeZero n := ⟨by omega⟩
  let T := {x | x ∈ D ∧ ∀ j, Small K (Real.exp (S * n)) (x j)}
  have span : Submodule.span ℂ T = D := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) ?_
    have inj : Function.Injective (un E n) := Subtype.val_injective.comp
      (unaryBasis E n).equivFun.symm.injective
    intro y hy
    suffices un E n y ∈ (Submodule.span ℂ T).map (un E n) from by
      obtain ⟨_,hz,eq⟩ := this
      exact inj eq ▸ hz
    refine Submodule.span_le.mpr ?_ (hC n k hk h _ ((ker_un hP p hk y).mp hy))
    intro f (hf : Good _ _ _ _ _ _ _)
    obtain ⟨x,rfl⟩ := hf.v.repr
    obtain ⟨a,ha,hx⟩ := hS n k x hf
    exact ⟨x,(Submodule.smul_mem_iff _ ha).mp
      (Submodule.subset_span ⟨D.smul_mem _ ((ker_un hP p hk x).mpr hf.v),hx⟩),rfl⟩
  obtain ⟨b,hb⟩ := subspace_basis_subset D span
  exact ⟨b, fun i => (hb i).2⟩

end OAI.NumberTheory.BSD.C04.Additivity.Pencil

/-!
## Adelic splitting

For an integral matrix of full row rank with small integral vectors
spanning its kernel, we can find a projector onto its row space
(or directly a splitting of a large radix multiple), with integral
entries of controlled size. Use a maximum minor at each world, then
glue by adelic approximation in the space of possible differences.

Applied to a prefix of a jet matrix, this gives a bounded-price
splitting of any sufficiently long radix step.
-/

namespace OAI.NumberTheory.BSD.C04.Additivity.Pencil

open RankCircuits RankCircuits.EC ShaFiniteness AG Filter Matrix

variable {K : Amb} {ι κ μ : Type}

private def In (K : Amb) (A : Matrix ι κ ℂ) : Prop := ∀ i j, A i j ∈ K

private lemma In.mul [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ}
    (hA : In K A) (hB : In K B) : In K (A * B) :=
  fun _ _ => K.sum_mem (fun _ _ => K.mul_mem (hA _ _) (hB _ _))

private lemma In.add {A B : Matrix ι κ ℂ}
    (hA : In K A) (hB : In K B) : In K (A + B) :=
  fun _ _ => K.add_mem (hA _ _) (hB _ _)

private lemma In.smul {A : Matrix ι κ ℂ} {c : ℂ}
    (hA : In K A) (hc : c ∈ K) : In K (c • A) :=
  fun _ _ => K.mul_mem hc (hA _ _)

/-- Patching lemma for the target inequality. -/
private lemma patch [NumberField K] [Fintype ι] {t : ℂ} (ht : t ∈ K)
    (M : Matrix μ κ ℂ → Matrix ι ι ℂ)
    (hM : ∀ C, In K C → In K (M C))
    (S : Matrix ι ι ℂ) (hs : In K S) (he : M 0 = t • S)
    (hex : ∀ w : World, ∃ C, In K C ∧ ∀ i j, w.v (M C i j) ≤ w.v t) :
    ∃ C : Matrix μ κ ℂ, In K C ∧ ∀ w : World, ∃ B,
      (∀ i j, w.v (M B i j) ≤ w.v t) ∧
      (∀ i j, w.v ((C - B) i j) ≤ w.loss (Real.exp (adelicCost K))) := by
  classical
  let P (r : AbsoluteValue K ℝ) (C) := ∃ h : In K C, ∀ i j,
    r ⟨M C i j, hM C h i j⟩ ≤ r ⟨t,ht⟩
  have pw (w : World) (C) : P (place K w).abs C ↔
      In K C ∧ ∀ i j, w.v (M C i j) ≤ w.v t := by
    simp [P, place_abs]
  let Y (r : AbsoluteValue K ℝ) := if P r 0 then 0 else Classical.epsilon (P r)
  have hy (v : Place K) : P v.abs (Y v.abs) := by
    dsimp only [Y]
    split
    · assumption
    · obtain ⟨w,rfl⟩ := place_surjective K v
      exact Classical.epsilon_spec ((hex w).imp fun _ => (pw w _).mpr)
  have hevent : ∀ᶠ v : Place K in cofinite, Y v.abs = 0 := by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
      cofinite_abs_le_one (⟨S i j, hs i j⟩ : K)] with v hv
    obtain ⟨w,rfl⟩ := place_surjective K v
    apply ite_eq_left
    rw [pw, he]
    refine ⟨fun _ _ => K.zero_mem, fun i j => ?_⟩
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]
    specialize hv i j
    rw [place_abs] at hv
    exact mul_le_of_le_one_right (w.v.nonneg _) hv
  let b (i j) (v : Place K) : K := ⟨Y v.abs i j, (hy v).choose i j⟩
  choose x _ hx using fun i j =>
    AdFrame.approx (Divisor.arch (adelicCost K)) (by simp) (b i j)
      (hevent.mono fun _ h => Subtype.ext (congrFun₂ h i j))
      (fun h => Subtype.ext (congrFun₂ (congrArg Y h) i j))
  refine ⟨of (fun i j => x i j), fun i j => (x i j).property, fun w =>
    ⟨_, ((pw w _).mp (hy _)).2, fun i j => ?_⟩⟩
  have hi := hx i j (place K w)
  rw [place_abs] at hi
  refine hi.trans ?_
  cases w <;> simp [place]

private lemma pivot [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℂ) (hA : In K A) {X : Matrix ι κ ℂ} (inv : A * X = 1) (w : World) :
    ∃ Y : Matrix ι κ ℂ, In K Y ∧ A * Y = 1 ∧ ∀ i j, w.v ((Y * A) i j) ≤ 1 := by
  classical
  let b := Pi.basisFun ℂ κ
  obtain ⟨c,hc,h⟩ := basis_subset_bounded b w.v (Set.range A.col) (Set.finite_range _)
    (by
      rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
      exact fun y => ⟨X *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, inv, one_mulVec]⟩)
  choose f hf using hc
  have inj : Function.Injective f := fun i j eq =>
    c.injective (by rw [← hf, ← hf, eq])
  let D : Matrix ι κ ℂ := of (fun i j => if i = f j then 1 else 0)
  have hD : In K D := by
    intro i j
    simp only [D,of_apply]
    split
    · exact K.one_mem
    · exact K.zero_mem
  have eq : A * D = b.toMatrix c := by
    ext i j
    rw [mul_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, ← hf]
    simp [D]
  have unit : (A * D) * c.toMatrix b = 1 := by
    rw [eq, b.toMatrix_mul_toMatrix_flip]
  refine ⟨D * c.toMatrix b, hD.mul ?_, by rw [← Matrix.mul_assoc, unit], fun i j => ?_⟩
  · rw [← Matrix.inv_eq_right_inv unit]
    exact nonsing_inv_mem K (hA.mul hD)
  have e := c.toMatrix_mul_toMatrix b A.col
  rw [show b.toMatrix A.col = A by ext; rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]; rfl] at e
  rw [Matrix.mul_assoc, e, mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨l,rfl⟩ := hi
    simpa [D,inj.eq_iff,Module.Basis.toMatrix_apply] using h _ ⟨j,rfl⟩ l
  · have hne : ∀ l, i ≠ f l := fun l e => hi ⟨l,e.symm⟩
    simp [D,hne]

private def BasisMat {V : Submodule ℂ (ι → ℂ)} (b : Module.Basis μ ℂ V) : Matrix ι μ ℂ :=
  of (fun i j => (b j).val i)

private lemma factor [Fintype μ] {V : Submodule ℂ (ι → ℂ)}
    (b : Module.Basis μ ℂ V) (hb : In K (BasisMat b))
    {M : Matrix ι κ ℂ} (hM : In K M) (hc : ∀ j, M.col j ∈ V) :
    ∃ C, In K C ∧ BasisMat b * C = M := by
  let x j := b.equivFun ⟨_,hc j⟩
  refine ⟨of (fun i j => x j i), fun i j => ?_, ?_⟩
  · have cov k : Covariant (fun _ ↦ id) K (b k) :=
      fun _ h l => (h _ (hb l k)).symm
    refine (covariant_iff b cov (x j)).mp ?_ i
    rw [show b.equivFun.symm (x j) = ⟨_,hc j⟩ from b.equivFun.symm_apply_apply _]
    exact fun _ h l => (h _ (hM l j)).symm
  · ext i j
    have e := basis_eval b (b.equivFun ⟨_,hc j⟩) i
    rw [b.equivFun.symm_apply_apply] at e
    rw [mul_apply]
    exact (Finset.sum_congr rfl (fun _ _ => mul_comm ..)).trans e.symm

private def Bound (w : World) (S : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  ∀ i j, w.v (A i j) ≤ w.loss S

private lemma bound_of {S : ℝ} {A : Matrix ι κ ℂ}
    (h : ∀ i j, Small K S (A i j)) (w : World) : Bound w S A := by
  intro i j
  cases w with
  | fin e => exact (h i j).fin e
  | inf g => exact (h i j).arch g

private lemma loss_nn (w : World) {s : ℝ} (h : 0 ≤ s) : 0 ≤ w.loss s := by cases w <;> simp [h]

private lemma Bound.mul {w : World} [Fintype κ] {S S' : ℝ}
    {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ}
    (h : Bound w S A) (h' : Bound w S' B) (hs : 0 ≤ S) (hs' : 0 ≤ S') :
    Bound w (Fintype.card κ * (S * S')) (A * B) := by
  intro i j
  rw [mul_apply]
  refine (w.v_sum _ _ (mul_nonneg (loss_nn w hs) (loss_nn w hs')) (fun k _ => ?_)).trans ?_
  · rw [map_mul]
    exact mul_le_mul (h i k) (h' k j) (w.v.nonneg _) (loss_nn w hs)
  · cases w <;> simp

private lemma plus {w : World} (t : ℕ) {S : ℝ} {x y : ℂ}
    (h : w.v x ≤ w.v (t : ℂ)) (e : w.v (y - x) ≤ w.loss S) :
    w.v y ≤ w.loss (t + S) := by
  rw [← add_sub_cancel x y]
  cases w with
  | fin a =>
    have lo : (World.fin a).v (t : ℂ) ≤ 1 := by
      rw [World.v_fin, map_natCast]
      exact IsUltrametricDist.norm_natCast_le_one _ _
    exact (Mist.Ultra.na _ _).trans (max_le (h.trans lo) e)
  | inf g =>
    rw [World.inf_nat] at h
    exact ((World.inf g).v.add_le _ _).trans (add_le_add h e)

private theorem split [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [NumberField K]
    {S T : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ T)
    {A : Matrix κ ι ℂ} (ha : ∀ i j, Small K S (A i j))
    (b : Module.Basis μ ℂ (LinearMap.ker A.mulVecLin))
    (hb : ∀ j i, Small K T ((b j).val i))
    {X : Matrix ι κ ℂ} (hX : In K X) (inv : A * X = 1) (t : ℕ) :
    ∃ Z : Matrix ι κ ℂ, A * Z = (t : ℂ) • (1 : Matrix κ κ ℂ) ∧
      ∀ i j, Small K
        (t + Fintype.card κ * ((Fintype.card μ * (T * Real.exp (adelicCost K))) * S)) ((Z * A) i j) := by
  let B := BasisMat b
  have hA : In K A := fun i j => (ha i j).mem
  have hB : In K B := fun i j => (hb j i).mem
  have ker : A * B = 0 := by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (b j).property) i
  let Z (C : Matrix μ κ ℂ) := (t : ℂ) • X + B * C
  let M C := Z C * A
  have hM C (hc : In K C) : In K (M C) :=
    ((hX.smul (K.natCast_mem t)).add (hB.mul hc)).mul hA
  obtain ⟨C,hc,approx⟩ := patch (K.natCast_mem t) M hM _ (hX.mul hA) (by simp [M,Z]) (by
    intro w
    obtain ⟨Y,hY,inv',bd⟩ := pivot A hA inv w
    have m : In K (Y-X) := fun i j => K.sub_mem (hY i j) (hX i j)
    obtain ⟨D,hD,eq⟩ := factor b hB m (by
      intro j
      have : A * (Y-X) = 0 := by rw [Matrix.mul_sub, inv', inv, sub_self]
      exact LinearMap.mem_ker.mpr (funext (fun i => congrFun₂ this i j)))
    refine ⟨_, hD.smul (K.natCast_mem t), fun i j => ?_⟩
    dsimp only [M,Z,B]
    rw [Matrix.mul_smul, eq, ← smul_add, add_sub_cancel, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_of_le_one_right (w.v.nonneg _) (bd i j))
  refine ⟨Z C, ?_, ?_⟩
  · dsimp only [Z]
    rw [Matrix.mul_add, Matrix.mul_smul, inv, ← Matrix.mul_assoc, ker, Matrix.zero_mul, add_zero]
  intro i j
  have est (w : World) : w.v (M C i j) ≤ w.loss
      (t + Fintype.card κ * ((Fintype.card μ * (T * Real.exp (adelicCost K))) * S)) := by
    obtain ⟨C',lo,err⟩ := approx w
    apply plus t (lo i j)
    rw [← Matrix.sub_apply, show M C - M C' = B * (C - C') * A by
      rw [Matrix.mul_sub]; dsimp only [M,Z]; rw [← Matrix.sub_mul, add_sub_add_left_eq_sub]]
    have bw : Bound w T B := bound_of (fun a k => hb k a) w
    exact ((bw.mul err ht (Real.exp_pos _).le).mul (bound_of ha w) (by positivity) hs) i j
  exact ⟨hM C hc i j, fun e => est (.fin e), fun g => est (.inf g)⟩

variable [NumberField K] [JetMatAPI] {E : Geo} {P : Pt}

private lemma rowSmall (hP : P ∈ Defined E K) (p : Nat.Primes) :
    ∃ S : ℝ, ∀ (n : ℕ) [NeZero n] i j, Small K (Real.exp (S * n)) (jetMat E n K P p i j) := by
  obtain ⟨D,hD⟩ := (jetErr_lim E K p).bddAbove_range
  refine ⟨height E P + jetCost E * Real.exp 1 + D, fun n _ i j =>
    ⟨jetMat_mem hP n p i j, fun e => jetMat_fin hP n p e i j, fun g => ?_⟩⟩
  refine ((jetMat_spec hP n p).arch g i j).trans (Real.exp_le_exp.mpr ?_)
  rw [add_mul, add_mul, mul_assoc, mul_comm (height E P), mul_assoc]
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (jetCost_nonneg E)))
    ((div_le_iff₀ (by exact_mod_cast Nat.pos_of_neZero n)).mp (hD ⟨n,rfl⟩))
  rcases (Nat.cast_nonneg (α := ℝ) i.val).eq_or_lt with hz|hp
  · rw [← hz, zero_mul]
    positivity
  · rw [← le_div_iff₀' hp]
    exact Real.log_le_self (by positivity)

public theorem projector [UnaryBasisAPI] (hP : P ∈ Defined E K) (p : Nat.Primes) (R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ) (hk : k < n), 2*k ≤ R*(n-k) → ∀ t : ℕ,
      let A := jetRows E n K P p hk.le
      ∃ Z : Matrix (Fin n) (Fin k) ℂ, A * Z = (t : ℂ) • (1 : Matrix _ _ ℂ) ∧
        ∀ i j, Small K (t + Real.exp (C * n)) ((Z * A) i j) := by
  obtain ⟨S,hS⟩ := rowSmall hP p
  obtain ⟨T,hT⟩ := columns hP R
  let c := 1 + ((1 + (T + |adelicCost K|)) + S)
  refine ⟨max c 0, le_max_right .., fun n k hk h t => ?_⟩
  intro A
  have : NeZero n := ⟨by omega⟩
  have ha : ∀ i j, Small K (Real.exp (S * n)) (A i j) :=
    fun i j => hS n (Fin.castLE hk.le i) j
  let D := LinearMap.ker A.mulVecLin
  obtain ⟨b,hb⟩ := hT n k hk p h
  obtain ⟨Z,hZ,bd⟩ := split (Real.exp_pos _).le (Real.exp_pos _).le ha b hb
    (jetCols_mem hP n p hk.le) (jetRows_mul_jetCols hP n p hk.le) t
  refine ⟨Z,hZ, fun i j => {bd i j with
    arch := fun g => ((bd i j).arch g).trans (add_le_add le_rfl ?_)} ⟩
  apply le_trans _ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg n)))
  have hd : Module.finrank ℂ D ≤ n := by simpa using D.finrank_le
  have hn : (n : ℝ) ≤ Real.exp n :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  simp only [Fintype.card_fin,c,add_mul,one_mul,Real.exp_add]
  gcongr
  · exact (Nat.cast_le.mpr hk.le).trans hn
  · exact (Nat.cast_le.mpr hd).trans hn
  · exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
      (by exact_mod_cast Nat.pos_of_neZero n))

end OAI.NumberTheory.BSD.C04.Additivity.Pencil
