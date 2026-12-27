module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce.Annulus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Honda.Taylor

/-!
# Algebraic dependence from meromorphic functions with a self-match

Two meromorphic functions in the unit disk with integral Taylor coefficients.
Suppose near some interior point they can both be recovered by their values
near zero, by substitution. If we can arrange a sufficiently strong
contraction of radius for this substitution, they are algebraically dependent.

Use the preceding leading coefficient estimate and pigeonhole on jets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce
open Filter Metric Set
open scoped Topology
variable {f g : ℂ → ℂ} {k : ℕ} {b : ℂ}

open Honda PowerSeries

structure Whole (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  mer : MeromorphicOn f (ball 0 1)
  swarm : jet f ∈ swarm ints

variable {n : ℕ}

lemma analytic_eval (p : Grid n) {z} (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => eval p (f w) (g w)) z := by
  unfold eval
  fun_prop

lemma whole_eval (hf : Whole f) (hg : Whole g) (p : Grid n) :
    Whole (fun z => eval p (f z) (g z)) where
  analytic := analytic_eval p hf.analytic hg.analytic
  mer z hz := by
    have := hf.mer z hz
    have := hg.mer z hz
    unfold eval
    fun_prop
  swarm := by
    unfold eval
    have := hf.analytic
    have := hg.analytic
    rw [jet_sum _ _ (fun i => by fun_prop)]
    refine sum_mem fun i _ => ?_
    rw [jet_mul analyticAt_const (by fun_prop), jet_const,
      jet_mul (by fun_prop) (by fun_prop), jet_pow hf.analytic, jet_pow hg.analytic]
    exact mul_mem (C_swarm (mem_ints.mpr ⟨_,rfl⟩))
      (mul_mem (pow_mem hf.swarm _) (pow_mem hg.swarm _))

lemma Lead.coeff_eq (h : Lead f k b) : coeff k (jet f) = b := by
  obtain ⟨u,hu,h0,e⟩ := h
  rw [jet_congr e, jet_mul (by fun_prop) hu, jet_pow (f:=fun z => z) analyticAt_id, jet_id,
    coeff_X_pow_mul']
  simp [h0]

lemma has_lead (ha : AnalyticAt ℂ f 0) (h : ¬ ∀ᶠ z in 𝓝 0, f z = 0) :
    ∃ k b, Lead f k b ∧ b ≠ 0 := by
  obtain ⟨k,u,hu,hne,e⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  exact ⟨k,u 0, ⟨u,hu,rfl, by simpa [EventuallyEq] using e⟩, hne⟩

private lemma collision (r s n : ℕ) (hn : r*s < n)
    (code : Grid n → ℕ → ℤ) (hsub : ∀ p q, code (p-q) = code p - code q) :
    ∃ p : Grid n, p ≠ 0 ∧ (∀ i, |p i| ≤ 2^n) ∧ ∀ k < r*n, 2^(s*n) ∣ code p k := by
  let expand (a : Fin n × Fin n → Fin (2^n)) : Grid n := fun i => (a i).val
  let mod (a : Fin n × Fin n → Fin (2^n)) (k : Fin (r*n)) : ZMod (2^(s*n)) :=
    code (expand a) k
  have h : ¬ Function.Injective mod := by
    intro hi
    have h := Fintype.card_le_of_injective mod hi
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
      ←pow_mul] at h
    refine (not_lt_of_ge h) (pow_lt_pow_right₀ (by decide) ?_)
    rw [show s*n*(r*n) = r*s*(n*n) by ring]
    exact Nat.mul_lt_mul_of_pos_right hn (Nat.mul_pos (by omega) (by omega))
  obtain ⟨a,b,he,ne⟩ := Function.not_injective_iff.mp h
  refine ⟨expand a - expand b, ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    exact fun e => ne (funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun e i)))
  · intro i
    have ha : ((a i).val:ℤ) < 2^n := by exact_mod_cast (a i).isLt
    have hb : ((b i).val:ℤ) < 2^n := by exact_mod_cast (b i).isLt
    simp only [expand,Pi.sub_apply]
    exact abs_le.mpr ⟨by omega, by omega⟩
  · intro k hk
    rw [hsub, Pi.sub_apply]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (code (expand a) k - code (expand b) k)
      (2^(s*n))).mp (by rw [Int.cast_sub, sub_eq_zero]; exact congrFun he ⟨k,hk⟩)
    simpa using hd

lemma eval_sub (p q : Grid n) (x y : ℂ) :
    eval (p-q) x y = eval p x y - eval q x y := by
  simp [eval,sub_mul,Finset.sum_sub_distrib]

theorem Match.depend (hm : Match f g) (hf : Whole f) (hg : Whole g) :
    ∃ n, ∃ p : Grid n, p ≠ 0 ∧ ∀ᶠ z in 𝓝 0, eval p (f z) (g z) = 0 := by
  obtain ⟨L,hL,d,hd,c,hc,h⟩ := hm.bound hf.analytic hg.analytic hf.mer hg.mer
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt c hd
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt c one_lt_two
  obtain ⟨n,hn⟩ := exists_gt (r*s)
  have hn0 : n ≠ 0 := by omega
  choose code he using fun p : Grid n => fun k =>
    mem_ints.mp (mem_swarm.mp (whole_eval hf hg p).swarm k)
  have sub (p q) : code (p-q) = code p - code q := by
    funext k
    apply_fun (Int.cast : ℤ → ℂ)
    · rw [Pi.sub_apply, Int.cast_sub, he, he, he]
      simp only [eval_sub]
      rw [jet_sub (whole_eval hf hg p).analytic (whole_eval hf hg q).analytic, map_sub]
    · exact Int.cast_injective
  obtain ⟨p,hp,size,dvd⟩ := collision _ _ n hn code sub
  refine ⟨_,p,hp,?_⟩
  by_contra hne
  obtain ⟨k,b,hb,bne⟩ := has_lead (whole_eval hf hg p).analytic hne
  have eq := (he p k).trans hb.coeff_eq
  have low (x : ℤ) (hx : x ∣ code p k) : (x : ℝ) ≤ ‖b‖ := by
    have ne : code p k ≠ 0 := by simpa [←eq] using bne
    rw [←eq,Complex.norm_intCast]
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr ne) (by simpa using hx)
  have b1 : 1 ≤ ‖b‖ := by simpa using low 1 (one_dvd _)
  have hbound := h n p size k b hb
  have dk := one_le_pow₀ (n:=k) hd.le
  have klt : k < r*n := by
    apply (pow_lt_pow_iff_right₀ hd).mp
    calc
      _ ≤ c^n := (le_mul_of_one_le_left (zero_le_one.trans dk)
        (one_le_pow₀ b1)).trans hbound
      _ < _ := by rw [pow_mul]; exact pow_lt_pow_left₀ hr (zero_le_one.trans hc) hn0
  refine hbound.not_gt ?_
  calc
    _ < (2^s)^n := pow_lt_pow_left₀ hs (zero_le_one.trans hc) hn0
    _ ≤ ‖b‖ := by simpa [pow_mul] using low _ (dvd k klt)
    _ ≤ ‖b‖^L := le_self_pow₀ b1 hL.ne'
    _ ≤ _ := le_mul_of_one_le_right (by positivity) dk

lemma continue_zero (hf : MeromorphicOn f (ball 0 1)) (hz : ∀ᶠ z in 𝓝 0, f z = 0) :
    ∀ᶠ z in codiscreteWithin (ball 0 1), f z = 0 := by
  have h0 : meromorphicOrderAt f 0 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hz.filter_mono nhdsWithin_le_nhds)
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun x hx => ?_
  have h : meromorphicOrderAt f x = ⊤ := by
    by_contra hn
    exact hf.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
      hx (mem_ball_self one_pos) hn h0
  exact mem_of_superset (meromorphicOrderAt_eq_top_iff.mp h) subset_union_left

lemma continue_ne (hf : MeromorphicOn f (ball 0 1)) (hz : ¬ ∀ᶠ z in 𝓝[≠] 0, f z = 0) :
    ∀ᶠ z in codiscreteWithin (ball 0 1), f z ≠ 0 := by
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr fun x hx => ?_
  have h := hf.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
    (mem_ball_self one_pos) hx (meromorphicOrderAt_eq_top_iff.not.mpr hz)
  exact mem_of_superset
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x hx)).mp h) subset_union_left

private lemma few {u : Fin n → ℂ} (i) (hi : u i ≠ 0) :
    Set.Finite {x : ℂ | ∑ j, u j * x^j.val = 0} := by
  let p := ∑ j, Polynomial.monomial j.val (u j)
  have hc : p.coeff i.val = u i := by
    simp [p, Polynomial.coeff_monomial, Fin.val_inj]
  have hp : p ≠ 0 := fun h => hi (hc.symm.trans (by simp [h]))
  simpa [Polynomial.IsRoot, p, Polynomial.eval_finsetSum] using
    _root_.Polynomial.finite_setOfPred_isRoot hp

private lemma finite_fibers {p : Grid n} (hp : p ≠ 0) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ x ∉ S, Set.Finite {y : ℂ | eval p x y = 0} := by
  obtain ⟨⟨i,j⟩,hne⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hn
    exact hp (funext hn)
  let c (x : ℂ) (k : Fin n) := ∑ l, p (l,k) * x^l.val
  refine ⟨{x | c x j = 0}, few i (by simpa), fun x hx => ?_⟩
  have e (y) : eval p x y = ∑ k, c x k * y^k.val := by
    simp [eval,c,Fintype.sum_prod_type_right,Finset.sum_mul,mul_assoc]
  simp_rw [e]
  exact few j hx

/-- A meromorphic second coordinate takes values in a *finite* fiber
depending on the first, generically. -/
theorem Match.fibers (hm : Match f g) (hf : Whole f) (hg : Whole g)
    (hn : ∀ a : ℂ, ¬ ∀ᶠ z in 𝓝[≠] 0, f z = a) :
    ∃ F : ℂ → Set ℂ, (∀ x, (F x).Finite) ∧
      ∀ᶠ z in codiscreteWithin (ball 0 1), g z ∈ F (f z) := by
  classical
  obtain ⟨n,p,hp,e⟩ := hm.depend hf hg
  obtain ⟨S,hS,h⟩ := finite_fibers hp
  have avoid : ∀ᶠ z in codiscreteWithin (ball 0 1), ∀ x ∈ S, f z ≠ x := by
    refine (eventually_all_finite hS).mpr fun x _ => ?_
    have m : MeromorphicOn (fun z => f z - x) (ball 0 1) :=
      hf.mer.sub (fun _ _ => .const ..)
    simpa [sub_eq_zero] using continue_ne m (by simpa only [sub_eq_zero] using hn x)
  refine ⟨fun x => if x ∈ S then ∅ else {y | eval p x y = 0}, ?_, ?_⟩
  · intro x; dsimp only; split
    · exact finite_empty
    · exact h _ ‹_›
  · filter_upwards [avoid, continue_zero (whole_eval hf hg p).mer e] with z hz ez
    rw [_root_.ite_eq_right (fun hmem => hz _ hmem rfl)]
    exact ez

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bounce
