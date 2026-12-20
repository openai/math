module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.NSA.Analytic
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

namespace FProb
open Finset Real

variable {I J : Type*}

private theorem exists_good (P : FProb J) {f : J → ℝ} {a : ℝ}
    (hf : P.eval f ≤ a) : ∃ j ∈ P.supp, f j ≤ a := by
  by_contra! h
  obtain ⟨j,hj⟩ := P.supp_nonempty
  exact (P.mono_on_strict (f:=fun _ => a) (fun j m => (h j m).le)
    ⟨j,hj,h j hj⟩).not_ge (by simpa)

private theorem greedy [Fintype I] (P : FProb J) (g : I → J → ℝ)
    (mgf : ∀ i, P.eval (fun j => exp (g i j)) ≤ 1) (n : ℕ) :
    ∃ x : Fin n → J, (∀ k, x k ∈ P.supp) ∧
      ∑ i, exp (∑ k, g i (x k)) ≤ Nat.card I := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, by simp [Nat.card_eq_fintype_card]⟩
  | succ n ih =>
    obtain ⟨x,m,h⟩ := ih
    let e i := exp (∑ k, g i (x k))
    have next : P.eval (fun j => ∑ i, e i * exp (g i j)) ≤ Nat.card I := by
      rw [FMeasure.eval_sum]
      refine le_trans (sum_le_sum fun i _ => ?_) h
      rw [FMeasure.eval_mul]
      exact mul_le_of_le_one_right (exp_pos _).le (mgf i)
    obtain ⟨j,mj,t⟩ := P.exists_good next
    exact ⟨Fin.snoc x j, fun k => by cases k using Fin.lastCases <;> simp [m,mj],
      by simpa [e,Fin.sum_univ_castSucc,exp_add] using t⟩

private theorem shift (P : FProb J) (f : J → ℝ) (z : P.eval f = 0)
    {b : ℝ} (hb : 10 ≤ b) (u : ∀ j ∈ P.supp, |f j| ≤ 2*b) :
    P.eval (fun j => exp ((b^5)⁻¹ * (f j - 1/(2*b)))) ≤ 1 := by
  have bp : 0 < b := by linarith
  have next j (m : j ∈ P.supp) :
      exp ((b^5)⁻¹ * (f j - 1/(2*b))) ≤ 1 + (b^5)⁻¹ * f j := by
    have sm : |(b^5)⁻¹ * (f j - 1/(2*b))| ≤ 3/b^4 := by
      rw [abs_le]
      constructor <;> field_simp <;> cash [u j m]
    have a := (abs_le.mp (abs_exp_sub_one_sub_id_le (sm.trans (by
      field_simp
      exact (by linarith : 3 ≤ b).trans (le_self_pow₀ (by linarith) (by decide)))))).2
    have c := a.trans (sq_le_sq.mpr (sm.trans (le_abs_self _)))
    have e := c.trans (show (3/b^4)^2 ≤ (b^5)⁻¹ * (1/(2*b)) by field_simp; cash)
    linarith only [e]
  exact (P.mono_on next).trans (by rw [FMeasure.eval_add,eval_const,FMeasure.eval_mul,z]; simp)

/-- Empirical approximation via the exponential potential. -/
theorem empirical [Finite I] (P : FProb J) (f : I → J → ℝ)
    {b : ℝ} (hb : 10 ≤ b) (u : ∀ i j, j ∈ P.supp → |f i j| ≤ b)
    (hc : log (Nat.card I) ≤ b) {n : ℕ} (hn : b^8 ≤ n) :
    ∃ x : Fin n → J, (∀ k, x k ∈ P.supp) ∧
      ∀ i, |(∑ k, f i (x k)) / n - P.eval (f i)| ≤ 1/b := by
  let := Fintype.ofFinite I
  have bp : 0 < b := by linarith
  have np : 0 < (n:ℝ) := (pow_pos bp _).trans_le hn
  let f' (p : I × Bool) (j : J) := if p.2 then f p.1 j else -f p.1 j
  have ub p j (m : j ∈ P.supp) : |f' p j| ≤ b := by
    unfold f'; split <;> simpa using u p.1 j m
  let g p j := (b^5)⁻¹ * (f' p j - P.eval (f' p) - 1/(2*b))
  have sh p : P.eval (fun j => exp (g p j)) ≤ 1 := by
    apply shift P (fun j => f' p j - P.eval (f' p)) _ hb
    · have l : -b ≤ P.eval (f' p) := by
        rw [← P.eval_const (-b)]
        exact P.mono_on (fun j m => (abs_le.mp (ub p j m)).1)
      have r : P.eval (f' p) ≤ b :=
        (P.mono_on (fun j m => (abs_le.mp (ub p j m)).2)).trans (P.eval_const _).le
      intro j m; cash [ub p j m]
    · simp [FMeasure.eval_sub]
  obtain ⟨x,m,t⟩ := P.greedy g sh n
  refine ⟨x,m,fun i => ?_⟩
  have step p : (∑ k, f' p (x k)) / n - P.eval (f' p) ≤ 1/b := by
    let : Nonempty I := ⟨i⟩
    have cp : 0 < (Nat.card I : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have h : ∑ k, g p (x k) ≤ 2*b := by
      have w := (single_le_sum (f := fun p => exp (∑ k, g p (x k))) (fun _ _ => (exp_pos _).le)
        (mem_univ p)).trans t
      rw [Nat.card_prod,show Nat.card Bool = 2 by simp,Nat.cast_mul,Nat.cast_ofNat,
        ← le_log_iff_exp_le (by positivity),log_mul cp.ne' (by norm_num)] at w
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    unfold g at h
    rw [← Finset.mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at h
    field_simp at h ⊢
    have : 4*b^7 ≤ n := le_trans (by
      rw [pow_succ' b 7]
      gcongr; linarith) hn
    linarith only [h,this]
  refine abs_le.mpr ⟨?_,step (i,true)⟩
  have l := step (i,false)
  simp [f',FMeasure.eval_neg,neg_div] at l
  rw [one_div]
  linarith

end FProb

namespace Scale
open Growth HMeasure
variable {D G : Scale} {I J : Obj} [Testable I] [Testable J]

/-- Empirical compression through d-moderate precision. -/
theorem empirical (h : D ≤ G) (hI : D.Mod (hlog (hcard I)))
    (P : HDist J) (f : I → J → G.R) (lf : Legal f)
    (hf : ∀ i j, D.Mod (f i j).val)
    (δ : G.R) (p : 0 < δ) (m : D.Mod δ.val⁻¹) :
    ∃ (K : Obj.{0}) (_ : D.Small K) (_ : G.Small K) (_ : HFinite K) (_ : Nonempty K)
      (x : K ⟶ᵢ J), ∀ i, |ravg (fun k => f i (x k)) - rexpect P (f i)| ≤ δ := by
  obtain ⟨a,u⟩ := (show Legal (fun z : I ×ᵢ J => f (ifst z) (isnd z)) by legal).approxRes
  have hg := le_def.mp h
  have am z : D.Mod (a z) := by trop only [hg,u z,hf (ifst z) (isnd z)]
  obtain ⟨c,cm,_,ac⟩ := Legal.exists_mod_bound (by legal) am
  let b := max (max 10 c) (max (hlog (hcard I)) δ.val⁻¹)
  have bm : D.Mod b := by unfold b; trop
  have b10 : 10 ≤ b := le_trans (le_max_left ..) (le_max_left ..)
  have bl : hlog (hcard I) ≤ b := le_trans (le_max_left ..) (le_max_right ..)
  have d : 1 / b ≤ δ.val := by
    rw [one_div]
    exact (inv_le_of_inv_le₀ (by rtrop) (le_trans (le_max_right ..) (le_max_right ..)))
  have ab z : |a z| ≤ b := (ac z).trans ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨n,l,r⟩ : ∃ n : ℕˢ, b^8 ≤ (n:ℝˢ) ∧ (n:ℝˢ) ≤ b^8 + 1 := by
    generalize b = x at b10 ⊢
    standardize with b10
    exact ⟨_,Nat.le_ceil _,(Nat.ceil_lt_add_one (by positivity : 0 ≤ x^8)).le⟩
  have np : (0:ℝˢ) < n := by trop
  have ne : Nonempty (HFin n) := by standardize with np; exact ⟨⟨0,by exact_mod_cast np⟩⟩
  have ks : D.Small (HFin n) := ⟨inferInstance,by rw [hcard_hFin]; trop⟩
  have ks' : G.Small (HFin n) := ⟨inferInstance, (D.small_mod _).mono h⟩
  obtain ⟨x,k⟩ : ∃ x : HFin n ⟶ᵢ J, ∀ i,
      |hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
        - hexpect P (fun j => a (ipair i j))| ≤ 1 / b := by
    have fi : HFinite I := Testable.finite
    generalize b = q at ab b10 bl l ⊢
    standardize with fi ab b10 bl l
    obtain ⟨x,_,g⟩ := P.empirical (fun i j => a (i,j)) b10 (fun i j _ => ab _) bl l
    refine ⟨x,fun i => ?_⟩
    rw [FProb.eval_uniform]
    rw [show Fintype.ofFinite (Fin n) = (inferInstance : Fintype (Fin n)) from Subsingleton.elim ..]
    simpa using g i
  refine ⟨_,ks,ks',inferInstance,ne,x,fun i => ?_⟩
  have e j : a (ipair i j) =ₐ[G.v] (f i j).val := by simpa using u (ipair i j)
  have ap : hexpect P (fun j => a (ipair i j)) =ₐ[G.v] (rexpect P (f i)).val :=
    reval_approx _ (by legal) e
  have ax : hexpect (HDist.unif (HFin n)) (fun k => a (ipair i (x k)))
      =ₐ[G.v] (ravg fun k => f i (x k)).val :=
    reval_approx _ (by legal) (fun _ => e _)
  rtrop only [ax,ap,(k i).trans d]

end Scale
