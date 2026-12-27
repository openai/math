module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Portrait.Read
public import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

/-!
# Eigen-coordinate on the zero-label factor of a prime-torsion portrait

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open CategoryTheory Polynomial

variable {R k : Type} [CommRing R] [Field k] (ρ : R →+* k)
  (G : GS R)

def pull (n : ℕ) : G.Func →ₐ[R] G.Func := (n • 𝟙 G).pullFun

lemma eval_pull {S : Type} [CommRing S] {a : R →+* S} (x : G.pt a)
    (n : ℕ) (w : G.Func) :
    G.eval x (pull G n w) = G.eval (n • x) w :=
  GS.eval_pullFun _ _ _

lemma idem_pull [Closed ρ] [IsAlgClosed k] [G.FiniteFree] (n : ℕ) :
    let e := idem (0 : G.pt ρ)
    e * pull G n e = e := by
  intro e
  refine idem_ext ρ G ((idem_sq _).mul ((idem_sq _).map _)) (idem_sq _) ?_
  intro P
  unfold e
  rw [map_mul,eval_pull,eval_idem,eval_idem]
  split
  · subst P; simp
  · rw [zero_mul]

lemma pull_tangent (v : (G.bc ρ).Lie) (n : ℕ) (w : G.Func) :
    ((G.bc ρ).eval v.val (G.funcBc ρ (pull G n w))).snd =
      (n:k) * ((G.bc ρ).eval v.val (G.funcBc ρ w)).snd := by
  rw [← eval_smul,Nat.cast_smul_eq_nsmul,GS.eval_funcBc,GS.eval_funcBc,eval_pull]
  rw [show (n • v).val = n • v.val from map_nsmul (GS.Lie.valHom _) n v]

variable {q : ℕ} [Fact q.Prime]

private def avg (τ : (ZMod q)ˣ →* Rˣ) (w : G.Func) : G.Func :=
  ∑ u : (ZMod q)ˣ, ((τ u)⁻¹:Rˣ).val • pull G u.val.val w

private lemma avg_origin (τ : (ZMod q)ˣ →* Rˣ) (w : G.Func)
    (h : G.eval (0 : G.pt (.id R)) w = 0) :
    G.eval (0 : G.pt (.id R)) (avg G τ w) = 0 := by
  simp [avg,map_sum,Algebra.smul_def,eval_pull,h]

private lemma avg_detects [CharP k q] (τ : (ZMod q)ˣ →* Rˣ)
    (hτ : ∀ u, ρ (τ u) = (u.val.val : k)) (w : G.Func)
    (hd : Detects (G.bc ρ) (G.funcBc ρ w)) :
    Detects (G.bc ρ) (G.funcBc ρ (avg G τ w)) := by
  intro v hv
  let c := ((G.bc ρ).eval v.val (G.funcBc ρ w)).snd
  have he (u : (ZMod q)ˣ) :
      ((G.bc ρ).eval v.val (G.funcBc ρ (((τ u)⁻¹:Rˣ).val • pull G u.val.val w))).snd = c := by
    rw [bc_smul,Algebra.smul_def,map_mul,GS.eval_algebraMap,TrivSqZeroExt.snd_mul,pull_tangent]
    change ρ _ * (_ * c) + _ • (0:k) = c
    rw [smul_zero,add_zero,← hτ, ← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]
  rw [avg,map_sum,map_sum,TrivSqZeroExt.snd_sum] at hv
  simp only [he, Finset.sum_const,Finset.card_univ] at hv
  have hq := Fact.out (p := q.Prime)
  rw [ZMod.card_units_eq_totient,Nat.totient_prime hq,nsmul_eq_mul,Nat.cast_sub hq.one_lt.le,
    CharP.cast_eq_zero,Nat.cast_one,zero_sub,neg_mul, one_mul, neg_eq_zero] at hv
  exact hd v hv

private lemma avg_pull (A : GS R) (τ : (ZMod q)ˣ →* Rˣ)
    (w : (A.tors q).Func) (u : (ZMod q)ˣ) :
    pull (A.tors q) u.val.val (avg _ τ w) = (τ u).val • avg _ τ w := by
  rw [avg,map_sum,Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun v => ?_
  rw [map_smul,show (Equiv.mulRight u) v = v*u from rfl,map_mul, mul_inv_rev,Units.val_mul,
    smul_smul,← mul_assoc,Units.mul_inv,one_mul]
  congr 1
  apply GS.func_ext
  intro S _ a x
  rw [eval_pull,eval_pull,eval_pull, ← mul_smul]
  let := AddCommGroup.zmodModule (fun y : (A.tors q).pt a => GS.tors_nsmul y)
  rw [← Nat.cast_smul_eq_nsmul (ZMod q),Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, ← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val, Units.val_mul]

variable [Closed ρ] [IsAlgClosed k] [G.FiniteFree]

omit [IsAlgClosed k] in
private lemma lift_detects (h : ∃ z, Detects (G.bc ρ) z) :
    ∃ w, G.eval (0 : G.pt (.id R)) w = 0 ∧ Detects (G.bc ρ) (G.funcBc ρ w) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,rfl⟩ := bc_surj ρ G z
  let a := G.eval (0 : G.pt (.id R)) w
  refine ⟨w - algebraMap _ _ a, by simp [a], fun v hv => hz v ?_⟩
  have hm : G.funcBc ρ (algebraMap _ _ a) = algebraMap _ _ (ρ a) := Sch.funcBc_char ..
  rw [map_sub,hm,map_sub,TrivSqZeroExt.snd_sub,GS.eval_algebraMap] at hv
  exact (sub_eq_zero.mp hv)

namespace Portrait

variable {ρ G}

/-- Eigen property on factor zero. -/
@[expose] def Eigen (p : Portrait ρ G) (τ : (ZMod q)ˣ →* Rˣ) : Prop :=
  ∀ u, idem (0 : G.pt ρ) * pull G u.val.val p.z =
    idem (0 : G.pt ρ) * ((τ u).val • p.z)

lemma exists_eigen (ρ : R →+* k) [Closed ρ] [IsLocalRing R] [CharP k q]
    {A : GS R} [(A.tors q).FiniteFree] (ha : A.AbDim 1)
    (τ : (ZMod q)ˣ →* Rˣ) (hτ : ∀ u, ρ (τ u) = (u.val.val : k)) :
    ∃ p : Portrait ρ (A.tors q), p.Eigen τ := by
  obtain ⟨w,hw,hd⟩ := lift_detects ρ (A.tors q) (by
    rw [GS.bc_tors]
    exact exists_detects (ha.bc ρ) (Fact.out (p := q.Prime)).pos)
  obtain ⟨p,hp,_⟩ := portrait_lift ρ (A.tors q) _
    (avg_origin _ τ w hw) (avg_detects ρ _ τ hτ w hd)
  refine ⟨p, fun u => ?_⟩
  have hm := congrArg (pull (A.tors q) u.val.val) hp
  rw [map_mul,map_mul,avg_pull] at hm
  have hi := idem_pull ρ (A.tors q) u.val.val
  nth_rw 1 [← hi]
  rw [mul_assoc,hm,← mul_assoc,hi,mul_smul_comm,← hp,mul_smul_comm]

private lemma coeff_scale (f : R[X]) (a : R) (i : ℕ) :
    (f.comp (C a * X)).coeff i = a^i * f.coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,coeff_add,hf,hg,mul_add]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,mul_pow,
      ← mul_assoc,← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst i; rw [mul_comm]
    · rw [mul_zero]

private lemma same_eval {S : Type} [CommRing S] [Algebra R S]
    {a x y : S} (h : a*x = a*y) (f : R[X]) :
    a * aeval x f = a * aeval y f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,mul_add,mul_add,hf,hg]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,aeval_X,aeval_X]
    rw [mul_left_comm,same_pow h,mul_left_comm]

variable {p : Portrait ρ G} {τ : (ZMod q)ˣ →* Rˣ}

lemma Eigen.coord {S : Type} [CommRing S] [IsLocalRing S] {a : R →+* S}
    (he : p.Eigen τ) (u : (ZMod q)ˣ) {x : G.pt a} (hx : label ρ G x = 0) :
    p.coord (u.val.val • x) = a (τ u) * p.coord x := by
  have h := congrArg (G.eval x) (he u)
  simpa [Portrait.coord,map_mul,eval_idem_label,hx,eval_pull,Algebra.smul_def] using h

lemma Eigen.covariance (he : p.Eigen τ) (u : (ZMod q)ˣ) :
    let a := (τ u).val
    (p.F 0).comp (C a * X) = C (a ^ p.d) * p.F 0 := by
  intro a
  apply sub_eq_zero.mp
  apply p.small_zero 0
  · rw [degree,degree_lt_iff_coeff_zero]
    intro i hi
    rw [coeff_sub,coeff_scale,coeff_C_mul]
    rcases (show p.d ≤ i by exact_mod_cast hi).eq_or_lt with h | h
    · rw [h,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [p.natDegree]),mul_zero,mul_zero,sub_self]
  · rw [map_sub,mul_sub,map_mul]
    rw [mul_left_comm _ (aeval p.z (C _)), p.F_eval, mul_zero, sub_zero]
    rw [aeval_comp,map_mul,aeval_C,aeval_X,← Algebra.smul_def]
    change _ * aeval ((τ u).val • p.z) _ = _
    rw [← same_eval (he u), aeval_algHom_apply]
    have hi := idem_pull ρ G u.val.val
    nth_rw 1 [← hi]
    rw [mul_assoc,← map_mul,F_eval,map_zero,mul_zero]

lemma card_units (q : ℕ) [Fact q.Prime] : Nat.card (ZMod q)ˣ = q-1 := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out]

lemma step_pos (q : ℕ) [Fact q.Prime] : 0 < q - 1 :=
  Nat.sub_pos_of_lt (Fact.out (p := q.Prime)).one_lt

variable {D : ℕ}

lemma Eigen.coeff_dvd [IsDomain R] (he : p.Eigen τ) (hi : Function.Injective τ)
    (hd : p.d = D*(q-1)+1) (n : ℕ) (hn : (p.F 0).coeff (n+1) ≠ 0) :
    q-1 ∣ n := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [card_units] at hu
  have hc := congrArg (fun f : R[X] => f.coeff (n+1)) (he.covariance u)
  rw [coeff_scale,coeff_C_mul] at hc
  have h : u^(n+1) = u^p.d := by
    apply hi
    rw [map_pow,map_pow]
    exact Units.ext (mul_right_cancel₀ hn hc)
  rw [← hu] at hd ⊢
  rw [hd,pow_succ,pow_succ,mul_comm D,pow_mul,pow_orderOf_eq_one,one_pow] at h
  exact orderOf_dvd_of_pow_eq_one (mul_right_cancel h)

def line (p : Portrait ρ G) (q : ℕ) : R[X] :=
  contract (q-1) (p.F 0).divX

lemma line_coeff (p : Portrait ρ G) (q : ℕ) [Fact q.Prime] (i : ℕ) :
    (p.line q).coeff i = (p.F 0).coeff (i*(q-1)+1) := by
  rw [line, coeff_contract (step_pos q).ne', coeff_divX]

lemma line_degree (p : Portrait ρ G) (hd : p.d = D*(q-1)+1) :
    (p.line q).natDegree = D ∧ (p.line q).Monic := by
  have := ρ.domain_nontrivial
  have hc : (p.line q).coeff D = 1 := by
    rw [line_coeff,← hd, ← p.natDegree 0]
    exact p.monic 0
  have hn : (p.line q).natDegree = D := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero
      (by rw [hc]; exact one_ne_zero))
    intro i hi
    rw [line_coeff]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree,hd]
    exact Nat.succ_lt_succ ((Nat.mul_lt_mul_right (step_pos q)).mpr hi)
  exact ⟨hn, by rw [Monic,leadingCoeff,hn,hc]⟩

lemma line_reduction (p : Portrait ρ G) (hd : p.d = D*(q-1)+1) :
    (p.line q).map ρ = X^D := by
  ext i
  rw [coeff_map,line_coeff,← coeff_map,reduction,coeff_X_pow,coeff_X_pow,hd]
  simp [mul_left_inj' (step_pos q).ne']

lemma Eigen.line_eq [IsDomain R] [IsLocalRing R] (he : p.Eigen τ) (hi : Function.Injective τ)
    (hd : p.d = D*(q-1)+1) :
    p.F 0 = (p.line q).comp (X^(q-1)) * X := by
  rw [← expand_eq_comp_X_pow]
  ext i
  cases i with
  | zero => simp [constant_zero]
  | succ i =>
    rw [coeff_mul_X,coeff_expand (step_pos q)]
    split
    · rw [line_coeff,Nat.div_mul_cancel ‹_›]
    · by_contra hn
      exact ‹¬ _› (he.coeff_dvd hi hd i hn)

omit [IsAlgClosed k] in
lemma lift_injective [CharP k q] (ρ : R →+* k) (τ : (ZMod q)ˣ →* Rˣ)
    (hτ : ∀ u, ρ (τ u) = (u.val.val : k)) : Function.Injective τ := by
  let i : ZMod q →+* k := ZMod.castHom dvd_rfl k
  have hi (u) : i u.val = ρ (τ u) := by
    rw [hτ, ← map_natCast i,ZMod.natCast_zmod_val]
  intro u v h
  exact Units.ext (i.injective (by rw [hi,hi,h]))

lemma d_cases [IsLocalRing R] [IsDomain R] [CharP k q]
    {A : GS R} [(A.tors q).FiniteFree] (ha : A.AbDim 1) (p : Portrait ρ (A.tors q)) :
    (p.d = q ∧ Nat.card ((A.tors q).pt ρ) = q) ∨
      (p.d = q^2 ∧ Nat.card ((A.tors q).pt ρ) = 1) := by
  have hq := Fact.out (p := q.Prime)
  have hc := p.card_mul_d.trans (ff_tors ha hq.pos).2
  have hd := p.one_lt_d_tors ha (CharP.cast_eq_zero _ _)
  have hdp : p.d ∣ q^2 := by rw [← hc]; exact dvd_mul_left _ _
  obtain ⟨i,hi,h⟩ := (Nat.dvd_prime_pow hq).mp hdp
  rw [h] at hd hc ⊢
  interval_cases i
  · simp at hd
  · rw [pow_one] at hc ⊢
    rw [sq] at hc
    exact .inl ⟨rfl,mul_right_cancel₀ hq.ne_zero hc⟩
  · exact .inr ⟨rfl,mul_right_cancel₀ (pow_ne_zero _ hq.ne_zero) (hc.trans (one_mul _).symm)⟩

end Portrait
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
