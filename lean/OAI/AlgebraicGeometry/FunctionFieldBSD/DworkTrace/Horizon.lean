module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.Compare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.DworkTrace.WinScore
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Padic

/-!
# Horizontal determinants controlled by L

Evaluating first at pz then at z. All comparisons have precision
quadratic in m, beating possible roots that cost only linearly many digits.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open Polynomial Filter

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {V : Coefs p I} {L : PolyFrac ℚ_[p]} {M N n c : ℕ}

private lemma rescale (V : Coefs p I) (M : ℕ) (x : ℚ_[p]) :
    (fred V M (p:ℚ_[p])⁻¹).eval ((p:ℚ_[p])*x) = (fred V M 1).eval x := by
  rw [fred,fred,PolyFrac.eval_det,PolyFrac.eval_det,fro,fro,smul_smul,
    one_smul,mul_comm (p:ℚ_[p]), mul_inv_cancel_right₀ (NeZero.ne _)]

private lemma inner (V : Coefs p I) (M z : ℕ) :
    (fred V M 1).eval ((p:ℚ_[p])*z) ≠ 0 ∧
      ((fred V M 1).eval ((p:ℚ_[p])*z)).valuation = 0 := by
  let A := (winMat V M).charpolyRev
  let y := A.eval ((p:ℤ_[p])*z)
  have eq : (y:ℚ_[p]) = (fred V M 1).eval ((p:ℚ_[p])*z) := by
    change PadicInt.Coe.ringHom ((winMat _ _).charpolyRev.eval _) = _
    rw [fred,PolyFrac.eval_det,PolyFrac.eval_det,RingHom.map_det,map_sub,map_one]
    rw [fro, one_smul]
    congr 2
  have h : Prec 1 ((y:ℚ_[p]) - 1) := by
    have dvd := A.sub_dvd_eval_sub ((p:ℤ_[p])*z) 0
    rw [sub_zero,show A.eval 0 = 1 by simp [A]] at dvd
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub]
    exact (Prec.coe_dvd _ 1).mpr ((show (p:ℤ_[p])^1 ∣ _ by rw [pow_one]; exact dvd_mul_right ..).trans dvd)
  rw [← eq, ← Padic.valuation_one (p:=p)]
  exact h.unchanged one_ne_zero (by rw [Padic.valuation_one]; decide)

private def Small (x : ℚ_[p]) (t : ℤ) := x ≠ 0 ∧ x.valuation ≤ t

private lemma step (h : Match L V M n) (k : Match L V N n)
    (hd : Dagger V c)
    {t r : ℤ} (num : Bound (-t) L.num) (den : Bound (-t) L.den)
    {x : ℚ_[p]} (hx : Prec 0 x)
    (a : Small (L.num.eval x) t)
    (b : Small ((fred V N 1).eval x) r)
    (enough : r + 2*t < floorCost I (c+1) + ((n/3:ℕ):ℤ)) :
    Small ((fred V M (p:ℚ_[p])⁻¹).eval x) (r + 2*t) ∧
      ((fred V M (p:ℚ_[p])⁻¹).eval x).valuation =
      ((fred V N 1).eval x).valuation + (L.eval x).valuation := by
  obtain ⟨an,av⟩ := a
  obtain ⟨bn,bv⟩ := b
  obtain ⟨nz,val⟩ := (cross h k hd num den hx).unchanged (mul_ne_zero bn an)
    (by rw [Padic.valuation_mul bn an]; omega)
  obtain ⟨dn,qn⟩ := mul_ne_zero_iff.mp nz
  rw [Padic.valuation_mul dn qn,Padic.valuation_mul bn an] at val
  have := den.eval hx qn
  refine ⟨⟨dn,by omega⟩,?_⟩
  rw [PolyFrac.eval,div_eq_mul_inv,Padic.valuation_mul an (inv_ne_zero qn),Padic.valuation_inv]
  omega


private abbrev budget (m : ℕ) : ℤ := ((m^2:ℕ):ℤ) / 64

private lemma linear (K : ℕ) : ∀ᶠ m in atTop, (K:ℤ)*m ≤ budget m := by
  filter_upwards [eventually_ge_atTop (64*K)] with m hm
  unfold budget
  rw [Int.le_ediv_iff_mul_le (by decide), mul_right_comm, mul_comm (K:ℤ)]
  rw [← Nat.cast_ofNat, ← Nat.cast_mul, ← Nat.cast_mul,Int.ofNat_le,pow_two]
  exact Nat.mul_le_mul_right _ hm

private lemma beats (x : ℤ) : ∀ᶠ m in atTop, x ≤ budget m := by
  filter_upwards [linear 1,eventually_ge_atTop x.toNat] with m hm hm'
  exact (show x ≤ (m:ℤ) by omega).trans (by simpa using hm)

private lemma bounded (P : Polynomial ℚ_[p]) : ∀ᶠ m in atTop, Bound (-budget m) P := by
  obtain ⟨e,he⟩ := Bound.exists_bound P
  filter_upwards [beats (-e)] with m hm
  exact he.weaken (by omega)

private lemma small (L : PolyFrac ℚ_[p]) (u : ℚ_[p]) (hu : u ≠ 0) :
    ∀ᶠ m in atTop, Small (L.num.eval (u * (probe p m : ℚ_[p]))) (budget m) := by
  obtain ⟨K,h⟩ := PolyFrac.padic_poly _ L.num_ne_zero u hu
  filter_upwards [linear K,h] with m le ⟨nz,val⟩
  rw [probe,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  exact ⟨nz,val.trans le⟩

private lemma enough {m : ℕ} {r f : ℤ} (pos : 1 ≤ budget m)
    (hf : -f ≤ budget m) (le : r ≤ 2*budget m) :
    r + 2*budget m < f + ((m^2/3:ℕ):ℤ) := by
  unfold budget at *
  omega

private lemma cheap {m M b H : ℕ} {f : ℤ} (pos : 1 ≤ budget m)
    (hf : -f ≤ budget m)
    (le : M ≤ H*m^2) (big : 64*H < b) :
    2*budget m + 2*budget m ≤ f - 1 - ((M/b:ℕ):ℤ) + ((m^2/2:ℕ):ℤ) := by
  have bound : M / b * 64 ≤ m^2 := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < b by omega)
    calc
      _ ≤ (H*m^2)*64 := by rw [mul_right_comm]; gcongr 1; exact (Nat.div_mul_le_self ..).trans le
      _ = m^2*(64*H) := by ring
      _ ≤ _ := by gcongr
  have : ((M/b:ℕ):ℤ) ≤ budget m :=
    (Int.le_ediv_iff_mul_le (by decide)).mpr (by exact_mod_cast bound)
  unfold budget at *
  omega

theorem horizon (H : ℕ) {P : Coefs p I} {diag e : I → ℕ}
    (col : Columns P V diag e (p:ℚ_[p])⁻¹) (L : PolyFrac ℚ_[p])
    (hd : Dagger V c) :
    ∀ᶠ m in atTop, ∀ M, M ≤ H*m^2 →
      Match L V M (m^2) → Match L V (M/2) (m^2) →
      Horizon P V diag m M ((L.eval (probe p m)).valuation + weight e M) := by
  let b := c+1+64*H
  have big : 64*H < b := by omega
  have cb : c < b := by omega
  filter_upwards [beats 1, beats (-floorCost I (c+1)), beats (-floorCost I b),
    bounded L.num, bounded L.den, small L p (NeZero.ne _), small L 1 one_ne_zero]
    with m pos be be' num den pa a
  rw [one_mul] at a
  intro M le h k
  have z := Prec.nat (p:=p) (probe p m)
  have unit := inner V (M/2) (probe p m)
  have t := (step k k hd num den ((Prec.prime.mul z).weaken (by decide)) pa
    ⟨unit.1,unit.2.le⟩ (enough pos be (by omega))).1
  rw [rescale, zero_add] at t
  obtain ⟨t',eq⟩ := step h k hd num den z a t (enough pos be le_rfl)
  obtain ⟨ca,va⟩ := hor_cost col hd cb inv_prime t'.1
    (t'.2.trans (cheap pos be' le big))
  have col' : Columns V V (fun _ => 1) (fun _ => 0) 1 := by simp [Columns]
  obtain ⟨cb,vb⟩ := hor_cost col' hd cb (Prec.one.weaken (by decide)) t.1
    (t.2.trans ((le_add_of_nonneg_right (by omega)).trans
      (cheap pos be' ((Nat.div_le_self _ _).trans le) big)))
  refine ⟨ca,cb,?_⟩
  rw [va,vb,eq,show weight (fun _ : I => 0) (M/2) = 0 by simp [weight]]
  omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
