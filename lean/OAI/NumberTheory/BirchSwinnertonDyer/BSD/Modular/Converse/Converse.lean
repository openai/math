module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Operators
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
A converse theorem in weight one without root numbers, prime twists only.
The use of Ramanujan sums here is inspired by A. R. Booker,
[A converse theorem without root numbers](https://arxiv.org/pdf/1703.01834v2).

We exploit freedom to vary the twisting prime `q` even for a fixed target
matrix. Fourier coefficients after transformation are the original ones
times some periodic factor `ν`, which can depend on unknown root numbers,
but its value on multiples of `q` is determined. Comparing two choices
of prime proves the transformation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Converse

open UpperHalfPlane Filter CongruenceSubgroup Auto
open scoped ModularForm MatrixGroups
local notation "𝟙" => (1 : ℤ)

def W (N : ℕ) [NeZero N] : GQ :=
  GQ.of 0 (-1) N 0 (by simpa using NeZero.pos N)

@[simp] theorem W_mat (N) [NeZero N] : (W N).mat = !![0,-1;(N:ℚ),0] := rfl

def Pair (N : ℕ) [NeZero N] (a b : ℕ → ℂ) : Prop :=
  ∃ f g, ∃ s : ℂ, s ≠ 0 ∧ QSeries 1 f a ∧ QSeries 1 g b ∧
    g ∣[𝟙] (W N) = s • f

def Euler (q : ℕ) (α ε : ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ n, a (q*n) + ε * (if q ∣ n then a (n/q) else 0) = α * a n


def Good (N : ℕ) [NeZero N] (a b : ℕ → ℂ) (ε : ℂ) (q : ℕ) [NeZero q] : Prop :=
  (∃ α, Euler q α ε a ∧ Euler q (ε*α) ε b) ∧
  ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    Pair (N*q^2) (fun n => χ⁻¹ n * a n) (fun n => χ n * b n)

variable {N : ℕ} [NeZero N] {f g : ℍ → ℂ} {a b : ℕ → ℂ} {s α ε : ℂ}

section ram
variable (q : ℕ) [NeZero q]

private abbrev V := Hecke.vMat q

private theorem shift (hf : QSeries 1 f a) :
    QSeries 1 (f ∣[𝟙] (V q)) (fun n => if q ∣ n then a (n/q) else 0) := by
  convert hf.stretch (NeZero.pos q) (Hecke.vMat_smul q) using 1
  funext z
  simp [V,GQ.slash_apply]

/-- Form of the Ramanujan sum on using Euler relation. -/
private def R (α ε : ℂ) (f : ℍ → ℂ) :=
  (q:ℂ) • (α • (f ∣[𝟙] (V q)) - ε • (f ∣[𝟙] (V q * V q))) - f

private def ram (x : ZMod q) : ℂ := (if x = 0 then (q:ℂ) else 0) - 1


private theorem R_series (hf : QSeries 1 f a) (he : Euler q α ε a) :
    QSeries 1 (R q α ε f) (fun n => ram q n * a n) := by
  rw [R,SlashAction.slash_mul]
  have h := shift q hf
  convert (((h.smul α).sub ((shift q h).smul ε)).smul q).sub hf using 1
  funext n
  simp only [ram, ZMod.natCast_eq_zero_iff,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rw [← he (n/q),Nat.mul_div_cancel' ‹q ∣ n›]
    ring
  · ring

private theorem slash_scalar (g : ℍ → ℂ) (c : ℚˣ) :
    g ∣[𝟙] (GQ.scalar c) = (↑(c:ℚ) : ℂ)⁻¹ • g := by
  rw [GQ.slash_scalar,show (1:ℤ)-2 = -1 by rfl,zpow_neg,zpow_one]

private theorem R_slash (hw : g ∣[𝟙] (W N) = s • f) (hε : ε^2 = 1) :
    R q (ε*α) ε g ∣[𝟙] (W (N*q^2)) =
      (s * ε / q) • R q α ε f := by
  let c : ℚˣ := Units.mk0 q (by exact_mod_cast NeZero.ne q)
  have e₀ : W (N*q^2) = W N * (V q * V q) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,V,sq]

  have e₁ : V q * W (N*q^2) = W N * (V q * GQ.scalar c) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,V,c,sq]
  have e₂ : V q * V q * W (N*q^2) = W N * GQ.scalar (c*c) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [GQ.mul_apply,V,c,sq]
  unfold R
  simp only [sub_eq_add_neg,SlashAction.add_slash,SlashAction.neg_slash,GQ.smul_slash]
  rw [← SlashAction.slash_mul, e₁,
    ← SlashAction.slash_mul (h := W (N*q^2)), e₂,e₀]
  simp only [SlashAction.slash_mul,hw,GQ.smul_slash,slash_scalar]
  funext z
  simp [c]
  field_simp [NeZero.ne q]

  ring_nf
  rw [hε]
  ring

end ram

section Twist

variable {q : ℕ} [Fact q.Prime]

private theorem fourier {u : ZMod q → ℂ} (h0 : u 0 = 0) (hs : ∑ x, u x = 0) :
    ∃ c : DirichletCharacter ℂ q → ℂ, c 1 = 0 ∧ ∀ x, ∑ χ, c χ * χ x = u x := by
  have ht : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos _)).ne'
  refine ⟨fun χ => (q.totient : ℂ)⁻¹ * ∑ y, u y * χ y⁻¹, ?_, fun x => ?_⟩
  · have e (y : ZMod q) : u y * (1 : DirichletCharacter ℂ q) y⁻¹ = u y := by
      by_cases hy : y = 0
      · simp [hy,h0]
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero hy)),mul_one]
    simp_rw [e,hs,mul_zero]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]

  rw [Finset.sum_comm]
  have e (y : ZMod q) :
      ∑ χ : DirichletCharacter ℂ q, u y * (χ y⁻¹ * χ x) =
        if y = x then u y * q.totient else 0 := by
    by_cases hy : y = 0
    · simp [hy,h0]
    rw [← Finset.mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_iff_ne_zero.mpr hy)]
    split <;> simp
  simp_rw [e]
  simp
  field_simp

private def Transform (N : ℕ) [NeZero N] (a b : ℕ → ℂ) (u v : ZMod q → ℂ) : Prop :=
  ∃ F, QSeries 1 F (fun n => u n * b n) ∧
    QSeries 1 (F ∣[𝟙] (W (N*q^2))) (fun n => v n * a n)

private theorem trans_add {u u' v v' : ZMod q → ℂ}
    (h : Transform N a b u v) (h' : Transform N a b u' v') :
    Transform N a b (u+u') (v+v') := by
  obtain ⟨F,hf,hg⟩ := h
  obtain ⟨F',hf',hg'⟩ := h'
  refine ⟨F+F', ?_, ?_⟩
  · simpa [add_mul] using! hf.add hf'
  · simpa [SlashAction.add_slash,add_mul] using! hg.add hg'

private theorem trans_zero : Transform N a b (0 : ZMod q → ℂ) 0 := by
  refine ⟨0,?_,?_⟩ <;>
    simpa using! QSeries.zero (w:=1)

private theorem trans_smul {u v : ZMod q → ℂ}
    (h : Transform N a b u v) (c : ℂ) : Transform N a b (c • u) (c • v) := by
  obtain ⟨F,hf,hg⟩ := h
  refine ⟨c • F, ?_, ?_⟩
  · simpa [mul_assoc] using! hf.smul c
  · simpa [GQ.smul_slash,mul_assoc] using! hg.smul c

private theorem trans_fourier (hd : Good N a b ε q)
    {u : ZMod q → ℂ} (h0 : u 0 = 0) (hs : ∑ x, u x = 0) :
    ∃ v, Transform N a b u v ∧ v 0 = 0 := by
  obtain ⟨c,hc,e⟩ := fourier h0 hs
  let P (f : ZMod q → ℂ) := ∃ v, Transform N a b f v ∧ v 0 = 0
  have hz : P 0 := ⟨_,trans_zero,rfl⟩
  have hadd : ∀ f g, P f → P g → P (f+g) := by
    rintro f g ⟨v,hv,hv0⟩ ⟨w,hw,hw0⟩
    exact ⟨_,trans_add hv hw, by simp [hv0,hw0]⟩
  have : u = ∑ χ, c χ • (χ : ZMod q → ℂ) := by
    ext x; simp [e]
  rw [this]
  refine Finset.sum_induction _ P hadd hz (fun χ _ => ?_)

  by_cases hχ : χ = 1
  · rwa [hχ,hc,zero_smul]
  obtain ⟨F,G,s,-,hf,hg,hw⟩ := hd.2 χ hχ
  have ht : Transform N a b (χ : ZMod q → ℂ) (fun x => s * χ⁻¹ x) := by
    refine ⟨G,hg,?_⟩
    rw [hw]
    simpa [mul_assoc] using! hf.smul s
  refine ⟨_,trans_smul ht _,?_⟩
  simp [MulChar.map_nonunit χ⁻¹ not_isUnit_zero]

private theorem trans_centered
    (hd : Good N a b ε q) (hf : QSeries 1 f a) (hg : QSeries 1 g b)
    (hw : g ∣[𝟙] (W N) = s • f) (hε : ε^2 = 1)
    {u : ZMod q → ℂ} (hs : ∑ x, u x = 0) :
    ∃ v, Transform N a b u v ∧ v 0 = s * ε / q * u 0 := by
  obtain ⟨α,ha,hb⟩ := hd.1
  have hr : Transform N a b (ram q) ((s*ε/q) • ram q) := by
    refine ⟨_,R_series _ hg hb,?_⟩
    rw [R_slash q hw hε]
    simpa [mul_assoc] using! (R_series _ hf ha).smul (s*ε/q)
  have h0 : ram q 0 ≠ 0 := by
    simp only [ram,_root_.ite_eq_left,Ne,sub_eq_zero]
    exact_mod_cast (Fact.out (p := q.Prime)).ne_one
  have hr0 : ∑ x, ram q x = 0 := by simp [ram,Finset.sum_sub_distrib,ZMod.card]

  let d := u 0 / ram q 0
  have e : d * ram q 0 = u 0 := div_mul_cancel₀ _ h0
  obtain ⟨v,hv,hv0⟩ := trans_fourier hd (u := u - d • ram q)
    (by simp [e]) (by simp [Finset.sum_sub_distrib,← Finset.mul_sum,hs,hr0])
  have h := trans_add hv (trans_smul hr d)
  rw [sub_add_cancel] at h
  refine ⟨_,h,?_⟩
  rw [Pi.add_apply,hv0,zero_add,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← e]
  ring

private def U (q : ℕ) (t : ℤ) := GQ.upper ((t:ℚ)/q)
private def E (q : ℕ) [NeZero q] (t : ℤ) (x : ZMod q) := ZMod.stdAddChar (x * (t:ZMod q))

private theorem translate (hf : QSeries 1 f a) (t : ℤ) :
    QSeries 1 (f ∣[𝟙] (U q t)) (fun n => E q t n * a n) := by
  rw [U,GQ.slash_upper, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  convert hf.shift ((t:ℝ)/q) using 1
  funext n
  push_cast
  have h := qParam_div (d:=q) one_ne_zero t
  simp only [Complex.ofReal_one,one_mul] at h
  rw [h, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm (a n)]
  rfl


private theorem at_prime
    (hd : Good N a b ε q) (hf : QSeries 1 f a) (hg : QSeries 1 g b)
    (hw : g ∣[𝟙] (W N) = s • f) (hs : s ≠ 0) (hε : ε^2 = 1)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 N) (ha : γ 0 0 = q) :
    ∃ ν : ZMod q → ℂ, QSeries 1 (f ∣[𝟙] γ) (fun n => ν n * a n) ∧ ν 0 = ε := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hγ)
  have det := γ.property
  rw [Matrix.det_fin_two,ha,hc] at det
  let t := -c
  have ht : (t : ZMod q) ≠ 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod q) det
    intro e
    simp [t] at e
    simp [e] at h
  have hE : ∑ x, E q t x = 0 :=
    (AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)).trans (by rw [_root_.ite_eq_right ht,Nat.cast_zero])
  obtain ⟨v,⟨F,hF,hW⟩,hv⟩ := trans_centered hd hf hg hw hε hE
  rw [hF.ext (translate hg t)] at hW

  let z : ℚˣ := Units.mk0 q (by exact_mod_cast NeZero.ne q)
  have rel : U q t * W (N*q^2) * U q (γ 0 1) = W N * GQ.int γ * GQ.scalar z := by
    have d := congrArg (Int.cast : ℤ → ℚ) det
    push_cast at d
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U,GQ.mul_apply,t,z,hc,ha] <;>
      field_simp [NeZero.ne q]
    linear_combination d
  have e := (translate (q:=q) hW (γ 0 1)).smul (q/s)
  have sc : q/s * ((q:ℂ)⁻¹ * s) = 1 := by field_simp [NeZero.ne q]
  rw [← SlashAction.slash_mul _ (U q t), ← SlashAction.slash_mul,
    rel, SlashAction.slash_mul, slash_scalar, SlashAction.slash_mul, hw,
    GQ.smul_slash,smul_smul,smul_smul] at e

  rw [mul_assoc, show (↑(z:ℚ) : ℂ) = q by simp [z],sc,one_smul,GQ.slash_int] at e
  refine ⟨fun x => q/s * E q (γ 0 1) x * v x, ?_, ?_⟩
  · simpa [mul_assoc] using! e
  · simp [hv,E]; field_simp [NeZero.ne q]

end Twist

private theorem backwards {u : ℕ → ℂ} (hε : ε ≠ 0)
    (h : ∀ i, u (i+2) = α*u (i+1) - ε*u i)
    (k : ℕ) (hk : u k = 0) (hk' : u (k+k) = 0) : u 0 = 0 := by
  by_contra h0
  have ne (i) : u i ≠ 0 ∨ u (i+1) ≠ 0 := by
    induction i with
    | zero => exact .inl h0
    | succ i ih =>
      by_cases e : u (i+1) = 0
      · right
        simpa [h,e,hε] using ih.resolve_right (not_not.mpr e)
      · exact .inl e
  have det (i : ℕ) : u i * u (k+i+1) - u (k+i) * u (i+1) ≠ 0 := by
    induction i with
    | zero =>
      simpa [hk,h0] using (ne k).resolve_left (not_not.mpr hk)
    | succ i ih =>
      convert mul_ne_zero hε ih using 1
      rw [← Nat.add_assoc, h (k+i), h i]
      ring
  simpa [hk,hk'] using det k


private theorem compare {q r : ℕ} [NeZero q] [NeZero r] (hc : r.Coprime q)
    (hε : ε ≠ 0) (ha : Euler q α ε a)
    (v : ZMod q → ℂ) (w : ZMod r → ℂ) (hv : v 0 = ε)
    (e : ∀ n : ℕ, v n * a n = w n * a n)
    (n : ℕ) : v n * a n = ε * a n := by
  rw [e n, ← sub_eq_zero, ← sub_mul]
  let u i := (w n - ε) * a (q^i*n)
  have h (i) : u (i+2) = α*u (i+1) - ε*u i := by
    have t := ha (q*(q^i*n))
    rw [_root_.ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (NeZero.pos _)] at t
    unfold u
    rw [pow_succ', pow_succ', mul_assoc q,mul_assoc q]
    linear_combination (w n - ε) * t
  have van (i : ℕ) (hi : i ≠ 0) (e' : (q : ZMod r)^i = 1) : u i = 0 := by
    have z := e (q^i*n)
    push_cast at z
    rw [e',one_mul,ZMod.natCast_self,zero_pow hi,zero_mul,hv] at z
    exact (sub_mul ..).trans (sub_eq_zero.mpr z.symm)

  have hk := Nat.totient_pos.mpr (NeZero.pos r)
  have eq : (q : ZMod r)^r.totient = 1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one,IsUnit.unit_spec] using congrArg Units.val (ZMod.pow_totient
      ((ZMod.isUnit_iff_coprime ..).mpr hc.symm).unit)
  simpa [u] using backwards hε h _ (van _ hk.ne' eq)
    (van _ (by omega) (by rw [pow_add,eq,one_mul]))


omit [NeZero N] in
private theorem unit {γ : SL(2,ℤ)} (h : γ ∈ Gamma0 N) :
    IsUnit (γ 0 0 : ZMod N) := by
  have e := γ.property
  rw [Matrix.det_fin_two] at e
  apply IsUnit.of_mul_eq_one (γ 1 1 : ZMod N)
  simpa [Gamma0_mem.mp h] using congrArg (Int.cast : ℤ → ZMod N) e

open ModularGroup (T) in
private theorem progress (γ : SL(2,ℤ)) (hne : γ 1 0 ≠ 0) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ m : ℤ, (T^m * γ) 0 0 = q.val := by
  rw [frequently_cofinite_iff_infinite]
  let c := (γ 1 0).natAbs
  have : NeZero c := ⟨by simpa [c] using hne⟩
  have hg : γ ∈ Gamma0 c := by
    rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natAbs_dvd]
  let : Preorder Nat.Primes := Preorder.lift (fun p => p.val)
  have : Nonempty Nat.Primes := ⟨⟨2,by decide⟩⟩
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨q,hq,hp,e⟩ := Nat.forall_exists_prime_gt_and_eq_mod (unit hg) n.val
  have hd : γ 1 0 ∣ q - γ 0 0 := by
    rw [← Int.natAbs_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [c,sub_eq_zero] using e
  obtain ⟨m,hm⟩ := hd
  refine ⟨⟨q,hp⟩,⟨m,?_⟩,hq⟩
  simp [Matrix.mul_apply,Fin.sum_univ_two,ModularGroup.coe_T_zpow]
  linear_combination -hm


variable {M L : ℕ}

open ModularGroup (T) in
private theorem regular (hp : Pair N a b) (hf : QSeries 1 f a)
    (u : Nat.Primes → ℂ)
    (hd : ∀ᶠ q : Nat.Primes in cofinite, Good N a b (u q) q.val ∧ u q ^ 2 = 1)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 N) (hne : γ 1 0 ≠ 0) :
    ∀ᶠ q : Nat.Primes in cofinite,
      (∃ m : ℤ, (T^m * γ) 0 0 = q.val) → f ∣[𝟙] γ = u q • f := by
  obtain ⟨f',g,s,hs,hf',H,hw⟩ := hp
  obtain rfl := hf.ext hf'
  have step : ∀ᶠ q : Nat.Primes in cofinite,
      (∃ m : ℤ, (T^m * γ) 0 0 = q.val) →
      ∃ ν : ZMod q → ℂ, QSeries 1 (f ∣[𝟙] γ) (fun n => ν n * a n) ∧ ν 0 = u q := by
    filter_upwards [hd]
    rintro q ⟨hdq,hε⟩ ⟨m,he⟩
    have ht : T^m * γ ∈ Gamma0 N :=
      (Gamma0 N).mul_mem (by simp [Gamma0_mem,ModularGroup.coe_T_zpow]) hγ
    have ht' : f ∣[𝟙] (T^m) = f := by
      rw [slash_T_eq_iff]
      simpa using (hf.period one_ne_zero).int_mul m
    have h := at_prime hdq hf H hw hs hε ht he
    rw [SlashAction.slash_mul,ht'] at h
    exact h
  filter_upwards [step,hd]
  rintro q st ⟨hq,hε⟩ hit
  obtain ⟨v,hv,hv0⟩ := st hit
  obtain ⟨r,tr,sr,hne⟩ := ((progress γ hne).and_eventually (step.and (eventually_cofinite_ne q))).exists
  obtain ⟨α,ha,-⟩ := hq.1
  have hc : r.val.Coprime q.val :=
    (Nat.coprime_primes r.property q.property).mpr fun h => hne (Subtype.ext h)
  obtain ⟨w,hr,-⟩ := sr tr
  have e : u q ≠ 0 := by intro h; simp [h] at hε
  apply hv.ext
  convert hf.smul (u q) using 1
  exact funext (compare hc e ha v w hv0 (congrFun (hv.unique hr zero_lt_one)))



theorem W_lower (N : ℕ) [NeZero N] (x : ℚ) :
    W N * GQ.lower (x*N) = GQ.upper (-x) * W N := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [GQ.mul_apply]

theorem Pair.lower (hp : Pair N a b) (hf : QSeries 1 f a) (x : ℤ) :
    f ∣[𝟙] GQ.lower (x * (N:ℚ)) = f := by
  obtain ⟨f',g,s,hs,hf',H,hw⟩ := hp
  obtain rfl := hf.ext hf'
  apply smul_right_injective _ hs
  beta_reduce
  rw [← GQ.smul_slash,← hw, ← SlashAction.slash_mul,W_lower,SlashAction.slash_mul]
  have ht : g ∣[𝟙] GQ.upper (-(x:ℚ)) = g := by
    funext z
    simp only [GQ.slash_upper]
    simpa using ((H.period one_ne_zero).int_mul (-x)) z
  rw [ht]


private def lower (L : ℕ) : SL(2,ℤ) :=
  ⟨!![1,0;(L:ℤ),1], by simp⟩


private lemma lower_eq (hp : Pair N a b) (hf : QSeries 1 f a)
    (hn : N ∣ L) : f ∣[𝟙] lower L = f := by
  obtain ⟨d,rfl⟩ := hn
  have t : GQ.int (lower (N*d)) = GQ.lower ((d:ℤ) * (N:ℚ)) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [lower,mul_comm]
  rw [← GQ.slash_int,t,hp.lower hf]

variable (hp : Pair N a b) (hf : QSeries 1 f a)
    (u : Nat.Primes → ℂ)
    (hd : ∀ᶠ q : Nat.Primes in cofinite, Good N a b (u q) q.val ∧ u q ^ 2 = 1)

include hp hf hd

theorem signs [NeZero L] (hn : N ∣ L) {γ : SL(2,ℤ)} (hγ : γ ∈ Gamma0 L) :
    ∃ᶠ q : Nat.Primes in cofinite, (q.val : ZMod L) = γ 0 0 ∧ f ∣[𝟙] γ = u q • f := by
  wlog hc : γ 1 0 ≠ 0 generalizing γ
  · replace hc := not_not.mp hc
    have hg : lower L ∈ Gamma0 L := by simp [lower,Gamma0_mem]
    have hx : (lower L * γ) 1 0 ≠ 0 := by
      have det := γ.property
      rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at det
      simp [Matrix.mul_apply,Fin.sum_univ_two,lower,hc,NeZero.ne L,left_ne_zero_of_mul_eq_one det]
    have h := this ((Gamma0 L).mul_mem hg hγ) hx
    simp only [SlashAction.slash_mul,lower_eq hp hf hn] at h
    simpa [Matrix.mul_apply,Fin.sum_univ_two,lower] using h

  refine ((progress γ hc).and_eventually
    (regular hp hf u hd (gamma0_mono hn hγ) hc)).mono ?_
  rintro q ⟨hit,h⟩
  refine ⟨?_,h hit⟩
  obtain ⟨m,he⟩ := hit
  simpa [Matrix.mul_apply,Fin.sum_univ_two,ModularGroup.coe_T_zpow,Gamma0_mem.mp hγ] using
    congrArg (Int.cast : ℤ → ZMod L) he.symm

theorem invariance : Invariant (Gamma1 N) 1 f := by
  intro γ hγ
  have z := regular hp hf u hd (γ:=lower N) (by simp [lower,Gamma0_mem]) (by simp [lower,NeZero.ne N])
  obtain ⟨q,⟨eq,h⟩,hq⟩ :=
    ((signs hp hf u hd dvd_rfl (Gamma1_in_Gamma0 _ hγ)).and_eventually z).exists
  rw [h,← hq _,lower_eq hp hf dvd_rfl]
  have d : (N:ℤ) ∣ q.val - (1:ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [eq,((Gamma1_mem ..).mp hγ).1])
  obtain ⟨m,e⟩ := d
  refine ⟨m,?_⟩
  simp [Matrix.mul_apply,Fin.sum_univ_two,lower,ModularGroup.coe_T_zpow]
  linear_combination -e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Converse
