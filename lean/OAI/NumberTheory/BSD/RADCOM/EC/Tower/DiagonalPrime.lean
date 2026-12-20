module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Diagonalize
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Integral

/-!
# Integral diagonalization safe at one odd prime

Diagonalize a graded integral width by an integral change of coordinates
with an integral two-sided inverse up to scaling prime to a given odd prime.

Over the ring of p-local coefficients we find good pivots: choose among
possible diagonal values one of minimum valuation, then use that 4 is
invertible. Apply general graded diagonalization; clear denominators.
-/

noncomputable section
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

private def DivR (R : QSubring) (x y : ℍ) : Prop := ∃ z ∈ R, x * z = y

variable {R : QSubring} {x y z : ℍ}

private lemma DivR.trans (h : DivR R x y) (k : DivR R y z) : DivR R x z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, mul_mem hu hv, (mul_assoc ..).symm⟩

private lemma DivR.mul (h : DivR R x y) (hz : z ∈ R) : DivR R x (y * z) :=
  h.trans ⟨z,hz,rfl⟩

private lemma DivR.add (h : DivR R x y) (k : DivR R x z) : DivR R x (y+z) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, add_mem hu hv, mul_add ..⟩

private lemma DivR.sub (h : DivR R x y) (k : DivR R x z) : DivR R x (y-z) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, sub_mem hu hv, mul_sub ..⟩

private lemma divr_zero : DivR R x 0 := ⟨0,zero_mem _,mul_zero _⟩

private lemma divr_abs (m : ℤ) :
    DivR R m m.natAbs ∧ DivR R m.natAbs m := by
  rcases Int.natAbs_eq m with h|h
  · have : (m:ℍ) = m.natAbs := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℍ)) h
    rw [this]
    exact ⟨⟨1,one_mem _,mul_one _⟩,⟨1,one_mem _,mul_one _⟩⟩
  · have : (m:ℍ) = -(m.natAbs:ℍ) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℍ)) h
    rw [this]
    exact ⟨⟨-1, neg_mem (one_mem _), by simp⟩, ⟨-1, neg_mem (one_mem _), by simp⟩⟩

variable {p : ℕ}

private def den (hp : p.Prime) : Submonoid ℕ where
  carrier := {n | ¬p ∣ n}
  one_mem' := hp.not_dvd_one
  mul_mem' ha hb := by simpa [hp.dvd_mul] using And.intro ha hb

private lemma cast_ne {hp : p.Prime} {n} (hn : n ∈ den hp) : (n : ℍ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (fun h => hn (h.symm ▸ dvd_zero _))

variable (hp : p.Prime) (g : Prop) (c : Color)

local notation "L" => QSubring.denom (Color.intCoeff g c) (den hp)

private lemma den_cancel {n} (hn : n ∈ den hp) (h : x * (n:ℍ) = y) :
    DivR L x y ∧ DivR L y x := by
  have hz := cast_ne hn
  subst y
  refine ⟨⟨_,natCast_mem _ _,rfl⟩, ⟨(n:ℍ)⁻¹, ⟨n,hn,?_⟩, by rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]⟩⟩
  rw [nsmul_eq_mul,mul_inv_cancel₀ hz]; exact one_mem _

private lemma associate {a : ℝ} (ha : (a:ℍ) ∈ L) (nz : a ≠ 0) :
    ∃ k : ℕ, DivR L a ((p:ℍ)^k) ∧ DivR L ((p:ℍ)^k) a := by
  obtain ⟨n,hn,hm⟩ := ha
  obtain ⟨m,h⟩ : ∃ m : ℤ, (a:ℍ)*(n:ℍ) = m := by
    rw [nsmul_eq_mul, ← Quaternion.coe_natCast, ← Quaternion.coe_mul,
      Color.ofReal_mem_intCoeff] at hm
    obtain ⟨m,he⟩ := hm
    exact ⟨m, by rw [← Quaternion.coe_natCast, ← Quaternion.coe_mul,
      mul_comm, ← he, Quaternion.coe_intCast]⟩
  have az : (a:ℍ) ≠ 0 := fun e => nz (congrArg (fun x : ℍ => x.re) e)
  have mz : m ≠ 0 := Int.cast_ne_zero.mp (h ▸ mul_ne_zero az (cast_ne hn))
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_pos.mpr mz).ne' p hp.ne_one
  obtain ⟨d₁,d₁'⟩ := den_cancel hp g c hn h
  obtain ⟨d₂,d₂'⟩ := divr_abs (R := L) m
  obtain ⟨d₃,d₃'⟩ := den_cancel hp g c (n := u) hu
    (show (p:ℍ)^k*u = m.natAbs by rw [he,Nat.cast_mul,Nat.cast_pow])
  exact ⟨k, (d₁.trans d₂).trans d₃', (d₃.trans d₂').trans d₁'⟩

private lemma least_divisor (D : Set ℝ) (hD : D.Nonempty) (hm : ∀ a ∈ D, (a:ℍ) ∈ L) :
    ∃ d ∈ D, ∀ a ∈ D, DivR L d a := by
  classical
  by_cases hn : ∃ a ∈ D, a ≠ 0
  swap
  · push Not at hn
    obtain ⟨d,hd⟩ := hD
    refine ⟨d,hd,fun a ha => ?_⟩
    rw [hn a ha,Quaternion.coe_zero]
    exact divr_zero
  have he : ∃ k : ℕ, ∃ d ∈ D, DivR L d ((p:ℍ)^k) := by
    obtain ⟨a,ha,az⟩ := hn
    obtain ⟨k,h,_⟩ := associate hp g c (hm a ha) az
    exact ⟨k,a,ha,h⟩
  obtain ⟨d,hd,h⟩ := Nat.find_spec he
  refine ⟨d,hd,fun a ha => ?_⟩
  by_cases hz : a = 0
  · rw [hz,Quaternion.coe_zero]
    exact divr_zero
  obtain ⟨k,ha₁,ha₂⟩ := associate hp g c (hm a ha) hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' he (m := k) ⟨a,ha,ha₁⟩)
  rw [pow_add] at ha₂
  exact (h.mul (pow_mem (natCast_mem _ _) j)).trans ha₂

private lemma split (hx : x ∈ L) :
    x = (x.re:ℍ) ∨ (qi ∈ L ∧ x = x.re + x.imI * qi) := by
  obtain ⟨n,hn,hm⟩ := hx
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp (cast_ne hn))
  rw [nsmul_eq_mul, Color.mem_intCoeff, mem_qIntI_iff] at hm
  obtain ⟨⟨_,_,hj,hk⟩,hi⟩ := hm
  simp [nz] at hj hk hi
  by_cases hz : x.imI = 0
  · exact Or.inl (by ext <;> simp [hj,hk,hz])
  · right
    refine ⟨QSubring.le_denom _ _ ?_, by ext <;> simp [hj,hk]⟩
    obtain ⟨hc,hg⟩ := hi hz
    rw [hc,Color.intCoeff_M hg]
    exact qi_mem_qIntI

private lemma hasPivots_local (h2 : p ≠ 2) : HasPivots L := by
  intro D hD hm
  obtain ⟨d,hd,h⟩ := least_divisor hp g c D hD hm
  refine ⟨d,hd,fun x hx _ hpair => ?_⟩
  have h2' : 2 ∈ den hp := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  have h4 : 4 ∈ den hp := mul_mem h2' h2'
  have pair (y) (hy : y ∈ L) : DivR L d (x*y).re := by
    obtain ⟨a,ha,b,hb,e⟩ := hpair y hy
    refine ((h a ha).sub (h b hb)).trans (den_cancel hp g c h4 ?_).2
    rw [← Quaternion.coe_sub,e,mul_comm (4:ℝ),Quaternion.coe_mul]
    rw [← Quaternion.coe_natCast]; norm_num
  have real : DivR L d x.re := by simpa only [mul_one] using pair 1 (one_mem _)
  change DivR L d x
  rcases split hp g c hx with he | ⟨hq,he⟩
  · rwa [he]
  · have imag : DivR L d x.imI := by simpa using pair (-qi) (neg_mem hq)
    rw [he]
    exact real.add (imag.mul hq)

variable {ι : Type} {g : Prop} {col : ι → Color} {A : HMat ι}

/-- Integral diagonalization on given axes, with inverse up to a positive
integer coprime to an odd prime of choice. -/
public lemma Integral.exists_diag_p_on (hA : A.Integral g col) (s : Finset ι)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧ B.On s ∧ C.On s ∧
      B * C = n • QMat.diagId s ∧ C * B = n • QMat.diagId s ∧
      (A.pull B).Diagonal := by
  have hg : A.Graded (fun k => (Color.intCoeff g k).denom (den hp)) col :=
    hA.mono fun _ => QSubring.le_denom _ _
  obtain ⟨P,hP,hd⟩ := hg.exists_diag_of_hasPivots s (fun k => hasPivots_local hp g k h2)
  obtain ⟨R,hR,hPR,hRP⟩ := hP.symm
  obtain ⟨i,hi,gi⟩ := hP.graded.clear_denom
  obtain ⟨j,hj,gj⟩ := hR.graded.clear_denom
  have h : ¬p ∣ i*j := (mul_mem hi hj : i*j ∈ den hp)
  refine ⟨_,_,i*j, Nat.pos_of_ne_zero (fun e => h (by rw [e]; exact dvd_zero _)),
    h, gi, gj, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ i, ← Nat.cast_smul_eq_nsmul ℝ j,
    ← Nat.cast_smul_eq_nsmul ℝ (i*j), Nat.cast_mul]
  refine ⟨hP.on.smul _, hR.on.smul _, ?_, ?_, ?_⟩
  · rw [QMat.smul_mul, QMat.mul_smul, hPR, mul_smul]
  · rw [QMat.mul_smul, QMat.smul_mul, hRP, mul_smul]
  · have e : A.pull ((i:ℝ) • P) = (i:ℝ) • (i:ℝ) • A.pull P := by
      apply mat_injective
      rw [mat_pull,QMat.adj_smul,QMat.mul_smul,QMat.smul_mul,QMat.smul_mul,
        mat_smul,mat_smul,mat_pull]
    rw [e]; exact (hd.smul _).smul _

/-- Integral diagonalization with inverse up to a positive integer coprime
to an odd prime of choice. -/
public lemma Integral.exists_diag_p [Finite ι] (hA : A.Integral g col)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧
      B * C = n • (1 : QMat ι ι) ∧ C * B = n • (1 : QMat ι ι) ∧
      (A.pull B).Diagonal := by
  let := Fintype.ofFinite ι
  simpa only [QMat.on_univ,QMat.diagId_univ,true_and] using
    hA.exists_diag_p_on Finset.univ hp h2

end OAI.NumberTheory.BSD.RADCOM.HMat
