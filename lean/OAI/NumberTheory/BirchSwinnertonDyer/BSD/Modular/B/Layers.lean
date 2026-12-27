module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Jet

/-!
# The finite jet group

We prove all the uniform-group facts needed here for Jet.
Everything works also at 2 (our principal congruence group starts at p²).
Digit arguments by first order approximation; we only need the cardinality
**lower** bound so prove this directly by injection.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


open Auto

namespace Layer

variable {p : Primes} {n k : ℕ}
abbrev M (p : Primes) := Matrix (Fin 2) (Fin 2) ℤ_[p]
private abbrev red (p : Primes) (n : ℕ) : M p →+* Matrix (Fin 2) (Fin 2) (ZMod ((p:ℕ)^n)) :=
  (PadicInt.toZModPow n).mapMatrix
variable {g h : GL2 ℤ_[p]} {A B : M p}


private lemma red_eq : red p n A = red p n B ↔
    ∀ i j, (↑p : ℤ_[p])^n ∣ A i j - B i j := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  change (PadicInt.toZModPow n (A i j) = PadicInt.toZModPow n (B i j)) ↔ _
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private lemma ball : g ∈ glBall p n ↔ red p n g.mat = red p n 1 := by
  rw [glBall, MonoidHom.mem_ker, ← GL2.mat_injective.eq_iff, GL2.mat_one, map_one]
  rfl

end Layer

open Layer

lemma glBall_anti {p : Primes} : Antitone (glBall p) := by
  intro m n h g hg
  rw [ball,red_eq] at hg ⊢
  exact fun i j => dvd_trans (pow_dvd_pow _ h) (hg i j)

namespace Layer
variable {p : Primes} {n k : ℕ} {g h : GL2 ℤ_[p]} {A B : M p}

private def lin (n : ℕ) (A : M p) : M p := 1 + (p : ℕ)^n • A

private lemma lin_eq :
    red p (n+k) (lin n A) = red p (n+k) (lin n B) ↔ red p k A = red p k B := by
  rw [red_eq,red_eq]
  have h : (↑p : ℤ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  simp only [lin,Matrix.add_apply,Matrix.smul_apply,add_sub_add_left_eq_sub]
  simp only [nsmul_eq_mul,Nat.cast_pow,← mul_sub,pow_add,mul_dvd_mul_iff_left h]

private lemma ball_repr (hg : g ∈ glBall p n) : ∃ A, g.mat = lin n A := by
  rw [ball,red_eq] at hg
  choose a ha using hg
  refine ⟨Matrix.of a,?_⟩
  ext i j
  rw [lin,Matrix.add_apply,Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow,Matrix.of_apply,
    ← ha]
  abel

private lemma red_kill (A : M p) (h : k ≤ n) : red p k ((p:ℕ)^n • A) = 0 := by
  rw [← map_zero (red p k),red_eq]
  intro i j
  rw [Matrix.zero_apply,sub_zero,Matrix.smul_apply,nsmul_eq_mul,Nat.cast_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _

/-- Approximation to k digits. -/
private def Lead (n k : ℕ) (g : GL2 ℤ_[p]) (A : M p) :=
  red p (n+k) g.mat = red p (n+k) (lin n A)

private lemma Lead.ball (hg : Lead n k g A) : g ∈ glBall p n := by
  rw [Layer.ball]
  trans red p n (lin n A)
  · exact red_eq.mpr fun i j => dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+k))
      (red_eq.mp hg i j)
  rw [lin,map_add,red_kill _ le_rfl,add_zero]

private lemma Lead.mul (hg : Lead n k g A) (hh : Lead n k h B) (hk : k ≤ n) :
    Lead n k (g*h) (A+B) := by
  unfold Lead
  rw [GL2.mat_mul,map_mul,hg,hh,← map_mul]
  unfold lin
  rw [add_mul,mul_add,mul_add,mul_one,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
    ← mul_nsmul',← pow_add,map_add,map_add _ (_ • A),red_kill (A*B) (by omega)]
  simp only [smul_add,map_add]; abel

private lemma Lead.pow (hg : Lead n k g A) (hk : k ≤ n) (i : ℕ) :
    Lead n k (g^i) (i • A) := by
  induction i with
  | zero => simp [Lead,GL2.mat_one,lin]
  | succ i ih => rw [pow_succ,succ_nsmul]; exact ih.mul hg hk

private lemma Lead.same (hg : Lead n k g A) (hh : Lead n k h A) :
    g⁻¹*h ∈ glBall p (n+k) := by
  rw [glBall,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  exact GL2.mat_injective (hg.trans hh.symm)

private lemma Lead.step (hg : Lead n 1 g A) (hn : 2 ≤ n) :
    Lead (n+1) 1 (g^(p:ℕ)) A := by
  obtain ⟨B,hB⟩ := ball_repr hg.ball
  have e : red p 1 B = red p 1 A := by
    unfold Lead at hg
    rwa [hB,lin_eq] at hg
  have hw : Lead n 2 g B := by rw [Lead,hB]
  have hb := hw.pow hn p.val
  unfold Lead at hb ⊢
  rw [show n+2=n+1+1 by omega,show lin n ((p:ℕ) • B) = lin (n+1) B by
    rw [lin,lin,pow_succ,mul_nsmul']] at hb
  rw [hb,lin_eq,e]

private lemma Lead.raise (hg : Lead 2 1 g A) (i : ℕ) :
    Lead (i+2) 1 (g^(p:ℕ)^i) A := by
  induction i with
  | zero => rw [pow_zero,pow_one]; exact hg
  | succ i ih => rw [pow_succ,pow_mul]; exact ih.step (by omega)

private lemma lin_unit (A : M p) : IsUnit (lin 2 A).det := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,RingHom.mem_ker,
    RingHom.map_det,lin,map_add,map_one,map_nsmul]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p),Nat.cast_pow,CharP.cast_eq_zero]
  simp

private def push (A : M p) : glBall p 2 :=
  ⟨GL2.mk _ (lin_unit A), Lead.ball (k := 1) (A := A) rfl⟩


private lemma descend {m : ℕ} (H : Subgroup (glBall p 2))
    (deep : ∀ g : glBall p 2, g.val ∈ glBall p m → g ∈ H)
    (full : ∀ A : M p, ∃ g : glBall p 2, Lead 2 1 g A ∧ g^((p:ℕ)^n) ∈ H) :
    ∀ g : glBall p 2, g.val ∈ glBall p (n+2) → g ∈ H := by
  suffices ∀ i, n ≤ i → ∀ g : glBall p 2, g.val ∈ glBall p (i+2) → g ∈ H from this n le_rfl
  intro i
  by_cases hi : m < i
  · exact fun _ g hg => deep g (glBall_anti (by omega) hg)
  replace hi : i ≤ m := by omega
  induction hi using Nat.decreasingInduction with
  | self => exact fun _ g hg => deep g (glBall_anti (by omega) hg)
  | of_succ i _ ih =>
    intro h g hg
    obtain ⟨A,hA⟩ := ball_repr hg
    obtain ⟨k,hk,hH⟩ := full A
    have wh : k^((p:ℕ)^i) ∈ H := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add,pow_mul]
      exact H.pow_mem hH _
    rw [← mul_inv_cancel_left (k^((p:ℕ)^i)) g]
    refine H.mul_mem wh (ih (by omega) _ ?_)
    exact (hk.raise i).same (by rw [Lead,hA])


private def basis (p : Primes) : Fin 3 → M p :=
  ![!![1,0;0,0], !![0,1;0,0], !![0,0;1,0]]

private lemma push_scalar : (push (1 : M p)).val ∈ GL2.scalar.range := by
  let u : ℤ_[p] := 1 + (↑p)^2
  have hu : IsUnit u := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod,RingHom.mem_ker]
    simp [u]
  refine ⟨hu.unit, GL2.ext fun i j => ?_⟩
  simp only [GL2.scalar_apply,IsUnit.unit_spec,push,GL2.mat_mk,lin,Matrix.add_apply,
    Matrix.one_apply,Matrix.smul_apply]
  split <;> simp [u]

private def Hits (H : Subgroup (glBall p 2)) (A : M p) :=
  ∃ g : glBall p 2, Lead 2 1 g A ∧ g ∈ H

private lemma hits_all (H : Subgroup (glBall p 2))
    (he : ∀ i, push (basis p i) ∈ H) (hu : push 1 ∈ H) (A : M p) :
    Hits H A := by
  have add {A B} (h : Hits H A) (k : Hits H B) : Hits H (A+B) := by
    obtain ⟨g,hg,eg⟩ := h
    obtain ⟨f,hf,ef⟩ := k
    exact ⟨g*f,hg.mul hf (by decide), H.mul_mem eg ef⟩
  have mul (t : ℤ_[p]) {A} (ha : push A ∈ H) : Hits H (t • A) := by
    let c := (PadicInt.toZModPow 1 t).val
    have h : Lead 2 1 (push A) A := rfl

    refine ⟨push A ^ c, Eq.trans (h.pow (by decide) c) (lin_eq.mpr ?_), H.pow_mem ha c⟩
    ext i j
    simp only [red,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply]
    rw [nsmul_eq_mul,smul_eq_mul,map_mul,map_mul,map_natCast]
    dsimp [c]
    rw [ZMod.natCast_zmod_val]
  have e : A = (A 0 0 - A 1 1) • basis p 0 + (A 0 1) • basis p 1 +
      A 1 0 • basis p 2 + A 1 1 • (1 : M p) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [basis]
  rw [e]
  exact add (add (add (mul _ (he _)) (mul _ (he _))) (mul _ (he _))) (mul _ hu)

end Layer


variable {p : Primes} {m n : ℕ}

/-- A subgroup containing some ball and all p^n-th powers. -/
lemma glBall_power (H : Subgroup (glBall p 2))
    (deep : ∀ g : glBall p 2, g.val ∈ glBall p m → g ∈ H)
    (power : ∀ g, g^((p:ℕ)^n) ∈ H) :
    ∀ g : glBall p 2, g.val ∈ glBall p (n+2) → g ∈ H :=
  descend H deep (fun A => ⟨push A,rfl,power _⟩)

namespace Jet

lemma proj_deep (g : glBall p 2) (hg : g.val ∈ glBall p (m+2)) : proj p m g = 1 :=
  (proj_eq_one ..).mpr (Subgroup.mem_sup_right hg)

lemma exponent (x : Jet p m) : x^((p:ℕ)^m) = 1 := by
  obtain ⟨g,rfl⟩ := proj_surjective p m x
  obtain ⟨A,h⟩ := ball_repr g.property
  have hw : Lead 2 1 g A := by rw [Lead,h]
  rw [← map_pow]
  exact proj_deep _ (hw.raise m).ball

private lemma deep (H : Subgroup (Jet p m)) (g : glBall p 2)
    (hg : g.val ∈ glBall p (m+2)) : g ∈ H.comap (proj p m) := by
  rw [Subgroup.mem_comap,proj_deep g hg]; exact H.one_mem

def gen (p : Primes) (m : ℕ) (i : Fin 3) : Jet p m := proj p m (push (basis p i))

lemma generates (H : Subgroup (Jet p m)) (h : ∀ i, gen p m i ∈ H)
    (x : Jet p m) : x ∈ H := by

  obtain ⟨g,rfl⟩ := proj_surjective p m x
  refine descend _ (deep H) (n := 0) ?_ g g.property
  intro A
  simp only [pow_zero,pow_one]
  refine hits_all (H.comap (proj p m)) h ?_ A
  have : proj p m (push 1) = 1 :=
    (proj_eq_one ..).mpr (Subgroup.mem_sup_left push_scalar)
  rw [Subgroup.mem_comap,this]; exact H.one_mem

lemma powerful (H : Subgroup (Jet p m)) (h : ∀ x, x^((p:ℕ)^2) ∈ H)
    (x y : Jet p m) : (x*y)⁻¹ * (y*x) ∈ H := by
  obtain ⟨g,rfl⟩ := proj_surjective p m x
  obtain ⟨f,rfl⟩ := proj_surjective p m y
  rw [← map_mul, ← map_inv, ← map_mul, ← map_mul]
  refine glBall_power _ (deep H) (n := 2) ?_ _ ?_
  · intro x
    rw [Subgroup.mem_comap,map_pow]; exact h _
  · obtain ⟨A,hA⟩ := ball_repr g.property
    obtain ⟨B,hB⟩ := ball_repr f.property
    have hg : Lead 2 2 g A := by rw [Lead,hA]
    have hf : Lead 2 2 f B := by rw [Lead,hB]
    apply (hg.mul hf le_rfl).same
    rw [add_comm]; exact hf.mul hg le_rfl


private lemma normalize (g f : glBall p 2) (hg : g.val 1 1 = 1) (hf : f.val 1 1 = 1)
    (h : proj p m g = proj p m f) :
    red p (m+2) g.val.mat = red p (m+2) f.val.mat := by
  let r := PadicInt.toZModPow (p := p.val) (m+2)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, proj_eq_one] at h
  obtain ⟨_, ⟨u,rfl⟩, z,hz,e⟩ := Subgroup.mem_sup_of_normal_right.mp h
  have hz' : GL2.map r z = 1 := hz
  have w := congrArg (GL2.map r) e
  rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul,map_mul,map_inv,hz',
    mul_one, GL2.map_scalar,eq_inv_mul_iff_mul_eq] at w
  have e' := congrArg (fun a : GL2 _ => a 1 1) w
  simp [GL2.mul_apply,hg,hf] at e'
  have : Units.map r.toMonoidHom u = 1 := Units.ext e'
  rw [this,map_one,mul_one] at w
  exact congrArg GL2.mat w


lemma card_lower (p : Primes) (m : ℕ) : ((p:ℕ)^m)^3 ≤ Nat.card (Jet p m) := by
  let A (x : Fin 3 → ZMod ((p:ℕ)^m)) : M p :=
    !![(x 0).val,(x 1).val; (x 2).val,0]
  have norm (x) : (push (A x)).val 1 1 = 1 := by
    simp only [push,GL2.mat_mk,lin, Matrix.add_apply,Matrix.smul_apply]
    simp [A]
  have sz : Nat.card (Fin 3 → ZMod ((p:ℕ)^m)) = ((p:ℕ)^m)^3 := by
    simp [Nat.card_eq_fintype_card,ZMod.card]
  rw [← sz]
  refine Nat.card_le_card_of_injective (fun x => proj p m (push (A x))) (fun {x y} h => ?_)
  have w := normalize _ _ (norm x) (norm y) h
  simp only [push,GL2.mat_mk] at w
  rw [add_comm m,lin_eq] at w
  rw [← Matrix.ext_iff] at w
  simp only [red,RingHom.mapMatrix_apply,Matrix.map_apply] at w
  funext i; fin_cases i
  · simpa [A,-ZMod.natCast_val,ZMod.natCast_zmod_val] using w 0 0
  · simpa [A,-ZMod.natCast_val,ZMod.natCast_zmod_val] using w 0 1
  · simpa [A,-ZMod.natCast_val,ZMod.natCast_zmod_val] using w 1 0

end Jet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
