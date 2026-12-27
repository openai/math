module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Chart
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
open Common Hodge Cyc WeilGroup

variable {p : Nat.Primes}



open scoped TensorProduct

/-- Algebraic tensor for the two Witt actions. Compare `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Cyc/Bi.lean`,
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Residue/Residue.lean`. -/
@[no_expose] def Ax (p : Nat.Primes) := AInf p ⊗[ℤ] AInf p

@[no_expose] instance : CommRing (Ax p) :=
  inferInstanceAs (CommRing (AInf p ⊗[ℤ] AInf p))

section
open Algebra.TensorProduct

@[no_expose] def xi : AInf p →+* Ax p := (includeLeft (S := ℤ)).toRingHom
@[no_expose] def yi : AInf p →+* Ax p := includeRight.toRingHom

variable {R : Type*} [Ring R] {x y : AInf p →+* R} (h : ∀ a b, Commute (x a) (y b))

@[no_expose] def Ax.lift : Ax p →+* R :=
  (Algebra.TensorProduct.lift x.toIntAlgHom y.toIntAlgHom h).toRingHom

theorem Ax.lift_xi (a) : lift h (xi a) = x a := by
  change Algebra.TensorProduct.lift _ _ h (includeLeft (S := ℤ) a) = _
  simp

theorem Ax.lift_yi (a) : lift h (yi a) = y a := by
  change Algebra.TensorProduct.lift _ _ h (includeRight a) = _
  simp


-- As in Bi.induction
theorem Ax.induction {P : Ax p → Prop} (zero : P 0)
    (prod : ∀ a b, P (xi a * yi b)) (add : ∀ z w, P z → P w → P (z+w)) (z) : P z := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset z
  refine Finset.sum_induction _ P add zero ?_
  rintro ⟨a, b⟩ _
  have e : xi a * yi b = a ⊗ₜ[ℤ] b :=
    (Algebra.TensorProduct.tmul_mul_tmul (R := ℤ) a 1 1 b).trans (by simp)
  exact e ▸ prod a b
end

def X : TiltInt p →*₀ Ax p := xi.toMonoidWithZeroHom.comp AInf.teich
def Y : TiltInt p →*₀ Ax p := yi.toMonoidWithZeroHom.comp AInf.teich

/-- A difference of axis monomials. -/
def gap (a b : TiltInt p) := X a - Y b

/-- Step generator (used for inertia). -/
def step (z : Chart p) (i : WeilGroup p) := gap (i.hatTilt z.t) z.t

structure Cell (p : Nat.Primes) where
  M : Type*
  [add : AddCommGroup M]
  [module : Module (Ax p) M]
  xt : ℝ → Submodule (Ax p) M
  yt : ℝ → Submodule (Ax p) M
  xanti : Antitone xt
  yanti : Antitone yt

attribute [instance] Cell.add Cell.module

namespace Cell

open scoped Pointwise

variable (C : Cell p)

/-- Lattice (two-depth window tail). -/
def L (d e : ℝ) := C.xt d ⊓ C.yt e

/-- Noise, generating the receding tail topology. -/
def E (d : ℝ) := C.xt d ⊔ C.yt d

theorem Lanti {a b c d} (h : a ≤ c) (k : b ≤ d) : C.L c d ≤ C.L a b :=
  inf_le_inf (C.xanti h) (C.yanti k)

theorem Eanti : Antitone C.E := fun _ _ h => sup_le_sup (C.xanti h) (C.yanti h)

theorem highX {D d e} (h : D ≤ d) : C.L d e ≤ C.E D :=
  le_trans inf_le_left ((C.xanti h).trans le_sup_left)

theorem highY {D d e} (h : D ≤ e) : C.L d e ≤ C.E D :=
  le_trans inf_le_right ((C.yanti h).trans le_sup_right)

structure Complete : Prop where
  sep {x} : (∀ D, x ∈ C.E D) → x = 0
  closed {x} {z : Ax p} {d e} :
    (∀ D, x ∈ z • C.L d e ⊔ C.E D) → x ∈ z • C.L d e
  xinj {a : TiltInt p} (h : a ≠ 0) : Function.Injective (fun x : C.M => X a • x)
  yinj {b : TiltInt p} (h : b ≠ 0) : Function.Injective (fun x : C.M => Y b • x)
  xlat {a : TiltInt p} {r : ℝ} (h : v a = ↑r) (d e) :
    X a • C.L d e = C.L (d + r) e
  ylat {b : TiltInt p} {r : ℝ} (h : v b = ↑r) (d e) :
    Y b • C.L d e = C.L d (e + r)

end Cell

open scoped Pointwise
variable {C D : Cell p}

/-- Propagation with depth factor `l` under a coarse step granularity `p^k`.
It suffices to use integral powers divisible by `p^k`, **and**
to propagate only to step exponents strictly below `l` times the original one. -/
structure Flows (l : ℝ) (k : ℕ) (f : C.M →+ D.M) : Prop where
  pos : 0 < l
  lat {x a b} (h : x ∈ C.L a b) : f x ∈ D.L (l*a) (l*b)
  move {x a b} (h : x ∈ C.L a b) (z : Chart p) (i : WeilGroup p) (hi : i.deg = 0)
    {m n : ℕ} (hm : (p:ℕ)^k ∣ m) (hn : (p:ℕ)^k ∣ n) (lt : n < l*m) :
    f (step z i ^ m • x) ∈ step z i ^ n • D.L (l*a) (l*b)

/-- Output is killed by a scalar, on every lattice. -/
def Dead (f : C.M →+ D.M) (z : Ax p) : Prop :=
  ∀ ⦃x a b⦄, x ∈ C.L a b → z • f x = 0

/-- The alternative: vanishing or Witt semilinearity on the first axis,
over all lattices. -/
structure Rigid (l : ℝ) (f : C.M →+ D.M) : Prop where
  off (h : ∀ k : ℤ, l ≠ (p:ℝ)^k) {x a b} (hx : x ∈ C.L a b) : f x = 0
  aligned {k : ℤ} (h : l = (p:ℝ)^k) (z : AInf p)
    {x a b} (hx : x ∈ C.L a b) :
    f (xi z • x) = xi ((AInf.phi ^ k) z) • f x

section

/-! Reduction modulo p in the symbolic ring. -/

abbrev mp := Ideal.Quotient.mk (Ideal.span {(p : Ax p)})

theorem mp_eq (a b : Ax p) : mp a = mp b ↔ (p : Ax p) ∣ a - b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem mp_fresh {n : ℕ} (hn : ∃ k : ℕ, n = (p:ℕ)^k) (a b : Ax p) :
    mp (a^n - b^n) = mp ((a-b)^n) := by
  rcases hn with ⟨k, rfl⟩
  rw [map_sub, map_pow, map_pow, map_pow, map_sub]
  nontriviality (Ax p ⧸ Ideal.span {(p:Ax p)})
  have : CharP (Ax p ⧸ Ideal.span {(p:Ax p)}) (p:ℕ) :=
    (CharP.charP_iff_prime_eq_zero p.2).mpr (by
      rw [← map_natCast mp]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  exact (sub_pow_char_pow ..).symm

private theorem mp_teich (g : AInf p →+* Ax p) (a b : TiltInt p) :
    mp (g (AInf.teich a) - g (AInf.teich b)) = mp (g (AInf.teich (a-b))) := by
  rw [mp_eq, ← map_sub, ← map_sub, ← map_natCast g]
  apply map_dvd
  simp [← AInf.red_eq_zero]

theorem mp_X (a b : TiltInt p) : mp (X a - X b) = mp (X (a-b)) :=
  mp_teich xi a b

theorem mp_Y (a b : TiltInt p) : mp (Y a - Y b) = mp (Y (a-b)) :=
  mp_teich yi a b

/-- Element killed by p. -/
def Mute (x : C.M) : Prop := (p : Ax p) • x = 0

theorem Mute.smul {x : C.M} (hx : Mute x) (z : Ax p) : Mute (z • x) := by
  unfold Mute at *
  rw [smul_comm, hx, smul_zero]

theorem Mute.sub {x y : C.M} (hx : Mute x) (hy : Mute y) : Mute (x - y) := by
  unfold Mute at *
  rw [smul_sub, hx, hy, sub_self]

theorem Mute.replace {x : C.M} (hx : Mute x) {a b : Ax p} (h : mp a = mp b) :
    a • x = b • x := by
  obtain ⟨c,hc⟩ := (mp_eq ..).mp h
  rw [← sub_eq_zero, ← sub_smul, hc, mul_smul]
  exact hx.smul c

variable {f : C.M →+ D.M} {x : C.M} {d e : ℝ}

theorem Dead.mute (hf : Dead f p) (hx : x ∈ C.L d e) : Mute (f x) := hf hx

theorem Dead.replace (hf : Dead f p) (hx : x ∈ C.L d e) {a b : Ax p} (h : mp a = mp b) :
    f (a • x) = f (b • x) := by
  obtain ⟨c,hc⟩ := (mp_eq ..).mp h
  rw [← sub_eq_zero, ← map_sub, ← sub_smul, hc, mul_smul, Nat.cast_smul_eq_nsmul,
    map_nsmul, ← Nat.cast_smul_eq_nsmul (Ax p)]
  exact hf (Submodule.smul_mem _ _ hx)

end

section

variable {z : Ax p} {S : Submodule (Ax p) C.M} {x : C.M}

theorem in_image : x ∈ z • S ↔ ∃ b ∈ S, z • b = x :=
  Submodule.mem_smul_pointwise_iff_exists ..

private theorem in_iff (h : Function.Injective (fun x : C.M => z • x)) :
    z • x ∈ z • S ↔ x ∈ S := by
  rw [in_image]
  simp [show ∀ b, z • b = z • x ↔ b = x from fun _ => h.eq_iff]

namespace Cell.Complete

variable (H : C.Complete) {a : TiltInt p} {d e r : ℝ}
include H

theorem x_iff (h : v a = ↑r) :
    X a • x ∈ C.L (d+r) e ↔ x ∈ C.L d e := by
  rw [← H.xlat h]
  exact in_iff (H.xinj (ne_zero_of_v h))

theorem y_iff (h : v a = ↑r) :
    Y a • x ∈ C.L d (e+r) ↔ x ∈ C.L d e := by
  rw [← H.ylat h]
  exact in_iff (H.yinj (ne_zero_of_v h))

theorem xp_iff (h : v a = ↑r) (n : ℕ) :
    X a ^ n • x ∈ C.L (d+n*r) e ↔ x ∈ C.L d e := by
  rw [← map_pow]
  exact H.x_iff (v_pow h n)

theorem yp_iff (h : v a = ↑r) (n : ℕ) :
    Y a ^ n • x ∈ C.L d (e+n*r) ↔ x ∈ C.L d e := by
  rw [← map_pow]
  exact H.y_iff (v_pow h n)

theorem xpre (h : v a = ↑r) (hx : x ∈ C.L d e) (n : ℕ) :
    ∃ y ∈ C.L (d-n*r) e, X a ^ n • y = x := by
  rwa [← in_image, ← map_pow, H.xlat (v_pow h n), sub_add_cancel]

theorem ypre (h : v a = ↑r) (hx : x ∈ C.L d e) (n : ℕ) :
    ∃ y ∈ C.L d (e-n*r), Y a ^ n • y = x := by
  rwa [← in_image, ← map_pow, H.ylat (v_pow h n), sub_add_cancel]

theorem xdeep {s : ℝ} (h : ↑(s-d) ≤ v a) (hx : x ∈ C.L d e) :
    X a • x ∈ C.L s e := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨r,hr⟩ := v_real ha
  rw [hr, WithTop.coe_le_coe] at h
  exact C.Lanti (by linarith) le_rfl ((H.x_iff hr).mpr hx)

theorem ydeep {s : ℝ} (h : ↑(s-e) ≤ v a) (hx : x ∈ C.L d e) :
    Y a • x ∈ C.L d s := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨r,hr⟩ := v_real ha
  rw [hr, WithTop.coe_le_coe] at h
  exact C.Lanti le_rfl (by linarith) ((H.y_iff hr).mpr hx)

end Cell.Complete

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.R
