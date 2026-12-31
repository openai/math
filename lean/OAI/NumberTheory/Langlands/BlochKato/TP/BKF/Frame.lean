module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Packet

/-!
## Single BKF frame

For the cutoff 1. 'Under' means here relative to unmodified
étale coordinates (bottom cutoff). We store two scaled transition
matrices U,D with product μ^w. Effective basis in étale coordinates is
D / μ^w; actual basis D / μ^(w−n).

The leg condition says this basis becomes an honest basis on the
de Rham side, decoded by a GL matrix L. To avoid denominators, work
with M=δ^n N, where δ is the cutoff denominator (μ for cutoff 1)
and N is the de Rham matrix. Thus M D = δ^w L or M = L U.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

section
variable {ι κ : Type*} {R : Type*} [CommRing R]

def part (a b : R) : R := by
  classical
  exact if h : a ∣ b then h.choose else 0

lemma part_spec {a b : R} (h : a ∣ b) : b = a * part a b := by
  rw [part, dite_eq_left h]; exact h.choose_spec

def strip (a : R) (A : Matrix ι κ R) := A.map (part a)

lemma strip_spec {a : R} {A : Matrix ι κ R} (h : ∃ B, A = a • B) : A = a • strip a A := by
  obtain ⟨_, rfl⟩:=h
  exact Matrix.ext fun _ _ => part_spec (dvd_mul_right _ _)

lemma strip_smul {a : R} (ha : IsRegular a) (B : Matrix ι κ R) :
    strip a (a • B) = B :=
  smul_cancel ha (strip_spec ⟨B, rfl⟩).symm

variable [Fintype ι] [DecidableEq ι] {A B : Sq ι R} {a : R}

lemma pair_comm (h : A * B = a • 1) (ha : IsRegular a) : B * A = a • 1 := by
  have ht : IsRegular (A.det * B.det) := by
    rw [← Matrix.det_mul, h, Matrix.det_smul, Matrix.det_one, mul_one]
    exact ha.pow _
  apply mat_mul_cancel ht.of_mul_left A.adjugate_mul
  rw [← mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

lemma unit_pair (h : A * B = a • 1) (ha : IsUnit a) : IsUnit A :=
  unit_mat (B := back a • B) (by rw [Matrix.mul_smul, h, ← mul_smul, back_mul ha, one_smul])

end

variable {p : ℕ} [Fact p.Prime]

abbrev start : Cut := ↑(1 : ℤ)

lemma regδ (p : ℕ) [Fact p.Prime] (i) :
    IsRegular (δ p i) := IsRegular.of_ne_zero (δ_ne_zero p i)

namespace Surface
variable (S : Surface p)

abbrev d (i : Cut) (f : ℤ) := S.leg f (δ p i)

def rel (i : Cut) (f : ℤ) := part S.uniform (S.d i f)

variable {i : Cut} {f : ℤ}

lemma d_reg (i f) : IsRegular (S.d i f) := by
  rcases lt_or_ge (↑f : Cut) i with h|h
  · exact IsRegular.of_ne_zero ((S.δ_assoc h).ne_zero_iff.mpr S.xi_ne)
  · exact (S.unit_δ h).isRegular

lemma d_eq (hf : ↑f < i) : S.d i f = S.rel i f * S.uniform := by
  rw [mul_comm]
  exact part_spec (S.δ_assoc hf).symm.dvd

lemma rel_unit (hf : ↑f < i) : IsUnit (S.rel i f) := by
  obtain ⟨x, h⟩: S.d i f ∣ S.uniform := (S.δ_assoc hf).dvd
  rw [S.d_eq hf, mul_comm (S.rel ..), mul_assoc] at h
  exact isUnit_of_dvd_unit (show S.rel i f ∣ 1 from ⟨x, S.reg.left ((mul_one _).trans h)⟩) isUnit_one
end Surface

open Matrix (diagonal fromBlocks)

namespace Packet
variable {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Packet S ι}

namespace Size
variable (s : V.Size)

abbrev m := s.w - s.n
lemma mn : s.m + s.n = s.w := Nat.sub_add_cancel s.le
lemma nm : s.n + s.m = s.w := by rw [add_comm, s.mn]

abbrev weight (k : ι) := (V.wt k + s.n).toNat
abbrev diag := diagonal (fun k => S.uniform ^ s.weight k)
def raw := s.diag * V.U
def M (i f) := S.rel i f ^ s.n • s.raw

lemma raw_spec : s.raw.map S.embed = S.pi ^ s.n • V.N := by
  rw [raw, diag, V.split, Matrix.map_mul, mmap_diag, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
  congr 2
  funext k
  rw [map_pow, Pi.smul_apply, smul_eq_mul, mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ S.pi_ne]
  rw [weight, Int.toNat_of_nonneg (s.lower k)]

lemma raw_right : ∃ Y, s.raw * Y = S.uniform ^ s.w • 1 := by
  refine ⟨back V.U * diagonal (fun k => S.uniform ^ (s.w - s.weight k)), ?_⟩
  rw [raw, diag, mul_assoc, mul_back_mul V.unit_U, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
  congr 1
  funext k
  have le : s.weight k ≤ s.w := Int.toNat_le.mpr (s.upper k)
  rw [Pi.smul_apply, smul_eq_mul, mul_one, ← pow_add, Nat.add_sub_of_le le]

variable {i : Cut} {f : ℤ}

lemma M_spec (hf : ↑f < i) : (s.M i f).map S.embed = S.embed (S.d i f) ^ s.n • V.N := by
  rw [M, mmap_smul, map_pow, s.raw_spec, S.d_eq hf, map_mul, mul_pow, mul_smul]

lemma M_left (hf : ↑f < i) : ∃ Y, Y * s.M i f = S.d i f ^ s.w • 1 := by
  obtain ⟨Y, h⟩:=s.raw_right
  refine ⟨S.rel i f ^ s.m • Y, ?_⟩
  rw [M, Matrix.smul_mul, Matrix.mul_smul, pair_comm h (S.reg.pow _),
    S.d_eq hf, mul_pow, mul_smul, ← mul_smul, ← pow_add, s.mn]

lemma M_over (b : V.Column) (hf : ↑f < i) :
    (s.over b).M i f =
      fromBlocks (s.M i f) (s.M i f * b.d) 0 (S.d i f ^ s.n • 1) := by
  apply mmap_inj S.embed_inj
  rw [M_spec _ hf, Matrix.fromBlocks_map, mmap_zero, mmap_smul, mmap_one, map_pow,
    Matrix.map_mul, s.M_spec hf, Matrix.smul_mul,
    show b.over.N = fromBlocks V.N (V.N * b.d.map S.embed) 0 1 from rfl, Matrix.fromBlocks_smul, smul_zero]
  rfl
end Size

structure Frame (s : V.Size) where
  U : Sq ι (AinfC p)
  D : Sq ι (AinfC p)
  pair : D * U = μ p ^ s.w • 1
  at_leg (f : ℤ) : f < 1 → ∃ L, IsUnit L ∧
    s.M start f * D.map (S.leg f) = S.d start f ^ s.w • L

def Tate.frame (h : V.Tate) : Frame h.size where
  U := μ p • 1
  D := 1
  pair := by change _ = μ p ^ 1 • _; rw [pow_one, one_mul]
  at_leg f hf := by
    have hf' : ↑f< start := WithBot.coe_lt_coe.mpr hf
    refine ⟨back (S.rel start f) • V.U, unit_smul (back_unit (S.rel_unit hf')) V.unit_U, ?_⟩
    have hd : h.size.diag = S.uniform • 1 := by
      rw [Size.diag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      congr 1;funext i;simp [Size.weight, h.wt, size]
    rw [mmap_one, mul_one, Size.M, Size.raw, hd, Matrix.smul_mul, one_mul,
      show h.size.n = 0 from rfl, show h.size.w = 1 from rfl, pow_zero, pow_one, one_smul,
      S.d_eq hf', mul_comm, mul_smul, ← mul_smul (S.rel ..), mul_back (S.rel_unit hf'), one_smul]

variable {s : V.Size}

structure Frame.Bigger (F : Frame s) {b : V.Column} (G : Frame (s.over b)) : Prop where
  D : ∃ e, G.D = fromBlocks F.D e 0 (μ p ^ s.m • 1)
  U : ∃ e, G.U = fromBlocks F.U e 0 (μ p ^ s.n • 1)

end Packet
variable {ι κ : Type}

namespace Surface.Sees
variable {S:Surface p} (P : S.Sees)
include P

lemma congr_δ (i : Cut) (k : ℕ) {A B : Matrix ι κ (AinfC p)}
    (h : ∀ f : ℤ, ↑f < i → CongMat (S.d i f ^ k) (A.map (S.leg f)) (B.map (S.leg f))) :
    CongMat (δ p i ^ k) A B :=
  CongMat.of_entry fun a b => P.dvd_δ _ _ fun f hf => by
    rw [map_sub]
    exact ((S.δ_assoc hf).pow_pow.symm.dvd).trans ((h f hf).entry a b)

lemma factor_δ (i : Cut) (k : ℕ) {A : Matrix ι κ (AinfC p)}
    (h : ∀ f : ℤ, ↑f < i → ∃ B, A.map (S.leg f) = S.d i f ^ k • B) :
    ∃ B, A = δ p i ^ k • B := by
  simpa only [CongMat, sub_zero] using P.congr_δ i k (A := A) (B := 0) fun f hf => by
    rw [mmap_zero, CongMat, sub_zero]; exact h f hf

end Surface.Sees
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
