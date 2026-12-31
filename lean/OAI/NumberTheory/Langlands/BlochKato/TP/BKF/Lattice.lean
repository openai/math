module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Frame
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Colon
import OAI.NumberTheory.Langlands.Witt.Adic
import OAI.NumberTheory.Langlands.WittVector.Unit
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
## Constructing a BKF frame

Evaluate drilled periods at X=0 to obtain matrices H,J in the shore ring.
They have compositions μ^w, and legwise give a basis after scaling.
Lift over A up to p-powers modulo μ^(2w), and use the two-generator
trick. Check the basis criterion at each leg directly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

section
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
public lemma mmap_clear {ι κ : Type*} [Finite ι] [Finite κ]
    (x : R) [IsLocalization.Away x T] (A : Matrix ι κ T) :
    ∃ (l : ℕ) (B : Matrix ι κ R), B.map (algebraMap R T) = algebraMap R T x ^ l • A := by
  obtain ⟨⟨_, l, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers x) (fun t : ι × κ => A t.1 t.2)
  refine ⟨l, mmap_lift _ fun i j => ?_⟩
  rw [Matrix.smul_apply, ← map_pow, IsScalarTower.algebraMap_smul]
  exact h (i, j)
end

variable {p : ℕ} [Fact p.Prime] {S : Surface p}
variable {ι κ : Type}

namespace Surface.Sees
variable (P : S.Sees)
include P

lemma multi_approx [Finite ι] [Finite κ] (k : ℕ)
    (C : Matrix ι κ S.C)
    (h : ∀ f : ℤ, f < 1 → ∃ B : Matrix ι κ S.O, B.map S.embed = C.map (S.j f)) :
    ∃ (A : Matrix ι κ (AinfC p)) (l : ℕ), ∀ f : ℤ, f < 1 →
      ∀ (B : Matrix ι κ S.O), B.map S.embed = C.map (S.j f) →
        CongMat (S.d start f ^ k) (A.map (S.leg f)) ((p : S.O) ^ l • B) := by
  obtain ⟨C, rfl⟩ := mmap_lift S.shore.subtype (A := C) (fun i j => by
    refine ⟨⟨_, ?_⟩, rfl⟩
    intro f hf
    obtain ⟨B, he⟩ := h f hf
    rw [show S.j f (C i j) = S.embed (B i j) from Matrix.ext_iff.mpr he.symm i j]
    exact (B i j).property)
  obtain ⟨Q, hQ⟩ := (P.touch_mu k).mat C
  obtain ⟨l, A, hA⟩ := mmap_clear (p : AinfC p) Q
  rw [map_natCast] at hA
  refine ⟨A, l, fun f hf B hb => ?_⟩
  have hb : B = C.map (S.inlet hf) := mmap_inj S.embed_inj hb
  have h0 := hQ.symm.map (S.inlet hf)
  rw [mmap_flat (S.inlet_land hf), S.inlet_land, map_pow] at h0
  change CongMat _ ((A.map (algebraMap _ (AQ p))).map (S.edge f)) _
  rw [hA, mmap_smul, map_pow, map_natCast, hb]
  exact h0.smul _
end Surface.Sees

namespace Packet
variable [Fintype ι] [DecidableEq ι] {V : Packet S ι}

lemma Size.forward (s : V.Size) {f : ℤ} (hf : f < 1)
    {Y} (hy : Y * s.M start f = S.d start f ^ s.w • 1)
    {C : Matrix ι κ S.C} {D T : Matrix ι κ S.O}
    (h : V.N * C.map (S.j f) + V.N * D.map S.embed = T.map S.embed) :
    (Y * T - S.d start f ^ s.m • D).map S.embed = (S.ac (μ p) ^ s.m • C).map (S.j f) := by
  have hf' : ↑f< start := WithBot.coe_lt_coe.mpr hf
  have he : Y.map S.embed * V.N = S.embed (S.d start f) ^ s.m • 1 := by
    apply smul_cancel ((S.δ_unit start |>.map (S.j f) |>.pow s.n).isRegular)
    rw [show S.j f (S.ca (incQ p (δ p start))) = S.embed (S.d start f) from S.j_ca _ _]
    rw [← Matrix.mul_smul, ← s.M_spec hf', ← Matrix.map_mul, hy,
      mmap_smul, mmap_one, map_pow, ← mul_smul, ← pow_add, s.nm]
  rw [mmap_sub, mmap_smul, map_pow, mmap_smul, map_pow,
    show S.j f (S.ac (μ p)) = S.embed (S.d start f) from S.j_ca _ _,
    Matrix.map_mul, ← h, ← Matrix.mul_add, ← Matrix.mul_assoc, he,
    Matrix.smul_mul, Matrix.one_mul, smul_add, add_sub_cancel_right]

lemma Size.backward (s : V.Size) {f : ℤ} (hf : f < 1)
    {C : Matrix κ ι S.C} {T : Matrix κ ι S.O}
    (h : T.map S.embed * V.N = C.map (S.j f)) :
    (T * s.M start f).map S.embed = (S.ac (μ p) ^ s.n • C).map (S.j f) := by
  rw [Matrix.map_mul, s.M_spec (WithBot.coe_lt_coe.mpr hf), Matrix.mul_smul, h, mmap_smul, map_pow,
    show S.j f (S.ac (μ p)) = S.embed (S.d start f) from S.j_ca _ _]

open Polynomial (C)

lemma drill (V : Packet S ι) :
    ∃ A : Sq ι S.C, IsUnit A ∧ ∀ f, Based S.embed (V.N * A.map (S.j f)) := by
  refine ⟨(V.P 1).map (Polynomial.constantCoeff), mmap_unit _ (V.unit_P _), fun f => ?_⟩
  let L := (V.L f).map (cv (S.change 1) (-S.center f))
  refine ⟨L.map Polynomial.constantCoeff, mmap_unit _ (mmap_unit _ (V.unit_L _)), ?_⟩
  have z {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (x) :
      g (Polynomial.constantCoeff x) = Polynomial.constantCoeff (rise g x) := (coeff_rise _ x 0).symm
  rw [mmap_exchange (z S.embed), mmap_exchange (z (S.j f))]
  unfold L
  rw [← V.compare, Matrix.map_mul]
  rw [show (V.N.map C).map Polynomial.constantCoeff = V.N from Matrix.ext fun _ _ => by simp]

variable {R : Type} [CommRing R] {d c : R} {M H J : Sq ι R}

def Snap (d c : R) (M H J : Sq ι R) :=
  ∃ Y L Z, Y * M = d • 1 ∧ L * Z = c • 1 ∧ CongMat (d ^ 2) H (Y * L) ∧ CongMat (d ^ 2) J (Z * M)

lemma Snap.first (h : Snap d c M H J) : CongMat (d ^ 2) (H * J) ((c * d) • 1) := by
  obtain ⟨Y, L, Z, hy, hz, h, j⟩ := h
  simpa only [mul_assoc Y, ← mul_assoc L, hz, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    hy, mul_smul] using h.mul j

lemma Snap.second (h : Snap d c M H J) (hd : IsRegular d) : CongMat d (J * H) 0 := by
  obtain ⟨Y, L, Z, hy, _, h, j⟩ := h
  apply ((j.mul h).mono (dvd_pow_self _ (by decide))).trans
  exact ⟨Z * L, by rw [mul_assoc, ← mul_assoc M, pair_comm hy hd,
    Matrix.smul_mul, one_mul, Matrix.mul_smul, sub_zero]⟩

lemma Snap.criterion (h : Snap d c M H J) (hd : IsRegular d) (hc : IsUnit c)
    {D Q B N : Sq ι R} (dq : D * Q = d • 1) (db : D * B = H) (jd : J * D = d • N) :
    ∃ A, IsUnit A ∧ M * D = d • A := by
  obtain ⟨Y, L, Z, hy, hz, h, j⟩ := h
  have dv : d ∣ d ^ 2 := dvd_pow_self _ (by decide)
  obtain ⟨t, ht⟩ := j.mono dv
  have dA : ∃ A, M * D = d • A := by
    have hu := unit_pair (pair_comm hz hc.isRegular) hc
    refine ⟨back Z * (N - t * D), unit_cancel hu ?_⟩
    rw [← mul_assoc, ← sub_sub_self J (Z * M), ht, sub_mul, jd, Matrix.smul_mul,
      Matrix.mul_smul, mul_back_mul hu, smul_sub]
  obtain ⟨A, ha⟩ := dA
  obtain ⟨s, hs⟩ := h.mono dv
  let T := B - Q * s
  have dt : D * T = Y * L := by
    rw [show T = B - Q * s from rfl, mul_sub, db, ← mul_assoc, dq, Matrix.smul_mul, one_mul, ← hs, sub_sub_self]
  have al : A * T = L := smul_cancel hd (by
    rw [← Matrix.smul_mul, ← ha, mul_assoc, dt, ← mul_assoc, pair_comm hy hd, Matrix.smul_mul, one_mul])
  exact ⟨A, unit_pair (B := T * Z) (by rw [← mul_assoc, al, hz]) hc, ha⟩

lemma snapshots (P : S.Sees) (s : V.Size) :
    ∃ (H J : Sq ι (AinfC p)) (l : ℕ), ∀ f : ℤ, ↑f< start →
      Snap (S.d start f ^ s.w) ((p : S.O) ^ l) (s.M start f) (H.map (S.leg f)) (J.map (S.leg f)) := by
  obtain ⟨A, hA, h⟩ := V.drill
  let C := S.ac (μ p) ^ s.m • A
  let C' := S.ac (μ p) ^ s.n • back A
  have localStep (f : ℤ) (hf : f < 1) :
      ∃ Y T, Y * s.M start f = S.d start f ^ s.w • 1 ∧ IsUnit T ∧
        (Y * T).map S.embed = C.map (S.j f) ∧
        (back T * s.M start f).map S.embed = C'.map (S.j f) := by
    obtain ⟨Y, hy⟩ := s.M_left (WithBot.coe_lt_coe.mpr hf)
    obtain ⟨T, ht, t⟩ := h f
    refine ⟨Y, T, hy, ht, ?_, s.backward hf ?_⟩
    · simpa only [smul_zero, sub_zero] using s.forward hf hy (D := 0) (C := A) (T := T)
        (by rw [mmap_zero, Matrix.mul_zero, add_zero, t])
    · rw [mmap_back _ ht, mmap_back _ hA, t, back_mul_eq V.unit_N, mul_assoc,
        back_mul V.unit_N, mul_one]
  obtain ⟨H, l, g⟩ := P.multi_approx (s.w * 2) C fun f hf =>
    let ⟨_, _, _, _, e, _⟩ := localStep f hf; ⟨_, e⟩
  obtain ⟨J, r, k⟩ := P.multi_approx (s.w * 2) C' fun f hf =>
    let ⟨_, _, _, _, _, e⟩ := localStep f hf; ⟨_, e⟩
  refine ⟨H, J, l + r, fun f hf => ?_⟩
  have hf := WithBot.coe_lt_coe.mp hf
  obtain ⟨Y, T, hy, ht, e, e'⟩ := localStep f hf
  refine ⟨Y, (p : S.O) ^ l • T, (p : S.O) ^ r • back T, hy, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, mul_back ht, pow_add, mul_smul]
  · rw [Matrix.mul_smul, ← pow_mul]; exact g _ hf _ e
  · rw [Matrix.smul_mul, ← pow_mul]; exact k _ hf _ e'

public theorem Size.nonempty_frame (s : V.Size) (P : S.Sees) : Nonempty (Frame s) := by
  obtain ⟨H, J, l, h⟩ := snapshots P s
  have hj : CongMat ((μ p ^ s.w) ^ 2) (H * J) (((p : AinfC p) ^ l * μ p ^ s.w) • 1) := by
    rw [← pow_mul]
    refine P.congr_δ start _ fun f hf => ?_
    rw [Matrix.map_mul, mmap_smul, mmap_one, map_mul, map_pow, map_pow, map_natCast, pow_mul]
    exact (h f hf).first
  have jh : ∃ B, J * H = μ p ^ s.w • B := by
    refine P.factor_δ start _ fun f hf => ?_
    simpa only [Matrix.map_mul, CongMat, sub_zero] using (h f hf).second ((S.d_reg ..).pow _)
  obtain ⟨D, U, B, N, du, db, jd⟩ := Colon.lattice (p : AinfC p) (μ p ^ s.w) (residue p)
    (fun x => (Witt.p_dvd x).symm)
    (fun x => ⟨WittVector.teichmuller p x, by simp⟩)
    (fun _ _ => by rw [unitBall.dvd_iff_norm_le, unitBall.dvd_iff_norm_le]; exact le_total ..)
    (IsRegular.of_ne_zero (WittVector.p_nonzero _ _))
    (fun x hx => (WittVector.isUnit_iff_coeff_zero x).mpr
      (show IsUnit (residue p x) from hx.symm ▸ isUnit_one))
    (by rw [map_pow]; exact pow_ne_zero _ (depth_δ p _).ne_zero)
    ((regδ p start).pow _) l H J jh hj
  refine ⟨U, D, du, fun f hf =>
    (h f (WithBot.coe_lt_coe.mpr hf)).criterion ((S.d_reg ..).pow _) (S.punit.pow _)
      (Q := U.map (S.leg f)) (B := B.map (S.leg f)) (N := N.map (S.leg f)) ?_ ?_ ?_⟩
  · rw [← Matrix.map_mul, du, mmap_smul, mmap_one, map_pow]
  · rw [← Matrix.map_mul, db]
  · rw [← Matrix.map_mul, jd, mmap_smul, map_pow]

/-! A frame for a block extension. -/

open Matrix (fromBlocks)

def Ready (s : V.Size) (b : V.Column) (e : Matrix ι V.Pos (AinfC p)) :=
  ∀ f : ℤ, f < 1 → ∃ H,
    s.M start f * (e.map (S.leg f) + S.d start f ^ s.m • b.d) = S.d start f ^ s.w • H

lemma ready (s : V.Size) (P : S.Sees) (L : V.Lines) :
    ∃ l e, Ready s (L.col l) e := by
  let C l := S.ac (μ p) ^ s.m • (L.col l).c
  have loc l (f : ℤ) (hf : f < 1) :
      ∃ B : Matrix ι V.Pos S.O, B.map S.embed = (C l).map (S.j f) ∧
        s.M start f * (B + S.d start f ^ s.m • (L.col l).d) = S.d start f ^ s.w • V.tag (L.col l).lev := by
    obtain ⟨Y, hy⟩ := s.M_left (WithBot.coe_lt_coe.mpr hf)
    refine ⟨_, s.forward hf hy (D := (L.col l).d) (T := V.tag (L.col l).lev)
      (by rw [(L.col l).direction, tag_map]), ?_⟩
    rw [sub_add_cancel, ← Matrix.mul_assoc, pair_comm hy ((S.d_reg ..).pow _),
      Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨e, l, h⟩ := P.multi_approx s.w (C 0) (fun f hf => (loc 0 f hf).imp (fun _ => And.left))
  refine ⟨l, e, fun f hf => ?_⟩
  obtain ⟨B0, h0, _⟩ := loc 0 f hf
  obtain ⟨B, hb, t⟩ := loc l f hf
  have scale : C l = (p : S.C) ^ l • C 0 := by unfold C; rw [L.scale l, smul_comm]
  have be : (p : S.O) ^ l • B0 = B := mmap_inj S.embed_inj (by
    rw [mmap_smul, map_pow, map_natCast, hb, scale, mmap_smul, map_pow, map_natCast, h0])
  obtain ⟨E, he⟩ := h f hf B0 h0
  rw [be] at he
  refine ⟨s.M start f * E + V.tag (L.col l).lev, ?_⟩
  rw [sub_eq_iff_eq_add.mp he, add_assoc, Matrix.mul_add, t, Matrix.mul_smul, smul_add]

variable {s : V.Size}

lemma ready_lift (P : S.Sees) (F : Frame s) {b : V.Column} {e} (h : Ready s b e) :
    ∃ G : Frame (s.over b), F.Bigger G := by
  obtain ⟨Z, hZ⟩ : ∃ Z, F.U * e = μ p ^ s.m • Z := by
    refine P.factor_δ start _ fun f hf => ?_
    obtain ⟨L, hu, t⟩ := F.at_leg f (WithBot.coe_lt_coe.mp hf)
    have lm : L * F.U.map (S.leg f) = s.M start f := by
      apply smul_cancel ((S.d_reg start f).pow s.w)
      rw [← Matrix.smul_mul, ← t, mul_assoc, ← Matrix.map_mul, F.pair,
        mmap_smul, mmap_one, map_pow, Matrix.mul_smul, mul_one]
    obtain ⟨H, k⟩ := h f (WithBot.coe_lt_coe.mp hf)
    refine ⟨back L * (S.d start f ^ s.n • H - s.M start f * b.d), unit_cancel hu ?_⟩
    rw [Matrix.map_mul, ← Matrix.mul_assoc, lm, Matrix.mul_smul, mul_back_mul hu,
      smul_sub, ← mul_smul, ← pow_add, s.mn, ← k, Matrix.mul_add, Matrix.mul_smul, add_sub_cancel_right]
  refine ⟨⟨fromBlocks F.U (-Z) 0 (μ p ^ s.n • 1), fromBlocks F.D e 0 (μ p ^ s.m • 1), ?_, ?_⟩,
    ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
  · change _=μ p ^ s.w • _
    refine pair_comm ?_ ((regδ p start).pow _)
    rw [Matrix.fromBlocks_multiply, pair_comm F.pair ((regδ p start).pow _), hZ,
      ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp [Matrix.mul_smul, ← mul_smul, ← pow_add, s.mn]
  · intro f hf
    obtain ⟨L, hu, t⟩ := F.at_leg f hf
    obtain ⟨H, k⟩ := h f hf
    refine ⟨fromBlocks L H 0 1, block_unit hu isUnit_one _, ?_⟩
    rw [s.M_over b (WithBot.coe_lt_coe.mpr hf), Matrix.fromBlocks_map, mmap_zero, mmap_smul, mmap_one, map_pow,
      show S.leg f (μ p) = S.d start f from rfl, Matrix.fromBlocks_multiply, t,
      Matrix.fromBlocks_smul, show (s.over b).w = s.w from rfl]
    rw [Matrix.mul_add, Matrix.mul_smul] at k
    simp only [Matrix.mul_smul, Matrix.mul_one, k,
      Matrix.zero_mul, Matrix.mul_zero, smul_zero, add_zero, zero_add,
      ← mul_smul, ← pow_add, s.mn]

public theorem Frame.bigger (F : Frame s) (P : S.Sees) (L : V.Lines) :
    ∃ l, ∃ G : Frame (s.over (L.col l)), F.Bigger G :=
  let ⟨_, _, h⟩ := ready s P L
  ⟨_, ready_lift P F h⟩

end Packet
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
