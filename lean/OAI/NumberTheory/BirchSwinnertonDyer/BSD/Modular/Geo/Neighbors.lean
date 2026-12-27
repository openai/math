module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Width
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.PrimeDiag

/-!
# Tag formulas for spherical Hecke neighbors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open GF E
open scoped LaurentSeries

variable {q : Nat.Primes} {k : Khat} {U : Level} {N : ℕ}

def tagR (q : Nat.Primes) : Khat := Khat.diag 1 (primeUnit q)
def tagL (q : Nat.Primes) : Khat := Khat.diag (primeUnit q) 1

@[simp] lemma tagR_self : tagR q q = 1 := by simp [tagR]
@[simp] lemma tagL_self : tagL q q = 1 := by simp [tagL]

lemma slash_diagL (f : F) :
    F.slash ((GQ.diagL q)⁻¹) f = F.slash (GQ.diagR q) f := by
  let u : ℚˣ := Units.mk0 (q.val : ℚ) (by exact_mod_cast q.prop.ne_zero)
  have e : GQ.diagR q = (GQ.diagL q)⁻¹ * GQ.scalar u := by
    rw [eq_inv_mul_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GQ.mul_apply,u]
  rw [e,F.slash_mul,F.slash_scalar]

lemma slash_diagR (f : F) :
    F.slash ((GQ.diagR q)⁻¹) f = F.slash (GQ.diagL q) f := by
  apply (F.slash (GQ.diagR q)).injective
  rw [← F.slash_mul, inv_mul_cancel, F.slash_one,
      ← slash_diagL, ← F.slash_mul,mul_inv_cancel,F.slash_one]

lemma tag_diagR (hk : k q = 1) :
    includeG k * diagR q = ratG (GQ.diagR q) * includeG ((tagR q)⁻¹*k) := by
  have e : Commute (diagR q) (includeG k) := here_commute (by simp [hk])
  rw [← e.eq, rat_diagR, tagR, map_mul, map_inv]; group

lemma tag_diagL (hk : k q = 1) :
    includeG k * diagL q = ratG (GQ.diagL q) * includeG ((tagL q)⁻¹*k) := by
  have e : Commute (diagL q) (includeG k) := here_commute (by simp [hk])
  rw [← e.eq, rat_diagL, tagL, map_mul, map_inv]; group

variable {i : ZMod q} {b : ℤ}

lemma iw_coset_tag [NeZero N] (hk : k q = 1) (hb : (N : ℤ) ∣ b) (hi : (b : ZMod q) = i) :
    (includeG k * hereK q (iwRep q (some i)))⁻¹ *
      (ratG (GQ.upper b) * (includeG k * hereK q GL2.swap)) ∈
      ((Level.principal N).update q (iw q)).sub := by
  rw [rat_upper_int]
  intro l
  rcases eq_or_ne l q with rfl|hl
  · simp only [G.mul_apply,G.inv_apply,includeG_apply,hk,hereK_self,Level.update_self]
    simp only [← map_mul, ← map_inv, LocalLevel.include_mem_image]
    rw [mem_iw]
    simp [hi]
    rw [mul_assoc,← GL2.inv_upper,inv_mul_cancel_left,GL2.swap_mul_swap]; rfl
  · have e : k⁻¹ * (Khat.upper b * k) ∈ (Level.principal N).compact := by
      rw [Level.mem_principal]
      have hz : (b : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hb
      simp [hz]
    simpa [hl] using
      (show includeG _ ∈ (Level.principal N).sub from e) l

lemma swap_w (q : Nat.Primes) : hereK q GL2.swap * weyl q = diagL q := by
  simp [hereK,weyl,diagL]
  rw [← mul_assoc, ← map_mul,GL2.swap_mul_swap,map_one,one_mul]

lemma iw_neighbor_w (i : ZMod q) :
    hereK q (iwRep q (some i)) * weyl q = neighbor q (some i) := by
  rw [neighbor_some,iwRep_some,map_mul,mul_assoc,unip]
  rw [swap_w]

namespace E

lemma eval_neighbor_none (hk : k q = 1) (f : E U) :
    eval (includeG k * neighbor q none) f =
    F.slash (GQ.diagL q) (eval (includeG ((tagR q)⁻¹*k)) f) := by
  rw [neighbor_none,tag_diagR hk,eval_rat,slash_diagR]

lemma eval_neighbor_some (hk : k q = 1)
    (hN : ¬q.val ∣ N) (le : Level.principal N ≤ U)
    (hb : (N : ℤ) ∣ b) (hi : (b : ZMod q) = i) (f : E U) :
    eval (includeG k * neighbor q (some i)) f =
    F.slash (GQ.upper (-b))
      (F.slash (GQ.diagR q) (eval (includeG ((tagL q)⁻¹*k)) f)) := by
  have : NeZero N := ⟨by rintro rfl; exact hN (dvd_zero _)⟩
  have hle : (Level.principal N).update q (iw q) ≤ U :=
    le_trans (Level.update_le.mpr ⟨by simp [Level.principal_at hN], fun _ _ => le_rfl⟩) le
  have hn := Level.weyl_normalizer (Level.update_self (Level.principal N) q (iw q))
  have e := eval_same f (Level.sub_mono hle ((coset_right_iff hn).mpr (iw_coset_tag hk hb hi)))
  simpa only [mul_assoc,iw_neighbor_w,swap_w,eval_rat,tag_diagL hk,slash_diagL,
    GQ.inv_upper] using e

end E

variable {d : ℕ}

lemma hasQL {f : F} {s} (h : f.mer.HasQ d s) (q : Nat.Primes) :
    (F.slash (GQ.diagL q) f).mer.HasQ d (dilate q.val s) := by
  rw [F.mer_slash,GQ.diagL]
  exact h.diag _ _ _ h.pos _ (by simp)

lemma dilate_one_eq (s : ℂ⸨X⸩) : dilate 1 s = s := by
  ext i
  simpa using dilate_coeff_mul 1 s i

lemma hasQR {f : F} {s} (h : f.mer.HasQ d s) (q : Nat.Primes) :
    (F.slash (GQ.diagR q) f).mer.HasQ (d*q.val) s := by
  rw [F.mer_slash,GQ.diagR,← dilate_one_eq s]
  have : (q.val : ℚ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  exact h.diag _ _ _ (Nat.mul_pos h.pos q.prop.pos) _ (by push_cast; field_simp)

def spin (D : ℕ) (b : ℤ) : ℂˣ :=
  Units.mk0 (qp D ((-b : ℚ) : ℂ)) (qp_ne _)

lemma hasQ_neighbor_none (hk : k q = 1) (w : Width U (includeG ((tagR q)⁻¹*k)) d)
    (f : E U) :
    (eval (includeG k * neighbor q none) f).mer.HasQ d (dilate q.val (w.series f)) := by
  rw [E.eval_neighbor_none hk]
  exact hasQL (w.hasQ f) q

lemma hasQ_neighbor_some (hk : k q = 1)
    (hN : ¬q.val ∣ N) (le : Level.principal N ≤ U)
    (hb : (N : ℤ) ∣ b) (hi : (b : ZMod q) = i)
    (w : Width U (includeG ((tagL q)⁻¹*k)) d) (f : E U) :
    (eval (includeG k * neighbor q (some i)) f).mer.HasQ (d*q.val)
      (scale (spin (d*q.val) b) (w.series f)) := by
  rw [E.eval_neighbor_some hk hN le hb hi,F.mer_slash]
  exact (hasQR (w.hasQ f) q).upper _

lemma spin_pow (d n : ℕ) (hd : 0 < d) [NeZero n] (hb : (d : ℤ) ∣ b) :
    (spin (d*n) b : ℂ)^n = 1 := by
  obtain ⟨z,rfl⟩ := hb
  simp only [spin,Units.val_mk0,GF.qp,Function.Periodic.qParam, ← Complex.exp_nat_mul]
  push_cast
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne _
  rw [Complex.exp_eq_one_iff]
  refine ⟨-z, ?_⟩
  push_cast; field_simp

lemma exists_lift_dvd (hN : ¬q.val ∣ N) (i : ZMod q) :
    ∃ b : ℤ, (N : ℤ) ∣ b ∧ (b : ZMod q) = i := by
  have h : (N : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  exact ⟨N * (i / N).val, dvd_mul_right .., by simp; field_simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
