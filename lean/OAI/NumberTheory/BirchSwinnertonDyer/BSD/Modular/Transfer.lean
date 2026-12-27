module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Hol.Principle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms

/-!
# Transferring coefficient bounds for weight two

Uses the result on modular functions and the form E₄ E₆ / Δ of weight -2,
a p-unit in the Laurent series sense at every prime.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common.Hodge UpperHalfPlane CongruenceSubgroup Auto GF
open scoped LaurentSeries MatrixGroups ModularForm

private def fuse := e4 * e6 / delta

private lemma fuse_hol : fuse.Hol :=
  fun z => (((hol_e4 z).spec.mul (hol_e6 z).spec).div (hol_delta z).spec (delta_nz z)).reg

private lemma fuse_wt : Weight 1 (-2) (fun _ => fuse) :=
  (wt_e4.mul wt_e6).div wt_delta

private def fuseS := e4q * e6q / deltaQ

private lemma fuse_q : fuse.HasQ 1 fuseS := (q_e4.mul q_e6).div q_delta

private lemma fuse_good : Good fuseS (-1) := (good_e4.mul good_e6).div good_delta


variable {N w : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ}

private def mer (h : Controlled f) : Mer := Mer.ofHol f fun z =>
  ((UpperHalfPlane.mdifferentiable_iff.mp h.holo).analyticOnNhd
    isOpen_upperHalfPlaneSet) z z.2

private def trans (h : Controlled f) := mer h * fuse

private lemma mer_hol (h : Controlled f) : (mer h).Hol := Mer.hol_ofHol _ _

private lemma trans_hol (h : Controlled f) : (trans h).Hol := (mer_hol h).mul fuse_hol

private lemma trans_apply (h : Controlled f) (z) :
    trans h z = f z * fuse z := (mer_hol h z).mul_apply (fuse_hol z)


private def ps (a : ℕ → ℂ) : ℂ⸨X⸩ := (PowerSeries.mk a : PowerSeries ℂ)

private lemma trans_hasQ (h : Controlled f) [NeZero w] (ha : QSeries w f a) :
    (trans h).HasQ w (ps a * dilate w fuseS) := by
  have hf : (mer h).HasQ w (ps a) := ⟨NeZero.pos _,.of_forall fun z => by
    rw [ps,Reads.powerSeries]
    simpa [qp] using! ha z⟩
  exact hf.mul (by simpa using fuse_q.dilate w)


private lemma trans_slash (h : Controlled f) (γ : SL(2,ℤ)) :
    Mer.slash (GQ.int γ) (trans h) =
      trans (show Controlled (f ∣[(2:ℤ)] γ) from h.slash ..) := by
  apply Mer.ext
  intro z
  rw [Mer.slash_int,trans_apply,trans_apply,fuse_wt.slash_apply (fun _ => fuse_hol) 1 γ]
  rw [den_eq,ModularForm.SL_slash_apply,← mul_assoc]; rfl

private lemma trans_invar (h : IsForm (Gamma N) 2 f) :
    (trans h.controlled).Invariance N := by
  intro γ hγ
  rw [trans_slash]
  apply Mer.ext
  intro z
  rw [trans_apply,trans_apply,h.invariant γ hγ]

private lemma trans_mod [NeZero N] (h : IsForm (Gamma N) 2 f) :
    (trans h.controlled).IsModular := by
  refine ⟨⟨N,NeZero.pos N,trans_invar h⟩,fun γ => ?_⟩
  rw [trans_slash]
  exact (trans_hasQ _ (h.slash_gamma γ).qseries).growth


variable {p : Nat.Primes} (σ : ℂ →+* Cp p) {r : ℝ}

open HahnSeries IsUltrametricDist

private def Bound (r : ℝ) (s : ℂ⸨X⸩) := ∀ n, ‖σ (s.coeff n)‖ ≤ r

private lemma ps_bound :
    Bound σ r (ps a) ↔ ∀ n, ‖σ (a n)‖ ≤ r := by
  constructor
  · intro h n
    simpa [ps,PowerSeries.coeff_coe,show ¬(n:ℤ) < 0 by omega] using h n
  · intro h n
    rw [ps,PowerSeries.coeff_coe]
    split
    · rw [map_zero,norm_zero]
      exact (norm_nonneg _).trans (h 0)
    · rw [PowerSeries.coeff_mk]
      exact h _

private lemma bound_mul {t : ℂ⸨X⸩} {i} (ht : Good t i) {s : ℂ⸨X⸩} (hs : Bound σ r s) :
    Bound σ r (s*t) := by
  intro n
  rw [coeff_mul,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hs 0))
  rintro ⟨x,y⟩ _
  obtain ⟨z,hz⟩ := ht.int y
  rw [← hz,map_mul,map_intCast,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)).trans (hs x)

private lemma bound [NeZero w] :
    Bound σ r (ps a * dilate w fuseS) ↔ ∀ n, ‖σ (a n)‖ ≤ r := by
  rw [← ps_bound]
  have g := fuse_good.dilate w
  exact ⟨fun h => by simpa [g.ne] using bound_mul σ g.inv h,bound_mul σ g⟩


variable [NeZero N] [NeZero w]

public lemma IsForm.coeff_transfer (h : IsForm (Gamma N) 2 f) (ha : QSeries w f a)
    (hb : ∀ n, ‖σ (a n)‖ ≤ r)
    {γ : SL(2,ℤ)} (hγ : γ ∈ Γ(p.val ^ N.factorization p.val))
    {v : ℕ} [NeZero v] {b} (hq : QSeries v (f ∣[(2:ℤ)] γ) b) :
    ∀ n, ‖σ (b n)‖ ≤ r := by
  let g := F.mk _ (trans_mod h)
  have e : g.mer = trans h.controlled := F.mer_mk ..
  have hh : g.Hol := by rw [F.Hol,e]; exact trans_hol _
  have tq := trans_hasQ h.controlled ha
  rw [← e] at tq
  have hl : g.Level N := by rw [F.level_iff,e]; exact trans_invar h
  refine (bound σ (w:=v)).mp (hh.coeff_transfer (d':=v) tq σ
    ((bound σ).mpr hb) (NeZero.ne N) hl hγ ?_)
  rw [F.mer_slash,e,trans_slash]
  exact trans_hasQ _ hq

public lemma IsForm.coeff_bounded (h : IsForm (Gamma N) 2 f) (ha : QSeries w f a) :
    ∃ r, ∀ n, ‖σ (a n)‖ ≤ r := by
  let g := F.mk _ (trans_mod h)
  have e : g.mer = trans h.controlled := F.mer_mk ..
  have hh : g.Hol := by rw [F.Hol,e]; exact trans_hol _
  have tq := trans_hasQ h.controlled ha
  rw [← e] at tq
  obtain ⟨r,hr⟩ := hh.coeff_bounded tq σ
  exact ⟨r,(bound σ).mp hr⟩


/-- Transfer for a sum of slashes (width-one series at both ends). -/
public lemma IsForm.sum_transfer (h : IsForm (Gamma N) 2 f) (ha : QSeries 1 f a)
    (hb : ∀ n, ‖σ (a n)‖ ≤ r)
    {ι : Type*} [Fintype ι] (γ : ι → SL(2,ℤ))
    (hγ : ∀ i, γ i ∈ Γ(p.val ^ N.factorization p.val))
    {b} (hq : QSeries 1 (∑ i, f ∣[(2:ℤ)] γ i) b) :
    ∀ n, ‖σ (b n)‖ ≤ r := by
  have ht := QSeries.sum (s:=Finset.univ) (fun i _ => (h.slash_gamma (γ i)).qseries)
  have hu := hq.widen (NeZero.pos N)
  rw [mul_one] at hu
  intro n
  have e := congrFun (hu.unique ht (by exact_mod_cast NeZero.pos N)) (N*n)
  rw [_root_.ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (NeZero.pos N),Finset.sum_apply] at e
  rw [e,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hb n))
  intro i _
  exact h.coeff_transfer (w:=1) σ (by simpa) hb (hγ i)
    (h.slash_gamma _).qseries _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
