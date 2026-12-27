module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Reveal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Glow.Glow
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Level

/-! # Elliptic window discrepancy -/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

open Filter Real Moment Kernel
open Complex (I)

/-! ## Positive contribution -/

variable {r : ℕ} (E : Fin r → Target)

private lemma rich_ell (α : Fin r → ℝ)
    (unit : (∑ i, α i ^ 2) = 1) : Rich (fun i j => if i = j then 1 else 0) α := by
  constructor
  · intro i
    have hu : α i ^ 2 ≤ 1 := unit ▸ Finset.single_le_sum
      (f := fun j => α j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← sq_abs] at hu
    nlinarith
  · nth_rw 1 [← unit]
    apply le_of_eq
    unfold mass
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_two]

private def block (T : Target) (B L Y : ℝ) (Φ : ℝ → ℂ) : Mat (Fin (d B L)) :=
  Matrix.of fun i j => ∑ n ∈ terms L,
    T.flux n * Complex.exp (-I*Y*log n) * Φ (log n - (u B L i - u B L j))

private lemma peek_total (α : Fin r → ℝ) (B L Y : ℝ) (Φ : ℝ → ℂ)
    (P : Mask (Fin (d B L))) :
    (P.peek (total B L 0 Φ (wire E α Y))).re =
      ∑ i, α i * (P.peek (block (E i) B L Y Φ)).re := by
  have he : total B L 0 Φ (wire E α Y) =
      ∑ i, (α i : ℂ) • block (E i) B L Y Φ := by
    ext i j : 2
    simp only [total_apply, wire, zero_add, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, block, Matrix.of_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [he, map_sum, Complex.re_sum]
  simp


private lemma collect (α : Fin r → ℝ) (hα : Rich (fun i j => if i = j then 1 else 0) α)
    (hp : 0 ≤ ∑ i, α i)
    (B L Y : ℝ) (Φ : ℝ → ℂ) (P : Mask (Fin (d B L)))
    (base : ℝ) (φ : ℝ → ℝ) (w : Fin r → ℝ) (hb : -100*d B L ≤ base)
    (ht : ∀ i, Summable (fun τ : ℝ => (E i).m (I*τ) * φ τ) ∧
      |(∑' τ : ℝ, (E i).m (I*τ)*φ τ) - (base + 2*(P.peek (block (E i) B L Y Φ)).re)| ≤
        d B L * w i) :
    2 * (P.peek (total B L 0 Φ (wire E α Y))).re - d B L * ∑ i, (w i + 100) ≤
      ∑' τ : ℝ, (∑ i, α i * (E i).m (I*τ)) * φ τ := by
  rw [peek_total]
  simp_rw [Finset.sum_mul, mul_assoc _ ((E _).m _)]
  rw [Summable.tsum_finsetSum (fun i _ => (ht i).1.mul_left (α i))]
  have h0 := mul_nonneg hp (sub_nonneg.mpr hb)
  refine le_trans (le_add_of_nonneg_right h0) ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tsum_mul_left]
  have h := mul_le_of_le_one_left
    (abs_nonneg ((∑' τ : ℝ, (E i).m (I*τ)*φ τ) -
      (base + 2*(P.peek (block (E i) B L Y Φ)).re))) (hα.bound i)
  rw [← abs_mul] at h
  have g := (abs_le.mp (h.trans (ht i).2)).1
  have ai := mul_le_mul_of_nonneg_right (abs_le.mp (hα.bound i)).2 (Nat.cast_nonneg (d B L))
  linarith only [g,ai]

private lemma cutoff (L : ℝ) (hl : 1 ≤ L) :
    exp (L+1) ≤ ⌊exp (8*L)⌋₊ := by
  have h : exp (L+1)+1 ≤ exp (8*L) := calc
    _ ≤ exp (L+1) * 2 := by linarith [add_one_le_exp (L+1)]
    _ ≤ exp (L+1) * exp 1 := by gcongr; linarith [add_one_le_exp 1]
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  linarith [Nat.lt_floor_add_one (exp (8*L))]

public theorem window_of_match [BSD.Common.EC.HalfPlane] (hd : ∀ i, (E i).g = 1)
    (h : Match E (fun i j => if i = j then 1 else 0)) :
    ∃ c > 0, ∀ᶠ B : ℝ in atTop, ∀ (Y : ℝ) (α : Fin r → ℝ),
      (∑ j, α j ^ 2) = 1 → 0 ≤ ∑ j, α j →
      Flare (fun y => ∑ j, α j * (E j).m (I * y))
        (window Y (Ell.radius Y B)) (c * B * log B) (c * B) := by
  have := Contour.reporter_of_halfPlane
  choose N hN using fun i => (E i).exists_level (hd i)
  let w (i : Fin r) := 10^41 + 2*log (N i)
  obtain ⟨c,hc,ap⟩ := appraise E _ h
  refine ⟨c,hc,?_⟩
  filter_upwards [ap, eventually_scale, Ell.Glow.test,
    (depth_top.const_mul_atTop hc).eventually (eventually_gt_atTop (∑ i, (w i + 100)))]
    with B apB hs glow big Y α unit hp
  have rich := rich_ell α unit
  let L := depth B
  have hb := hs.Rpos
  have hd' : 0 < (d B L : ℝ) := hs.dpos
  have hl : 0 < L := hs.Lpos
  have hi : exp L ≤ B := le_trans (exp_le_exp.mpr (show L ≤ 100*L by linarith only [hl])) hs.rad
  have dim : d B L ≤ 2*B*L := hs.d_le.trans (by change B*L ≤ _; gcongr; linarith only [hb])
  obtain ⟨Φ,hΦ,lo,test⟩ := glow
  specialize test Y L (u B L) hs.u_mem hs.len hi
  rw [Fintype.card_fin] at test
  obtain ⟨col,test⟩ := test dim _ (cutoff L hs.len)
  refine flare (by positivity)
    (r := d B L * (10^11*L/B)) (by positivity) (fun K hK => ?_)
  obtain ⟨ζ,_,hz,P,kill,peek⟩ := apB α rich Y 0 le_rfl
    (mul_nonneg (by norm_num) hs.Lpos.le) Φ hΦ lo K hK col
  rw [hz rfl, one_smul] at peek
  obtain ⟨base,φ,hbase,nn,good,van,approx⟩ := test P
  refine ⟨φ,nn,good,fun v hv => van v (kill v hv), ?_⟩
  apply lt_of_lt_of_le _ (collect E α rich hp B L Y Φ P base φ w hbase
    (fun i => approx (E i) (N i) ⟨hd i,hN i⟩))
  rw [show c * B * (d B L * (10^11*L/B)) = 10^11*c*d B L*L by field_simp]
  change 10^12*c*d B L*L ≤ (P.peek (total B L 0 Φ (wire E α Y))).re at peek
  change _ < c*L at big
  have pos : 0 < c*d B L*L := by positivity
  linarith only [mul_lt_mul_of_pos_left big hd', pos, peek]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
