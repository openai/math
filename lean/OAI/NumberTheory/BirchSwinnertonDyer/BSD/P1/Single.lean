module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Artin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Inversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1


open Common
open scoped ComplexConjugate Matrix.Norms.Frobenius

namespace Interpolation

section Cardinal

open Blaschke

private def companion (m : ℝ → ℕ) (b v : ℝ) : Bool → ℂ → ℂ
  | true, z => unitPart b v z ^ m v
  | false, z => blaschke (omitAt m (-v)) b (-z)

variable {m : ℝ → ℕ} {D b : ℝ}

private lemma companion_reg (hm : LogSparse m D) (hb : 0 ≤ b) (v : ℝ) (jets : Bool)
    {z : ℂ} (hz : |z.re| < b+2) :
    AnalyticAt ℂ (companion m b v jets) z ∧ ‖companion m b v jets z‖ ≤ 1 := by
  cases jets with
  | true =>
    refine ⟨(unitPart_analytic hb hz.le v).pow _,?_⟩
    rw [companion,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_unitPart_le hb hz.le v)
  | false =>
    have hu := sparse_omitAt hm (-v)
    have hz' : |(-z).re| < b+2 := by simpa
    exact ⟨(analytic hu hb hz').comp (analyticAt_id.neg), Blaschke.norm_le hu hb hz'.le⟩

private lemma companion_ne (hm : LogSparse m D) (hb : 0 ≤ b) (v : ℝ) (jets : Bool) :
    companion m b v jets (iy v) ≠ 0 := by
  cases jets with
  | true => exact pow_ne_zero _ (unitPart_ne hb (iy_ok (by positivity) v).le v)
  | false => rw [companion, ← iy_neg]; exact omit_ne_zero hm hb _

private theorem cardinal_scalar {a : ℝ} (hm : LogSparse m D)
    (hb : 0 ≤ b) (ha : 0 < a) (hab : a < b+2) (v : ℝ) (jets : Bool) :
    ∃ h : ℝ → ℂ, HasDecay a (fun _ : Unit => h) ∧
      laplace h (iy v) = 1 ∧
      ∀ y ≠ v, ∀ k < m y, iteratedDeriv k (laplace h) (iy y) = 0 := by
  let U := blaschke (omitAt m v) b * companion m b v jets
  have hu := sparse_omitAt hm v
  have hv : U (iy v) ≠ 0 := mul_ne_zero (omit_ne_zero hm hb v) (companion_ne hm hb v jets)
  let g (z : ℂ) := (U (iy v))⁻¹ * Complex.exp ((z-iy v)^2)
  have hg (z) : AnalyticAt ℂ g z := by unfold g; fun_prop
  have hF : StripGaussian a v (‖(U (iy v))⁻¹‖ * Real.exp (a^2)) (g*U) := by
    refine ⟨ha,by positivity,fun z hz => (hg z).mul
      ((analytic hu hb (hz.trans_lt hab)).mul (companion_reg hm hb v jets (hz.trans_lt hab)).1),
      fun z hz => ?_⟩
    have humble : ‖U z‖ ≤ 1 := by
      unfold U
      rw [Pi.mul_apply,norm_mul]
      exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (Blaschke.norm_le hu hb (hz.trans_lt hab).le))
        (companion_reg hm hb v jets (hz.trans_lt hab)).2
    rw [Pi.mul_apply,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) humble).trans ?_
    unfold g
    rw [norm_mul,Complex.norm_exp,mul_assoc,← Real.exp_add]
    gcongr
    rw [sq, Complex.mul_re]
    simp only [Complex.sub_re,Complex.sub_im,iy_re,iy_im]
    nlinarith [sq_nonneg (z.im - v), sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2]
  refine ⟨inverse (g*U), hF.decay, ?_, fun y hy k hk => ?_⟩
  · rw [hF.transform (iy_ok ha _)]
    simp [g,hv]
  rw [hF.jet (iy_ok ha _)]
  have hz := iy_ok (ha.trans hab) y
  have h₁ := analytic hu hb hz
  have h₂ := (companion_reg hm hb v jets hz).1
  refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((hg _).mul (h₁.mul h₂))).mp ?_ k hk
  rw [analyticOrderAt_mul (hg _) (h₁.mul h₂), analyticOrderAt_mul h₁ h₂, Blaschke.order hu hb]
  rw [omitAt, _root_.ite_eq_right hy]
  exact le_add_left le_self_add

end Cardinal

open Classical

private theorem character_signal {G : Type} [Group G] [Finite G]
    {h : ℝ → ℂ} {b : ℝ} (hb : 0 < b) (hh : HasDecay b (fun _ : Unit => h))
    (r : Irr G) (c : ℝ) :
    ∃ f : G → ℝ → ℝ, HasDecay b f ∧ ∀ (s : Irr G) (y : ℝ) (k : ℕ),
      iteratedDeriv k (fourier s f) (center y) =
      ((if s = r then (c : ℂ) * iteratedDeriv k (laplace h) (iy y) else 0) +
       (if s = star r then (c : ℂ) * conj (iteratedDeriv k (laplace h) (iy (-y))) else 0)) • 1 := by
  let g (j : G) (x : ℝ) := r.char j * h x
  have hg : HasDecay b g :=
    .of_finite_range (Set.finite_range g) (fun j => hh.const_smul (r.char j))
  let f := (2 * c * r.d) • realPart g
  have hf : HasDecay b f := hg.re.const_smul _
  refine ⟨f,hf,fun s y k => ?_⟩
  let A := (c : ℂ) * iteratedDeriv k (laplace h) (iy y)
  let B := (c : ℂ) * conj (iteratedDeriv k (laplace h) (iy (-y)))
  have hj : jet f y k = (A*r.d) • r.char + (B*r.d) • (star r).char := by
    funext j
    unfold f
    rw [jet_smul,jet_realPart hb hg]
    simp only [jetC,g,iteratedDeriv_laplace_const_mul,A,B,map_mul,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Irr.star_char]
    push_cast
    ring
  have hx (r' : Irr G) (a : ℂ) (he : r'.d = r.d) :
      s.fourier ((a*r.d) • r'.char) = (if s = r' then a else 0) • 1 := by
    rw [map_smul, Irr.fourier_char]
    split
    · next e =>
        subst s
        rw [smul_smul, ← he, mul_assoc, mul_inv_cancel₀ (by exact_mod_cast r'.d_pos.ne'),
          mul_one]
    · simp
  rw [hf.fourier_jet hb,hj,map_add,hx _ _ rfl,hx _ _ r.d_star, ← add_smul]

end Interpolation

open Interpolation Classical

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {r : Irr Gal(K/ℚ)} {v : ℝ}

structure Single (jets : Bool) (r : Irr Gal(K/ℚ)) (v : ℝ) (f : Gal(K/ℚ) → ℝ → ℝ) : Prop where
  zero (s : Irr Gal(K/ℚ)) (y : ℝ) (k : ℕ) : (jets = true ∨ k = 0) → k < mult s y →
    (s,y) ≠ (r,v) → (s,y) ≠ (star r,-v) →
    iteratedDeriv k (fourier s f) (center y) = 0
  value (s : Irr Gal(K/ℚ)) (y : ℝ) : mult s y ≠ 0 →
    ((s,y) = (r,v) ∨ (s,y) = (star r,-v)) →
    fourier s f (center y) =
      ((if (star r,-v) = (r,v) then √2 else 1) / √r.d : ℝ) • 1

namespace Single

variable {jets : Bool}

lemma transport {P f} (hf : Single jets r v f) (h : ArtinMatch K P f) : Single jets r v P where
  zero s y k hj hk h₁ h₂ := (h s y k hk).trans (hf.zero s y k hj hk h₁ h₂)
  value s y hy he := (h.packetEq s y hy).trans (hf.value s y hy he)

private lemma exists_signal (r : Irr Gal(K/ℚ)) (v : ℝ) (jets : Bool)
    {a b : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hab : a < b+2) :
    ∃ f, HasDecay a f ∧ Single jets r v f := by
  let m y := if jets then maxMult K y else min 1 (maxMult K y)
  obtain ⟨D,_,hmax⟩ := maxMult_sparse K
  have hm : LogSparse m D := hmax.mono fun y => by unfold m; split <;> simp
  have hmneg y : m (-y) = m y := by simp [m,maxMult_neg]
  obtain ⟨h,hh,hv,h0⟩ := cardinal_scalar hm hb ha hab v jets
  let t := (if (star r,-v) = (r,v) then √2 else 1) / √r.d
  let c := if (star r,-v) = (r,v) then t/2 else t
  obtain ⟨f,hf,hj⟩ := character_signal ha hh r c
  have he (s : Irr Gal(K/ℚ)) (y : ℝ) (k : ℕ) (he : jets = true ∨ k = 0) (hk : k < mult s y) :
      let z := iteratedDeriv k (laplace h) (iy v)
      iteratedDeriv k (fourier s f) (center y) =
        ((if (s,y) = (r,v) then (c : ℂ) * z else 0) +
         (if (s,y) = (star r,-v) then (c : ℂ) * conj z else 0)) • 1 := by
    have hk' : k < m y := by
      have := hk.trans_le (mult_le_max s y)
      unfold m
      split
      · exact this
      · exact lt_min (by rw [he.resolve_left ‹_›]; decide) this
    dsimp only
    rw [hj]
    congr 1
    congr 1
    · by_cases hy : y = v
      · simp [hy]
      · simp [hy,h0 y hy k hk']
    · by_cases hy : y = -v
      · simp [hy]
      · have hz := h0 (-y) (fun e => hy (by rw [← e]; simp)) k
        rw [hmneg] at hz
        simp [ -iy_neg, hy,hz hk']
  refine ⟨f,hf,⟨fun s y k heq hk h₁ h₂ => ?_, fun s y hk hp => ?_⟩⟩
  · rw [he s y k heq hk]
    simp only [_root_.ite_eq_right h₁,_root_.ite_eq_right h₂,add_zero,zero_smul]
  · have H := he s y 0 (.inr rfl) (Nat.pos_of_ne_zero hk)
    simp only [iteratedDeriv_zero,hv,map_one,mul_one] at H
    change _ = t • 1
    rw [H,← Complex.coe_smul]
    congr 1
    rcases hp with hp|hp
    · rw [hp,_root_.ite_eq_left rfl]
      by_cases hs : (star r,-v) = (r,v)
      · rw [_root_.ite_eq_left hs.symm, ← Complex.ofReal_add]
        dsimp only [c]
        rw [_root_.ite_eq_left hs,add_halves]
      · rw [_root_.ite_eq_right (Ne.symm hs),add_zero]
        dsimp only [c]
        rw [_root_.ite_eq_right hs]
    · rw [hp,_root_.ite_eq_left rfl]
      unfold c
      split
      · rw [← Complex.ofReal_add,add_halves]
      · rw [zero_add]

variable {f : Gal(K/ℚ) → ℝ → ℝ}

lemma term (h : Single jets r v f) (s : Irr Gal(K/ℚ)) (y : ℝ) :
    mult s y * ‖fourier s f (center y)‖ ^ 2 =
      (if (s,y) = (r,v) then (mult r v : ℝ) else 0) +
      if (s,y) = (star r,-v) then (mult r v : ℝ) else 0 := by
  by_cases hp : (s,y) = (r,v) ∨ (s,y) = (star r,-v)
  · have ⟨hd,hm⟩ : s.d = r.d ∧ mult s y = mult r v := by
      rcases hp with hp|hp <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp <;> simp [mult_star]
    by_cases hy : mult s y = 0
    · simp [hy, ← hm]
    have hd' : ‖(1 : s.Mat)‖ ^ 2 = r.d := by
      rw [norm_one_sq_matrix]
      simp [hd]
    have hpos : 0 < (r.d:ℝ) := by exact_mod_cast r.d_pos
    rw [h.value s y hy hp,norm_smul,mul_pow,hd',Real.norm_eq_abs,sq_abs,
      div_pow, Real.sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne', hm]
    rcases hp with hp|hp
    · rw [hp,_root_.ite_eq_left rfl]
      simp only [eq_comm (a := (r,v))]
      split <;> norm_num
      ring
    · rw [hp,_root_.ite_eq_left rfl]
      split <;> norm_num
      ring
  · obtain ⟨h₁,h₂⟩ := not_or.mp hp
    rw [_root_.ite_eq_right h₁,_root_.ite_eq_right h₂]
    by_cases hy : mult s y = 0
    · simp [hy]
    have hz := h.zero s y 0 (.inr rfl) (Nat.pos_of_ne_zero hy) h₁ h₂
    simp at hz
    simp [hz]

lemma energy (h : Single jets r v f) : spectralEnergy K f = mult r v := by
  have hs (s t : Irr Gal(K/ℚ)) (w : ℝ) :
      HasSum (fun y => if (s,y) = (t,w) then (mult r v : ℝ) else 0)
        (if s = t then (mult r v : ℝ) else 0) := by
    convert hasSum_single w (f := fun y => if (s,y) = (t,w) then (mult r v : ℝ) else 0)
      (fun y hy => by simp [hy]) using 1
    simp
  have he (s : Irr Gal(K/ℚ)) :
      (∑' y, mult s y * ‖fourier s f (center y)‖ ^ 2) =
        (if s = r then (mult r v : ℝ) else 0) +
        if s = star r then (mult r v : ℝ) else 0 := by
    simp_rw [h.term]
    exact ((hs s r v).add (hs s (star r) (-v))).tsum_eq
  simp [spectralEnergy,he,Finset.sum_add_distrib]

private lemma after_padding {a B : ℝ} {P} {E}
    (hs : Single jets r v f) (ha : 0 < a) (hf : HasDecay a f) (hB : 1/2 < B)
    (hP : Interpolant B E (maxMult K) f P) :
    Single jets r v P ∧ SpectralEnergyConverges K P ∧ spectralEnergy K P = mult r v := by
  have hB' : 0 < B := by linarith
  have h := hP.jets.artinMatch hB' hP.decay ha hf
  exact ⟨hs.transport h, hP.decay.spectralEnergyConverges hB',
    h.packetEq.spectralEnergy_eq.trans hs.energy⟩

end Single

theorem single_zero (r : Irr Gal(K/ℚ)) (v T : ℝ) (left : Bool)
    {B c : ℝ} (hB : 1/2 < B) (hc : 0 < c) :
    ∃ P, HasDecay B P ∧ 0 ≤ P ∧ (∀ g x, x ∉ halfline left T → P g x = 0) ∧
      mass P (weight left) = c ∧ Single true r v P ∧
      SpectralEnergyConverges K P ∧ spectralEnergy K P = mult r v := by
  obtain ⟨f,hf,hs⟩ := Single.exists_signal r v true zero_le_two zero_lt_two (by norm_num)
  obtain ⟨P,hP,hc'⟩ := padding_mass left T zero_lt_two hB hc hf
  exact ⟨P,hP.decay,hP.nonneg,hP.zero,hc',hs.after_padding zero_lt_two hf hB hP⟩

theorem isolating_test (r : Irr Gal(K/ℚ)) (v T : ℝ) (left : Bool)
    {B : ℝ} (hB : 1/2 < B) :
    ∃ P, HasDecay B P ∧ 0 ≤ P ∧ (∀ g x, x ∉ halfline left T → P g x = 0) ∧
      Single false r v P ∧
      SpectralEnergyConverges K P ∧ spectralEnergy K P = mult r v := by
  obtain ⟨f,hf,hs⟩ := Single.exists_signal r v false le_rfl zero_lt_one (by norm_num)
  obtain ⟨_,_,_,h⟩ := padding_artin K (show 0 < (1:ℝ)/4 by norm_num)
    (show 1/4 ≤ B by linarith) zero_lt_one
  obtain ⟨P,hP,_,_⟩ := h (room_halfline left T) (hf.mono (by norm_num))
  exact ⟨P,hP.decay,hP.nonneg,hP.zero,hs.after_padding zero_lt_one hf hB hP⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
