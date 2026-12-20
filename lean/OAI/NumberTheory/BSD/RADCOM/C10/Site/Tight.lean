module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Leaf
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Tune
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Product
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost

/-!
# Attaining tight pairs
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Isle Sheet
variable {s : Kit} {Y Z : s.N.Ob}

namespace Isle

variable {C : Type} [Fintype C]

def Air.mass (n : Air) (T : Term s (P C) Y) (η : ℝ) :=
  (n.showAt C Y).mass (T.erode η) T

structure Noise.Hit (n : Noise) (T : Term s (P Bool) Y) (η ε : ℝ) (q : Mat) : Prop where
  pos : 0 < n.mass T η 0
  helm : n.helm T η 0 = n.mass T η 0 • q
  nonneg : 0 ≤ q
  le : q ≤ (s.a : ℝ) • 1
  off : (s.a : ℝ) / 55 ≤ ‖q false true‖
  second (i j : Bool) :
    |n.tone (T.swell η) (n.second i j) (base Bool) / n.mass T η 0 - corr s.a i j q| ≤ ε
  tight (x) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    let fee := ε * ‖x‖ ^ 2
    let F := (n.showAt Bool Y).F 0 x (T.erode η) t
    F u - F (q.quad x + fee) ≤ n.mass T η 0 * fee

end Isle

namespace Term
variable [s.Law]

theorem erode_fat {I : Type} [Fintype I] {Q : Pins I} (T : Term s Q Y)
    (u : Fat Y Z) (η : ℝ) :
    (T.fat u).erode η = (T.erode η).fat u := by
  unfold fat
  rw [erode_map _ _ u.f_on u.f_iso.mono, erode_amp T]

variable {C : Type} [Fintype C] {T : Term s (P C) Y}

theorem steady.fatten (ht : T.steady) (u : Fat Y Z) : (T.fat u).steady := by
  intro S U hs hu
  rw [rk_fat hs, rk_fat hu, ht hs hu]

theorem swell_fat {S} (h : S ∈ region C) (T : Term s (P C) Y) (u : Fat Y Z) (η) :
    (T.fat u).swell η S = T.swell η S * u.W.rk := by
  simp only [swell, leak, erode_fat, rk_fat h, sub_mul]

theorem F_fat {I : Type} [Fintype I] {Q : Pins I} (T : Term s Q Y)
    (u : Fat Y Z) {X} (hx : Q.Legal X) (z) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (T.fat u).F X z t r = T.F X z t r * u.W.rk := by
  rw [fat, F_map hx z u.f_on u.f_iso _ ht hr, F_amp hx z _ _ ht hr]

end Term

namespace Isle

variable [s.Law] {t u : ℝ}

private theorem extend {n : Air} {K : Term s (P Bool) Y}
    {A : Mat} (ha : 0 ≤ A) {b : ℝ}
    (h : ∀ x : QCol Bool, ‖x‖ = 1 → ∀ {t u : ℝ}, 0 ≤ t → 0 ≤ u →
      (n.showAt Bool Y).F 0 x K t u - (n.showAt Bool Y).F 0 x K t (A.quad x) ≤ b)
    (x : QCol Bool) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (n.showAt Bool Y).F 0 x K t u - (n.showAt Bool Y).F 0 x K t (A.quad x) ≤ b * ‖x‖ ^ 2 := by
  let S := n.showAt Bool Y
  have hq := HMat.nonneg_iff.mp ha x
  by_cases hx : x = 0
  · subst x
    rw [S.F_zero S.zero_mem_dom K ht hu, S.F_zero S.zero_mem_dom K ht hq]
    simp
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < ‖x‖⁻¹ := by positivity
  have hy : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hn.ne']
  have he := h _ hy (mul_nonneg (sq_nonneg ‖x‖⁻¹) ht) (mul_nonneg (sq_nonneg ‖x‖⁻¹) hu)
  rw [HMat.quad_smul, S.F_scale S.zero_mem_dom _ _ ht hu hc,
    S.F_scale S.zero_mem_dom _ _ ht hq hc, ← mul_sub, inv_pow, inv_mul_le_iff₀ (by positivity)] at he
  rwa [mul_comm b]

variable [s.OfSky] [s.Calib]
variable {n : Noise} {d : Dial} {ε δ : ℝ}

section
variable (h : Tuned s ε n d δ (d.meter s)) (f : Fat ((d.pair s).tray s) Y)
local notation "T" => Term.fat (d.raw s) f
local notation "K" => Term.erode T d.η
local notation "m" => n.mass T d.η 0

include h

private theorem cost (x : QCol Bool) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (n.showAt Bool Y).F 0 x K t u -
      (n.showAt Bool Y).F 0 x K t ((proj s.a).quad x) ≤ m * δ * ‖x‖ ^ 2 := by
  have hp := drift_nonneg (region_pd (mem_region le_rfl)) s.a
  refine extend (n := n.toAir) (A := proj s.a) hp ?_ x ht hu
  intro y hy t u ht hu
  have hr := HMat.nonneg_iff.mp (show 0 ≤ proj s.a from hp) y
  have h0 : base Bool + 0 ∈ region Bool := by rw [add_zero]; exact mem_region le_rfl
  apply Spread.le zero_lt_one
    (((K).spread_F n.toAir h0 y ht hu).sub ((K).spread_F n.toAir h0 y ht hr))
    (((T).spread_mass n.toAir h0 d.η).mul_const δ)
  intro ω
  rw [add_zero]
  let S := base Bool + n.chord ω
  have hc : S ∈ cube := h.range ω
  have hs := mem_region hc.1
  rw [Term.erode_fat, Term.F_fat _ _ hs _ ht hu, Term.F_fat _ _ hs _ ht hr, ← sub_mul,
    Term.swell_fat hs, mul_right_comm _ f.W.rk δ]
  apply mul_le_mul_of_nonneg_right _ f.W.rk_nonneg
  have hr' := HMat.nonneg_iff.mp (drift_nonneg (region_pd hs) s.a) y
  refine le_trans (sub_le_sub_left
    (Term.F_mono hs _ _ ht hr' le_rfl (HMat.le_iff.mp (drift_le_proj s.a hc.1) y)) _)
    ((d.bound s hs y ht hu).trans ?_)
  have he := h.err _ hc _ hy
  rwa [Dial.meter, mul_comm δ, div_mul_eq_mul_div, le_div_iff₀ (d.factor_pos s)] at he

open MeasureTheory

private theorem hit [s.FirstVar] (hf : 0 < f.W.rk) :
    ∃ q, n.Hit T d.η ε q := by
  let c := d.factor s * f.W.rk
  have cp : 0 < c := mul_pos (d.factor_pos s) hf
  have tone (w) :
      n.tone ((T).swell d.η) w (base Bool) = n.tone (d.meter s) w (base Bool) * c := by
    rw [Air.tone, Air.tone, ← integral_mul_const]
    congr 1; funext ω
    rw [Term.swell_fat (n.plus_mem (mem_region le_rfl) _), Dial.meter]
    dsimp only [c]
    have := d.factor_pos s
    field_simp
  have mass : m = n.avg (d.meter s) (base Bool) * c := by
    have he : base Bool + 0 ∈ region Bool := by rw [add_zero]; exact mem_region le_rfl
    rw [Air.mass, Term.tone_mass _ _ he, add_zero, tone, n.tone_one]
  have mp : 0 < m := mass.symm ▸ mul_pos h.avg_pos cp
  let q := (m)⁻¹ • n.helm T d.η 0
  have helm : n.helm T d.η 0 = m • q := (smul_inv_smul₀ mp.ne' _).symm
  have steady : (T).steady := Term.steady.fatten (d.raw_steady s) f
  have hz := (n.showAt Bool Y).zero_mem_dom
  have e := n.atHelm steady d.pos d.le_one hz
  have kn : 0 ≤ q := smul_nonneg (inv_nonneg.mpr mp.le) (e.M_nonneg hz)
  have cap : q ≤ proj s.a + δ • 1 := by
    apply HMat.le_iff.mpr
    intro x
    have hp : 0 ≤ proj s.a := drift_nonneg (region_pd (mem_region le_rfl)) s.a
    have hc := e.cap hz (Term.erode_le _ _) x (HMat.nonneg_iff.mp hp x)
      (fun _ ht => cost h f x ht ht)
    rw [helm, HMat.smul_quad] at hc
    apply le_of_mul_le_mul_left _ mp
    rw [HMat.add_quad, HMat.smul_quad _ 1, HMat.one_quad, mul_add, ← mul_assoc _ δ]
    exact hc
  have first (i) :
      n.tone (d.meter s) (n.first i) (base Bool) =
      n.avg (d.meter s) (base Bool) * q.diagonal i := by
    have he := n.helm_diag steady d.pos d.le_one hz i
    rw [helm, mass, HMat.diagonal_smul, add_zero, tone, mul_right_comm] at he
    exact mul_right_cancel₀ cp.ne' he.symm
  obtain ⟨hlo,hoff,hsecond⟩ := h.control q cap first
  refine ⟨q, mp, helm, kn, ?_, hoff, ?_, ?_⟩
  · have hb : n.helm T d.η 0 ≤ (m * (s.a : ℝ)) • 1 :=
      e.M_bound hz (Term.erode_le _ _)
    rw [mul_smul] at hb
    simpa only [inv_smul_smul₀ mp.ne'] using
      smul_le_smul_of_nonneg_left hb (inv_nonneg.mpr mp.le)
  · intro i j
    rw [mass, tone, mul_div_mul_right _ _ cp.ne']
    exact hsecond i j
  · intro x t u ht hu
    have hr := HMat.le_iff.mp hlo x
    rw [HMat.add_quad,HMat.smul_quad _ 1, HMat.one_quad] at hr
    have hp : 0 ≤ proj s.a := drift_nonneg (region_pd (mem_region le_rfl)) s.a
    refine le_trans (sub_le_sub_left
      ((n.showAt Bool Y).F_mono hz x K ht (HMat.nonneg_iff.mp hp x) le_rfl hr) _)
      ((cost h f x ht hu).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.le (sq_nonneg _)) mp.le

end

theorem hit_pair (s : Kit) [s.Law] [s.OfSky] [s.Calib] [s.FirstVar] {ε : ℝ} (he : 0 < ε) :
    ∃ (n : Noise) (d : Dial),
      ∀ {Y : s.N.Ob} (f : Fat ((d.pair s).tray s) Y),
        0 < f.W.rk → ∃ q, n.Hit ((d.raw s).fat f) d.η ε q := by
  obtain ⟨n,d,_,h⟩ := tune s he
  exact ⟨n,d,fun f => hit (h _ (d.track s)) f⟩

end Isle
end OAI.NumberTheory.BSD.RADCOM.C10
