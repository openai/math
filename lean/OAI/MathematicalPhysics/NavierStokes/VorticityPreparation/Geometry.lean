module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Visit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.ShellProjectionOperator
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.MemoryPhysical
public import OAI.Analysis.AsymptoticField.Exhaust
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Closed
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Band
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Memory
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.List
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Geometry of shell projection

Shells need separation for configurations through any suffix of a fold.
First prove sharp separation (using local sharp inversion and global
injectivity). Then use order compactness to extract a uniform, slow
order bound. This avoids, in particular, multiplying constants over
admissible depths. Then work out localization and displacement
for physical kernels.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open Hyperfinite PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.Asymptotic

open Wind Set Filter
open scoped FastCol Hyper

variable [Scale]

theorem Wind.Single.covers_fits (s : Single) :
    ∃ j : ℕ → Hyper ℕ, (∀ n, s.fits (j n)) ∧ {t | s.fits t} = ⋃ n, Iic (j n) := by
  choose j fit hi using fun n : ℕ => s.exists_norm_len
    (B := n + 1) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  refine ⟨j, fit, subset_antisymm ?_ (iUnion_subset (fun n _ => (fit n).mono))⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt ‖s.len t‖
  refine mem_iUnion.mpr ⟨n, show t ≤ j n from le_of_not_gt ?_⟩
  intro g
  have h := s.norm_len_mono ht g.le
  rw [hi n] at h
  exact hn.not_ge ((lt_add_one _).le.trans h)

theorem SigmaK.fitsMap (s : Single) {α : Type} {f : Hyper α → Hyper ℕ} (hf : NearlyInternal f) :
    SigmaK {t | s.fits (f t)} := by
  obtain ⟨j, _, e⟩ := s.covers_fits
  change SigmaK (f ⁻¹' {t | s.fits t})
  rw [e, preimage_iUnion]
  exact SigmaK.cover (fun _ => Hyper.kSet_of_ni (NearlyInternalOn.cut_le hf (.const _)))

theorem SigmaK.fits (s : Single) : SigmaK {t | s.fits t} :=
  fitsMap s .id

end VorticityPreparation.Asymptotic

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

open Asymptotic.Wind Filter
open scoped Asymptotic.Hyper

namespace Geo

/-! ## Normalized configurations -/

def cam (s : Single) (b : Backdrop) (l : Hyper (List Ang)) (θ t : 𝓡)
    (i : Bool) (p : AsymptoticVector3) :=
  b.ψ i t (shift θ (s.fold l p))

theorem same_of_shift {a} {p q : AsymptoticVector3}
    (h : Same (shift a p) (shift a q)) : Same p q := by
  obtain ⟨n, hn, e⟩ := h
  rw [shift_commute] at e
  exact ⟨n, hn, add_right_cancel e⟩

theorem mem_strip {x : AsymptoticVector3} {r} : x ∈ strip r ↔ cmag (hor x) ≤ r := by
  rw [cmag_le_iff_of_nonempty, Fin.forall_fin_two]
  rfl

theorem cmag_hor_le (x : AsymptoticVector3) : cmag (hor x) ≤ cmag x :=
  mem_strip.mp ⟨abs_le_cmag _ _, abs_le_cmag _ _⟩

def edge : 𝓡 := 19 / 20

theorem into : strip edge ⊆ strip 1 := tube_mono (by unfold edge; tiny_linarith)

variable {s : Single} {b : Backdrop} {l : Hyper (List Ang)} {θ t : 𝓡}
  (law : s.Law) (good : b.Good) (fit : s.fits l.length)

include law fit in
theorem full {p} (hp : p ∈ strip 1) (a) : shift a (s.fold l p) ∈ strip 1 :=
  shift_mem_strip _ (law.fold_strip fit (by norm_num) le_rfl hp)

include law good fit in
theorem inj {i j p q} (hp : p ∈ strip 1) (hq : q ∈ strip 1)
    (e : cam s b l θ t i p = cam s b l θ t j q) : i = j ∧ Same p q :=
  (good.inj (full law fit hp _) (full law fit hq _) e).imp_right fun h =>
    (law.same fit hp hq).mp (same_of_shift h)

theorem region : DiscRegion 𝓡 univ {v : AsymptoticVector3 | ‖v‖ ≤ 1} :=
  .univ_norm zero_lt_one

section
include good

theorem disc (i t) : DiscMap 𝓡 univ {v | ‖v‖ ≤ 1} (b.ψ i t) 1 := by
  intro x _ v hv
  simpa only [Function.uncurry, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero] using good.disc i (mem_univ (t, x)) (v := (0, v))
      ⟨by simpa using good.pos.le, hv⟩

theorem ni (i t) : NearlyInternal (b.ψ i t) := (good.ni i).after ((NearlyInternalOn.const t).prod .id)

theorem reg (i t) : Regular (b.ψ i t) := (disc good i t).regOn region (ni good i t)

theorem ψ_bound (i t p) : ‖b.ψ i t p‖ ≤ 1 :=
  (disc good i t).norm_le region (mem_univ p)

open Metric in
theorem ψ_fill (i t) {z x} (hz : z ∈ strip 1) (hx : ‖x - b.ψ i t z‖ < 1) :
    ∃ w, b.ψ i t w = x ∧ ‖w - z‖ = ‖x - b.ψ i t z‖ := by
  have hr := (reg good i t).mono (subset_univ (ball z 1))
  have hj w (_ : w ∈ ball z 1) :=
    (disc good i t).cjet region (ni good i t) (mem_univ w)
  have hd := (congrArg norm (good.det i t hz)).trans norm_one
  rw [← dist_eq_norm] at hx
  obtain ⟨w, hw, rfl⟩ := unit_fill_det hr hj hd (mem_ball.mpr hx)
  exact ⟨_, rfl, (unit_iso_det hr hj hd (mem_ball_self zero_lt_one) hw).symm⟩

include fit in
theorem repeats (θ t i) : Repeats (cam s b l θ t i) := by
  intro n hn p
  rw [cam, cam, s.fold_shift fit hn, shift_commute]
  exact good.periodic _ _ _ (mul_mem (s.len_int fit) hn) _

include law fit

theorem regular_cam (θ t i) : Regular (cam s b l θ t i) :=
  (reg good i t).after ((law.good fit).reg.add (.const _))

/-- Local filling and inverse bounds without needing a nearby preimage. -/
theorem fill (θ t i) {p x} (hp : p ∈ strip 1)
    (hx : ‖x - cam s b l θ t i p‖ < ‖s.wid l.length‖) :
    ∃ q, cam s b l θ t i q = x ∧ ‖q - p‖ < 1 ∧
      max (‖s.wid l.length‖ * ‖q - p‖) (‖s.len l.length‖ * ‖q 2 - p 2‖) =
        ‖x - cam s b l θ t i p‖ := by
  obtain ⟨w, e, hw⟩ := ψ_fill good i t (full law fit hp θ) (hx.trans_le (s.norm_wid_le _))
  let y := w - mk3 0 θ
  have he : ‖y - s.fold l p‖ = ‖x - cam s b l θ t i p‖ := by
    rw [show y - s.fold l p = w - shift θ (s.fold l p) by
      rw [shift, sub_add_eq_sub_sub_swap]]
    exact hw
  have hz := Fold.subset_box _ (mem_univ (p 2))
  have hb : ‖hor p‖ ≤ 1 := hor_of_strip norm_one.le hp
  obtain ⟨q, hq, hqz, eq⟩ := (law.good fit).fill hz hb (he.trans_lt hx)
  refine ⟨q, ?_, hq, ?_⟩
  · rw [cam, eq, shift, sub_add_cancel, e]
  · rw [← he, ← eq, (law.good fit).diff hz hb hqz, s.fold_g, s.fold_h]

/-- Sharp separation in the unit longitude cell. -/
theorem sharp {i j p q} (hp : p ∈ strip edge) (hq : q ∈ strip edge)
    (hz : |q 2 - p 2| ≤ 1 / 2)
    (hx : ‖cam s b l θ t j q - cam s b l θ t i p‖ < ‖s.wid l.length‖) :
    i = j ∧ max (‖s.wid l.length‖ * ‖q - p‖) (‖s.len l.length‖ * ‖q 2 - p 2‖) =
      ‖cam s b l θ t j q - cam s b l θ t i p‖ := by
  obtain ⟨u, e, hu, h⟩ := fill law good fit θ t i (into hp) hx
  have hu' : u ∈ strip 1 := strip_near hp hu (by unfold edge; tiny_linarith only) (by
    rw [show 1 - edge = 1 / 20 by unfold edge; tiny_linarith only]
    simp)
  obtain ⟨hij, n, hn, en⟩ := inj law good fit hu' (into hq) e
  have he : u 2 + n = q 2 := congrFun en 2
  have hz' : |p 2 - u 2| < 1 / 2 := by
    apply col_lt (by positivity)
    rw [abs_sub_comm, norm_abs_eq_norm, norm_div, norm_one, norm_ofNat_col, div_one]
    exact (norm_le_pi_norm (u - p) 2).trans_lt hu
  have h0 : n = 0 := by
    by_contra ne
    apply (one_le_abs_int hn ne).not_gt
    rw [show n = q 2 - u 2 by rw [← he, add_sub_cancel_left]]
    exact (abs_sub_le ..).trans_lt ((add_lt_add_of_le_of_lt hz hz').trans_eq (add_halves _))
  rw [h0, shift_zero] at en
  rw [en] at h
  exact ⟨hij, h⟩
end

/-! ## Upgrading sharp to order bounds -/

def pair : Set (AsymptoticVector3 × AsymptoticVector3) :=
  {x | x.1 ∈ strip edge ∧ x.2 ∈ strip edge ∧ |x.2 2 - x.1 2| ≤ 1 / 2}

theorem pair_exhaust : SigmaK pair := by
  let A := {p | p ∈ tube edge ∧ p 2 ∈ Icc 0 0}
  let Z := A ×ˢ A ×ˢ (univ : Set 𝓡) ×ˢ Icc (-(1 / 2 : 𝓡)) (1 / 2)
  have hA : SigmaK A := SigmaK.compact (kSet_window ..)
  have hZ : SigmaK Z := hA.prod (hA.prod (SigmaK.ambient.prod (SigmaK.compact kSet_Icc)))
  let f (x : AsymptoticVector3 × AsymptoticVector3 × 𝓡 × 𝓡) :=
    (mk3 (hor x.1) x.2.2.1, mk3 (hor x.2.1) (x.2.2.2 + x.2.2.1))
  have e : pair = f '' Z := by
    apply Subset.antisymm
    · rintro ⟨p, q⟩ ⟨hp, hq, h⟩
      exact ⟨(mk3 (hor p) 0, mk3 (hor q) 0, p 2, q 2 - p 2),
        ⟨⟨hp, le_rfl, le_rfl⟩, ⟨hq, le_rfl, le_rfl⟩, trivial, abs_le.mp h⟩, by simp [f]⟩
    · rintro _ ⟨⟨p, q, z, t⟩, ⟨hp, hq, _, h⟩, rfl⟩
      refine ⟨hp.1, hq.1, ?_⟩
      simpa [f] using abs_le.mpr h
  rw [e]
  exact hZ.image
    ((NearlyInternalOn.mk3 (NearlyInternalOn.id.fst.clm hor) NearlyInternalOn.id.snd.snd.fst).prod
      (NearlyInternalOn.mk3 (NearlyInternalOn.id.snd.fst.clm hor)
        (NearlyInternalOn.id.snd.snd.snd.add NearlyInternalOn.id.snd.snd.fst)))

/-! ## Uniform separation -/

def gap (s : Single) (d : Hyper ℕ) (i j : Bool) (p q : AsymptoticVector3) : 𝓡 :=
  if i = j then min (s.wid d)
    (max (s.wid d * cmag (q - p)) (s.len d * |q 2 - p 2|))
  else s.wid d

include law good fit in
theorem gap_sharp {i j p q} (hpq : (p, q) ∈ pair) :
    ‖gap s l.length i j p q‖ ≤
      ‖cmag (cam s b l θ t j q - cam s b l θ t i p)‖ := by
  rw [norm_cmag]
  have hm := le_max_of_le_left
    (b := s.wid l.length * cmag (q - p)) (c := s.len l.length * |q 2 - p 2|)
    (mul_nonneg (s.wid_pos fit).le (cmag_nonneg _))
  have hnn := le_min (s.wid_pos fit).le hm
  unfold gap
  rcases lt_or_ge ‖cam s b l θ t j q - cam s b l θ t i p‖ ‖s.wid l.length‖ with h | h
  · obtain ⟨he, he'⟩ := sharp law good fit hpq.1 hpq.2.1 hpq.2.2 h
    rw [ite_eq_left he, ← he']
    refine (norm_mono hnn (min_le_right ..)).trans ?_
    rcases max_choice (s.wid l.length * cmag (q - p)) (s.len l.length * |q 2 - p 2|) with e | e
    · rw [e, norm_mul, norm_cmag]
      exact le_max_left ..
    · rw [e, norm_mul, norm_abs_eq_norm]
      exact le_max_right ..
  · split
    · exact (norm_mono hnn (min_le_left ..)).trans h
    · exact h

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]

include good in
theorem cam_ni {S : Set X} {p : X → AsymptoticVector3} {l : X → Hyper (List Ang)} {θ t : X → 𝓡}
    (hl : NearlyInternalOn l S) (fit : ∀ x ∈ S, s.fits (l x).length) (ha : NearlyInternalOn θ S)
    (ht : NearlyInternalOn t S) (i) (hp : NearlyInternalOn p S) :
    NearlyInternalOn (fun x => cam s b (l x) (θ x) (t x) i (p x)) S := by
  exact (good.ni i).after
    (ht.prod ((s.ni_fold hl hp fit).add (NearlyInternalOn.mk3 (NearlyInternalOn.const 0) ha)))

/-- Uniform geometric order bound. -/
def Bound (s : Single) (b : Backdrop) (K : 𝓡) : Prop :=
  ∀ ⦃l : Hyper (List Ang)⦄, s.fits l.length → ∀ θ t i j ⦃p q⦄, (p, q) ∈ pair →
    gap s l.length i j p q ≤ K * cmag (cam s b l θ t j q - cam s b l θ t i p)

include law good in
theorem exists_bound : ∃ K : 𝓡, 1 ≤ K ∧ ‖K‖ = 1 ∧ Bound s b K := by
  let T := {l : Hyper (List Ang) | s.fits l.length} ×ˢ (univ : Set (𝓡 × 𝓡)) ×ˢ pair
  have hT : SigmaK T := (Asymptotic.SigmaK.fitsMap s ni_length).prod
    (SigmaK.ambient.prod pair_exhaust)
  have hd : NearlyInternalOn (fun x => x.1.length) T := by ni_hyper; exact NearlyInternalOn.id.fst
  have fit : ∀ x ∈ T, s.fits x.1.length := fun _ h => h.1
  have hp := (NearlyInternalOn.id (S := T)).snd.snd.fst
  have hq := (NearlyInternalOn.id (S := T)).snd.snd.snd
  have hf (r : Bool × Bool) : NearlyInternalOn (fun x =>
      gap s x.1.length r.1 r.2 x.2.2.1 x.2.2.2) T := by
    have hw := s.ni_wid.after hd
    by_cases h : r.1 = r.2
    · simp only [gap, ite_eq_left h]
      exact hw.min ((hw.mul (hq.sub hp).cmag).max
        ((s.ni_len.comp hd fit).mul ((hq.apply 2).sub (hp.apply 2)).abs))
    · simpa only [gap, ite_eq_right h]
  obtain ⟨K, h1, h2, hK⟩ := hT.linear hf
    (fun r => ((cam_ni good NearlyInternalOn.id.fst fit
      NearlyInternalOn.id.snd.fst.fst NearlyInternalOn.id.snd.fst.snd r.2 hq).sub
      (cam_ni good NearlyInternalOn.id.fst fit NearlyInternalOn.id.snd.fst.fst
        NearlyInternalOn.id.snd.fst.snd r.1 hp)).cmag)
    (fun _ _ => cmag_nonneg _)
    (fun _ _ hx => gap_sharp law good hx.1 hx.2.2)
  exact ⟨K, h1, h2, fun l hl θ t i j p q hpq => hK (i, j) (l, (θ, t), p, q) ⟨hl, trivial, hpq⟩⟩

theorem Bound.sep {K} (bd : Bound s b K) (hK : 0 ≤ K) (fit : s.fits l.length)
    {i j p q} (hp : p ∈ strip edge) (hq : q ∈ strip edge) (hz : |q 2 - p 2| ≤ 1 / 2)
    {ρ} (small : K * ρ < s.wid l.length)
    (h : cmag (cam s b l θ t j q - cam s b l θ t i p) ≤ ρ) :
    i = j ∧ s.wid l.length * cmag (q - p) ≤ K * ρ ∧ s.len l.length * |q 2 - p 2| ≤ K * ρ := by
  have g := (bd fit θ t i j ⟨hp, hq, hz⟩).trans (mul_le_mul_of_nonneg_left h hK)
  unfold gap at g
  split at g
  next he => exact ⟨he, max_le_iff.mp ((min_le_iff.mp g).resolve_left small.not_ge)⟩
  next => exact (small.not_ge g).elim

include good in
theorem diameter : ∃ D : 𝓡, 1 ≤ D ∧ ‖D‖ = 1 ∧ ∀ i t p, cmag (b.ψ i t p) ≤ D := by
  obtain ⟨D, h1, h2, hD⟩ := SigmaK.ambient.bound (fun i => (good.ni i).cmag) (fun i x _ =>
    (norm_cmag _).trans_le (ψ_bound good i x.1 x.2))
  exact ⟨D, h1, h2, fun i t p => hD i (t, p) trivial⟩

end Geo

/-!
## Geometry at a visit; shell cells

* A `Photo` of memory geometry, giving a periodic physical chart.
* Displacement formula: the synthetic calculation gives exactly normalized
  displacement in the chart.
* Localization: a kernel in the full cell is out of range unless the
  integration variables are well within bounds.

The pointwise formulas here do not involve any integration.
-/

open Geo

namespace Lens

variable {P : Profile} {a : Hyper ℕ} {s : Single}

/-- Actual annuli used in the projection have this tighter geometry. -/
structure RealFit (j : Lens) (P : Profile) (bro : Bool) (a : Hyper ℕ) : Prop extends
    Fits j P bro a where
  pos : 0 < j.r
  small : bro = false → j.r * j.d⁻¹ ≤ P.R ∧ j.d⁻¹ ≤ 1

variable {bro : Bool} {j : Lens}

theorem real_broad (P a) : (broad P a).RealFit P true a :=
  ⟨broad_fits .., zero_lt_one, by simp⟩

theorem real_far (h : P.Good) {b} (hb : b ≤ a) : (far P b).RealFit P false a :=
  ⟨far_fits P hb, zero_lt_one, fun _ => by simp [far, r, d, h.R_le]⟩

theorem real_near {M : Memory} (h : M.Good) {i} (hi : M.s.fits i) (a) :
    (M.nearLens i).RealFit M.P false a := by
  refine ⟨Memory.nearLens_fits h i a, Memory.nearLens_pos h hi, fun _ => ?_⟩
  simp [Memory.nearLens, near, r, d,
    mul_le_of_le_one_right h.profile.R_pos.le (M.s.wid_le i)]

theorem RealFit.rho_pos (hj : j.RealFit P bro a) (hp : P.Good) (fit : s.fits a) :
    0 < j.rho s a :=
  hj.toFits.rho_pos hp fit hj.pos

theorem broad_rho (P s a) : (broad P a).rho s a = P.U := by
  simp [rho, broad, r, d, b]

/-- Half cell in integration coordinates. -/
def half (j : Lens) (s : Single) (a : Hyper ℕ) :=
  (s.len (a - j.b) / 2) / j.rho s a

theorem len_subcell (fit : s.fits a) (hle : j.b ≤ a) (τ) :
    s.len (a - j.b) * (s.len j.b * j.subcell s a τ) = τ * j.rho s a := by
  rw [← mul_assoc, ← s.len_split fit hle, subcell]
  rw [← mul_assoc, mul_left_comm, mul_inv_cancel₀ (s.len_pos fit).ne', mul_one, mul_comm]

theorem RealFit.cell (hj : j.RealFit P bro a) (hp : P.Good) (fit : s.fits a) (τ) :
    |s.len j.b * j.subcell s a τ| ≤ 1 / 2 ↔ |τ| ≤ j.half s a := by
  have hd := s.len_pos (fit.sub j.b)
  rw [← mul_le_mul_iff_right₀ hd, ← abs_of_pos hd, ← abs_mul, abs_of_pos hd,
    len_subcell fit hj.le, abs_mul, abs_of_pos (hj.rho_pos hp fit), mul_one_div, half,
    le_div_iff₀ (hj.rho_pos hp fit)]

theorem half_broad (P s a) : (broad P a).half s a = P.span true := by
  rw [half, broad_rho]
  simp [broad, b, Profile.span, div_eq_mul_inv, mul_comm]

/-- Source location in cell with offset z. -/
def source (j : Lens) (s : Single) (a : Hyper ℕ)
    (p : AsymptoticVector3) (z τ : 𝓡) (h : AsymptoticVector2) :=
  p + mk3 (j.r • h) (z + j.subcell s a τ)

theorem hor_source (j s a p z τ h) : hor (source j s a p z τ h) = hor p + j.r • h := by
  rw [source, map_add, hor_mk3]

theorem source_z (j s a p z τ h) :
    source j s a p z τ h 2 = p 2 + (z + j.subcell s a τ) := rfl

end Lens

namespace Memory

/-- Geometry throughout a physical realization. -/
structure Calibration (M : Memory) : Prop where
  good : M.Good
  law : M.s.Law
  sep : Geo.Bound M.s M.b (M.P.box / 2)
  diam (i t p) : cmag (M.b.ψ i t p) ≤ M.P.U / 16
  box : 4 ≤ M.P.box
  slack : M.P.box * M.P.R ≤ 1 / 2

/-- Instant of physical geometry. -/
structure Photo (M : Memory) where
  cal : M.Calibration
  v : Visit
  l : Hyper (List Ang)
  θ : 𝓡
  δ : 𝓡
  base : 𝓡
  pos : 0 < base
  slow : ‖base‖ = 1
  fit : M.s.fits v.depth
  ni : NearlyInternal v.angle
  see : v.Sighting M.s l θ δ

variable {M : Memory}
namespace Photo
variable (w : M.Photo)

abbrev a := w.v.depth

include w

theorem fit' : M.s.fits w.l.length := w.see.depth ▸ w.fit
theorem good : M.Good := w.cal.good
theorem bd : M.b.Good := w.good.backdrop
theorem prop : M.P.Good := w.good.profile

def H := w.base * M.s.size w.a

theorem Hpos : 0 < w.H := mul_pos w.pos (M.s.size_pos w.fit)

theorem Hslow : ‖w.H‖ = 1 := by
  rw [H, norm_mul, w.slow, M.s.norm_size w.fit, mul_one]

def Y₀ (i : Bool) (p : AsymptoticVector3) := cam M.s M.b w.l w.θ w.v.time i (shift w.δ p)
def Y := M.b.sight M.s w.base w.l w.θ w.δ w.v.time

theorem Y_eq (i p) : w.Y i p = w.H • w.Y₀ i p := by
  rw [H, a, w.see.depth]
  rfl

theorem normY (i p) : ‖w.Y i p‖ ≤ 1 := by
  rw [w.Y_eq, norm_smul, w.Hslow, one_mul]
  exact ψ_bound w.bd ..

theorem diam (i j p q) :
    cmag (w.Y j q - w.Y i p) ≤ w.H * (M.P.U / 8) := by
  rw [w.Y_eq, w.Y_eq, ← smul_sub, cmag_smul, abs_of_pos w.Hpos]
  refine mul_le_mul_of_nonneg_left ((cmag_sub_le _ _).trans ?_) w.Hpos.le
  rw [show M.P.U / 8 = M.P.U / 16 + M.P.U / 16 by tiny_linarith]
  exact add_le_add (w.cal.diam ..) (w.cal.diam ..)

theorem repeats₀ (i) : Repeats (w.Y₀ i) := by
  intro n hn p
  rw [Y₀, Y₀, shift_commute]
  exact repeats w.bd w.fit' _ _ _ n hn _

theorem inj {i j p q} (hp : p ∈ strip 1) (hq : q ∈ strip 1)
    (he : w.Y i p = w.Y j q) : i = j ∧ Same p q := by
  rw [w.Y_eq, w.Y_eq] at he
  exact (Geo.inj w.cal.law w.bd w.fit' (shift_mem_strip _ hp) (shift_mem_strip _ hq)
    (smul_right_injective _ w.Hpos.ne' he)).imp_right same_of_shift

theorem lift {i p x} (hp : p ∈ strip 1)
    (hx : ‖x - w.Y i p‖ < ‖M.s.wid w.a‖) :
    ∃ q, w.Y i q = x ∧ ‖q - p‖ < 1 := by
  have h : ‖w.H⁻¹ • x - w.Y₀ i p‖ < ‖M.s.wid w.l.length‖ := by
    rw [← w.see.depth, ← one_mul ‖w.H⁻¹ • x - w.Y₀ i p‖, ← w.Hslow, ← norm_smul,
      smul_sub, smul_inv_smul₀ w.Hpos.ne', ← w.Y_eq]
    exact hx
  obtain ⟨q, e, lt, _⟩ := fill w.cal.law w.bd w.fit' _ _ _ (shift_mem_strip _ hp) h
  refine ⟨q - mk3 0 w.δ, ?_, ?_⟩
  · rw [w.Y_eq, Y₀, shift, sub_add_cancel, e, smul_inv_smul₀ w.Hpos.ne']
  · rw [← sub_add_eq_sub_sub_swap]
    exact lt

theorem axis : M.AxisOK w.base Mask.clear w.v ‖M.s.len w.a‖ :=
  w.good.axis_ok w.pos w.slow w.fit le_rfl w.ni _

theorem jac (i) {p} (hp : p ∈ strip edge) :
    M.A w.base Mask.clear w.v i p = jacobianWithin univ (w.Y i) p :=
  w.good.jac_eq w.cal.law w.see w.fit hp _ _

theorem det (i) {p} (hp : p ∈ strip edge) :
    (jacobianWithin univ (w.Y i) p).det = w.base ^ 3 := by
  rw [← w.jac i hp]
  exact w.axis.det ..

theorem chart : Chart w.Y where
  reg i := by
    rw [funext (w.Y_eq i)]
    exact (RegularOn.const _).smul ((regular_cam w.cal.law w.bd w.fit' _ _ _).after
      (RegularOn.id.add (.const _)))
  periodic i p := by
    rw [← one_smul 𝓡 (asymptoticUnitVec 2), ← shift_asymptoticUnitVec,
      w.Y_eq, w.Y_eq, w.repeats₀ i 1 (one_mem _)]
  inj hp hq he := by
    have mono := tube_mono (show (9 : 𝓡) / 10 ≤ 1 by tiny_linarith)
    obtain ⟨h, n, hn, e⟩ := w.inj (mono hp) (mono hq) he
    exact ⟨h, n, hn, e.symm.trans (shift_asymptoticUnitVec ..)⟩
  det i p hp := by
    rw [w.det i (tube_mono (by unfold edge; tiny_linarith) hp)]
    exact pow_ne_zero _ w.pos.ne'

/-! ## Localization -/

variable {bro : Bool} {j : Lens}

theorem span_fits (hj : j.RealFit M.P bro w.a) : M.P.span bro ≤ j.half M.s w.a := by
  cases bro with
  | true => rw [hj.broad rfl, Lens.half_broad]
  | false =>
    rw [Lens.half, le_div_iff₀ (hj.rho_pos w.prop w.fit), Lens.rho]
    have hc := w.fit.sub j.b
    have hu := mul_le_of_le_one_right
      (mul_nonneg hj.pos.le (inv_pos.mpr (hj.toFits.d_pos w.prop)).le) (M.s.wid_le (w.a - j.b))
    exact (mul_le_mul_of_nonneg_left (hu.trans (hj.small rfl).1) w.prop.box_pos.le).trans
      (w.cal.slack.trans (div_le_div_of_nonneg_right (M.s.len_ge hc) zero_le_two))

/-- Apply the suffix order estimate after folding the prefix. -/
theorem cell_sep {i j p q} (hp : p ∈ strip edge) (hq : q ∈ strip edge)
    {ρ} (hd : cmag (w.Y₀ j q - w.Y₀ i p) ≤ ρ)
    {b} (hb : b ≤ w.a) (small : (M.P.box / 2) * ρ < M.s.wid (w.a - b))
    {k} (hk : k ∈ cInt) (hz : |M.s.len b * (q 2 - p 2) - k| ≤ 1 / 2) :
    i = j ∧ M.s.len (w.a - b) * |M.s.len b * (q 2 - p 2) - k| ≤ M.P.box / 2 * ρ ∧
    (b = 0 → M.s.wid (w.a - b) * cmag (hor q - hor p) ≤ M.P.box / 2 * ρ) := by
  have hb' : b ≤ w.l.length := w.see.depth ▸ hb
  obtain ⟨u, r, eu, er, el⟩ : ∃ u r : Hyper (List Ang), u.length = b ∧
      r.length = w.l.length - b ∧ w.l = u ++ r := by
    generalize w.l = l at hb' ⊢
    transfer t [hb']
    exact ⟨_, _, by rw [List.length_take, min_eq_left hb'], List.length_drop,
      (List.take_append_drop _ _).symm⟩
  rw [← w.see.depth] at er
  have fu : M.s.fits u.length := eu ▸ w.fit.mono hb
  have fr : M.s.fits r.length := er ▸ w.fit.sub b
  let f p := M.s.fold u (shift w.δ p)
  have mem {p} (h : p ∈ strip edge) : f p ∈ strip edge :=
    w.cal.law.fold_strip fu (by unfold edge; norm_num) (by unfold edge; norm_num)
      (shift_mem_strip _ h)
  have e i p : w.Y₀ i p = cam M.s M.b r w.θ w.v.time i (f p) := by
    rw [Y₀, cam, el, M.s.fold_append fu fr]
    rfl
  have e' : shift (-k) (f q) 2 - f p 2 = M.s.len b * (q 2 - p 2) - k := by
    simp only [f, shift_z, Fold.apply_z, Single.fold_f, eu]
    rw [add_sub_right_comm, ← mul_sub, add_sub_add_right_eq_sub, ← sub_eq_add_neg]
  rw [← e'] at hz ⊢
  rw [e, e, ← repeats w.bd fr _ _ j _ (neg_mem hk) (f q)] at hd
  obtain ⟨he, h1, h2⟩ := w.cal.sep.sep (div_nonneg w.prop.box_pos.le zero_le_two)
    fr (mem hp) (shift_mem_strip _ (mem hq)) hz (er ▸ small) hd
  rw [er] at h1 h2
  refine ⟨he, h2, fun hb0 => le_trans ?_ h1⟩
  apply mul_le_mul_of_nonneg_left _ (M.s.wid_pos (w.fit.sub b)).le
  refine le_trans ?_ (cmag_hor_le _)
  rw [map_sub, hor_shift]
  have e := Hyper.drop_length u
  rw [eu, hb0, Hyper.drop_zero] at e
  simp [f, e, Single.fold_nil]

theorem localize (hj : j.RealFit M.P bro w.a)
    {z} (hz : M.s.len j.b * z ∈ cInt) {τ} (ht : |τ| ≤ j.half M.s w.a)
    {p q h} (he : q = j.source M.s w.a p z τ h) (hp : p ∈ strip edge) (hq : q ∈ strip edge)
    {obs src} (hd : cmag (w.Y₀ src q - w.Y₀ obs p) ≤ j.rho M.s w.a) :
    (bro = true ∨ obs = src) ∧ |τ| ≤ M.P.span bro ∧ cmag h ≤ M.P.box / 2 := by
  have ey : hor q - hor p = j.r • h := by rw [he, Lens.hor_source, add_sub_cancel_left]
  have simple (hr : j.r = 1) : cmag h ≤ M.P.box / 2 := by
    rw [hr, one_smul] at ey
    rw [← ey]
    exact (cmag_sub_le _ _).trans ((add_le_add (mem_strip.mp hq) (mem_strip.mp hp)).trans
      (by unfold edge; tiny_linarith only [w.cal.box]))
  cases bro
  case true =>
    obtain rfl := hj.broad rfl
    rw [Lens.half_broad] at ht
    exact ⟨.inl rfl, ht, simple rfl⟩
  have box := w.prop.box_pos
  have halfbox := (div_pos box zero_lt_two).le
  have hw := M.s.wid_pos (w.fit.sub j.b)
  obtain ⟨hs, hs'⟩ := hj.small rfl
  have small : (M.P.box / 2) * j.rho M.s w.a < M.s.wid (w.a - j.b) := by
    rw [Lens.rho, ← mul_assoc]
    apply mul_lt_of_lt_one_left hw
    refine (mul_le_mul_of_nonneg_left hs halfbox).trans_lt ?_
    rw [div_mul_eq_mul_div]
    tiny_linarith only [w.cal.slack]
  apply (hj.cell w.prop w.fit τ).mpr at ht
  have ez : M.s.len j.b * (q 2 - p 2) - M.s.len j.b * z = M.s.len j.b * j.subcell M.s w.a τ := by
    rw [he, Lens.source_z, add_sub_cancel_left, mul_add, add_sub_cancel_left]
  obtain ⟨ho, ht', hh⟩ := w.cell_sep hp hq hd hj.le small hz (by rwa [ez])
  refine ⟨.inr ho, ?_, ?_⟩
  · have hr := hj.rho_pos w.prop w.fit
    rw [ez, ← abs_of_pos (M.s.len_pos (w.fit.sub j.b)), ← abs_mul, Lens.len_subcell w.fit hj.le,
      abs_mul, abs_of_pos hr, mul_le_mul_iff_left₀ hr] at ht'
    exact ht'.trans (half_le_self box.le)
  · rcases (show 0 ≤ j.b from zero_le).eq_or_lt with hb | hb
    · specialize hh hb.symm
      rw [ey, cmag_smul, abs_of_pos hj.pos, Lens.rho,
        mul_comm _ (M.s.wid (w.a - j.b)), mul_left_comm (M.P.box / 2),
        mul_le_mul_iff_right₀ hw, mul_left_comm (M.P.box / 2), mul_le_mul_iff_right₀ hj.pos] at hh
      exact hh.trans (mul_le_of_le_one_right halfbox hs')
    · exact simple (hj.far hb)

end Photo

/-! ## Echo algebra for the displacement formula -/

namespace Delta

variable {a b : Hyper ℕ}

variable {f g : Hyper ℕ → AsymptoticVector2}

theorem echo (M : Memory) (a f) : M.echo Mask.clear a f =
    a.range.sum fun t => M.s.wid (a - 1 - t) • f t := by
  simp only [Memory.echo, Mask.not_hides_clear, ↓reduceIte]

variable (fit : M.s.fits a)

theorem tap_ni (M : Memory) (a : Hyper ℕ) (hf : NearlyInternal f) :
    NearlyInternalOn (fun t => M.s.wid (a - 1 - t) • f t) a.range.carrier :=
  (M.s.ni_wid.after (by ni_hyper)).smul
    (hf.mono (subset_univ _))

include fit

theorem echo_sub (hf : NearlyInternal f) (hg : NearlyInternal g) :
    M.echo Mask.clear a (fun t => f t - g t) = M.echo Mask.clear a f - M.echo Mask.clear a g := by
  simp only [echo, smul_sub]
  exact Hyper.sum_sub fit.small.poly.card_range (tap_ni M a hf) (tap_ni M a hg)

theorem echo_scale (hf : NearlyInternal f) (r : 𝓡) (h : ∀ t < a, g t = r • f t) :
    M.echo Mask.clear a g = r • M.echo Mask.clear a f := by
  have hp := fit.small.poly.card_range
  rw [echo, echo, ← Hyper.sum_smul hp (tap_ni M a hf)]
  exact Hyper.sum_congr hp fun t ht => by rw [h t (Hyper.mem_range.mp ht), smul_comm]

theorem short (le : b ≤ a) (hf : NearlyInternal f) (h : ∀ t < a, b ≤ t → f t = 0) :
    M.echo Mask.clear a f = M.s.wid (a - b) • M.echo Mask.clear b f := by
  have fb := fit.mono le
  have fc := fit.sub b
  have hp := fb.small.poly.card_range
  have hsum := Hyper.sum_range_add fb.small.poly fc.small.poly
    (f := fun t => M.s.wid (a - 1 - t) • f t)
  rw [add_tsub_cancel_of_le le] at hsum
  rw [echo, echo, hsum (tap_ni M a hf), ← Hyper.sum_smul hp (tap_ni M b hf)]
  refine (congrArg₂ (· + ·) (Hyper.sum_congr hp ?_) ?_).trans (add_zero _)
  · intro t ht
    have ht := Hyper.mem_range.mp ht
    rw [show a - 1 - t = a - b + (b - 1 - t) by transfer i [ht, le]; omega,
      M.s.wid_add, mul_smul]
  · rw [← Hyper.sum_zero fc.small.poly.card_range]
    refine Hyper.sum_congr fc.small.poly.card_range (fun t ht => ?_)
    have ht := Hyper.mem_range.mp ht
    rw [h _ (by transfer i [ht]; omega) (le_self_add), smul_zero]

theorem integer_above (le : b ≤ a) {z} (hz : M.s.len b * z ∈ cInt) :
    M.s.len a * z ∈ cInt := by
  rw [M.s.len_split fit le, mul_assoc]
  exact mul_mem (M.s.len_int (fit.sub b)) hz

end Delta

namespace Photo
open Delta
variable (w : M.Photo)

/-- Current absolute input to the backdrop. -/
def spot (p : AsymptoticVector3) :=
  mk3 (M.mark Mask.clear (w.v.atZ M.s (p 2)) (hor p)) ((w.v.atZ M.s (p 2)).angle w.a)

theorem at_spot {p} (hp : p ∈ strip edge) (i) :
    w.Y₀ i p = M.b.ψ i w.v.time (w.spot p) :=
  smul_right_injective _ w.Hpos.ne' ((w.Y_eq i p).symm.trans
    (w.good.sight_eq w.see w.fit hp w.base i))

def phase (z : 𝓡) := (w.v.atZ M.s z).angle

theorem ni_phase (z) : NearlyInternal (w.phase z) := w.v.ni_atZ w.ni w.fit z

theorem phase_add (x z t) :
    w.phase (x + z) t = w.phase x t + Lens.gridPhase M.s w.a z t := by
  simp only [phase, Visit.atZ_angle, Lens.gridPhase, a, mul_add, add_assoc]

variable {bro : Bool} {j : Lens}

theorem phase_cell (x z τ) {t} (ht : t ≤ w.a) :
    w.phase (x + (z + j.subcell M.s w.a τ)) t =
      w.phase (x + z) t + j.rho M.s w.a * ((M.s.len (w.a - t))⁻¹ * τ) := by
  rw [← add_assoc, phase_add, Lens.gridPhase, min_eq_left ht, Lens.subcell]
  have e := M.s.len_split w.fit ht
  -- ratio len_t / len_a
  have hr : M.s.len t * (M.s.len w.a)⁻¹ = (M.s.len (w.a - t))⁻¹ := by
    rw [e, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (M.s.len_pos (w.fit.mono ht)).ne', one_mul]
  rw [← mul_assoc, mul_left_comm, hr, mul_assoc]

def mem (x : 𝓡) := M.echo Mask.clear w.a fun t => M.s.c (w.phase x t)

theorem mark {p : AsymptoticVector3} (hp : p ∈ strip edge) :
    hor (w.spot p) = M.s.wid w.a • hor p + w.mem (p 2) := by
  rw [spot, hor_mk3, Memory.mark,
    w.prop.sat_id _ (cmag_le_iff_of_nonempty.mp (mem_strip.mp hp))]
  rfl

theorem mem_sub (x y) : w.mem x - w.mem y =
    M.echo Mask.clear w.a (fun t => M.s.c (w.phase x t) - M.s.c (w.phase y t)) :=
  (echo_sub w.fit (M.s.regular_c.ni.after (w.ni_phase _))
    (M.s.regular_c.ni.after (w.ni_phase _))).symm

theorem rho_d (hj : j.RealFit M.P bro w.a) :
    j.rho M.s w.a * j.d = M.s.wid (w.a - j.b) * j.r := by
  rw [Lens.rho, mul_right_comm, mul_assoc j.r, inv_mul_cancel₀ (hj.toFits.d_pos w.prop).ne',
    mul_one, mul_comm]

theorem grid_diff (hj : j.RealFit M.P bro w.a) {z} (hz : M.s.len j.b * z ∈ cInt) (x) :
    w.mem (x + z) - w.mem x = (j.rho M.s w.a * j.d) • M.echo Mask.clear j.b (fun t =>
      M.s.c (w.phase x t + Lens.gridPhase M.s w.a z t) - M.s.c (w.phase x t)) := by
  simp only [mem_sub, ← phase_add]
  rw [short w.fit hj.le
    ((M.s.regular_c.ni.after (w.ni_phase _)).sub (M.s.regular_c.ni.after (w.ni_phase _)))]
  · rw [w.rho_d hj]
    rcases (show 0 ≤ j.b from zero_le).eq_or_lt with hb | hb
    · rw [← hb, Delta.echo, Hyper.sum_range_zero, smul_zero, smul_zero]
    · rw [hj.far hb, mul_one]
  · intro t ht le
    rw [phase_add, Lens.gridPhase, min_eq_left ht.le,
      M.s.periodic_c (integer_above (w.fit.mono ht.le) le hz), sub_self]

theorem cell_diff (hj : j.RealFit M.P bro w.a) (x z τ) :
    w.mem (x + (z + j.subcell M.s w.a τ)) - w.mem (x + z) =
      j.rho M.s w.a • M.echo Mask.clear w.a (fun t =>
        adh M.s.c (w.phase x t + Lens.gridPhase M.s w.a z t)
          ((M.s.len (w.a - t))⁻¹ * τ) (j.rho M.s w.a)) := by
  have hr := (hj.rho_pos w.prop w.fit).ne'
  rw [← inv_smul_eq_iff₀ hr, mem_sub]
  exact (echo_scale w.fit ((M.s.regular_c.ni.after (w.ni_phase _)).sub
    (M.s.regular_c.ni.after (w.ni_phase _))) _ fun t ht => by
      rw [adh, ite_eq_right hr, w.phase_cell _ _ _ ht.le, phase_add, smul_eq_mul]).symm

theorem delta_eq (hj : j.RealFit M.P bro w.a) {z} (hz : M.s.len j.b * z ∈ cInt)
    {p q τ h} (he : q = j.source M.s w.a p z τ h)
    (hp : p ∈ strip edge) (hq : q ∈ strip edge) :
    hor (w.spot q) - hor (w.spot p) =
      j.rho M.s w.a • M.delta Mask.clear (w.v.atZ M.s (p 2)) j (Lens.gridPhase M.s w.a z) h τ := by
  rw [w.mark hp, w.mark hq, he, Lens.hor_source, Lens.source_z,
    add_sub_add_comm, ← smul_sub, add_sub_cancel_left]
  have hor_term :
      M.s.wid w.a • (j.r • h) = (j.rho M.s w.a * j.d) • (M.s.wid j.b • h) := by
    rw [w.rho_d hj, smul_smul, smul_smul, mul_right_comm (M.s.wid (w.a - j.b)),
      ← M.s.wid_split hj.le]
  rw [← sub_add_sub_cancel _ (w.mem (p 2 + z)) (w.mem (p 2)), add_comm (_ - _),
    cell_diff w hj, grid_diff w hj hz, hor_term, ← add_assoc, ← smul_add, mul_smul,
    ← smul_add]
  rfl

theorem displacement (hj : j.RealFit M.P bro w.a) {obs src} (ho : bro = true ∨ obs = src)
    {z} (hz : M.s.len j.b * z ∈ cInt)
    {p q τ h} (he : q = j.source M.s w.a p z τ h)
    (hp : p ∈ strip edge) (hq : q ∈ strip edge) :
    M.disp Mask.clear (w.v.atZ M.s (p 2)) bro obs src j (Lens.gridPhase M.s w.a z)
        (hor p) h τ =
      (j.rho M.s w.a)⁻¹ • (w.Y₀ src q - w.Y₀ obs p) := by
  let x := w.spot p
  let d := mk3 (M.delta Mask.clear (w.v.atZ M.s (p 2)) j (Lens.gridPhase M.s w.a z) h τ) τ
  let ρ := j.rho M.s w.a
  let k := M.s.len w.a * z
  have hr : ρ ≠ 0 := (hj.rho_pos w.prop w.fit).ne'
  have hk : k ∈ cInt := integer_above w.fit hj.le hz
  have loc : w.spot q = shift k (x + ρ • d) := by
    apply ext_hor
    · rw [hor_shift, map_add, map_smul, hor_mk3, ← delta_eq w hj hz he hp hq]
      exact (add_sub_cancel _ _).symm
    · rw [shift_z]
      change w.phase (q 2) w.a = w.phase (p 2) w.a + ρ * τ + k
      rw [he, Lens.source_z, w.phase_cell _ _ _ le_rfl, phase_add, Lens.gridPhase, min_self,
        tsub_self, M.s.len_zero, inv_one, one_mul, add_right_comm]
  rw [w.at_spot hp, w.at_spot hq, loc, w.bd.periodic _ _ _ hk]
  let F i := M.b.ψ i w.v.time
  change adh (F src) x d ρ + (if bro then j.d • (F src x - F obs x) else 0) =
    ρ⁻¹ • (F src (x + ρ • d) - F obs x)
  rw [adh, ite_eq_right hr]
  split
  next hb =>
    have e : ρ⁻¹ = j.d := by simp [ρ, hj.broad hb, Lens.broad_rho]; rfl
    rw [e, ← smul_add, sub_add_sub_cancel]
  next hb => rw [ho.resolve_left hb, add_zero]

end Photo
end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
