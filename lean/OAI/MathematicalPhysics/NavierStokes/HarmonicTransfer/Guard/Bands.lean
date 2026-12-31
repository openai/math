module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.Analysis.AsymptoticField.Trajectory.Basic
import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Trajectory.Stability
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Flow.Peano
import OAI.Analysis.AsymptoticField.Trajectory.Mapper
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Warp

/-!
# Noncrossing and seal construction tools

Tools for the seal construction in Paper II §A18.

Seals use mask levels in the Colombeau ordered field. The value
range is [0,1]. The values are constant up to power-small errors along the
allowed trajectories (errors included); this is the basic noncrossing
criterion we want. Here we show that we can test it on trajectories staying
strictly in the transition band. Also constructors for stationary seals,
tools for time concatenation and moving frames, estimates for the oval profile.
-/

open OAI.Analysis AsymptoticField.Flow
open AsymptoticField.SeparatedParameters AsymptoticField.Trajectory
open scoped AsymptoticField.Hyperfinite NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.Guard

open AsymptoticField Set
open scoped FastCol

lemma one_le_large [p : Params] {i} : 1 ≤ large i := Real.one_le_exp (p.B_pos i).le

variable [Scale]

/-- To control a nearly internal function with clipping at two levels,
test on ordered segments staying strictly between those levels. -/
theorem clipped_lt {a b lo hi : 𝓡} {f : 𝓡 → 𝓡} (ni : NearlyInternalOn f (uIcc a b))
    (small : ∀ s t, s ≤ t → Icc s t ⊆ uIcc a b →
      (∀ x ∈ Icc s t, f x ∈ Ioo lo hi) → ‖f t - f s‖ < 1) :
    ‖max lo (min hi (f b)) - max lo (min hi (f a))‖ < 1 := by
  let g x := max lo (min hi (f x))
  change ‖g b - g a‖ < 1
  suffices ∀ x y, uIcc x y ⊆ uIcc a b → g x < g y → ‖g y - g x‖ < 1 by
    rcases lt_trichotomy (g a) (g b) with h | h | h
    · exact this _ _ .rfl h
    · rw [h, sub_self, norm_zero]; exact zero_lt_one
    · rw [norm_sub_rev]
      exact this _ _ (uIcc_comm ..).subset h
  intro x y sub h
  have lb : lo ≤ g x := le_max_left ..
  have eq : g y = min hi (f y) :=
    max_eq_right ((lt_max_iff.mp (lb.trans_lt h)).resolve_left (lt_irrefl _)).le
  have ub := eq.le.trans (min_le_left ..)
  have start : f x ≤ g x :=
    (min_le_iff.mp (le_max_right ..)).resolve_left (h.trans_le ub).not_ge
  -- Cross a middle band of half the thickness.
  obtain ⟨z, xz, zy⟩ := exists_between h
  have l := left_lt_add_div_two.mpr xz
  have r := add_div_two_lt_right.mpr zy
  rw [add_comm] at r
  obtain ⟨t, ht, s, hs, fs, ft, mid⟩ := (ni.mono sub).crosses
    (start.trans l.le) (div_le_div_of_nonneg_right (add_le_add_left h.le _) zero_le_two)
    (r.le.trans (eq.le.trans (min_le_right ..)))
  have seg := (uIcc_subset_uIcc (uIcc_subset_uIcc_left ht hs) ht).trans sub
  have hit : ∀ u ∈ uIcc s t, f u ∈ Ioo lo hi := fun u hu =>
    ⟨(lb.trans_lt l).trans_le (mid u hu).1, ((mid u hu).2.trans_lt r).trans_le ub⟩
  have : ‖f t - f s‖ < 1 := by
    rcases le_total s t with st | ts
    · rw [uIcc_of_le st] at seg hit
      exact small s t st seg hit
    rw [uIcc_comm, uIcc_of_le ts] at seg hit
    rw [norm_sub_rev]
    exact small t s ts seg hit
  rwa [ft, fs, ← sub_div, add_sub_add_right_eq_sub, norm_div, norm_ofNat_col, div_one] at this

/-- Criterion for sealing: check only paths strictly inside the transition band. -/
theorem seal_of_band [Params] {v : Wind} {I : Set 𝓡} {ψ : Stamp}
    (mask : CMask I ψ tame)
    (h : ∀ a b, a ≤ b → Icc a b ⊆ I → ∀ x : CCurve AsymptoticVector3,
      x.Tracks (Icc a b) toll v → (∀ t ∈ Icc a b, ψ t (x t) ∈ Ioo 0 1) →
      ‖ψ b (x b) - ψ a (x a)‖ < 1) : Seal v I ψ := by
  refine ⟨mask, ?_⟩
  intro a b ab hab x hx
  rw [← uIcc_of_le ab] at hab hx
  have ni : NearlyInternalOn (fun t => ψ t (x t)) (uIcc a b) :=
    mask.ni.comp (NearlyInternalOn.id.prod hx.ni) fun _ ht => ⟨hab ht, trivial⟩
  have clip := clipped_lt ni (fun s t st sub => h s t st (sub.trans hab) x (hx.mono sub))
  have l := mask.range (hab left_mem_uIcc) (x a)
  have r := mask.range (hab right_mem_uIcc) (x b)
  simpa only [min_eq_right l.2, min_eq_right r.2, max_eq_right l.1, max_eq_right r.1] using clip

/-! ## Round profiles for stationary seals -/

section Profile

variable {x y : 𝓡}

theorem shade_range (x : 𝓡) : shade x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

theorem shade_lip (x y : 𝓡) : |shade x - shade y| ≤ |x - y| := by
  refine (abs_max_sub_max_le_max ..).trans ?_
  have diag (z : 𝓡) : |z - z| ≤ |x - y| := by simp only [sub_self, abs_zero]; exact abs_nonneg _
  refine max_le (diag _) ((abs_min_sub_min_le_max ..).trans (max_le (diag _) ?_))
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

theorem ni_shade : NearlyInternal shade :=
  (NearlyInternalOn.const _).max
    ((NearlyInternalOn.const _).min ((NearlyInternalOn.const _).sub NearlyInternalOn.id))

theorem shade_sharp (x y : 𝓡) : ‖shade x - shade y‖ ≤ ‖x - y‖ :=
  norm_le_norm_of_abs_le_abs (shade_lip x y)

theorem shade_pos : 0 < shade x ↔ x < 2 := by
  rw [shade, lt_max_iff, lt_min_iff, sub_pos]
  exact (or_iff_right (lt_irrefl _)).trans (and_iff_right zero_lt_one)

theorem shade_lt : shade x < 1 ↔ 1 < x := by
  rw [shade, max_lt_iff, min_lt_iff, sub_lt_comm, ← one_add_one_eq_two, add_sub_cancel_right]
  exact (and_iff_right zero_lt_one).trans (or_iff_right (lt_irrefl _))

theorem shade_full (hx : x ≤ 1) : shade x = 1 :=
  (shade_range x).2.antisymm (le_of_not_gt <| shade_lt.not.mpr hx.not_gt)

end Profile

section Round

variable {x y : AsymptoticVector3} {R : 𝓡}

theorem round_range (R : 𝓡) (x : AsymptoticVector3) : roundMask R x ∈ Icc 0 1 := shade_range _

theorem round_pos (hr : 0 < R) : 0 < roundMask R x ↔ clen x < 2 * R :=
  shade_pos.trans (div_lt_iff₀ hr)

theorem round_lt (hr : 0 < R) : roundMask R x < 1 ↔ R < clen x :=
  shade_lt.trans (one_lt_div hr)

theorem round_full (hr : 0 < R) (hx : clen x ≤ R) : roundMask R x = 1 :=
  shade_full ((div_le_one hr).mpr hx)

theorem round_outer (hr : 0 < R) (hx : 0 < roundMask R x) : ‖x‖ ≤ ‖R‖ := by
  simpa only [norm_clen, norm_mul, norm_ofNat_col, one_mul] using
    AsymptoticField.norm_mono (clen_nonneg _) ((round_pos hr).mp hx).le

theorem round_inner (hr : 0 < R) (hx : roundMask R x < 1) : ‖R‖ ≤ ‖x‖ := by
  simpa only [norm_clen] using AsymptoticField.norm_mono hr.le ((round_lt hr).mp hx).le

theorem round_ring (hr : 0 < R) (hx : roundMask R x ∈ Ioo 0 1) : ‖x‖ = ‖R‖ :=
  (round_outer hr hx.1).antisymm (round_inner hr hx.2)

theorem round_lip (hr : 1 ≤ ‖R‖) (x y : AsymptoticVector3) :
    ‖roundMask R x - roundMask R y‖ ≤ ‖x - y‖ := by
  refine (shade_sharp ..).trans ?_
  rw [← sub_div, norm_div]
  exact (div_le_self (norm_nonneg _) hr).trans (norm_clen_sub_le x y)

theorem round_ni (R : 𝓡) : NearlyInternal (roundMask R) := by
  unfold roundMask
  simp only [div_eq_mul_inv]
  exact ni_shade.after (ni_clen.mul (NearlyInternalOn.const _))

theorem static (hr : 1 ≤ ‖R‖) (I : Set 𝓡) {M : ℝ} (hM : 1 ≤ M) :
    CMask I (fun _ => roundMask R) M where
  ni := (round_ni _).after NearlyInternalOn.id.snd
  range _ := round_range R
  lip _ _ _ _ := (round_lip hr _ _).trans <|
    (le_max_right ..).trans (le_mul_of_one_le_left (le_max_of_le_right (norm_nonneg _)) hM)

variable [Params] {v : Wind} {I : Set 𝓡} {M : ℝ}

lemma sRad_pos : 0 < sRad := mul_pos (cpowN_pos _) (cpowN_pos _)

lemma dRad_pos : 0 < dRad := cpowN_pos _

theorem Collar.seal (h : Collar v I ‖R‖ M) (pos : 0 < R) (big : 1 ≤ ‖R‖) :
    Seal v I (fun _ => roundMask R) := by
  refine seal_of_band (static big I one_le_large) ?_
  intro a b ab sub x hx hit
  refine (shade_sharp ..).trans_lt ?_
  rw [← sub_div, norm_div, div_lt_one (norm_pos_iff.mpr pos.ne')]
  exact (h ab sub hx fun _ ht => round_ring pos (hit _ ht)).1

theorem Collar.band (h : Collar v I ‖R‖ M) (pos : 0 < R) :
    TameZone v I (fun _ x => roundMask R x ∈ Ioo 0 1) toll M :=
  fun _ _ ab sub _ hx hit => (h ab sub hx fun _ ht => round_ring pos (hit _ ht)).2

end Round

/-!
## Certifying collars via tether

Small perturbative velocity on a ring; tame right and inverse linear
budgets. Use the tether stability theorem for variations; to preserve
radii also apply it (just the positional estimate) at the endpoints.
-/

theorem Collar.of_tether [Params] {u G v : Wind} {I : Set 𝓡} {R P ε M : ℝ}
    (tether : Tether G u (ringZone I R) P)
    (radius : ∀ t ∈ I, ∀ x : AsymptoticVector3, ‖x‖ = R → ‖clen (G t x) - clen x‖ < R)
    (gap : ∀ t ∈ I, ∀ x : AsymptoticVector3, ‖x‖ = R → VGap u v ε t x)
    (sub : I ⊆ life) (big : 1 ≤ R) (ok : toll ≤ ε) (price : P ^ 2 * ε < 1)
    (paid : P ^ 2 ≤ M) :
    Collar v I R M := by
  intro a b ab span x hx hit
  rw [← uIcc_of_le ab] at span hx hit ⊢
  have hs (t) (ht : t ∈ uIcc a b) : (t, x t) ∈ ringZone I R :=
    ⟨span ht, hit _ ht⟩
  have near (t) (ht : t ∈ uIcc a b) : VGap u v ε t (x t) :=
    gap _ (span ht) _ (hit _ ht)
  have pos : 0 ≤ ε := (Real.exp_pos _).le.trans ok
  have free : P ^ 2 * ε * ‖a - b‖ < 1 :=
    (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) pos)
      (clock_span (sub (span left_mem_uIcc)) (sub (span right_mem_uIcc)))).trans_lt price
  have calm := tether.calm (hx.weaken ok) hs near free
  refine ⟨?_, calm.weaken ok paid⟩
  have lead (t) (ht : t ∈ uIcc a b) :=
    radius _ (span ht) _ (hit _ ht)
  refine um_symm_lt (um_trans_lt (um_symm_lt (lead a left_mem_uIcc))
    (um_trans_lt ?_ (lead b right_mem_uIcc)))
  refine ((norm_clen_sub_le _ _).trans (tether.drift (hx.weaken ok) hs near)).trans_lt ?_
  have h : P ≤ P ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans tether.one_le) tether.one_le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h pos)
    (norm_nonneg _)).trans_lt (free.trans_le big)

/-! ## Concatenation -/

section Join

variable {a b c : 𝓡} {M N : ℝ}

/-- Subinterval split around the seam `b`: all left, all right,
or two nonempty parts. -/
theorem cases_at_cut (b : 𝓡) {s t : 𝓡} (st : s ≤ t) (h : Icc s t ⊆ Icc a c) :
    Icc s t ⊆ Icc a b ∨ Icc s t ⊆ Icc b c ∨
    (s ≤ b ∧ b ≤ t ∧ Icc s b ⊆ Icc a b ∧ Icc b t ⊆ Icc b c) := by
  have l := (h (left_mem_Icc.mpr st)).1
  have r := (h (right_mem_Icc.mpr st)).2
  rcases le_total t b with htb | hbt
  · exact .inl (Icc_subset_Icc l htb)
  right
  rcases le_total b s with hbs | hsb
  · exact .inl (Icc_subset_Icc hbs r)
  exact .inr ⟨hsb, hbt, Icc_subset_Icc_left l, Icc_subset_Icc_right r⟩

section

variable {ε B : ℝ} {v : Wind} {I I' : Set 𝓡} {w z : 𝓡 → AsymptoticVector3 → Prop}

theorem LogZone.restrict (h : LogZone v I z ε B) (s : I' ⊆ I)
    (m : ∀ t ∈ I', ∀ y, w t y → z t y) : LogZone v I' w ε B :=
  fun _ _ ab sub _ hp band =>
    h ab (sub.trans s) hp fun _ ht => m _ (sub ht) _ (band _ ht)

theorem LogZone.join (l : LogZone v (Icc a b) z ε B) (r : LogZone v (Icc b c) z ε B) :
    LogZone v (Icc a c) z ε B := by
  intro s t st sub p hp band
  rcases cases_at_cut b st sub with f | g | ⟨sb, bt, f, g⟩
  · exact l st f hp band
  · exact r st g hp band
  have ls : Icc s b ⊆ Icc s t := Icc_subset_Icc_right bt
  have rt : Icc b t ⊆ Icc s t := Icc_subset_Icc_left sb
  have x := l sb f (hp.mono ls) (fun _ ht => band _ (ls ht))
  have y := r bt g (hp.mono rt) (fun _ ht => band _ (rt ht))
  rw [← Icc_union_Icc_eq_Icc sb bt]
  exact x.union y ⟨_, right_mem_Icc.mpr sb, left_mem_Icc.mpr bt⟩

end

variable {ψ : Stamp}

private theorem join_mask (l : CMask (Icc a b) ψ M) (r : CMask (Icc b c) ψ M)
    (hm : 0 ≤ M) : CMask (Icc a c) ψ M where
  ni := NearlyInternalOn.Icc_prod_union l.ni r.ni
  range {t} ht := (le_total t b).elim (fun h => l.range ⟨ht.1, h⟩) (fun h => r.range ⟨h, ht.2⟩)
  lip {s t} hs ht x y := by
    wlog st : s ≤ t generalizing s t x y
    · rw [norm_sub_rev, norm_sub_rev s, norm_sub_rev x]
      exact this ht hs y x (le_of_not_ge st)
    rcases cases_at_cut b st (Icc_subset_Icc hs.1 ht.2) with f | g | ⟨sb, bt, f, g⟩
    · exact l.lip (f (left_mem_Icc.mpr st)) (f (right_mem_Icc.mpr st)) x y
    · exact r.lip (g (left_mem_Icc.mpr st)) (g (right_mem_Icc.mpr st)) x y
    have hb : b ∈ uIcc t s := (uIcc_of_ge st).symm ▸ ⟨sb, bt⟩
    apply um_via (ψ b y)
    · refine (l.lip (f (left_mem_Icc.mpr sb)) (f (right_mem_Icc.mpr sb)) x y).trans ?_
      exact mul_le_mul_of_nonneg_left
        (max_le_max (col_span (uIcc_subset_uIcc_right hb)) le_rfl) hm
    · refine (r.lip (g (left_mem_Icc.mpr bt)) (g (right_mem_Icc.mpr bt)) y y).trans ?_
      rw [sub_self, norm_zero]
      exact mul_le_mul_of_nonneg_left (max_le_max (col_step hb) (norm_nonneg _)) hm

variable [Params] {v : Wind} {I : Set 𝓡} {χ : Stamp}

theorem Seal.join (l : Seal v (Icc a b) ψ) (r : Seal v (Icc b c) ψ) :
    Seal v (Icc a c) ψ where
  toCMask := join_mask l.toCMask r.toCMask (Real.exp_pos _).le
  holds := by
    intro s t st sub x hx
    rcases cases_at_cut b st sub with f | g | ⟨sb, bt, f, g⟩
    · exact l.holds st f hx
    · exact r.holds st g hx
    exact um_trans_lt (r.holds bt g (hx.mono (Icc_subset_Icc_left sb)))
      (l.holds sb f (hx.mono (Icc_subset_Icc_right bt)))

theorem Seal.congr (k : Seal v I ψ) (h : EqOn ψ χ I) : Seal v I χ where
  ni := k.ni.congr fun _ p => congrFun (h p.1).symm _
  range {t} ht := (h ht) ▸ k.range ht
  lip ht hu x y := by rw [← h ht, ← h hu]; exact k.lip ht hu x y
  holds := by
    intro s t st sub x hx
    rw [← h (sub (right_mem_Icc.mpr st)), ← h (sub (left_mem_Icc.mpr st))]
    exact k.holds st sub hx

theorem Seal.glue (l : Seal v (Icc a b) ψ) (r : Seal v (Icc b c) χ) (e : ψ b = χ b) :
    ∃ F, Seal v (Icc a c) F ∧ EqOn F ψ (Icc a b) ∧ EqOn F χ (Icc b c) := by
  let F := fun t => if t ≤ b then ψ t else χ t
  have fl : EqOn F ψ (Icc a b) := fun _ ht => ite_eq_left ht.2
  have fr : EqOn F χ (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht
    · exact (ite_eq_left le_rfl).trans e
    exact ite_eq_right ht.not_ge
  exact ⟨F, (l.congr fl.symm).join (r.congr fr.symm), fl, fr⟩

omit [Params] in
theorem append_calm {x : CCurve AsymptoticVector3} {ε : ℝ}
    (l : x.Calm (Icc a b) ε v M) (r : x.Calm (Icc b c) ε v N) (ab : a ≤ b) (bc : b ≤ c)
    (hm : 1 ≤ M) (hn : 1 ≤ N) : x.Calm (Icc a c) ε v (M * N) := by
  rw [← uIcc_of_le ab] at l
  rw [← uIcc_of_le bc] at r
  rw [← uIcc_of_le (ab.trans bc)]
  exact l.append r hm hn

end Join

/-! ## Oval geometry -/

variable [Params]

theorem oval_ni : NearlyInternal oval := by
  refine ni_shade.after (ni_clen.after (NearlyInternalOn.pi ?_))
  intro i
  simp only [ovalCoord, div_eq_mul_inv]
  exact (NearlyInternalOn.eval i).mul (NearlyInternalOn.const _)

private theorem norm_ovalCoord (x : AsymptoticVector3) : ‖ovalCoord x‖ =
    max (max (‖x 0‖ / Real.sqrt ‖rf‖) (‖x 1‖ / Real.sqrt ‖rf‖))
      (‖x 2‖ / ‖J‖ ^ 2) := by
  rw [norm_asymptoticVector3_max]
  simp only [ovalCoord, ite_eq_right (by decide : (0 : Fin 3) ≠ 2),
    ite_eq_right (by decide : (1 : Fin 3) ≠ 2), ite_true,
    norm_div, norm_csqrt (show 0 ≤ rf from (cpowN_pos _).le), norm_pow]

variable {x : AsymptoticVector3}

theorem oval_lip [FarApart] (x y : AsymptoticVector3) : ‖oval x - oval y‖ ≤ large 270 * ‖x - y‖ := by
  refine (shade_sharp ..).trans ((norm_clen_sub_le ..).trans ?_)
  rw [show ovalCoord x - ovalCoord y = ovalCoord (x - y) from
    funext fun _ => (sub_div ..).symm, norm_ovalCoord, norm_asymptoticVector3_max]
  trop

theorem oval_support (h : 0 < oval x) :
    ‖area x‖ ≤ ‖rf‖ ∧ ‖x 2‖ ≤ ‖J‖ ^ 2 := by
  have r := AsymptoticField.norm_mono (clen_nonneg _) (shade_pos.mp h).le
  rw [norm_clen, norm_ovalCoord] at r
  rw [norm_area_eq]
  constructor <;> trop [r]

theorem oval_rim (h : oval x < 1) :
    ‖rf‖ ≤ ‖area x‖ ∨ ‖J‖ ^ 2 ≤ ‖x 2‖ := by
  have r := AsymptoticField.norm_mono zero_le_one (shade_lt.mp h).le
  rw [norm_clen, norm_ovalCoord] at r
  rw [norm_area_eq]
  by_contra! k
  trop [k.1, k.2, r]

theorem oval_full [FarApart] (h : ‖x‖ ≤ ‖rf‖) : oval x = 1 := by
  refine shade_full (col_lt zero_le_one ?_).le
  rw [norm_clen, norm_ovalCoord]
  rw [norm_asymptoticVector3_max] at h
  trop [h]

end HarmonicTransfer.Guard

/-! ## Calculus in the moving frame -/

namespace HarmonicTransfer.Guard.Zoom

open AsymptoticField Set Slot

variable [Scale]

abbrev rate : 𝓡 := (Nscl ^ 2)⁻¹

/-- Change the clock of a curve to the receiving time. -/
@[expose] def shift {E : Type} [SMul 𝓡 E] (x : CCurve E) : CCurve E where
  val s := x (phi s)
  d s := rate • x.d (phi s)

lemma reg_shift {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] {x : CCurve E}
    {I J : Set 𝓡} (h : x.Reg I) (hw : MapsTo phi J I) :
    (shift x).Reg J := by
  refine ⟨h.ni.comp (regular_phi.ni.mono (subset_univ _)) hw,
    (NearlyInternalOn.const _).smul (h.ni_d.comp (regular_phi.ni.mono (subset_univ _)) hw),
    fun s hs => ?_⟩
  exact (h.deriv _ (hw hs)).scomp _ (hasDerivAt_phi s).hasDerivWithinAt hw

variable [Params] {I : Set 𝓡} {x : CCurve AsymptoticVector3}

/-- Riding the boost, still in slot time. -/
@[expose] def boosted (k : 𝓡) (x : CCurve AsymptoticVector3) : CCurve AsymptoticVector3 where
  val s := k • (x s - center s)
  d s := k • (x.d s + boost)

theorem reg_boosted (k) (h : x.Reg I) : (boosted k x).Reg I where
  ni := (NearlyInternalOn.const _).smul
    (h.ni.sub (((NearlyInternalOn.const 1).sub NearlyInternalOn.id).smul (.const _)))
  ni_d := (NearlyInternalOn.const _).smul (h.ni_d.add (.const _))
  deriv s hs := by
    have hd : HasDerivAt center (-boost) s := by
      simpa using! (((hasDerivAt_id' s).const_sub 1).smul_const boost)
    simpa only [sub_neg_eq_add] using!
      (((h.deriv s hs).sub hd.hasDerivWithinAt).const_smul k)

end HarmonicTransfer.Guard.Zoom

end

end OAI.MathematicalPhysics.NavierStokes
