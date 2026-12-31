module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Interior
import OAI.Analysis.AsymptoticField.Param

/-!
# Exterior continuation by reduction of order
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField Filter Set
open scoped Topology

variable [Scale]

namespace Bessel

local notation "M[" R ", " k "]" => width Side.outer R k

/-!
The exterior solution is built from ratios and a reduction-of-order
integral. In usual notation with regular modified Bessel solution I,
the integral is

   W(r) = I(r)² ∫_r^R I(t)⁻² dt/t .

We cannot use these factors separately, so we differentiate by
anchoring the ratio at a nearby basepoint.
-/

section

def ray (k r : 𝓡) : Set 𝓡 := {t | 0 < t ∧ ExpOK (gap k r t)}

def kern (l : ℕ) (k r t : 𝓡) : 𝓡 := ratio l k r t ^ 2 / t

variable {R k r s t : 𝓡}

theorem ray_up (hs : s ∈ ray k r) (hst : s ≤ t) : t ∈ ray k r :=
  ⟨hs.1.trans_le hst, by
    rw [← gap_add k r s t]
    exact hs.2.add (.of_nonpos (gap_nonpos k hs.1.le hst))⟩

theorem ord_ray (k r : 𝓡) : (ray k r).OrdConnected :=
  ⟨fun _ hs _ _ _ ht => ray_up hs ht.1⟩

theorem ray_self (k : 𝓡) (hr : 0 < r) : r ∈ ray k r :=
  ⟨hr, gap_ok_self k r⟩

theorem open_ray {X : Type} [TopologicalSpace X] {k r t : X → 𝓡}
    (hk : Continuous k) (hr : Continuous r) (ht : Continuous t) :
    IsOpen {x | t x ∈ ray (k x) (r x)} := by
  have hg := continuous_iff_continuousAt.mpr fun _ =>
    cont_gap hk.continuousAt hr.continuousAt ht.continuousAt
  exact (isOpen_lt continuous_const ht).inter (isOpen_expOK.preimage hg)

theorem nhds_ray (k : 𝓡) (hr : 0 < r) : ray k r ∈ 𝓝 r :=
  (open_ray continuous_const continuous_const continuous_id).mem_nhds (ray_self k hr)

theorem reg_kern {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {k r t : X → 𝓡} {S : Set X}
    (l : ℕ) (hk : RegularOn k S) (hr : RegularOn r S) (ht : RegularOn t S)
    (h : ∀ x ∈ S, t x ∈ ray (k x) (r x)) :
    RegularOn (fun x => kern l (k x) (r x) (t x)) S :=
  (((reg_ratio l hk hr ht (fun _ hx => (h _ hx).1)
    (fun _ hx => (h _ hx).2)).pow 2).div ht (fun _ hx => (h _ hx).1.ne') : _)

theorem ni_ratio (l : ℕ) (k r : 𝓡) : NearlyInternalOn (ratio l k r) (ray k r) :=
  (reg_ratio l (RegularOn.const k) (RegularOn.const r) RegularOn.id
    (fun _ ht => ht.1) (fun _ ht => ht.2)).ni

theorem ni_kern (l : ℕ) (k r : 𝓡) : NearlyInternalOn (kern l k r) (ray k r) :=
  (reg_kern l (RegularOn.const k) (RegularOn.const r) RegularOn.id (fun _ ht => ht)).ni

theorem W_intervalIntegral (l : ℕ) (R k r : 𝓡) : W l R k r = intervalIntegral r R (kern l k r) := rfl

theorem W_neg (l : ℕ) (R k r : 𝓡) : W l R (-k) r = W l R k r := by
  simp only [W, ratio_neg]

private theorem W_anchor (l : ℕ) (hR : R ∈ ray k r)
    (hs : s ∈ ray k r) (hr : r ∈ ray k s) :
    W l R k s = ratio l k s r ^ 2 * -intervalIntegral R s (kern l k r) := by
  have h := (ord_ray k r).uIcc_subset hs hR
  have hn := (ni_kern l k r).mono h
  rw [intervalIntegral_symm hn, neg_neg, ← intervalIntegral_const_mul hn, W_intervalIntegral]
  refine intervalIntegral_congr fun t ht => ?_
  rw [kern, kern, ← mul_div_assoc, ← mul_pow,
    ratio_mul l hr.1.ne' hr.2 (h ht).2]

theorem der_W (l : ℕ) (k : 𝓡) (hr : 0 < r) (h : r ≤ R) :
    HasDerivAt (W l R k) ((2 * P l (k * r) * W l R k r - 1) / r) r := by
  have h₀ := ray_self k hr
  have hR := ray_up h₀ h
  have hd := (hasDerivWithinAt_intervalIntegral (ord_ray k r) (ni_kern l k r) hR h₀).hasDerivAt
    (nhds_ray k hr)

  have he := ((der_ratio_self l k hr.ne').fun_pow 2).mul hd.fun_neg
  have heq := W_anchor l hR h₀ h₀
  rw [ratio_self l k hr.ne', one_pow, one_mul] at heq
  refine (he.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [kern, ratio_self l k hr.ne', one_pow, one_pow, ← heq]
    ring
  · filter_upwards [nhds_ray k hr, gap_ok_left h₀.2] with s hs hg
    exact W_anchor l hR hs ⟨hr, hg⟩

def tilted (l : ℕ) (d k r t : 𝓡) : 𝓡 := 2 * (P l (k * t) - d) * kern l k r t

theorem reg_tilted {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {k r t : X → 𝓡} {S : Set X}
    (l : ℕ) (d : 𝓡) (hk : RegularOn k S) (hr : RegularOn r S) (ht : RegularOn t S)
    (h : ∀ x ∈ S, t x ∈ ray (k x) (r x)) :
    RegularOn (fun x => tilted l d (k x) (r x) (t x)) S :=
  (((RegularOn.const 2).mul (((regular_P l).comp (hk.mul ht) (mapsTo_univ _ _)).sub
    (RegularOn.const d))).mul (reg_kern l hk hr ht h) : _)

theorem ni_tilted (l : ℕ) (d k r : 𝓡) :
    NearlyInternalOn (tilted l d k r) (ray k r) :=
  (reg_tilted l d (RegularOn.const k) (RegularOn.const r) RegularOn.id (fun _ ht => ht)).ni

theorem ray_segment (k : 𝓡) (hr : 0 < r) (h : r ≤ R) :
    uIcc r R ⊆ ray k r :=
  (ord_ray k r).uIcc_subset (ray_self k hr) (ray_up (ray_self k hr) h)

theorem tilted_eq (l : ℕ) (d k : 𝓡) (hr : 0 < r) (h : r ≤ R) :
    1 - 2 * d * W l R k r =
      ratio l k r R ^ 2 + intervalIntegral r R (tilted l d k r) := by
  have seg := ray_segment k hr h
  have hn := (ni_kern l k r).mono seg
  have ht := (ni_tilted l d k r).mono seg
  have hi : intervalIntegral r R (fun t => tilted l d k r t + 2 * d * kern l k r t) =
      -(ratio l k r R ^ 2) - -(ratio l k r r ^ 2) := by
    apply intervalIntegral_eq_sub ((((ni_ratio l k r).mono seg).pow 2).neg)
    intro t ht
    have hp := seg ht
    refine (((der_ratio_right l hp.1.ne' hp.2).fun_pow 2).neg.congr_deriv ?_).hasDerivWithinAt
    rw [tilted, kern]
    ring
  rw [intervalIntegral_add ht ((NearlyInternalOn.const _).mul hn),
    intervalIntegral_const_mul hn, ← W_intervalIntegral,
    ratio_self l k hr.ne', one_pow] at hi
  tiny_linarith only [hi]

theorem P_W_le (l : ℕ) (k : 𝓡) (hr : 0 < r) (h : r ≤ R) :
    2 * P l (k * r) * W l R k r ≤ 1 := by
  rw [← sub_nonneg, tilted_eq _ _ _ hr h]
  have ht := (ni_tilted l (P l (k * r)) k r).mono (ray_segment k hr h)
  rw [uIcc_of_le h] at ht
  refine add_nonneg (sq_nonneg _) (intervalIntegral_nonneg h ht fun t ht => ?_)
  exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (P_mono l k hr.le ht.1)))
    (div_nonneg (sq_nonneg _) (hr.le.trans ht.1))

end

/-!
## Jet bound

We straighten the interval of integration. Near the bottom
the integral has a natural logarithmic weight, and we estimate
pointwise with the distance to that endpoint. For high local
frequency the ratio vanishes identically outside a thin layer
of radii. There is a separate possible loss when *both*
endpoints are in the layer: differentiation moving only the
bottom costs the inverse layer thickness. We need no estimate
in that case. Indeed:

* For W at the wall, the endpoints are very far apart.
* For W away from the wall we estimate the product N (defined below).
  The other factor, ratio with basepoint 1, limits the frequency:
  when both endpoints are of norm ‖R‖, it forces low local frequency.
-/

section

theorem width_radius (k : 𝓡) {R t : 𝓡} (hp : 0 < t) (h : t ≤ R) :
    M[R, k] ≤ K[k * t] / ‖t‖ := by
  unfold width
  trop [norm_pos_iff.mpr hp.ne', norm_mono hp.le h]

theorem nearJet_out {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {S : Set X} {x : X} {k r t : X → 𝓡} {R : 𝓡}
    (hp : 0 < r x) (h : t x ∈ Icc (r x) R)
    (hn : ‖gap (k x) (r x) (t x)‖ ≤ 1)
    (hk : JetBound S k x M[R, k x])
    (hr : JetBound S r x ‖r x‖)
    (hd : JetBound S (fun y => r y - t y) x (‖t x‖ / K[k x * t x])) :
    NearJet S x k r t := by
  have ht := hp.trans_le h.1
  have hg := gap_nonpos (k x) hp.le h.1
  have hr' := hr.mono (norm_mono hp.le h.1)
  exact ⟨ht, .of_nonpos hg, norm_cexp_le hg, hn, hk.mono (width_radius _ ht h.2), hr', hd⟩

def Wdom (R : 𝓡) : Set (𝓡 × 𝓡) := univ ×ˢ Ioo 0 R

def Wdirs (R k r : 𝓡) : Set (𝓡 × 𝓡) :=
  {v | ‖v‖ ≤ M[R, k]} ×ˢ {v | ‖v‖ ≤ ‖r‖}

def segment (R r u : 𝓡) : 𝓡 :=
  r + u * (R - r)

private def onSeg (l : ℕ) (R : 𝓡) (p : 𝓡 × 𝓡) (u : 𝓡) : 𝓡 :=
  kern l p.1 p.2 (segment R p.2 u)

variable {R r k u : 𝓡}

theorem open_Wdom : IsOpen (Wdom R) := isOpen_univ.prod isOpen_Ioo

theorem segment_mem (h : r ≤ R) (hu : u ∈ uIcc 0 1) :
    segment R r u ∈ Icc r R := by
  rw [uIcc_of_le zero_le_one] at hu
  refine ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.mpr h)), ?_⟩
  rw [segment, ← le_sub_iff_add_le']
  exact mul_le_of_le_one_left (sub_nonneg.mpr h) hu.2

private theorem reg_onSeg (l : ℕ) (R : 𝓡) :
    RegularOn (Function.uncurry (onSeg l R)) (Wdom R ×ˢ uIcc 0 1) := by
  have hi := RegularOn.id (S := Wdom R ×ˢ uIcc (0 : 𝓡) 1)
  exact (reg_kern l hi.fst.fst hi.fst.snd
    (hi.fst.snd.add (hi.snd.mul ((RegularOn.const R).sub hi.fst.snd)))
    (fun _ hp => ray_up (ray_self _ hp.1.2.1) (segment_mem hp.1.2.2.le hp.2).1) : _)

private theorem W_segment (l : ℕ) (R : 𝓡) :
    EqOn (Function.uncurry (W l R))
      (fun p => (R - p.2) * intervalIntegral 0 1 (onSeg l R p)) (Wdom R) :=
  fun p hp => intervalIntegral_unit ((ni_kern l p.1 p.2).mono (ray_segment _ hp.2.1 hp.2.2.le))

theorem reg_W (l : ℕ) (R : 𝓡) :
    RegularOn (Function.uncurry (W l R)) (Wdom R) :=
  (((RegularOn.const R).sub RegularOn.id.snd).mul
    (RegularOn.intervalIntegral_const_open (f := onSeg l R) (reg_onSeg l R) open_Wdom)).congr
      (W_segment l R)

private theorem seg_size (hr : r ∈ Ioo 0 R)
    (hs : ‖r‖ < ‖R‖ ∨ K[k * r] = 1) (hu : u ∈ uIcc 0 1)
    (hn : ‖gap k r (segment R r u)‖ ≤ 1) :
    ‖u‖ * ‖R‖ ≤ ‖segment R r u‖ / K[k * segment R r u] := by
  have h := segment_mem hr.2.le hu
  have ht := hr.1.trans_le h.1
  have hm := norm_mono hr.1.le h.1
  have hd := thickness hr.1.le ht hm hn
  rw [show r - segment R r u = -(u * (R - r)) by rw [segment, sub_add_cancel_left]] at hd
  rcases hs with hs | hs
  · trop [hs, hd]
  · rw [← K_eq_of_near hn, hs, div_one]
    rw [← K_eq_of_near hn, hs, div_one] at hd
    rw [uIcc_of_le zero_le_one] at hu
    trop [hd, hm, norm_mono hu.1 hu.2]

private theorem ck_W (R k r : 𝓡) :
    JetBound (Wdirs R k r) Prod.fst (k, r) M[R, k] :=
  (JetBound.id (P := {v | ‖v‖ ≤ M[R, k]}) (norm_le_width _ _ _) (fun _ hv => hv)).comp_fst
    (f := fun x => x) (fun _ hv => hv.1)

private theorem cr_W (R k r : 𝓡) :
    JetBound (Wdirs R k r) Prod.snd (k, r) ‖r‖ :=
  (JetBound.id (P := {v | ‖v‖ ≤ ‖r‖}) le_rfl (fun _ hv => hv)).comp_snd
    (f := fun x => x) (fun _ hv => hv.2)

private theorem cd_W (k : 𝓡) (hr : r ∈ Ioo 0 R) :
    JetBound (Wdirs R k r) (fun p => R - p.2) (k, r) ‖R‖ :=
  ((JetBound.const R).sub (cr_W R k r)).mono
    (max_le le_rfl (norm_mono hr.1.le hr.2.le))

private theorem jet_seg (l : ℕ) (hr : r ∈ Ioo 0 R)
    (hs : ‖r‖ < ‖R‖ ∨ K[k * r] = 1) (hu : u ∈ uIcc 0 1) :
    ∃ C, JetBound (Wdirs R k r) (fun p => onSeg l R p u) (k, r) C ∧
      ‖u‖ * C ≤ K[k * r]⁻¹ / ‖R‖ := by
  let t : 𝓡 × 𝓡 → 𝓡 := fun p => segment R p.2 u
  have h : t (k, r) ∈ Icc r R := segment_mem hr.2.le hu
  by_cases hn : ‖gap k r (t (k, r))‖ ≤ 1
  · have hd : ‖u‖ * ‖R‖ ≤ ‖t (k, r)‖ / K[k * t (k, r)] := seg_size hr hs hu hn
    have hj : NearJet (Wdirs R k r) (k, r) Prod.fst Prod.snd t := by
      refine nearJet_out hr.1 h hn (ck_W ..) (cr_W ..) ?_
      simp only [t, segment, sub_add_cancel_left]
      exact (((JetBound.const u).mul (cd_W k hr)).neg.mono hd : _)
    refine ⟨_, (((hj.cjet_ratio l).pow 2).div hj.ct hj.tpos.ne' le_rfl : _), ?_⟩
    rw [K_eq_of_near hn]
    trop [hd, norm_pos_iff.mpr (hr.1.trans hr.2).ne']

  · refine ⟨_, (JetBound.const 0).congr ?_, by trop []⟩
    have hc : ContinuousAt t (k, r) := by unfold t segment; fun_prop
    have ho := ExpOK.of_nonpos (gap_nonpos k hr.1.le h.1)
    filter_upwards [far_ratio l (cont_gap continuousAt_fst continuousAt_snd hc) ho hn] with p hp
    change kern l p.1 p.2 (t p) = 0
    rw [kern, hp, sq, zero_mul, zero_div]

theorem cjet_W (l : ℕ) (hr : r ∈ Ioo 0 R)
    (hs : ‖r‖ < ‖R‖ ∨ K[k * r] = 1) :
    JetBound (Wdirs R k r) (Function.uncurry (W l R)) (k, r) K[k * r]⁻¹ := by
  have hp : (k, r) ∈ Wdom R := ⟨trivial, hr⟩
  have hi := cjet_intervalIntegral_center open_Wdom hp (reg_onSeg l R) 0
    (B := K[k * r]⁻¹ / ‖R‖) (D := Wdirs R k r)
    (fun u hu => by rw [sub_zero]; exact jet_seg l hr hs hu)
  exact (((cd_W k hr).mul hi).mono (by trop [])).congr
    (Filter.eventually_of_mem (open_Wdom.mem_nhds hp) (W_segment l R))

end

/-!
## Homogeneous equation

Write `N` for the numerator, `fluxN` for r times its radial derivative.
They solve a first-order system by the Riccati equation for P.
-/

section

def N (l : ℕ) (R k r : 𝓡) : 𝓡 :=
  ratio l k 1 r * W l R k r

def fluxN (l : ℕ) (R k r : 𝓡) : 𝓡 :=
  P l (k * r) * N l R k r - ratio l k 1 r

def denom (l : ℕ) (R k : 𝓡) : 𝓡 :=
  P l k * W l R k 1 - 1

theorem N_wall (l : ℕ) (R k : 𝓡) :
    N l R k 1 = W l R k 1 := by
  rw [N, ratio_self l k one_ne_zero, one_mul]

theorem fluxN_wall (l : ℕ) (R k : 𝓡) :
    fluxN l R k 1 = denom l R k := by
  rw [fluxN, N_wall, ratio_self l k one_ne_zero, mul_one, denom]

variable {R k r : 𝓡}

theorem der_N (l : ℕ) (hr : r ∈ ray k 1) (h : r ≤ R) :
    HasDerivAt (N l R k) (fluxN l R k r / r) r := by
  refine ((der_ratio_right l hr.1.ne' hr.2).mul (der_W l k hr.1 h)).congr_deriv ?_
  rw [fluxN, N]
  ring

theorem der_fluxN (l : ℕ) (hr : r ∈ ray k 1) (h : r ≤ R) :
    HasDerivAt (fluxN l R k) ((((k * r)^2 + (l : 𝓡)^2) * N l R k r) / r) r := by
  have hp : HasDerivAt (fun x => P l (k * x))
      ((((k * r)^2 + (l : 𝓡)^2) - P l (k * r)^2) / r) r := by
    have hk := (hasDerivAt_id' r).const_mul k
    refine ((der_P l _).comp r hk).congr_deriv ?_
    rw [← riccati, mul_one, eq_div_iff hr.1.ne', mul_assoc, mul_comm]
  refine ((hp.mul (der_N l hr h)).sub (der_ratio_right l hr.1.ne' hr.2)).congr_deriv ?_
  rw [fluxN]
  ring

def Narea (l : ℕ) (R k Y : 𝓡) : 𝓡 :=
  N l R k (rad Y)

variable {Y : 𝓡}

theorem der_Narea (l : ℕ) (hy : 0 < Y) (hr : rad Y ∈ ray k 1) (h : rad Y ≤ R) :
    HasDerivAt (Narea l R k) (fluxN l R k (rad Y) / (2 * Y)) Y := by
  refine ((der_N l hr h).comp Y (der_rad hy)).congr_deriv ?_
  rw [← sq_rad hy.le, sq, ← div_div, ← div_eq_mul_inv]

private theorem der_div_linear {g : 𝓡 → 𝓡} {d : 𝓡} (hy : 0 < Y)
    (hg : HasDerivAt g d Y) :
    ∃ e, HasDerivAt (fun y => g y / (2 * y)) e Y ∧
      2 * Y * e + 2 * (g Y / (2 * Y)) = d := by
  have hn := (mul_pos zero_lt_two hy).ne'
  refine ⟨_, hg.div ((hasDerivAt_id' Y).const_mul 2) hn, ?_⟩
  rw [sq, ← div_div, mul_div_cancel₀ _ hn, ← mul_div_assoc, ← add_div, div_eq_iff hn]
  ring

private theorem der_fluxN_area (l : ℕ) (hy : 0 < Y) (hr : rad Y ∈ ray k 1) (h : rad Y ≤ R) :
    HasDerivAt (fun y => fluxN l R k (rad y))
      ((k^2 + (l : 𝓡)^2 / (2 * Y)) * Narea l R k Y) Y := by
  refine ((der_fluxN l hr h).comp Y (der_rad hy)).congr_deriv ?_
  rw [mul_pow, ← div_eq_mul_inv, div_div, ← sq, sq_rad hy.le, Narea, mul_div_right_comm,
    add_div, mul_div_cancel_right₀ _ (mul_pos zero_lt_two hy).ne']

theorem ode_Narea (l : ℕ) (hy : 0 < Y) (hr : rad Y ∈ ray k 1) (h : rad Y < R) :
    ∃ (g : 𝓡 → 𝓡) (e : 𝓡), (∀ᶠ y in 𝓝 Y, HasDerivAt (Narea l R k) (g y) y) ∧
      HasDerivAt g e Y ∧
      2 * Y * e + 2 * g Y = (k^2 + (l : 𝓡)^2 / (2 * Y)) * Narea l R k Y := by
  obtain ⟨e, he, hg⟩ := der_div_linear hy (der_fluxN_area l hy hr h.le)
  refine ⟨_, e, ?_, he, hg⟩
  filter_upwards [lt_mem_nhds hy,
    (open_ray continuous_const continuous_const cont_rad).mem_nhds hr,
    cont_rad.continuousAt.eventually (gt_mem_nhds h)] with y hp hr hb
  exact der_Narea l hp hr (le_of_lt hb)

theorem der_Narea_wall (l : ℕ) (k : 𝓡) (h : 1 ≤ R) :
    HasDerivAt (Narea l R k) (denom l R k) (1 / 2) := by
  have hr : rad (1 / 2) ∈ ray k 1 := rad_wall.symm ▸ ray_self k zero_lt_one
  refine (der_Narea l (by norm_num) hr (rad_wall.trans_le h)).congr_deriv ?_
  rw [rad_wall, fluxN_wall]
  simp

end

/-! ## Exterior symbol -/

local notation "S" => Side.outer
local notation "B[" R ", " k "]" => Set.ofPred (fun v : 𝓡 => ‖v‖ ≤ M[R, k])

section

variable {R Λ : 𝓡}

theorem cjet_freq (R k : 𝓡) : JetBound B[R, k] (fun x => x) k M[R, k] :=
  JetBound.id (norm_le_width ..) (fun _ hv => hv)

theorem cjet_W_via {X : Type} {E : ℕ → Type} [Model X E]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {U : Set X} {x : X} {k r : X → 𝓡}
    (l : ℕ) (hk : JetBound U k x M[R, k x]) (hr : JetBound U r x ‖r x‖)
    (hd : r x ∈ Ioo 0 R) (hs : ‖r x‖ < ‖R‖ ∨ K[k x * r x] = 1) :
    JetBound U (fun y => W l R (k y) (r y)) x K[k x * r x]⁻¹ :=
  (JetBound.comp (f := fun y => (k y, r y)) (cjet_W l hd hs) (hk.map.prod hr.map) : _)

theorem regular_W_one (l : ℕ) (h : Good R Λ) :
    Regular (fun k => W l R k 1) :=
  ((reg_W l R).comp (RegularOn.id.prod (RegularOn.const 1))
    («S» := univ) (fun _ _ => ⟨trivial, zero_lt_one, h.one_lt_R⟩) : _)

theorem regular_denom (l : ℕ) (h : Good R Λ) : Regular (denom l R) :=
  (((regular_P l).mul (regular_W_one l h)).sub (RegularOn.const 1) : _)

theorem cjet_W_one (l : ℕ) (h : Good R Λ) (k : 𝓡) :
    JetBound B[R, k] (fun x => W l R x 1) k K[k]⁻¹ := by
  simpa only [mul_one] using cjet_W_via l (cjet_freq R k) (JetBound.const 1)
    ⟨zero_lt_one, h.one_lt_R⟩ (.inl (by simpa using h.largeR))

theorem cjet_denom (l : ℕ) (h : Good R Λ) (k : 𝓡) :
    JetBound B[R, k] (denom l R) k 1 := by
  have hp := via ((cjet_freq R k).mono (width_le h k)) (cjet_P l k)
  exact (((hp.mul (cjet_W_one l h k)).sub (JetBound.const 1)).mono (show _ ≤ 1 by trop []) : _)

theorem denom_lower (l : ℕ) (h : Good R Λ) (k : 𝓡) :
    1 ≤ ‖denom l R k‖ := by
  have hh := P_W_le l k zero_lt_one h.one_lt_R.le
  rw [mul_one, mul_assoc] at hh
  have hlo : 1 ≤ 2 * -(denom l R k) := by
    rw [denom]
    tiny_linarith only [hh]
  trop [norm_mono zero_le_one hlo]

theorem denom_ne (l : ℕ) (h : Good R Λ) (k : 𝓡) :
    denom l R k ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (denom_lower l h k))

theorem oFun_wall (l : ℕ) (R k : 𝓡) :
    oFun l R 1 k = W l R k 1 / denom l R k := by
  change N l R k 1 / denom l R k = _
  rw [N_wall]

theorem oFun_neg (l : ℕ) (R r k : 𝓡) :
    oFun l R r (-k) = oFun l R r k := by
  simp only [oFun, ratio_neg, P_neg, W_neg]

theorem wall_ready_outer (h : Good R Λ) (m : ℤ) :
    WallReady S R m := by
  constructor
  · unfold wallSym
    simp only [oFun_wall]
    refine RegularOn.mul ?_ ((regular_W_one _ h).div (regular_denom _ h) (fun k _ => denom_ne _ h k))
    by_cases hm : m = 0 <;> simp only [↓reduceIte, hm] <;> fun_prop
  · intro k
    have hj := (cjet_W_one m.natAbs h k).div (cjet_denom m.natAbs h k)
      (denom_ne _ h k) (denom_lower _ h k)
    unfold wallSym wallSize
    simp only [oFun_wall]
    by_cases hm : m = 0
    · simp only [ite_eq_left hm]
      exact (((cjet_freq R k).pow 2).neg.mul hj).mono
        (by trop [width_le (side := S) h k, (cjet_freq R k).nonneg])
    · simp only [ite_eq_right hm, one_mul]
      exact hj.mono (by trop [])

end

/-!
## Exterior wall near zero

The exact identity in `tilted_eq` with d=l leaves an integrand
containing P-l. At low frequency this difference gains smallness
near the wall, and away from it any loss can be absorbed using
the power decay of the ratios for l>0.
-/

section

variable {R Λ t : 𝓡} {l : ℕ}

private theorem wall_t (ht : t ∈ Icc 1 R) : 0 < t ∧ 1 ≤ ‖t‖ :=
  ⟨zero_lt_one.trans_le ht.1, by trop [norm_mono zero_le_one ht.1]⟩

private theorem cjet_loss (l : ℕ) (k : 𝓡) (ht : t ∈ Icc 1 R) :
    JetBound B[R, k] (fun x => P l (x * t) - l) k (M[R, k] * ‖t‖) := by
  obtain ⟨hp, _⟩ := wall_t ht
  have hm : M[R, k] * ‖t‖ ≤ K[k * t] := by
    trop [width_radius k hp ht.2, norm_pos_iff.mpr hp.ne']
  have hk := (cjet_freq R k).mul (JetBound.const t)
  simp only [P_eq, add_sub_cancel_left]
  exact ((hk.pow 2).mul (via (hk.mono hm) (cjet_D l _))).mono
    (by trop [hm, (cjet_freq R k).nonneg])

private theorem cjet_tip (hl : l ≠ 0) (k : 𝓡) (ht : t ∈ Icc 1 R) :
    JetBound B[R, k] (fun x => ratio l x 1 t) k ‖t‖⁻¹ := by
  obtain ⟨hp, hm⟩ := wall_t ht
  by_cases hn : ‖gap k 1 t‖ ≤ 1
  · have hj : NearJet B[R, k] k (fun x => x) (fun _ => 1) (fun _ => t) :=
      nearJet_out zero_lt_one ht hn (cjet_freq R k) (JetBound.const 1)
        ((JetBound.const (1 - t)).mono (thickness zero_le_one hp (by rwa [norm_one]) hn))
    refine (hj.cjet_ratio_rel l (JetBound.const 1)).mono ?_
    rw [norm_one, one_div]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hm) hl
  · have ho := ExpOK.of_nonpos (gap_nonpos k zero_le_one ht.1)
    exact ((JetBound.const _).mono (by trop [])).congr
      (far_ratio l (cont_gap continuousAt_id continuousAt_const continuousAt_const) ho hn)

private theorem cjet_tilted (hl : l ≠ 0) (k : 𝓡) (ht : t ∈ Icc 1 R) :
    JetBound B[R, k] (fun x => tilted l l x 1 t) k (M[R, k] / ‖t‖) := by
  obtain ⟨hp, hm⟩ := wall_t ht
  have hc := ((cjet_tip hl k ht).pow 2).div (JetBound.const t) hp.ne' le_rfl
  exact ((((JetBound.const 2).mul (cjet_loss l k ht)).mul hc).mono
    (show _ ≤ M[R, k] / ‖t‖ by trop [hm, (cjet_freq R k).nonneg]) : _)

private theorem cjet_err (h : Good R Λ) (hl : l ≠ 0) (k : 𝓡) :
    JetBound B[R, k] (fun x => 1 - 2 * l * W l R x 1) k M[R, k] := by
  have hr := h.one_lt_R.le
  have hi : JetBound B[R, k] (fun x => intervalIntegral 1 R (tilted l l x 1)) k M[R, k] := by
    refine cjet_intervalIntegral_center (f := fun x => tilted l l x 1)
      isOpen_univ trivial
      (reg_tilted _ _ RegularOn.id.fst (RegularOn.const 1) RegularOn.id.snd
        (fun _ hp => ray_segment _ zero_lt_one hr hp.2)) 0 ?_
    rw [uIcc_of_le hr]
    exact fun t ht => ⟨_, cjet_tilted hl k ht, by rw [sub_zero]; trop [(cjet_freq R k).nonneg]⟩
  simp only [tilted_eq l (l : 𝓡) _ zero_lt_one hr]
  exact (((cjet_tip hl k ⟨hr, le_rfl⟩).pow 2).add hi).mono
    (by trop [h.largeR, width_ge (side := S) h k])

private theorem err_eq (h : Good R Λ) (k : 𝓡) (hl : (l : 𝓡) ≠ 0) :
    oFun l R 1 k + 1 / l =
      ((P l k - l) * W l R k 1 - (1 - 2 * l * W l R k 1)) / denom l R k / l := by
  rw [oFun_wall, div_add_div _ _ (denom_ne l h k) hl, div_div]
  congr 1
  rw [denom]
  ring

theorem cjet_oFun (h : Good R Λ) (hl : l ≠ 0) (k : 𝓡) :
    JetBound B[R, k] (fun x => oFun l R 1 x + 1 / l) k M[R, k] := by
  have hp := cjet_loss l k (t := 1) ⟨le_rfl, h.one_lt_R.le⟩
  simp only [mul_one, norm_one] at hp
  have hn : (l : 𝓡) ≠ 0 := by exact_mod_cast hl
  simp only [err_eq h _ hn]
  have hc := (hp.mul (cjet_W_one l h k)).sub (cjet_err h hl k)
  have hd := hc.div (cjet_denom l h k) (denom_ne l h k) (denom_lower l h k)
  exact (hd.div (JetBound.const _) hn le_rfl).mono (by
    rw [norm_natCast_col hl]
    trop [(cjet_freq R k).nonneg])

end

/-!
## Exterior continuation, also large radius
-/

section

structure OuterLoc (R Y k : 𝓡) : Prop where
  pos : 0 < Y
  size : 1 ≤ ‖Y‖
  lt : rad Y < R
  gap_le : gap k 1 (rad Y) ≤ fixed 9

variable {R Λ Y k : 𝓡}

theorem outer_loc (h : Good R Λ) (hY : Y ∈ tube S R Λ) (hk : k ∈ cap Λ) :
    OuterLoc R Y k := by
  have hh : 1 / 4 < Y := by tiny_linarith only [hY.1, inv_small h]
  have hp : 0 < Y := by tiny_linarith only [hh]
  have hr := rad_pos hp
  refine ⟨hp, ?_, ?_, gap_cap h hk zero_le_one hr.le ?_⟩
  · trop [norm_mono (by positivity) hh.le]
  · by_contra! he
    have he' := pow_le_pow_left₀ h.posR.le he 2
    rw [sq_rad hp.le] at he'
    tiny_linarith (α := 𝓡) only [he', hY.2]
  · rw [← neg_sub, rad_sub hp.le, ← neg_div, div_le_iff₀ (add_pos hr zero_lt_one)]
    rw [mul_add, mul_one]
    have hΛ := mul_pos zero_lt_two (inv_pos.mpr h.posΛ)
    tiny_linarith only [hY.1, mul_pos hΛ hr]

namespace OuterLoc

theorem mem (p : OuterLoc R Y k) : rad Y ∈ Ioo 0 R :=
  ⟨rad_pos p.pos, p.lt⟩

theorem ok (p : OuterLoc R Y k) : rad Y ∈ ray k 1 :=
  ⟨p.mem.1, (ExpOK.fixed 9).mono p.gap_le⟩

theorem rad_ge (p : OuterLoc R Y k) : ‖(1 : 𝓡)‖ ≤ ‖rad Y‖ := by
  trop [norm_rad p.pos.le, p.size]

theorem nearJet (p : OuterLoc R Y k) (hn : ‖gap k 1 (rad Y)‖ ≤ 1) :
    NearJet (dirs S R Y k) (Y, k) Prod.snd (fun _ => 1) (fun x => rad x.1) := by
  refine ⟨p.mem.1, p.ok.2, ok_size p.gap_le, hn,
    (cjet_k ..).mono (width_radius k p.mem.1 p.lt.le),
    (JetBound.const 1).mono p.rad_ge, ?_⟩
  have hd := thickness zero_le_one p.mem.1 p.rad_ge hn
  have he : K[k * rad Y] = K[k] := by rw [← K_eq_of_near hn, mul_one]
  rw [norm_sub_rev, he] at hd
  simpa only [neg_sub, he] using
    (cjet_rad_sub (side := S) (R := R) p.pos p.size hd).neg

theorem cjet_N (p : OuterLoc R Y k) (hR : 1 < ‖R‖) (l : ℕ) :
    JetBound (dirs S R Y k) (fun x => N l R x.2 (rad x.1)) (Y, k) K[k]⁻¹ := by
  by_cases hn : ‖gap k 1 (rad Y)‖ ≤ 1
  · have hj := p.nearJet hn
    have he : K[k * rad Y] = K[k] := by rw [← K_eq_of_near hn, mul_one]
    have hs : ‖rad Y‖ < ‖R‖ ∨ K[k * rad Y] = 1 := by
      rcases lt_or_ge (‖rad Y‖) (‖R‖) with hr | hr
      · exact .inl hr
      · right
        trop [he, hr, hR]
    have hc := cjet_W_via l (cjet_k S R Y k) hj.ct p.mem hs
    exact ((hj.cjet_ratio l).mul hc).mono (by rw [one_mul, he])
  · refine ((JetBound.const 0).mono (by trop [])).congr ?_
    filter_upwards [far_ratio l (cont_gap continuousAt_snd continuousAt_const
      (cont_rad.continuousAt.comp continuousAt_fst)) p.ok.2 hn] with x hx
    change ratio _ _ _ (rad x.1) = 0 at hx
    rw [N, hx, zero_mul]

theorem far (p : OuterLoc R Y k) (hy : 1 ≤ Y) (hk : 1 < ‖k‖) :
    ¬ ‖gap k 1 (rad Y)‖ ≤ 1 := by
  intro hn
  have hd := thickness zero_le_one p.mem.1 p.rad_ge hn
  have h : Y ≤ (rad Y + 1) * (rad Y - 1) := by
    rw [← sq_sub_sq, sq_rad p.pos.le, one_pow]
    tiny_linarith only [hy]
  rw [norm_sub_rev] at hd
  trop [norm_mono p.pos.le h, hd, hk, norm_rad p.pos.le, p.size]

end OuterLoc

theorem ampSym_outer (m : ℤ) (Y k : 𝓡) :
    ampSym S R m Y k = N m.natAbs R k (rad Y) / denom m.natAbs R k := rfl

theorem amp_ready_outer (h : Good R Λ) (m : ℤ) : AmpReady S R Λ m := by
  constructor
  · have hp : ∀ x ∈ tube S R Λ ×ˢ cap Λ, OuterLoc R x.1 x.2 :=
      fun _ hx => outer_loc h hx.1 hx.2
    have hi := RegularOn.id («S» := tube S R Λ ×ˢ cap Λ)
    have hr : RegularOn (fun x => rad x.1) (tube S R Λ ×ˢ cap Λ) :=
      ((RegularOn.const 2).mul hi.fst).csqrt (fun _ hx => mul_pos zero_lt_two (hp _ hx).pos)
    have hf := reg_ratio m.natAbs hi.snd (RegularOn.const 1) hr (fun _ hx => (hp _ hx).ok.1)
      (fun _ hx => (hp _ hx).ok.2)
    have hw := (reg_W m.natAbs R).comp (hi.snd.prod hr)
      (fun _ hx => ⟨trivial, (hp _ hx).mem⟩)
    exact ((hf.mul hw).div ((regular_denom m.natAbs h).comp hi.snd (mapsTo_univ _ _))
      (fun _ _ => denom_ne _ h _) : _)
  · intro Y hY k hk
    have hc := (outer_loc h hY hk).cjet_N h.largeR m.natAbs
    have hd := via (cjet_k S R Y k) (cjet_denom m.natAbs h k)
    have hm : K[k]⁻¹ / 1 ≤ ampSize m k := by unfold ampSize; split <;> trop []
    exact ((hc.div hd (denom_ne _ h k) (denom_lower _ h k)).mono hm : _)

theorem amp_outer (R Λ : 𝓡) (m : ℤ) (Y k : 𝓡) :
    amp S R Λ m Y k =
      cOfReal ((ccut Λ k / denom m.natAbs R k) * Narea m.natAbs R k Y) := by
  rw [amp, ampSym_outer, div_mul_eq_mul_div, mul_div_assoc, Narea]

theorem natAbs_sq (m : ℤ) : (m.natAbs : 𝓡)^2 = (m : 𝓡)^2 := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, ← Int.cast_pow, sq_abs, Int.cast_pow]

end
end Bessel

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
