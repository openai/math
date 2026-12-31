module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.LocalEstimates
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Registration: the ambient Lipschitz displacement

Obtain the estimate on the meridian using ribbon dynamics and
isolation. Take it to the full collar, then extend to space. This
sets up the restoration of vacuum in `Shadow`.

## Comparing bank displacements

Consider the ribbon area of the difference of two bank displacements.
To first order in displacement size, its rate is controlled by the
gap times displacement size (with the metric density factor).
Tangential slips drop out to this accuracy, using Lipschitz control
of tangents *up to sign*.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap.Ribbon

open AsymptoticField MovingLoop Room Meridian Set Filter
open scoped FastCol
variable [Scale]
variable [Params] [MovingLoop] [Wind] [Room]
variable {B : Set Panel} {V : Vacuum} {H : Offset}
variable {t σ x y : 𝓡}

variable {L : ℝ}

theorem normals (hd : t ≤ ChargingGeometry.join) (x y : 𝓡) :
    ‖wedge (N x t) (N y t)‖ ≤ ‖gap x y t‖ := by
  have he : wedge (N y t) (N x t) = wedge (τ y t) (τ x t) := by
    rw [N, N, nu_disk hd, nu_disk hd]
    simp [wedge, τ]; ring
  rw [wedge_comm, norm_neg, he, ← one_mul ‖gap x y t‖]
  exact turn hd le_rfl (tight _).tangent (by simp)

theorem matrix_lip (hg : ‖gap x y t‖ < 1) (v : Vec) :
    ‖A y t v - A x t v‖ ≤ ‖v‖ * ‖gap x y t‖ := by
  rw [mul_comm]
  simpa [dirDerivWithin_univ, A, gap] using short_secant ((U_regular t).cd uniqueDiffOn_univ v)
    hg (fun _ hz => (near_jet hz).dirDerivWithin_ball zero_lt_one v)

theorem quadratic (x t) {v : Vec} (hv : ‖v‖ ≤ tiny) :
    ‖U t (Y x t + v) - U t (Y x t) - A x t v‖ ≤ tiny * tiny := by
  have hs : ‖Y x t + v - Y x t‖ < 1 := by
    rw [add_sub_cancel_left]
    exact hv.trans_lt tiny_lt
  have hl := short_linear (U_regular _) hs (fun _ => near_jet)
  rw [add_sub_cancel_left, dirDerivWithin_univ, div_one, div_one, mul_one] at hl
  exact hl.trans (mul_le_mul hv hv (norm_nonneg _) tiny_pos.le)

/-- Difference of displacements. -/
def offset (H : Offset) (σ x y t : 𝓡) := shift H σ y t - shift H σ x t

namespace Bank
variable (C : Bank B V H) (hp : (t, σ) ∈ B) (hd : t ≤ ChargingGeometry.join)
include C hp hd

theorem offset_small (x y) : ‖offset H σ x y t‖ ≤ tiny :=
  um_sub (C.small hp hd _) (C.small hp hd _)

theorem offset_tangent (x y) :
    ‖wedge (N x t) (offset H σ x y t)‖ ≤ tiny * ‖gap x y t‖ := by
  change ‖wedge _ (_ • N y t - _ • N x t)‖ ≤ _
  rw [wedge_sub_right, wedge_smul_right, wedge_smul_right, wedge_self, mul_zero, sub_zero, norm_mul]
  exact mul_le_mul (C.drift.small hp hd _) (normals hd x y) (norm_nonneg _) tiny_pos.le

theorem cross (hl : tiny ≤ L) (hu : L < 1) (hg : ‖gap x y t‖ ≤ L) :
    ‖wedge (forcing x (shift H σ y) t - stream V σ x t 0) (τ x t)‖ ≤ tiny * L := by
  obtain ⟨b, kin⟩ := C.kin hp hd y
  let f := forcing x (shift H σ y) t - stream V σ x t 0
  let k := (g (t, y))⁻¹ • tilt H σ y t
  have hk : ‖k‖ ≤ tiny := by
    unfold k
    rw [norm_smul, norm_inv, inv_mul_le_iff₀ (g_norm_pos _), mul_comm]
    exact C.space hp hd y
  have sm := C.small hp hd y
  have hf : ‖f‖ ≤ tiny :=
    um_sub (um_sub (C.time hp hd y) ((A_norm ..).trans sm)) (C.speed hp hd x)
  apply turn hd hg hf
  -- Test at the exact perturbed tangent, to eliminate the slip.
  let v := T y t + tilt H σ y t
  have he : τ y t + k = (g (t, y))⁻¹ • v := by
    unfold v
    rw [smul_add, T, deriv_Y, inv_smul_smul₀ (g_pos _).ne']
  have unit : ‖τ y t + k‖ ≤ 1 := um_add (tight _).tangent (hk.trans tiny_lt.le)
  have w : wedge (f + b • v) (τ y t + k) = wedge f (τ y t + k) := by simp [he]
  rw [← add_sub_cancel_right (τ y t) k, wedge_sub_right, ← w]
  refine um_sub ((norm_wedge_le ..).trans
    ((mul_le_of_le_one_right (norm_nonneg _) unit).trans ?_)) (wedge_bound hf (hk.trans hl))
  -- The remaining terms are higher order, or Lipschitz in the gap.
  let d := shift H σ y t
  have split : f + b • v =
      (U t (Y y t + d) - U t (Y y t) - A y t d) +
      (A y t d - A x t d) +
      (edge V H σ y t - stream V σ y t 0) +
      (stream V σ y t 0 - stream V σ x t 0) := by
    unfold f forcing v d
    rw [eq_sub_iff_add_eq'.mpr kin]
    abel
  rw [split]
  have h₁ := mul_le_mul_of_nonneg_left hl tiny_pos.le
  have h₂ := mul_le_mul_of_nonneg_left hg tiny_pos.le
  exact um_add (um_add (um_add ((quadratic y t sm).trans h₁)
    ((matrix_lip (hg.trans_lt hu) d).trans (mul_le_mul sm hg (norm_nonneg _) tiny_pos.le)))
    ((C.current_lift hp hd _).trans h₁)) ((C.current_lip hp hd _ _).trans h₂)

omit hd in
theorem offset_at (x y) : RegularAt (offset H σ x y) t :=
  (C.shift_at hp y).sub (C.shift_at hp x)

theorem offset_rate (hl : tiny ≤ L) (hu : L < 1) (hg : ‖gap x y t‖ ≤ L) :
    ‖deriv (ribbon x (offset H σ x y)) t‖ ≤ G x t * (tiny * L) := by
  have e : forcing x (offset H σ x y) t =
      (forcing x (shift H σ y) t - stream V σ x t 0) -
        (forcing x (shift H σ x) t - stream V σ x t 0) := by
    unfold forcing offset
    rw [deriv_fun_sub (C.shift_at hp y).diff (C.shift_at hp x).diff, map_sub]
    abel
  rw [ribbon_rate_exact _ hd (C.offset_at hp x y), e, wedge_sub_left]
  exact mul_le_mul_of_nonneg_left (um_sub (C.cross hp hd hl hu hg)
    (C.cross hp hd hl hu (by simpa [gap] using tiny_pos.le.trans hl))) (norm_nonneg _)

end Bank

/-!
## Lipschitz displacement on the reference meridian

For points on possibly different passages, follow the gap toward
the join using the ribbon separation principle. Up to a stopping
distance this controls metric-weighted errors, allowing us to
compare the displacements by their ribbon area.
-/

abbrev modulus := scalePowerNorm (-0.35)
/-- Gap threshold below which we compare by dynamics. -/
abbrev threshold := scalePowerNorm (-0.1)

section
omit [Params] [MovingLoop] [Wind] [Room] [Scale]

theorem modulus_pos : 0 < modulus := Real.exp_pos _

theorem threshold_lt : threshold < 1 := Real.exp_lt_one_iff.mpr (by norm_num [Ex.N])

theorem tiny_modulus : tiny ≤ modulus :=
  Real.exp_le_exp.mpr (by norm_num [Ex.N])

theorem tiny_threshold : tiny ≤ modulus * threshold := by
  rw [modulus, threshold, scalePowerNorm, scalePowerNorm, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num [Ex.N])

theorem tiny_tiny : scalePowerNorm 1.2 * (tiny * tiny) ≤ modulus := by
  rw [tiny, scalePowerNorm, scalePowerNorm, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num [Ex.N])

end

omit [Params] [MovingLoop] [Wind] [Room] in
theorem reverse_bound {a b : 𝓡} {M : ℝ} {f : 𝓡 → 𝓡}
    (hf : RegularOn f (Icc a b)) (hab : a ≤ b) (hba : ‖b - a‖ ≤ 1)
    (hb : ‖f b‖ ≤ M) (h : ∀ s ∈ Icc a b, ‖deriv f s‖ ≤ M) :
    ‖f a‖ ≤ M := by
  have hd : ∀ s ∈ uIoo a b, HasDerivAt f (deriv f s) s := by
    rw [uIoo_of_le hab]
    exact fun _ hs => (hf.regAt (Icc_mem_nhds hs.1 hs.2)).diff.hasDerivAt
  rw [← uIcc_of_le hab] at hf h
  have he := hf.ni.norm_sub_le hd (fun s hs => h s (uIoo_subset_uIcc_self hs))
  rw [← sub_sub_cancel (f b) (f a)]
  exact um_sub hb (he.trans (mul_le_of_le_one_left ((norm_nonneg _).trans hb) hba))

namespace Bank
variable (C : Bank B V H) (hp : (t, σ) ∈ B) (hd : t ≤ ChargingGeometry.join)
include C hp hd

theorem far (h : threshold ≤ ‖gap x y t‖) :
    ‖offset H σ x y t‖ ≤ modulus * ‖gap x y t‖ :=
  ((C.offset_small hp hd x y).trans tiny_threshold).trans
    (mul_le_mul_of_nonneg_left h modulus_pos.le)

theorem end_bound (last : t = ChargingGeometry.join ∨ ‖gap x y t‖ = threshold) :
    ‖ribbon x (offset H σ x y) t‖ ≤ modulus * (G x t * ‖gap x y t‖) := by
  rw [ribbon_norm x hd, mul_left_comm]
  refine mul_le_mul_of_nonneg_left
    ((norm_wedge_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (tight _).tangent).trans ?_))
    (norm_nonneg _)
  rcases last with e | e
  · simp only [offset, shift, push, C.drift.initial hp e, zero_smul, sub_self, norm_zero]
    exact mul_nonneg modulus_pos.le (norm_nonneg _)
  · exact C.far hp hd e.ge

theorem rate_bound (hg : ‖gap x y t‖ ≤ threshold) {M : ℝ} (hm : 1 ≤ M)
    (hb : G x t * ‖gap x y t‖ ≤ M) :
    ‖deriv (ribbon x (offset H σ x y)) t‖ ≤ modulus * M := by
  rcases le_total tiny ‖gap x y t‖ with h | h
  · refine (C.offset_rate hp hd h (hg.trans_lt threshold_lt) le_rfl).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul tiny_modulus hb (by unfold G; positivity) modulus_pos.le
  · refine (C.offset_rate hp hd le_rfl tiny_lt h).trans ?_
    exact ((mul_le_mul_of_nonneg_right (g_disk hd) (mul_nonneg tiny_pos.le tiny_pos.le)).trans
      tiny_tiny).trans (le_mul_of_one_le_right modulus_pos.le hm)

/-- Compare bank displacements for two particles. Below the isolation
weight: local. Above threshold: direct. Otherwise, follow them to
the stopping time (threshold or join). There we have good control
of ribbon for the displacement difference. Return along that same
interval, monitoring the rate of change of ribbon (`rate_bound`);
the budget is in terms of the *initial* (here at `t`) gap times
density since that product will only be smaller going in. -/
theorem lip_bound :
    ‖offset H σ x y t‖ ≤ modulus * ‖gap x y t‖ := by
  rcases lt_or_ge (G x t * ‖gap x y t‖) 1 with h | h
  · exact (C.local_lip hp hd h).trans (mul_le_mul_of_nonneg_right tiny_modulus (norm_nonneg _))
  rcases le_total threshold ‖gap x y t‖ with hg | hg
  · exact C.far hp hd hg
  have htime : ‖ChargingGeometry.join - t‖ ≤ 1 := um_sub
    (by simp [ChargingGeometry.join]) (C.clock.size hp)
  obtain ⟨b, hb, last, small⟩ := stop hd htime threshold_lt hg
  have hp' : ∀ s ∈ Icc t b, (s, σ) ∈ B :=
    fun s hs => C.clock.adjust hp s (mem_uIcc_of_le hs.1 (hs.2.trans hb.2))
  have endpt : b ∈ Icc t b := ⟨hb.1, le_rfl⟩
  have hr : ‖ribbon x (offset H σ x y) t‖ ≤ modulus * (G x t * ‖gap x y t‖) :=
    reverse_bound
      (ribbon_reg ((C.shift_on hp' y).sub (C.shift_on hp' x)) x) hb.1
      ((AsymptoticField.norm_mono (sub_nonneg.mpr hb.1) (sub_le_sub_right hb.2 _)).trans htime)
      ((C.end_bound (hp' _ endpt) hb.2 last).trans
        (mul_le_mul_of_nonneg_left (small _ endpt).2 modulus_pos.le))
      (fun s hs => C.rate_bound (hp' s hs) (hs.2.trans hb.2)
        (small s hs).1 h (small s hs).2)
  rw [mul_left_comm, ribbon_norm x hd] at hr
  rw [(tight (t, x)).norm]
  exact max_le ((C.offset_tangent hp hd x y).trans
    (mul_le_mul_of_nonneg_right tiny_modulus (norm_nonneg _)))
    ((mul_le_mul_iff_right₀ (g_norm_pos _)).mp hr)

end Bank
end HarmonicTransfer.Gap.Ribbon

end

/-!
## Nearly internal Lipschitz extension in families

A scalar McShane construction used for registration at the gaps.
-/

public section
namespace HarmonicTransfer.Gap.McShane

open AsymptoticField Set

variable [Scale]
variable {P A X : Type} {P₀ A₀ X₀ : ℕ → Type} [Model P P₀] [Model A A₀] [Model X X₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [∀ i, SeminormedAddCommGroup (X₀ i)] [∀ i, NormedSpace ℝ (X₀ i)] [ModelNorm X X₀]
variable {S : Set P} {K : Set A}

/-- Extension matching `g`, with support control. -/
structure Extends (S : Set P) (K : Set A) (z : P × A → X) (f g : P × A → 𝓡)
    (L : 𝓡) (M : ℝ) (h : P × X → 𝓡) : Prop where
  ni : NearlyInternalOn h (S ×ˢ univ)
  small {p} : p ∈ S → ∀ x, ‖h (p, x)‖ ≤ M
  lip {p} : p ∈ S → ∀ x y, ‖h (p, x) - h (p, y)‖ ≤ ‖L‖ * ‖x - y‖
  vanish {p x} : p ∈ S →
    (∀ a ∈ K, |f (p, a)| ≤ L * cmag (x - z (p, a))) → h (p, x) = 0
  eqn {p a} : p ∈ S → a ∈ K → h (p, z (p, a)) = g (p, a)

private theorem reflect (x y : X) : cmag (x - y) = cmag (y - x) := by
  rw [← neg_sub y x, cmag_neg]

variable {f : P × A → 𝓡} {z : P × A → X} {L : 𝓡} {M : ℝ}

private theorem positive (hk : KSet K) (hne : K.Nonempty)
    (hf : NearlyInternalOn f (S ×ˢ K)) (hz : NearlyInternalOn z (S ×ˢ K))
    (hl : 0 ≤ L) (hb : ∀ u ∈ S ×ˢ K, ‖f u‖ ≤ M)
    (hd : ∀ p ∈ S, ∀ a ∈ K, ∀ b ∈ K,
      f (p, a) - f (p, b) ≤ L * cmag (z (p, a) - z (p, b))) :
    ∃ h, Extends S K z f (fun u => max (f u) 0) L M h := by
  let U := S ×ˢ (univ : Set X)
  let F (q : (P × X) × A) := f (q.1.1, q.2) - L * cmag (q.1.2 - z (q.1.1, q.2))
  have hw : MapsTo (fun q => (q.1.1, q.2)) (U ×ˢ K) (S ×ˢ K) := fun _ h => ⟨h.1.1, h.2⟩
  have hi := (NearlyInternalOn.id (S := U ×ˢ K)).fst.fst.prod NearlyInternalOn.id.snd
  have hF : NearlyInternalOn F (U ×ˢ K) := (hf.comp hi hw).sub ((NearlyInternalOn.const L).mul
    (ni_cmag.after (NearlyInternalOn.id.fst.snd.sub (hz.comp hi hw))))
  have Fle (p x a) : F ((p, x), a) ≤ f (p, a) :=
    sub_le_self _ (mul_nonneg hl (cmag_nonneg _))
  let v (q) := colMax K (fun a => F (q, a))
  have mx (p) (hp : p ∈ S) (x) :
      IsGreatest ((fun a => F ((p, x), a)) '' K) (v (p, x)) :=
    hk.colMax_spec hne (hF.comp ((NearlyInternalOn.const (p, x)).prod .id)
      (fun _ ha => ⟨⟨hp, trivial⟩, ha⟩))
  refine ⟨_, (hk.ni_colMax hne hF).max (NearlyInternalOn.const 0), ?_, ?_, ?_, ?_⟩
  · intro p hp x
    obtain ⟨a, ha, e⟩ := (mx p hp x).1
    exact (norm_mono (le_max_right _ 0) (max_le
      ((e.symm.trans_le (Fle ..)).trans (le_abs_self _)) (abs_nonneg _))).trans
        ((norm_abs_eq_norm _).trans_le (hb _ ⟨hp, ha⟩))
  · intro p hp x y
    have step (x y) : max (v (p, x)) 0 - max (v (p, y)) 0 ≤ L * cmag (x - y) := by
      rw [sub_le_iff_le_add]
      refine max_le ?_ (add_nonneg (mul_nonneg hl (cmag_nonneg _)) (le_max_right ..))
      obtain ⟨a, ha, e⟩ := (mx p hp x).1
      refine e.symm.trans_le (le_trans ?_ (add_le_add le_rfl
        (((mx p hp y).2 ⟨_, ha, rfl⟩).trans (le_max_left ..))))
      dsimp [F]
      have tri := cmag_add_le (y - x) (x - z (p, a))
      rw [sub_add_sub_cancel, reflect y x] at tri
      linarith [mul_le_mul_of_nonneg_left tri hl]
    have h := step y x
    rw [reflect y x] at h
    simpa only [norm_abs_eq_norm, norm_mul, norm_cmag] using norm_mono (abs_nonneg _)
      (abs_sub_le_iff.mpr ⟨step x y, h⟩)
  · intro p x hp hx
    obtain ⟨a, ha, e⟩ := (mx p hp x).1
    exact max_eq_right (e.symm.trans_le (sub_nonpos.mpr ((le_abs_self _).trans (hx a ha))))
  · intro p a hp ha
    congr 1
    obtain ⟨⟨b, hbb, e⟩, h⟩ := mx p hp (z (p, a))
    refine le_antisymm (e.symm.trans_le (sub_le_comm.mpr ?_)) ?_
    · rw [reflect]
      exact hd p hp b hbb a ha
    · simpa only [F, sub_self, cmag_zero, mul_zero, sub_zero] using h ⟨_, ha, rfl⟩

/-- Scalar Lipschitz extension from data parametrized by a `KSet`. -/
theorem extend (hk : KSet K) (hne : K.Nonempty)
    (hf : NearlyInternalOn f (S ×ˢ K)) (hz : NearlyInternalOn z (S ×ˢ K))
    (hl : 0 ≤ L) (hb : ∀ u ∈ S ×ˢ K, ‖f u‖ ≤ M)
    (hd : ∀ p ∈ S, ∀ a ∈ K, ∀ b ∈ K,
      f (p, a) - f (p, b) ≤ L * cmag (z (p, a) - z (p, b))) :
    ∃ h, Extends S K z f f L M h := by
  obtain ⟨r, hr⟩ := positive hk hne hf hz hl hb hd
  obtain ⟨s, hs⟩ := positive hk hne hf.neg hz hl (by simpa using hb)
    (fun p hp a ha b hb => by rw [neg_sub_neg, reflect]; exact hd p hp b hb a ha)
  refine ⟨_, hr.ni.sub hs.ni, fun hp x => um_sub (hr.small hp x) (hs.small hp x),
    ?_, ?_, ?_⟩
  · intro p hp x y
    rw [sub_sub_sub_comm]
    exact um_sub (hr.lip hp x y) (hs.lip hp x y)
  · intro p x hp hx
    rw [hr.vanish hp hx, hs.vanish hp (by simpa), sub_zero]
  · intro p a hp ha
    rw [hr.eqn hp ha, hs.eqn hp ha]
    exact posPart_sub_negPart _

end HarmonicTransfer.Gap.McShane

end

/-!
## Registration on and around the collars

Extend the bank displacement, constant across each transverse
fibre, to all space with a small Lipschitz bound. This uses the
ribbon argument's Lipschitz estimate along the reference.
-/

@[expose] public noncomputable section
namespace HarmonicTransfer.Gap

open AsymptoticField MovingLoop Room Meridian Set Ribbon
open scoped FastCol
variable [Scale]
variable [Params] [MovingLoop] [Wind] [Room]
variable {B : Set Panel} {V : Vacuum} {H : Offset} {p : Panel}

/-- Displacement on transverse fibre. -/
def liftBy (H : Offset) (p : Panel) (z : Label) :=
  rev z.2 (tie H (p, z) • nu (p.1, z.1))

omit [Params] [Room] in
theorem by_line (H : Offset) (p) (z) (h t : 𝓡) :
    chart (p, coord z (h + t * tie H (p, z))) =
      chart (p, coord z h) + t • liftBy H p z := by
  change spin z.2 (_ + (_ + _) • _) = _
  rw [add_smul, mul_smul, ← add_assoc, map_add, map_smul]
  rfl

omit [Params] [Room] in
theorem by_tie (H : Offset) (p : Panel) (z : Label) (h : 𝓡) :
    chart (p, coord z (h + tie H (p, z))) = chart (p, coord z h) + liftBy H p z := by
  simpa only [one_mul, one_smul] using by_line H p z h 1

abbrev slope := ns (-0.3)

def Distant (p : Panel) (x : AsymptoticVector3) : Prop :=
  ∀ z, Real.exp (-0.1) < ‖x - chart (p, coord z 0)‖

/-- An ambient extension of the collar displacement with uniform small
size and small spatial Lipschitz constant. The inverse registration
(file Shadow) uses the latter to identify the new vacuum region. -/
structure Registration (B : Set Panel) (H : Offset) (D : Spot → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn D (B ×ˢ univ)
  lip {p : Panel} : p ∈ B → ∀ x y, ‖D (p, x) - D (p, y)‖ ≤ ‖slope‖ * ‖x - y‖
  small {p : Panel} : p ∈ B → ∀ x, ‖D (p, x)‖ ≤ tiny
  neck {p : Panel} : p ∈ B → ChargingGeometry.join ≤ p.1 → ∀ x, D (p, x) = 0
  far {p : Panel} {x} : p ∈ B → Distant p x → D (p, x) = 0
  shift {p : Panel} {z h} : (p, coord z h) ∈ (reference B).tube →
    D (p, chart (p, coord z h)) = liftBy H p z

section
omit [Params] [MovingLoop] [Wind] [Room]
theorem slope_pos : 0 < slope := cpowN_pos _

theorem norm_slope : ‖slope‖ = scalePowerNorm (-0.3) := norm_cpowN _

theorem slope_modulus : modulus < ‖slope‖ := by
  rw [norm_slope]; exact Real.exp_lt_exp.mpr (by norm_num [Ex.N])

theorem norm_slope_lt : ‖slope‖ < 1 := by
  rw [norm_slope]; exact Real.exp_lt_one_iff.mpr (by norm_num [Ex.N])

theorem slope_tiny : tiny ≤ ‖slope‖ * Real.exp (-0.1) := by
  rw [norm_slope, scalePowerNorm, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by norm_num [Ex.N])

end

namespace Ribbon.Bank
variable (C : Bank B V H)
include C

theorem tie_cut : (moved B H).Cut (tie H) := by
  have step : ∀ p ∈ B, (min p.1 ChargingGeometry.join, p.2) ∈ B := by
    intro p hp
    apply C.clock.adjust hp
    rcases le_total p.1 ChargingGeometry.join with h | h
    · rw [min_eq_left h]
      exact left_mem_uIcc
    · rw [min_eq_right h]
      exact right_mem_uIcc
  exact {
    ni := C.drift.reg.ni.comp
      (((NearlyInternalOn.id.fst.fst.min (.const _)).prod NearlyInternalOn.id.fst.snd).prod
        NearlyInternalOn.id.snd.fst)
      fun _ h => ⟨step _ h.1, trivial⟩
    per := fun hp h => C.deck_H (step _ hp)
      (by simpa only [moved, reference, div_one] using h.1)
    near := fun _ _ => (by change |_ - tie H _| < _; rw [sub_self, abs_zero]; exact width_pos _)
  }

theorem lift_ni : NearlyInternalOn (Function.uncurry (liftBy H)) (B ×ˢ univ) := by
  refine ((regular_chart.ni.after (NearlyInternalOn.id.fst.prod (regular_coord.ni.after
    (NearlyInternalOn.id.snd.prod ((NearlyInternalOn.const 0).add C.tie_cut.ni))))).sub
    (regular_chart.ni.after (NearlyInternalOn.id.fst.prod
      (regular_coord.ni.after (NearlyInternalOn.id.snd.prod (NearlyInternalOn.const 0)))))).congr ?_
  intro s hs
  dsimp [Function.uncurry]
  rw [by_tie, add_sub_cancel_left]

theorem lift_small (hp : p ∈ B) (z) : ‖liftBy H p z‖ ≤ tiny := by
  rw [liftBy, rev_norm, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (tight _).normal).trans
    (tie_small C.clock C.drift hp _)

omit [Params] [Room] in
theorem lift_zero (hp : p ∈ B) (hn : ChargingGeometry.join ≤ p.1) (z) : liftBy H p z = 0 := by
  rw [liftBy, tie_neck C.clock C.drift hp hn, zero_smul]
  exact map_zero (spin z.2)

theorem lift_lip (hp : p ∈ B) {z w : Label} {h k}
    (hh : Thin p.1 z.1 h) (hk : Thin p.1 w.1 k) :
    ‖liftBy H p z - liftBy H p w‖ ≤
      modulus * ‖chart (p, coord z h) - chart (p, coord w k)‖ := by
  rcases le_total ChargingGeometry.join p.1 with hn | hd
  · rw [C.lift_zero hp hn, C.lift_zero hp hn, sub_zero, norm_zero]
    exact mul_nonneg modulus_pos.le (norm_nonneg _)
  rw [liftBy, liftBy, tie_disk hd, tie_disk hd]
  refine spin_lip (meridian_radial hh.rad).1.le (meridian_radial hk.rad).1.le
    modulus_pos.le ?_ ?_ _ _
  · rw [(meridian_radial hh.rad).2, r_disk (p := (p.1, z.1)) hd, mul_one]
    exact (norm_fst_le _).trans ((C.small hp hd z.1).trans tiny_modulus)
  · rw [separation hk hh]
    exact (C.lip_bound hp hd).trans (mul_le_mul_of_nonneg_left (le_max_left ..) modulus_pos.le)

end Ribbon.Bank

namespace Form

abbrev Tag := Label × 𝓡

/-- Parameter `KSet` for the collar including width endpoints. -/
def tags : Set Tag := stripe 1 ×ˢ Icc (-1) 1

omit [Params] [MovingLoop] [Wind] [Room] in
theorem compact : KSet tags := (stripe_compact _).prod kSet_Icc

omit [Params] [MovingLoop] [Wind] [Room] in
theorem nonempty : tags.Nonempty := by
  obtain ⟨z, hz, -⟩ := stripe_like zero_lt_one 0
  exact ⟨(z, 0), hz, neg_nonpos.mpr zero_le_one, zero_le_one⟩

def height (p : Panel) (a : Tag) := a.2 * width (p.1, a.1.1)

def pin (s : Panel × Tag) := chart (s.1, coord s.2.1 (height s.1 s.2))

omit [Params] [Wind] [Room] in
theorem thin (p : Panel) {a} (ha : a ∈ tags) : Thin p.1 a.1.1 (height p a) := by
  rw [Thin, height, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((norm_le_of_abs_le (abs_le.mpr ha.2)).trans_eq norm_one)

theorem pin_ni : NearlyInternal pin := regular_chart.ni.after (NearlyInternalOn.id.fst.prod
  (regular_coord.ni.after (NearlyInternalOn.id.snd.fst.prod
    (NearlyInternalOn.id.snd.snd.mul (regular_width.ni.after
      (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd.fst.fst))))))

theorem cover {z h} (ht : (p, coord z h) ∈ (reference B).tube) :
    ∃ a ∈ tags, chart (p, coord z h) = pin (p, a) := by
  obtain ⟨w, hw, he⟩ := stripe_like zero_lt_one z
  let a := (w, h / width (p.1, w.1))
  have hh : |h| < width (p.1, w.1) := by
    rw [← deck_width (show z.1 - w.1 ∈ cInt by simpa using he.1)]
    exact (tube_iff.mp ht).2
  have ha : a ∈ tags := by
    refine ⟨hw, abs_le.mp ?_⟩
    dsimp [a]
    rw [abs_div, abs_of_pos (width_pos _), div_le_one (width_pos _)]
    exact hh.le
  exact ⟨a, ha, (eq_chart (tube_thin ht) (thin p ha)).mpr
    ⟨he, (div_mul_cancel₀ _ (width_pos _).ne').symm⟩⟩

theorem far {x} (hf : Distant p x) {a} (ha : a ∈ tags) :
    Real.exp (-0.1) < ‖x - pin (p, a)‖ := by
  let z := a.1
  have hw : ‖height p a‖ ≤ Real.exp (-0.1) := le_trans (thin p ha)
    ((width_bound _).trans (mul_le_of_le_one_right (Real.exp_nonneg _) (r_upper _)))
  by_contra! h
  apply (hf z).not_ge
  rw [← sub_add_sub_cancel x (pin (p, a))]
  refine um_add h ?_
  rw [center_chart]
  change ‖rev z.2 (MovingLoop.Y (p.1, z.1) + height p a • nu (p.1, z.1)) - _‖ ≤ _
  rw [spin_add, add_sub_cancel_left, rev_norm, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (tight _).normal).trans hw

omit [Params] [MovingLoop] [Wind] [Room] in
private theorem scalar {v : 𝓡} {x : AsymptoticVector3} (h : ‖v‖ ≤ modulus * ‖x‖) :
    v ≤ slope * cmag x := by
  rcases eq_or_ne x 0 with rfl | hn
  · rw [norm_zero, mul_zero, norm_le_zero_iff] at h
    rw [h, cmag_zero, mul_zero]
  refine (col_lt (mul_nonneg slope_pos.le (cmag_nonneg _)) ?_).le
  rw [norm_mul, norm_cmag]
  exact h.trans_lt (mul_lt_mul_of_pos_right slope_modulus (norm_pos_iff.mpr hn))

def datum (H : Offset) (i) (s : Panel × Tag) := liftBy H s.1 s.2.1 i

variable (C : Bank B V H)
include C

theorem bound (hp : p ∈ B) (i) (a) : ‖datum H i (p, a)‖ ≤ tiny :=
  (norm_le_pi_norm (liftBy H p a.1) i).trans (C.lift_small hp _)

private theorem extend (i) :
    ∃ f, McShane.Extends B tags pin (datum H i) (datum H i) slope tiny f := by
  refine McShane.extend compact nonempty
    ((C.lift_ni.comp (NearlyInternalOn.id.fst.prod NearlyInternalOn.id.snd.fst)
      (fun _ h => ⟨h.1, trivial⟩)).apply i)
    (pin_ni.mono (subset_univ _)) slope_pos.le (fun _ h => bound C h.1 i _) ?_
  intro p hp a ha b hb
  exact scalar ((norm_le_pi_norm (_ - _) i).trans (C.lift_lip hp (thin p ha) (thin p hb)))

theorem register : ∃ D, Registration B H D := by
  choose f hf using extend C
  refine ⟨fun s i => f i s,
    NearlyInternalOn.pi (fun i => (hf i).ni), ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp x y
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (hf i).lip hp _ _
  · intro p hp x
    exact (pi_norm_le_iff_of_nonneg tiny_pos.le).mpr fun i => (hf i).small hp _
  · intro p hp hn x
    ext i
    apply (hf i).vanish hp
    intro a ha
    simp only [datum, C.lift_zero hp hn, Pi.zero_apply, abs_zero]
    exact mul_nonneg slope_pos.le (cmag_nonneg _)
  · intro p x hp hd
    ext i
    refine (hf i).vanish hp fun a ha => (col_abs_lt (mul_nonneg slope_pos.le (cmag_nonneg _)) ?_).le
    rw [norm_mul, norm_cmag]
    exact ((bound C hp i a).trans slope_tiny).trans_lt
      (mul_lt_mul_of_pos_left (far hd ha) (norm_pos_iff.mpr slope_pos.ne'))
  · intro p z h ht
    obtain ⟨a, ha, e⟩ := cover ht
    have hv := C.lift_lip ht.1 (tube_thin ht) (thin p ha)
    change ‖liftBy H p z - liftBy H p a.1‖ ≤ modulus * ‖chart (p, coord z h) - pin (p, a)‖ at hv
    rw [e, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hv
    rw [e, hv]
    ext i
    exact (hf i).eqn ht.1 ha

end Form

theorem Ribbon.Bank.register (C : Bank B V H) : ∃ D, Registration B H D := Form.register C

end HarmonicTransfer.Gap

end

end OAI.MathematicalPhysics.NavierStokes
