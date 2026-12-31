module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.Frame
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Local
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.LayerPotentialPotential
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Uniform layer estimate through arbitrary order

* Toll: value estimate, uniform despite the singularity.
* Recursion: tangential integration by parts moves derivatives onto coefficients.
* Masking: use Recursion when nearby; tame far terms can just be differentiated.
* Result: `layer_estimate`.

## The absolute integral estimate

In estimating the layer itself (after any number of differentiations
and integrations by parts), average with a local shift in the
meridian. This separates the integrable density factor from the
critical distance kernel. Near a shifted patch we use the
width-times-height estimate twice. Further-away interactions cost
nothing extra in these norms.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol

namespace Toll

variable [Scale] [MovingLoop] {t : 𝓡}

/-- Meridian label width of a unit patch. -/
private def ℓ (t x : 𝓡) := (g (t, x))⁻¹

private theorem regℓ (t) : Regular (ℓ t) :=
  regular_right regular_inv_g t

private def dl (t) := dirDerivWithin univ 1 (ℓ t)

private theorem derivℓ (t x) : HasDerivAt (ℓ t) (dl t x) x :=
  hasDerivAt_dirDerivWithin (regℓ t).atPoint.diff

private theorem dl_le (t x) : ‖dl t x‖ ≤ 1 := by
  have hj : JetBound {d | ‖d‖ ≤ ‖g (t, x)‖⁻¹} (ℓ t) x ‖g (t, x)‖⁻¹ :=
    (jet_inv_g (t, x)).right (fun _ h => ⟨by simp, h⟩)
  have hm : (g (t, x))⁻¹ • (1 : 𝓡) ∈ {d | ‖d‖ ≤ ‖g (t, x)‖⁻¹} := by simp
  exact (hj.dirDerivWithin_of_smul_mem (inv_ne_zero (g_pos _).ne') hm).norm.trans
    (by trop [one_le_g (t, x)])

/-- Local shift by arclength of order u. -/
private def hop (t x u : 𝓡) := x + u * ℓ t x
private def jac (t x u : 𝓡) := 1 + u * dl t x

private theorem near (t x) {u} (h : ‖u‖ < 1) : ‖hop t x u - x‖ < ‖g (t, x)‖⁻¹ := by
  rw [hop, add_sub_cancel_left, ℓ]
  trop [h, one_le_g (t, x)]

private theorem stable (t x) {u} (h : ‖u‖ < 1) :
    ‖g (t, hop t x u)‖ = ‖g (t, x)‖ := by
  exact MovingLoop.norm_g_eq (by simp) (near _ _ h)

private theorem jac_le (t x) {u} (h : ‖u‖ < 1) : ‖jac t x u‖ ≤ 1 := by
  unfold jac
  trop [dl_le t x, h]

private theorem hop_ni (t) : NearlyInternal (fun p : Coord => hop t p.1 p.2) :=
  .add (by fun_prop) (.mul (by fun_prop) ((regℓ t).after (f := Prod.fst) (by fun_prop)).ni)

private theorem jac_ni (t) : NearlyInternal (fun p : Coord => jac t p.1 p.2) :=
  .add (by fun_prop) (.mul (by fun_prop)
    (((regℓ t).cd uniqueDiffOn_univ _).after (f := Prod.fst) (by fun_prop)).ni)

private theorem avg {F : 𝓡 → 𝓡} (hf : NearlyInternal F) (hp : Function.Periodic F 1) (t ε) :
    intervalIntegral 0 1 (fun x => intervalIntegral 0 ε fun u => jac t x u * F (hop t x u)) =
      ε * intervalIntegral 0 1 F := by
  have hr := (jac_ni t).mul (hf.comp (hop_ni t) fun _ _ => trivial)
  rw [intervalIntegral_swap hr.onSet]
  have he (u) : intervalIntegral 0 1
    (fun x => jac t x u * F (hop t x u)) = intervalIntegral 0 1 F := by
    have he : hop t 1 u = hop t 0 u + 1 := by
      have hg : g (t, 1) = g (t, 0) := by simpa using period_g (t, 0)
      simp [hop, ℓ, hg, add_comm]
    exact (intervalIntegral_substitution (g := fun x => hop t x u) (g' := fun x => jac t x u)
      ordConnected_univ hf ((hop_ni t).comp (f := fun x => (x, u))
        (by fun_prop) (mapsTo_univ ..)) (mapsTo_univ ..)
      (fun x _ => (HasDerivAt.add (hasDerivAt_id' x)
        ((derivℓ t x).const_mul u)).hasDerivWithinAt)).trans
          (by rw [he, intervalIntegral_period hf hp])
  simp_rw [he]
  rw [intervalIntegral_const, sub_zero, smul_eq_mul]

variable [Params] [Wind] [Room]

/-- The source weight has bounded integral; it acts on arbitrary estimates. -/
private theorem pay {F : 𝓡 → 𝓡} {a : 𝓡} {A : ℝ} (hf : NearlyInternal F) (hA : 0 ≤ A)
    (h : ∀ x, ‖F x‖ ≤ A / ‖r (t, x)‖ ^ 2) : ‖intervalIntegral a (a + 1) F‖ ≤ A := by
  rcases le_total t ChargingGeometry.join with ht | ht
  · have hd (x) : ‖F x‖ ≤ A := by
      simpa [Room.r_disk (p := (t, x)) ht] using h x
    simpa using norm_intervalIntegral_le (a := a) (b := a + 1) hf.onSet (fun x _ => hd x)
  · let G (x) := g (t, x)
    have hg : NearlyInternal G := (regular_right regular_g t).ni
    have hp : Function.Periodic G 1 := fun x => by simpa [G] using period_g (t, x)
    have hlen : ‖intervalIntegral a (a + 1) G‖ =
      1 := by rw [intervalIntegral_period hg hp]; exact Room.len_neck ht
    have hd (x) : ‖F x‖ ≤ A * ‖G x‖ :=
      (h x).trans (by unfold G; trop [hA, Room.neck_product (p := (t, x)) ht])
    exact (norm_intervalIntegral_le_norm_intervalIntegral hf.onSet hg.onSet
      (fun _ _ => (g_pos _).le) hA (fun x _ => hd x)).trans (by rw [hlen, mul_one])

/-- It suffices to pay for the local averages at almost-unit scale. -/
private theorem pay_avg {F : 𝓡 → 𝓡} {a : 𝓡} {A : ℝ} (hf : NearlyInternal F) (hA : 0 ≤ A)
    (hp : Function.Periodic F 1)
    (h : ∀ x ε, ‖ε‖ < 1 →
      ‖intervalIntegral 0 ε (fun u => jac t x u * F (hop t x u))‖ ≤ A / ‖r (t, x)‖ ^ 2) :
    ‖intervalIntegral a (a + 1) F‖ ≤ A := by
  rw [intervalIntegral_period hf hp]
  have he (e : ℝ) (he : e < 0) : Real.exp e * ‖intervalIntegral 0 1 F‖ ≤ A := by
    rw [← norm_cpowN e, ← norm_mul, ← avg hf hp t]
    have hr := (jac_ni t).mul (hf.comp (hop_ni t) fun _ _ => trivial)
    have hi : NearlyInternal
      (fun x => intervalIntegral 0 (cpowN e) fun u => jac t x u * F (hop t x u)) :=
      NearlyInternalOn.intervalIntegral_const hr.onSet
    simpa only [zero_add] using pay (a := 0) hi hA (fun x => h x _ (by simpa using he))
  have hc : Continuous (fun e => Real.exp e * ‖intervalIntegral 0 1 F‖) := by fun_prop
  simpa using le_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := Iio 0)))
    (Filter.eventually_of_mem self_mem_nhdsWithin he)

private theorem short {u v : 𝓡} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (t x) :
    ‖MovingLoop.Y (t, hop t x u) - MovingLoop.Y (t, hop t x v)‖ = ‖u - v‖ := by
  have he : hop t x u - hop t x v = (u - v) * (g (t, x))⁻¹ := by
    rw [sub_mul]
    exact add_sub_add_left_eq_sub ..
  have hd : ‖hop t x u - hop t x v‖ < ‖g (t, hop t x u)‖⁻¹ := by
    rw [he, stable t x hu]
    trop [hu, hv, one_le_g (t, x)]
  rw [Gap.chord hd, he, stable t x hu]
  trop [one_le_g (t, x)]

/-- Compare separations to distance from target when one site
is better placed. Unit cost in meridian, angular width costs radius. -/
private theorem chord {s : Spot} {x u v α β : 𝓡}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hab : |α - β| ≤ cpi)
    (hp : ‖rel (s, hop s.1.1 x v, β)‖ ≤ ‖rel (s, hop s.1.1 x u, α)‖) :
    max ‖u - v‖ (‖r (s.1.1, x)‖ * ‖α - β‖) ≤ ‖rel (s, hop s.1.1 x u, α)‖ := by
  let t := s.1.1
  let p := (t, hop t x u)
  let q := (t, hop t x v)
  rw [← MovingLoop.norm_r_eq (p := (t, x)) (q := q) (by simp [q]) (near _ _ hv),
    ← short hu hv t x]
  change max ‖MovingLoop.Y p - MovingLoop.Y q‖
    (‖(MovingLoop.Y q).1‖ * ‖α - β‖) ≤ ‖s.2 - rev α (MovingLoop.Y p)‖
  rw [← rev_chord_abs (Room.r_pos q).le (Room.r_pos p).le hab]
  exact um_trans (um_symm le_rfl) hp

omit [Scale] [MovingLoop] [Params] [Wind] [Room] in
private theorem budget {A R D F J u v : ℝ} (ha : 0 ≤ A) (hr : 0 < R)
    (hd : 0 < D) (hf : 0 ≤ F) (hj : 0 ≤ J) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hj' : J ≤ 1) (hv' : v ≤ 1) (hn : max u (R * v) ≤ D)
    (hf' : F ≤ max (A / R ^ 2 / D) (A / R / D ^ 2)) :
    v * (u * (J * F)) ≤ A / R ^ 2 := by
  trop [ha, hr, hd, hf, hj, hu, hv, hj', hv', hn, hf']

/-- Singular toll allowed for the integrand, covering both monopole and dipole. -/
def Bill (s : Spot) (f : Coord → 𝓡) (A : ℝ) : Prop :=
  ∀ z, let d := ‖rel (s, z)‖; let R := ‖r (loc (s, z))‖
       ‖f z‖ ≤ max (A / R ^ 2 / d) (A / R / d ^ 2)

/-- Half-cylinder: apply chord estimate at minimum of distance on local patch,
then width bound in both variables about this center buys two powers of distance
(at radius cost), or width in meridian only buys one. -/
private theorem arc_estimate {s} {f} {A : ℝ} (hf : NearlyInternal f) (hp : Per periods f)
    (hne : ∀ z, rel (s, z) ≠ 0)
    (hA : 0 ≤ A) (hb : Bill s f A) {a b : 𝓡} (hab : b - a = cpi) (l : 𝓡) :
    ‖intervalIntegral l (l + 1) (fun x => intervalIntegral a b fun α => f (x, α))‖ ≤ A := by
  let t := s.1.1
  have hg := inner_ni (c := a) (d := b) (S := univ) hf
  apply pay_avg (t := t) hg hA
  · intro x
    exact intervalIntegral_congr (fun α _ => (per_iff.mp hp).1 α x)
  intro x ε he
  have small {u} (hu : u ∈ uIcc 0 ε) : ‖u‖ < 1 := (dc_norm_step hu).trans_lt he
  have hop' : NearlyInternal (fun p : Coord => hop t x p.1) :=
    (hop_ni t).comp (f := fun p : Coord => (x, p.1)) (by fun_prop) (fun _ _ => trivial)
  have hrel : NearlyInternal (fun p : Coord => rel (s, hop t x p.1, p.2)) :=
    (Source.loop_rel (S := univ)).reg.ni.comp (f := fun p : Coord => (s, hop t x p.1, p.2))
      ((NearlyInternalOn.const s).prod (hop'.prod (by fun_prop))) fun _ _ => ⟨trivial, trivial⟩
  obtain ⟨⟨v, β⟩, ⟨hv, hβ⟩, hpiv⟩ := ((kSet_uIcc (a := 0) (b := ε)).prod
    (kSet_uIcc (a := a) (b := b))).exists_min_norm
    (nonempty_uIcc.prod nonempty_uIcc) hrel.onSet
  refine norm_intervalIntegral_le_of_center ?_ v ?_
  · have h0 : NearlyInternalOn (fun u => (x, u)) (uIcc 0 ε) := by fun_prop
    exact ((jac_ni t).mul (hg.comp (hop_ni t) (fun _ _ => trivial))).comp h0 (fun _ _ => trivial)

  intro u hu
  let y := hop t x u
  let J := jac t x u
  have hs := slice_ni (S := uIcc a b) hf y
  change ‖u - v‖ * ‖J • intervalIntegral a b (fun α => f (y, α))‖ ≤ _
  rw [← norm_smul, ← intervalIntegral_smul hs,
      ← intervalIntegral_smul ((NearlyInternalOn.const J).smul hs)]
  refine norm_intervalIntegral_le_of_center
    ((NearlyInternalOn.const _).smul ((NearlyInternalOn.const _).smul hs)) β ?_
  intro α hα
  rw [norm_smul, norm_smul]
  have hang := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hβ hα)
  rw [hab, abs_of_pos cpi_pos] at hang
  have ha : ‖α - β‖ ≤ 1 :=
    (norm_le_norm_of_abs_le_abs (hang.trans (le_abs_self _))).trans_eq norm_cpi
  have hpivot := chord (s := s) (x := x) (small hu) (small hv) hang (hpiv (u, α) ⟨hu, hα⟩)
  refine budget hA (r_norm_pos _) (norm_pos_iff.mpr (hne _)) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (jac_le t x (small hu)) ha hpivot ?_
  rw [← MovingLoop.norm_r_eq (p := (t, x)) (q := (t, y)) (by simp) (near _ _ (small hu))]
  exact hb (y, α)

omit [MovingLoop] [Params] [Wind] [Room] in
private theorem rectangle (f : Coord → 𝓡) :
    tor periods f = intervalIntegral (-(1 / 2)) (-(1 / 2) + 1)
      (fun x => intervalIntegral (-cpi) cpi fun α => f (x, α)) := by
  simp only [tor, periods, box, half, Prod.fst_neg, Prod.snd_neg,
    show 2 * cpi / 2 = cpi by ring, show (-(1 / 2) + 1 : 𝓡) = 1 / 2 by ring]

theorem kernel_estimate {s} {f} {A} (hf : NearlyInternal f) (hp : Per periods f)
    (hne : ∀ z, rel (s, z) ≠ 0)
    (hA : 0 ≤ A) (hb : Bill s f A) : ‖tor periods f‖ ≤ A := by
  have he : ∀ x, intervalIntegral (-cpi) cpi (fun α => f (x, α)) =
      intervalIntegral (-cpi) 0 (fun α => f (x, α)) + intervalIntegral 0 cpi (fun α => f (x, α)) :=
    fun x => (intervalIntegral_add_adjacent (slice_ni hf x) (slice_ni hf x)).symm
  simp only [rectangle, he]
  rw [intervalIntegral_add (inner_ni hf) (inner_ni hf)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (arc_estimate hf hp hne hA hb (by ring) _)
    (arc_estimate hf hp hne hA hb (by ring) _))

theorem plain_estimate {f : Coord → 𝓡} {A} (hf : NearlyInternal f) (hA : 0 ≤ A)
    (h : ∀ z, ‖f z‖ ≤ A / ‖r (t, z.1)‖ ^ 2) : ‖tor periods f‖ ≤ A := by
  rw [rectangle]
  apply pay (t := t) (inner_ni hf) hA (fun x => ?_)
  exact (norm_intervalIntegral_le (slice_ni hf x) (fun α _ => h (x, α))).trans (by
    rw [show cpi - -cpi = 2 * cpi by ring, norm_mul, norm_ofNat_col, norm_cpi, one_mul, one_mul])

end Toll

/-!
## The layer differentiation step

Differentiate in any requested direction. For differentiation
landing on the kernel, the relative displacement has tangential,
azimuthal and normal components of size one, radius and radius,
respectively (where we need the recursion). Tangential differentiation
is easy by parts; azimuthal likewise. A normal derivative on the
monopole kernel produces just a dipole; on the dipole a Hessian
identity reduces it too to the two tangential derivatives.

This is a closed recursion on coefficient pairs. Applied with a
radius factor of extra room on the dipole this will preserve our
entire symbol bound, through arbitrary order and without requiring
a lower bound on distance.
-/

section Step

variable [Scale]

/-- Regular periodic coefficients. -/
structure Usable (S : Set Spot) (a : Coeff) : Prop where
  first : Looping S a.1
  second : Looping S a.2

theorem Usable.add {S a b} (ha : Usable S a) (hb : Usable S b) : Usable S (a + b) :=
  ⟨ha.first.add hb.first, ha.second.add hb.second⟩

theorem Packed.add [MovingLoop] {C a b w d A}
    (ha : Packed C a w d A) (hb : Packed C b w d A) : Packed C (a + b) w d A :=
  ⟨(ha.mono.add hb.mono).mono (max_le le_rfl le_rfl),
   (ha.dip.add hb.dip).mono (max_le le_rfl le_rfl)⟩

/-- Derivative landing on coefficients. -/
def tweak (v : Link) (a : Coeff) : Coeff :=
  (dirDerivWithin univ v a.1, dirDerivWithin univ v a.2)

theorem Usable.tweak {S a} (h : Usable S a) (hs : IsOpen S) (v) : Usable S (tweak v a) :=
  ⟨h.first.cd hs _, h.second.cd hs _⟩

theorem Packed.tweak [MovingLoop] {C a w d A} (h : Packed C a w d A) {v}
    (hv : v ∈ jointCap C w) : Packed C (tweak v a) w d A :=
  ⟨h.mono.cd hv, h.dip.cd hv⟩

variable [MovingLoop]
open Source

variable {S : Set Spot}

theorem integrand_add (a b w) :
    integrand (a + b) w = integrand a w + integrand b w := by
  simp [integrand, dotProduct_add, add_mul]
  ring

theorem Usable.loop {a} (h : Usable S a) (hs : ClearWater S) :
    Looping S (integrand a) := by
  have hp : Looping S (fun w => LayerPotential.P (rel w)) :=
    ⟨reg_P loop_rel.reg (fun _ hw => hs.rel hw.1),
      fun hm d hd z => congrArg _ (loop_rel.per hm d hd z)⟩
  have hk : Looping S (fun w => colForce (rel w)) :=
    ⟨reg_colForce loop_rel.reg (fun _ hw => hs.rel hw.1),
      fun hm d hd z => congrArg _ (loop_rel.per hm d hd z)⟩
  exact (h.first.mul hp).add (hk.dot h.second)

/-- Derivative landing on kernel. -/
def tax (a : Coeff) (w : Link) (d : AsymptoticVector3) : 𝓡 :=
  a.1 w * (colForce (rel w) ⬝ᵥ d) + LayerPotential.H (rel w) d ⬝ᵥ a.2 w

theorem Usable.cd {a} (h : Usable S a) (hs : ClearWater S) {w : Link} (hw : w.1 ∈ S) (v) :
    HasRegularDerivAlongAt w v (integrand a)
      (integrand (Cavity.tweak v a) w + tax a w (dirDerivWithin univ v rel w)) := by
  have hd := (loop_rel.regAt hs.isOpen hw).cdat v
  exact ((((h.first.regAt hs.isOpen hw).cdat v).mul (cd_P hd (hs.rel hw))).add
    ((cd_colForce hd (hs.rel hw)).dot ((h.second.regAt hs.isOpen hw).cdat v))).of_eq (by
      simp only [integrand, Cavity.tweak, tax]
      ring)

namespace Recursion

-- Components in the moving frame.
def tMove (d w) := move d w ⬝ᵥ tVec w
def aMove (d w) := move d w ⬝ᵥ aVec w
def nMove (d w) := move d w ⬝ᵥ nVec w
def rest (d w) := aMove d w • aVec w + nMove d w • nVec w

/-- Moving monopole not integrated by parts. -/
def turn (d : Spot) (a : Coeff) : Coeff :=
  (fun _ => 0, fun w => a.1 w • rest d w)

/-- To differentiate along the meridian. -/
def slide (d : Spot) (a : Coeff) : Coeff :=
  (fun w => a.1 w * tMove d w,
    fun w => tMove d w • a.2 w - nMove d w • (a.2 w ⨯₃ aVec w))

/-- To differentiate along the azimuth. -/
def tilt (d : Spot) (a : Coeff) : Coeff :=
  (fun _ => 0, fun w => aMove d w • a.2 w - nMove d w • (tVec w ⨯₃ a.2 w))

end Recursion
open Recursion

/-- Trade the normal derivative by harmonicity. -/
theorem tax_split [Params] [Wind] [Room] (a w d) :
    tax a w (move d w) = integrand (turn d a) w +
      tax (slide d a) w (tVec w) + tax (tilt d a) w (aVec w) := by
  have he : move d w = aMove d w • aVec w + tMove d w • tVec w + nMove d w • nVec w :=
    orthogonal_decomp _ (az_dot _) (along_dot ..) (along_dot_az ..)
  rw [he, tax, H_symm]
  simp only [integrand, turn, rest, slide, tilt, tax, zero_mul, zero_add, dotProduct_add,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [H_symm _ _ (tVec w), H_symm _ _ (aVec w)]
  have hm : LayerPotential.H (rel w) (a.2 w) ⬝ᵥ nVec w =
      -(LayerPotential.H (rel w) (aVec w) ⬝ᵥ tVec w ⨯₃ a.2 w)
      - LayerPotential.H (rel w) (tVec w) ⬝ᵥ a.2 w ⨯₃ aVec w := by
    rw [sub_eq_add_neg, ← neg_add, ← add_eq_zero_iff_eq_neg, ← add_assoc]
    exact H_cyclic ..
  rw [hm]
  ring

/-- Multiply coefficients pointwise by scalar weight. -/
def weigh (f : Link → 𝓡) (a : Coeff) : Coeff :=
  (fun w => f w * a.1 w, fun w => f w • a.2 w)

omit [MovingLoop] in
theorem Usable.weigh {a f} (h : Usable S a) (hf : Looping S f) :
    Usable S (weigh f a) := ⟨hf.mul h.first, hf.smul h.second⟩

theorem tax_reverse (a w) (m : Link → 𝓡) (hm : m w ≠ 0) (v : AsymptoticVector3) :
    tax (weigh (fun w => (m w)⁻¹) a) w (-(m w • v)) = -tax a w v := by
  simp only [tax, weigh, dotProduct_neg, dotProduct_smul, smul_eq_mul]
  rw [H_symm, dotProduct_neg, dotProduct_smul, smul_eq_mul, H_symm]
  field_simp
  ring

namespace Recursion

-- Terms to integrate by parts: convert to coordinate derivatives.
def shiftX (d) (a : Coeff) := weigh (fun w => (scaleG w)⁻¹) (slide d a)
def shiftA (d) (a : Coeff) := weigh (fun w => (scaleR w)⁻¹) (tilt d a)

/-- Differentiation recursion on coefficients. -/
def advance (d) (a : Coeff) :=
  tweak (d, 0) a + turn d a + tweak (0, Xdir) (shiftX d a) + tweak (0, Adir) (shiftA d a)

variable [Params] [Wind] [Room]

theorem scaleR_ne (w) : scaleR w ≠ 0 := (Room.r_pos _).ne'

theorem pieces {a : Coeff} (hs : IsOpen S) (ha : Usable S a) (d) :
    Usable S (turn d a) ∧ Usable S (shiftX d a) ∧ Usable S (shiftA d a) := by
  have ht := loop_along hs
  have hn := loop_face hs
  have hm : Looping S (move d) := loop_rel.cd hs _
  have hdt := hm.dot ht
  have hdn := hm.dot hn
  have hda := hm.dot loop_az
  have hu : Usable S (turn d a) :=
    ⟨.const _, ha.first.smul ((hda.smul loop_az).add (hdn.smul hn))⟩
  have hx : Usable S (slide d a) :=
    ⟨ha.first.mul hdt, (hdt.smul ha.second).sub (hdn.smul (ha.second.cross loop_az))⟩
  have hz : Usable S (tilt d a) :=
    ⟨.const _, (hda.smul ha.second).sub (hdn.smul (ht.cross ha.second))⟩
  exact ⟨hu, hx.weigh (loop_g.inv scaleG_ne), hz.weigh (loop_r.inv scaleR_ne)⟩

theorem advance_usable {a : Coeff} (hs : IsOpen S) (ha : Usable S a) (d) :
    Usable S (advance d a) :=
  have ⟨hu, hx, hz⟩ := pieces hs ha d
  (((ha.tweak hs _).add hu).add (hx.tweak hs _)).add (hz.tweak hs _)

omit [Params] [Wind] [Room] in
theorem rel_source (s z v) :
    dirDerivWithin univ (0, v) rel (s, z) = -dirDerivWithin univ v (surface s.1.1) z := by
  have h := (loop_rel (S := univ)).regAt isOpen_univ (w := (s, z)) trivial
  rw [← h.dirDerivWithin_right]
  have hg : Regular (surface s.1.1) := reg_surface (by fun_prop) (by fun_prop)
  exact ((HasRegularDerivAlongAt.const s.2).sub
    ((hg.regAt Filter.univ_mem).cdat v)).eqn.trans (zero_sub _)

/-- Integration-by-parts identity modulo source total derivatives. -/
theorem formula {a} (hs : ClearWater S) (ha : Usable S a) (d) {s} (hm : s ∈ S) (z) :
    dirDerivWithin univ d (fun s => integrand a (s, z)) s +
      dirDerivWithin univ Xdir (fun z => integrand (shiftX d a) (s, z)) z +
      dirDerivWithin univ Adir (fun z => integrand (shiftA d a) (s, z)) z =
        integrand (advance d a) (s, z) := by
  obtain ⟨-, hx, hz⟩ := pieces hs.isOpen ha d
  rw [((ha.loop hs).regAt hs.isOpen (w := (s, z)) hm).dirDerivWithin_left,
    ((hx.loop hs).regAt hs.isOpen (w := (s, z)) hm).dirDerivWithin_right,
    ((hz.loop hs).regAt hs.isOpen (w := (s, z)) hm).dirDerivWithin_right,
    (ha.cd hs hm _).eqn, (hx.cd hs hm _).eqn, (hz.cd hs hm _).eqn,
    rel_source, rel_source, surface_x, surface_angle]
  unfold advance shiftX shiftA
  erw [tax_reverse _ _ _ (scaleG_ne _) (tVec (s, z)),
    tax_reverse _ _ _ (scaleR_ne _) (aVec (s, z)),
    ← move, tax_split, integrand_add, integrand_add, integrand_add]
  abel

theorem layer_dirDerivWithin {a} (hs : ClearWater S) (ha : Usable S a) (d) {s} (hm : s ∈ S) :
    dirDerivWithin univ d (layer a) s = layer (advance d a) s := by
  obtain ⟨-, hx, hz⟩ := pieces hs.isOpen ha d
  have h := IntEq.deriv periods (F := fun s z => integrand a (s, z))
    (ha.loop hs).reg hs.isOpen hm d
  have x := hx.loop hs
  have z := hz.loop hs
  have hh := (h.add (IntEq.of_dirDerivWithin (x.slice hm) (x.per hm) Xdir)).add
    (IntEq.of_dirDerivWithin (z.slice hm) (z.per hm) Adir)
  rw [add_zero, add_zero] at hh
  exact hh.compare (.self _ (((advance_usable hs.isOpen ha d).loop hs).slice hm).ni)
    (formula hs ha d hm)

variable {C : Set Spot} {w : Link} {d : Spot} {A R : ℝ} {a : Coeff}

/-- Symbol class stable provided the transverse target scale is cheap
at the source (or the coefficients vanish to all orders there). -/
theorem advance_pack (h : Focus C w.1 R) (hd : d ∈ C)
    (ha : Packed C a w 1 A) (hs : R ≤ ‖scaleR w‖ ∨ A = 0) (ha0 : 0 ≤ A) :
    Packed C (advance d a) w 1 A := by
  have hr : 0 < ‖scaleR w‖ := r_norm_pos _
  have hg : 0 < ‖scaleG w‖ := norm_pos_iff.mpr (scaleG_ne w)
  let U := max ‖scaleR w‖ R
  have hu : ‖scaleR w‖ ≤ U := le_max_left ..
  have hru : R ≤ U := le_max_right ..
  have hu' : A * U ≤ A * ‖scaleR w‖ := by
    rcases hs with hs | hs
    · rw [show U = _ from max_eq_left hs]
    · simp [hs]
  have ham : JetBound (jointCap C w) (aMove d) w U :=
    h.move_dot hd hu hru h.angle ((JetBound.const 0).mono (by simp))
  have hnm : JetBound (jointCap C w) (nMove d) w U := h.move_dot hd hu hru h.face h.face_axial
  have htm : JetBound (jointCap C w) (tMove d) w (1 * 1) := (h.move_jet hd).dot h.along
  have hn1 : JetBound (jointCap C w) (nMove d) w (1 * 1) := (h.move_jet hd).dot h.face

  have hturn : Packed C (turn d a) w 1 A :=
    ⟨(JetBound.const (0 : 𝓡)).mono (by simpa using ha.mono.nonneg),
     (ha.mono.smul ((ham.smul h.angle).add (hnm.smul h.face))).mono
      (by trop [hr, ha0, hu, hu'])⟩
  have hz : Packed C (shiftA d a) w 1 A := by
    have hi := h.scale_r.inv (scaleR_ne w) le_rfl
    have hdip := hi.smul ((ham.smul ha.dip).sub (hnm.smul (h.along.cross ha.dip)))
    exact ⟨(hi.mul (.const 0)).mono (by simpa using ha.mono.nonneg),
      hdip.mono (by trop [hr, ha0, hu, hu'])⟩
  have hx : Packed C (tweak (0, Xdir) (shiftX d a)) w 1 A := by
    have hi := h.scale_g.inv (scaleG_ne w) le_rfl
    have hmono := hi.mul (ha.mono.mul htm)
    have hdip := hi.smul ((htm.smul ha.dip).sub (hn1.smul (ha.dip.cross h.angle)))
    have hv : (scaleG w)⁻¹ • ((0, Xdir) : Link) ∈ jointCap C w := by
      simp [jointCap, h.zero, Xdir, sourceCap, scaleG]
    have hc := inv_ne_zero (scaleG_ne w)
    exact ⟨(hmono.dirDerivWithin_of_smul_mem hc hv).mono (by trop [hg, hr, ha0]),
      (hdip.dirDerivWithin_of_smul_mem hc hv).mono (by trop [hg, hr, ha0])⟩
  exact (((ha.tweak ⟨hd, sourceCap_zero _⟩).add hturn).add hx).add
    (hz.tweak ⟨h.zero, by simp [sourceCap, Adir]⟩)

end Recursion

theorem Usable.layer_reg {a} (ha : Usable S a) (hs : ClearWater S) : RegularOn (layer a) S :=
  box_reg (F := fun s z => integrand a (s, z)) (ha.loop hs).reg hs.isOpen

variable [Params] [Wind] [Room]
open Topology

/-- Close the recursion; once all derivatives moved, use Toll. -/
theorem jet_near {s C R} (hs : ClearWater S) (hm : s ∈ S)
    (h : Focus C s R) {a} (ha : Usable S a) {m : Coord → ℝ} {A}
    (hb : ∀ z, Packed C a (s, z) 1 (m z))
    (hu : ∀ z, R ≤ ‖scaleR (s, z)‖ ∨ m z = 0)
    (h0 : ∀ z, 0 ≤ m z) (hmA : ∀ z, m z ≤ A) : JetBound C (layer a) s A where
  reg := (ha.layer_reg hs).regAt (hs.isOpen.mem_nhds hm)
  bound vs hvs := by
    induction vs using List.reverseRecOn generalizing a with
    | nil =>
        have hl := ha.loop hs
        change ‖tor periods (fun z => integrand a (s, z))‖ ≤ A
        refine Toll.kernel_estimate (s := s) (hl.slice hm).ni (hl.per hm)
          (fun _ => hs.rel hm) ((h0 0).trans (hmA 0)) fun z => ?_
        have hp := hb z
        have hr := norm_pos_iff.mpr (Recursion.scaleR_ne (s, z))
        unfold integrand
        dsimp only
        apply (IsUltrametricDist.norm_add_le_max ..).trans
        refine max_le_max ?_ ((norm_dotProduct_le ..).trans ?_)
        · rw [norm_mul, LayerPotential.norm_P]
          trop [hp.mono.norm, hr, h0 z, hmA z]
        · rw [norm_colForce]
          trop [hp.dip.norm, hr, h0 z, hmA z]
    | append_singleton vs d ih =>
        have hd : d ∈ C := hvs d (by simp)
        have he : cds univ [d] (layer a) =ᶠ[𝓝 s] layer (advance d a) :=
          Filter.eventually_of_mem (hs.isOpen.mem_nhds hm) fun _ hs' =>
            layer_dirDerivWithin hs ha d hs'
        rw [cds_append, cds_congr_nhds he]
        exact ih (advance_usable hs.isOpen ha d)
          (fun z => advance_pack h hd (hb z) (hu z) (h0 z)) fun v hv => hvs v (by simp [hv])

section Far

/-- For tame terms: differentiate under integral sign. -/
theorem jet_direct {s} {F : Spot → Coord → 𝓡} {C A}
    (hf : RegularOn (fun p : Link => F p.1 p.2) (S ×ˢ univ))
    (hs : IsOpen S) (hm : s ∈ S) (hA : 0 ≤ A)
    (hj : ∀ z, JetBound C (fun s => F s z) s (A / ‖scaleR (s, z)‖ ^ 2)) :
    JetBound C (fun s => tor periods (F s)) s A where
  reg := (box_reg hf hs).regAt (hs.mem_nhds hm)
  bound vs hvs := by
    unfold tor
    rw [box_cds hf hs hm]
    refine Toll.plain_estimate (t := s.1.1) ?_ hA ?_
    · exact (hf.sliceCds_left_prod hs vs).ni.comp
        ((NearlyInternalOn.const s).prod .id) (fun _ _ => ⟨hm, trivial⟩)
    · exact fun z => (hj z).bound vs hvs

variable {s : Spot} {C : Set Spot} {R A : ℝ}

theorem rangeFee_le (w : Link) (hd : 1 ≤ ‖rel w‖) :
    rangeFee w.1 ≤ ‖rel w‖ := by
  unfold rangeFee rel at *
  trop [surface_bound w.1.1.1 w.2, hd]

theorem integrand_far {w a} (h : Focus C w.1 R) (hd : 1 ≤ ‖rel w‖)
    (hA : 0 ≤ A) (hp : Packed C a w (rangeFee w.1) A) :
    JetBound (jointCap C w) (integrand a) w (A / ‖scaleR w‖ ^ 2) := by
  have hn : rel w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hd)
  have hl := rangeFee_le w hd
  exact ((hp.mono.mul (jet_P h.rel hn hl)).add ((jetNorm_colForce h.rel hn hl).dot hp.dip)).mono (by
    have he : 0 ≤ rangeFee w.1 := zero_le_one.trans (le_max_left ..)
    trop [hn, hA, hl, r_norm_pos (loc w), Room.r_upper (loc w), he])

/-- Smooth cutoff. It catches all genuinely nearby interactions;
where it is supported, transverse target motion is cheap. The
mask is also wholly off when the target escapes to infinity. -/
structure Mask (S : Set Spot) (s : Spot) (C : Set Spot) (R : ℝ)
    (f : Link → 𝓡) : Prop where
  loop : Looping S f
  bound (z) : JetBound (jointCap C (s, z)) f (s, z) 1
  on (z) : ‖rel (s, z)‖ < 1 → f =ᶠ[𝓝 (s, z)] fun _ => 1
  safe (z) : (R ≤ ‖scaleR (s, z)‖ ∧ rangeFee s = 1) ∨
    JetBound (jointCap C (s, z)) f (s, z) 0

/-- Partition layer with mask; recursive on-mask, direct off-mask. -/
theorem jet_masked (hs : ClearWater S) (hm : s ∈ S)
    (h : Focus C s R) {a} (ha : Usable S a) {f} (hf : Mask S s C R f)
    (hp : ∀ z, Packed C a (s, z) (rangeFee s) A) :
    JetBound C (layer a) s A := by
  have hA : 0 ≤ A := by
    have hd : 0 < rangeFee s := zero_lt_one.trans_le (le_max_left ..)
    apply nonneg_of_mul_nonneg_left _ hd
    simpa using (le_div_iff₀ (pow_pos (r_norm_pos _) 2)).mp (hp 0).mono.nonneg
  have hn : JetBound C (layer (weigh f a)) s A := by
    have aux (z) : ∃ B ≤ A, 0 ≤ B ∧ Packed C (weigh f a) (s, z) 1 B ∧
        (R ≤ ‖scaleR (s, z)‖ ∨ B = 0) := by
      rcases hf.safe z with ⟨h1, h2⟩ | h0
      · exact ⟨A, le_rfl, hA, ⟨((hf.bound z).mul (hp z).mono).mono (by rw [h2, one_mul]),
          ((hf.bound z).smul (hp z).dip).mono (by rw [h2, one_mul])⟩, .inl h1⟩
      · exact ⟨0, hA, le_rfl, ⟨(h0.mul (hp z).mono).mono (by simp),
          (h0.smul (hp z).dip).mono (by simp)⟩, .inr rfl⟩
    choose m hmA h0 hb hu using aux
    exact jet_near hs hm h (ha.weigh hf.loop) hb hu h0 hmA

  let v (w) := (1 - f w) * integrand a w
  have hv : Looping S v := ((Looping.const _).sub hf.loop).mul (ha.loop hs)
  have hfar : JetBound C (fun s => tor periods (fun z => v (s, z))) s A := by
    refine jet_direct (F := fun s z => v (s, z)) hv.reg hs.isOpen hm hA (fun z => ?_)
    suffices hjet : JetBound (jointCap C (s, z)) v (s, z) (A / ‖scaleR (s, z)‖ ^ 2) from
      hjet.left fun _ hd => ⟨hd, sourceCap_zero _⟩
    rcases lt_or_ge ‖rel (s, z)‖ 1 with hd | hd
    · refine ((JetBound.const (0 : 𝓡)).mono (by rw [norm_zero]; positivity)).congr ?_
      filter_upwards [hf.on z hd] with w he
      simp [v, he]
    · exact (((JetBound.const _).sub (hf.bound z)).mul (integrand_far h hd hA (hp z))).mono (by simp)
  refine ((hn.add hfar).mono (max_le le_rfl le_rfl)).congr ?_
  filter_upwards [hs.isOpen.mem_nhds hm] with t ht
  have hw := (ha.weigh hf.loop).loop hs
  exact (IntEq.self periods ((ha.loop hs).slice ht).ni).compare
    ((IntEq.self periods (hw.slice ht).ni).add (IntEq.self periods (hv.slice ht).ni)) (by
      intro z
      simp only [v, integrand, weigh, dotProduct_smul, smul_eq_mul]
      ring)

end Far

end Step

/-!
## Reaching local scale for the layer estimate

The source cutoff to cover interactions at distance of norm
less than one. Combines the recursion with the value estimate.
In the neck we seek a local transverse radius as large as the
radius of the detecting pass. Where sources have smaller natural
radius they are definitely far. We make this dichotomy usable
with a simple smooth partition by the ratio of radii.
-/

open Source Filter Topology
variable [Scale] [MovingLoop]

variable [Params] [Wind] [Room]

/-- Nearby neck sources have comparable radii by same-pass geometry. -/
private theorem detect {s z z'} (ht : ChargingGeometry.join ≤ s.1.1)
    (h : ‖rel (s, z)‖ < 1) (h' : ‖rel (s, z')‖ < 1) :
    scaleR (s, z') < 2 * scaleR (s, z) := by
  let t := s.1.1
  have hc : ‖surface t z - surface t z'‖ < 1 := by
    change ‖s.2 - surface t z‖ < 1 at h
    change ‖s.2 - surface t z'‖ < 1 at h'
    rw [← sub_sub_sub_cancel_left (surface t z') (surface t z) s.2]
    trop [h, h']
  have hc' := (meridian_le_rev (Room.r_pos (t, z.1)).le (Room.r_pos (t, z'.1)).le
    z.2 z'.2).trans_lt hc
  obtain ⟨x', hd, he⟩ := same_pass ht hc'
  have hm := MovingLoop.norm_r_sub_lt (p := (t, z.1)) (q := (t, x')) (by simp)
    (by rw [norm_sub_rev]; exact hd)
  have : r (t, x') - r (t, z.1) < r (t, z.1) :=
    lt_of_not_ge (fun h => hm.not_ge (norm_mono (Room.r_pos _).le h))
  change r (t, z'.1) < _
  rw [show r (t, z'.1) = r (t, x') from congrArg Prod.fst he, two_mul]
  exact sub_lt_iff_lt_add.mp this

variable {s : Spot} {C : Set Spot} {R : ℝ} {S : Set Spot}

private theorem mask_exists (h : Focus C s R) : ∃ f, Mask S s C R f := by
  by_cases hs : ‖s.2‖ ≤ 1
  swap
  · exact ⟨fun _ => 0, .const _, fun _ => (JetBound.const _).mono (by simp), fun z hd => by
      unfold rel at hd
      exfalso
      trop [hs, hd, surface_bound s.1.1 z], fun _ => Or.inr ((JetBound.const _).mono (by simp))⟩

  have he : rangeFee s = 1 := max_eq_left hs
  rcases h.small with hr | ⟨ht, z', hc, hr⟩
  · exact ⟨fun _ => 1, .const _, fun _ => (JetBound.const _).mono (by simp), fun _ _ => .rfl,
      fun _ => Or.inl ⟨hr _, he⟩⟩
  let m := scaleR (s, z')
  let f (w : Link) := 3 - m * (scaleR w)⁻¹
  have lf {S} : Looping S f :=
    .sub (.const _) ((Looping.const m).mul (loop_r.inv Recursion.scaleR_ne))
  have cf (z) : ContinuousAt f (s, z) :=
    (lf.regAt isOpen_univ trivial).diff.continuousAt
  let χ (w : Link) := cstep (f w)
  have bad (z) (hz : ‖scaleR (s, z)‖ < ‖m‖) :
      JetBound (jointCap C (s, z)) χ (s, z) 0 := by
    have hh : f (s, z) < 0 := by
      apply sub_neg.mpr
      rw [← div_eq_mul_inv]
      apply (lt_div_iff₀ (Room.r_pos _)).mpr
      by_contra! hh
      have hn := norm_mono (show 0 < m from Room.r_pos _).le hh
      trop [hz, hn]
    refine ((JetBound.const (0 : 𝓡)).mono (by simp)).congr ?_
    filter_upwards [(cf z).eventually (gt_mem_nhds hh)] with w hw
    exact cstep_zero_of_nonpos (le_of_lt hw)
  refine ⟨χ, ⟨lf.reg.cstep, fun hs d hd z => congrArg cstep (lf.per hs d hd z)⟩, ?_, ?_, ?_⟩
  · intro z
    rcases lt_or_ge ‖scaleR (s, z)‖ ‖m‖ with hh | hh
    · exact (bad z hh).mono zero_le_one
    · have h' : Focus C (s, z).1 R := h
      have hj := (JetBound.const (3 : 𝓡)).sub
        ((JetBound.const m).mul (h'.scale_r.inv (Recursion.scaleR_ne _) le_rfl))
      exact (cjet_cstep _).comp_ball (hj.mono (by trop [hh]))
  · intro z hd
    have hh : 1 < f (s, z) := by
      apply (lt_sub_comm).mpr
      rw [← div_eq_mul_inv, show (3 : 𝓡) - 1 = 2 by norm_num]
      exact (div_lt_iff₀ (Room.r_pos _)).mpr (detect ht hd hc)
    filter_upwards [(cf z).eventually (lt_mem_nhds hh)] with w hw
    exact cstep_one_of_one_le (le_of_lt hw)
  · intro z
    rcases lt_or_ge ‖scaleR (s, z)‖ ‖m‖ with hh | hh
    · exact Or.inr (bad z hh)
    · exact Or.inl ⟨hr.trans hh, he⟩

/-- Uniform layer estimate including all derivatives. -/
public theorem layer_estimate {a : Coeff} {A} (hs : ClearWater S) (hm : s ∈ S)
    (h : Focus C s R) (ha : Looping S a.1) (hb : Looping S a.2)
    (hp : ∀ z, Packed C a (s, z) (rangeFee s) A) : JetBound C (layer a) s A := by
  obtain ⟨f, hf⟩ := mask_exists h
  exact jet_masked hs hm h ⟨ha, hb⟩ hf hp

end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
