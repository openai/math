module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cc.Stress
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# A successful stencil

We use `Cc.Stress` for Lorenz preservation, crossing reciprocity and a
nonvanishing forward-scattering limit at Minkowski, with its intertwining
calculus to move the whole crossing argument into a frame on a general
background. We then transfer a fixed shape by a boost and change of scale.

* `Witness k`: Minkowski crossing with nonzero amplitude.
* `WitnessFrame.law`: transport such a witness to an actual stencil realization,
  given the Gram and covector relations for a scaled frame. The `Cc`
  intertwining calculation gives equality up to one common factor for
  all four cubic-symbol readouts; reciprocity follows. Gauge independence
  uses the freedom to pair at any input, as in `Core.crossed_descend`.
* `Boost`: `flat` is the central stencil in Minkowski. `L` absorbs tilt
  by a scaled boost; `success` reduces to witnessing at `flat`.
* `successful_stencil`: choose exactly such a flat stencil using
  `Rays.forward_nonzero` as in `Rays.write_choice`: the rays are
  generated from a planar direction and its reflection.
* `Bsource_dot`: the quadratic interaction needed at opposite frequencies
  in the adjoint equation.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Finset Matrix SmoothBranching.Cc Stabilization.Branching.Cc SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Branching.EAlg.Reduced Stabilization.Branching.Stab.Laser
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ

variable {u : G} {ξ k : Fin 4 → X} {b : ℝ} {F : Mat 4 4}

structure Witness (k : Fin 4 → X) : Prop extends Crossing k where
  nonzero : ∃ (j : Fin 4) (A : Fin 4 → Z), OneWay mink k A ∧ crossed k j A ≠ 0

structure WitnessFrame (u : G) (ξ k : Fin 4 → X) (b : ℝ) (F : Mat 4 4) : Prop where
  good : Good u
  pos : 0 < b
  gram : pull (mat (body u)) F = b ^ 2 • eta 4
  cov (i) : k i = FrameUse.H F (ξ i)
  witness : Witness k

namespace WitnessFrame

variable (h : WitnessFrame u ξ k b F)
include h

/-- Supply dummy extra data to the frame API; `wave_sC` and
`intertwines` do not require an actual pattern. -/
theorem frame : FrameUse ⟨0,0⟩ u b F 0 0 :=
  ⟨h.good, h.pos, h.gram, fun _ => by simp, fun _ _ => ⟨0, by simp⟩⟩

local notation "W" => FrameUse.wave u b F
local notation "T" => FrameUse.M u b F
local notation "s" => FrameUse.ratio u b

theorem surj : Function.Surjective T := by
  have hd : det W ≠ 0 := by
    rw [FrameUse.wave, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, det_smul, det_mul]
    exact mul_ne_zero (inv_ne_zero (lift_det mink_good)) (mul_ne_zero
      (pow_ne_zero _ (inv_ne_zero h.frame.sq_ne))
      (mul_ne_zero (pullMat_det h.frame.det) (lift_det h.good)))
  intro x
  refine ⟨cmul W⁻¹ x, ?_⟩
  change cmul W _ = _
  rw [← cmul_mul, mul_inv_mat hd, cmul_one]

theorem lor_iff (i x) : lorOK mink (k i) (T x) ↔ lorOK u (ξ i) x := by
  rw [h.cov]
  change lorOK _ (Fᵀ *ᵥ ξ i) (cmul W x) ↔ _
  rw [lorOK_parts_iff, lorOK_parts_iff, reVec_cmul, imVec_cmul,
    h.frame.wave_sC, h.frame.wave_sC]
  have hi (v) : Fᵀ *ᵥ v = 0 ↔ v = 0 :=
    (mulVec_injective_iff_det_ne.mpr h.frame.detT).eq_iff' (mulVec_zero _)
  rw [hi, hi]

omit h in
theorem tt_dot (u v w) :
    v ⬝ᵥ tt u *ᵥ w =
      (dvol (body u))⁻¹ * ((lift u *ᵥ v) ⬝ᵥ dewitt (body u) *ᵥ lift u *ᵥ w) := by
  rw [tt, smul_mulVec, dotProduct_smul, mv_dot,
    ← mulVec_mulVec, ← mulVec_mulVec, smul_eq_mul]

theorem wave_tt (x y) :
    (W *ᵥ x) ⬝ᵥ tt mink *ᵥ W *ᵥ y = x ⬝ᵥ tt u *ᵥ y := by
  let L := b⁻¹ • F
  have hd : L.det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.pos.ne')) h.frame.det
  have hl (v) : pullMat L *ᵥ v = (b^2)⁻¹ • (pullMat F *ᵥ v) := by
    apply mat_injective
    rw [map_smul, mat_pullMat, mat_pullMat, transpose_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← pow_two, inv_pow]
  have hg : body mink = pullMat L *ᵥ body u := by
    apply mat_injective
    rw [mink_mat, hl, map_smul, mat_pullMat, ← pull, h.gram,
      inv_smul_smul₀ h.frame.sq_ne]
  rw [tt_dot, tt_dot, FrameUse.wave_lift, FrameUse.wave_lift,
    ← hl, ← hl, hg, dvol_pullMat, dewitt_pullMat hd, dotProduct_comm,
    weigh_dot_pullMat hd, _root_.mul_inv_rev, _root_.mul_assoc, inv_mul_cancel_left₀ (abs_ne_zero.mpr hd),
    dotProduct_comm]

theorem pairing (x y) : pair (T x) (T y) = ttPair u x y := by
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero)
  change pairTT mink (cmul W x) (cmul W y) = pairTT u x y
  apply Complex.ext
  · simp only [pairTT_re, reVec_cmul, imVec_cmul, h.wave_tt]
  · simp only [pairTT_im, reVec_cmul, imVec_cmul, h.wave_tt]

theorem null_psym (i) : bil (psym u) (ξ i) (ξ i) = 0 := by
  have ht := h.witness.null i
  rw [h.cov, h.frame.scales.bil_eq] at ht
  exact (mul_eq_zero.mp ht).resolve_left h.frame.ratio_ne

theorem pair_psym {i j} (hij : i ≠ j) :
    bil (psym u) (ξ i) (ξ j) ≠ 0 := by
  have ht := h.witness.pair hij
  rw [h.cov, h.cov, h.frame.scales.bil_eq] at ht
  exact right_ne_zero_of_mul ht

theorem pair_nonchar (ε) {S : Finset (Fin 4)} (hs : S.card = 2) :
    charDen (psym u) (twist ε ξ) S ≠ 0 := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hs
  have hz (i) : bil (psym u) (twist ε ξ i) (twist ε ξ i) = 0 := by
    unfold twist; split
    · exact h.null_psym i
    · rw [bil_neg_neg]; exact h.null_psym i
  rw [charDen, freq, sum_pair hij, bil_add_self (psym_sym _),
    hz, hz, zero_add, add_zero]
  refine mul_ne_zero two_ne_zero ?_
  unfold twist
  split <;> split <;> simpa only [bil_neg_left, bil_neg_right, neg_ne_zero]
    using h.pair_psym hij

theorem freq_unique (ε) {S : Finset (Fin 4)} (hs : S.Nonempty)
    (hz : freq (twist ε ξ) S = 0) :
    S = univ ∧ ∀ i, ε i = ε 0 := by
  let c (i) : ℝ := if i ∈ S then (if ε i then 1 else -1) else 0
  have ha : (∑ i, c i • ξ i) = 0 := by
    rw [← hz, freq, ← sum_subset (subset_univ S) (f := fun i => c i • ξ i)
      (fun i _ hi => by simp [c, hi])]
    exact sum_congr rfl fun i hi => by cases e : ε i <;> simp [twist, c, hi, e]
  have hc := h.witness.unique c (by
    simp only [h.cov, ← map_smul, ← map_sum, ha, map_zero])
  obtain ⟨j,hj⟩ := hs
  have hmem (i) : i ∈ S := by
    by_contra hi
    have he := hc i j
    cases e : ε j <;> norm_num [c, hi, hj, e] at he
  refine ⟨eq_univ_of_forall hmem, fun i => ?_⟩
  have he := hc i 0
  cases e : ε i <;> cases f : ε 0
  · rfl
  · norm_num [c, hmem, e, f] at he
  · norm_num [c, hmem, e, f] at he
  · rfl

variable {A : Fin 4 → Z}

theorem flatWay (hl : OneWay u ξ A) :
    ∀ i, Cc.Lorenz mink (k i) (T (A i)) :=
  fun i => (h.lor_iff i _).mpr (hl i)

variable [ReducedAPI] [GeometryAPI]

theorem transform (A i) :
    out k (univ \ {i}) (fun j => T (A j)) = (s : ℂ) • T (M u ξ A i) := by
  have hr := (h.frame.scales.resonance h.cov).mp h.witness.toCrossing.reson
  have hi := h.frame.intertwines pure_core.natural (fun _ => pure_core.shape)
    T (fun v => cmul_cc _ v)
  rw [out, hi.ordinary h.cov hr (Core.comp_size i), sdiff_singleton_eq_erase,
    Complex.coe_smul]
  rfl

theorem lorenz (hl : OneWay u ξ A) : OneWay u ξ (M u ξ A) := by
  intro i
  apply (h.lor_iff i _).mp
  have hx := pure_core.comp_lorenz h.witness.toCrossing (h.flatWay hl) i
  have hy := lor_smul hx (s : ℂ)⁻¹
  rw [h.transform, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr h.frame.ratio_ne)] at hy
  exact hy

theorem crossed_eq (A i) :
    crossed k i (fun j => T (A j)) = (s : ℂ) * ttPair u (A i) (M u ξ A i) := by
  rw [crossed, h.transform, pair_smul, h.pairing]

theorem reciprocity (hl : OneWay u ξ A) (i) :
    ttPair u (A i) (M u ξ A i) = m u ξ A := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.frame.ratio_ne)
  rw [m, ← h.crossed_eq, ← h.crossed_eq]
  exact pure_core.reciprocity h.witness.toCrossing (h.flatWay hl) ..

theorem gauge {A A'} (hl : OneWay u ξ A) (hl' : OneWay u ξ A')
    (he : ∀ i, ∃ v, A' i = A i + cmul (sJ u (ξ i)) v) :
    m u ξ A' = m u ξ A := by
  symm
  refine Cc.descend _ (fun i => lorOK u (ξ i))
    (fun i x y => ∃ v, y = x + cmul (sJ u (ξ i)) v)
    (fun B hb i x hx hv => ?_) hl hl' he
  have hu : OneWay u ξ (Function.update B i x) := by
    intro j
    by_cases hij : j = i
    · subst j; rwa [Function.update_self]
    · rw [Function.update_of_ne hij]; exact hb j
  have hi : M u ξ (Function.update B i x) i = M u ξ B i :=
    (triple_slot u ξ i).update_of_notMem (by simp) _ _
  obtain ⟨v,hv⟩ := hv
  rw [← h.reciprocity hb i, ← h.reciprocity hu i, hi, Function.update_self, hv]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from two_ne_zero)
  change pairTT u (B i) _ = pairTT u _ _
  rw [pairTT_add_left, pairTT_gauge h.good (h.lorenz hb i), add_zero]

theorem onto (z : ℂ) : ∃ A, OneWay u ξ A ∧ m u ξ A = z := by
  obtain ⟨j,B,hb,hz⟩ := h.witness.nonzero
  choose A hA using (fun i => h.surj (B i))
  have he : (fun i => T (A i)) = B := funext hA
  have ha : OneWay u ξ A := fun i => (h.lor_iff i _).mp (by rw [hA]; exact hb i)
  rw [← he, h.crossed_eq, h.reciprocity ha] at hz
  let c (i : Fin 4) := if i = 0 then z / m u ξ A else 1
  refine ⟨fun i => c i • A i, fun i => (ha i).smul _, ?_⟩
  have hc : (∏ i, c i) = z / m u ξ A := by simp [c]
  rw [m_smul, hc, div_mul_cancel₀ _ (right_ne_zero_of_mul hz)]

theorem law : Law u ξ where
  good := h.good
  ne i hi := h.witness.ne i (by rw [h.cov, hi, map_zero])
  null i := by
    have hx := h.witness.null i
    rw [h.cov, h.frame.covectors] at hx
    exact (mul_eq_zero.mp hx).resolve_left h.frame.sq_ne
  pair := h.pair_psym
  pair_nonchar := h.pair_nonchar
  freq_ne ε _ hs hn hz := hn (h.freq_unique ε hs hz)
  lorenz := h.lorenz
  reciprocity := h.reciprocity
  gauge := h.gauge
  onto := h.onto

end WitnessFrame

namespace Boost

/-- Boost with signs on transverse axes. Matrix scaled to clear
denominators. -/
def L (x y r z : ℝ) : Mat 4 4 :=
  !![1, 0, 0, z;
    0, -(r*x), 0, 0;
    0, 0, -(r*y), 0;
    z, 0, 0, 1]

variable {x y r z : ℝ}

theorem transpose_L : (L x y r z)ᵀ = L x y r z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem action (v : X) :
    L x y r z *ᵥ v =
      ![v 0 + z*v 3, -(r*x*v 1), -(r*y*v 2), z*v 0 + v 3] := by
  funext i
  fin_cases i <;> simp [L, mulVec, dotProduct, Fin.sum_univ_four]

theorem gram (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1-r^2) :
    pull (eta 4) (L x y r z) = r^2 • eta 4 := by
  refine bil_ext fun v w => ?_
  rw [bil_pull, smul_bil, Rays.bil_four, Rays.bil_four, action, action]
  simp
  linear_combination (v 0*w 0-v 3*w 3)*hz +
    (r^2*v 1*w 1)*hx + (r^2*v 2*w 2)*hy

def flat (s : Stencil) (x y : ℝ) (i : Fin 4) :=
  Stencil.sign i • ![1, x*s.corner i 0, y*s.corner i 1, (0 : ℝ)]

theorem cov (s : Stencil) (hz : z = √(1-r^2)) (hs : z^2 = 1-r^2) (i) :
    (L x y r z)ᵀ *ᵥ tx 1 (-s.dir r i) =
      r^2 • ![1, x*s.corner i 0, y*s.corner i 1, (0 : ℝ)] := by
  have e : tx 1 (-s.dir r i) =
      ![1, -(r*s.corner i 0), -(r*s.corner i 1), -z] := by
    rw [hz]
    funext j
    fin_cases j <;> rfl
  rw [transpose_L, action, e]
  funext j
  fin_cases j <;> simp
  · linear_combination -hs
  · ring
  · ring

theorem success [ReducedAPI] [GeometryAPI] (s : Stencil)
    (hw : Witness (flat s x y)) (hx : x^2 = 1) (hy : y^2 = 1) :
    Success s := by
  intro u ξ hu hs
  have ht := hs.smul (inv_pos.mpr (Real.exp_pos (2*size u)))
  rw [decode, inv_smul_smul₀ (Real.exp_pos _).ne'] at ht
  obtain ⟨F,r,c,⟨hr,hr'⟩,hc,hF,hξ⟩ := ht
  let z := √(1-r^2)
  have hz : z^2 = 1-r^2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hr.le hr'))
  let d := (c*r^2)⁻¹
  have hn := mul_ne_zero hc (pow_ne_zero 2 hr.ne')
  have hb : 0 < |d| * r := mul_pos (abs_pos.mpr (inv_ne_zero hn)) hr
  suffices WitnessFrame u ξ (flat s x y) (|d| * r) (d • (F * L x y r z)) from this.law
  refine ⟨hu,hb,?_,fun i => ?_,hw⟩
  · rw [pull_smul, pull_mul, hF, gram hx hy hz, smul_smul, mul_pow, sq_abs]
  · symm
    change (d • (F * L x y r z))ᵀ *ᵥ ξ i = _
    rw [transpose_smul, transpose_mul, smul_mulVec,
      ← mulVec_mulVec, hξ, mulVec_smul, cov s rfl hz, smul_smul (Stencil.sign i * c),
      _root_.mul_assoc, ← smul_smul, smul_comm d,
      inv_smul_smul₀ hn]
    rfl

theorem sign_choice (v : ℝ) : ∃ x : ℝ, x^2 = 1 ∧ x*|v| = v := by
  rcases le_total 0 v with h|h
  · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
  · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_mul_neg, one_mul]⟩

theorem of_write {p : V 2} (hv : Rays.Valid p (Rays.reflect 1 p)) :
    ∃ (s : Stencil) (x y : ℝ), x^2 = 1 ∧ y^2 = 1 ∧
      flat s x y = (Rays.write p (Rays.reflect 1 p)).four := by
  have hd := hv.ne
  simp [Rays.det, Rays.reflect] at hd
  have ha : p 0 ≠ 0 := by intro h; simp [h] at hd
  have hb : p 1 ≠ 0 := by intro h; simp [h] at hd
  let s : Stencil := ⟨|p 0|, |p 1|, abs_pos.mpr ha, abs_pos.mpr hb,
    by rw [sq_abs, sq_abs]; exact hv.unitL⟩
  obtain ⟨x,hx,hxp⟩ := sign_choice (p 0)
  obtain ⟨y,hy,hyp⟩ := sign_choice (p 1)
  refine ⟨s,x,y,hx,hy,?_⟩
  change x * s.a = _ at hxp
  change y * s.b = _ at hyp
  funext i
  change _ = Hb.sign i • Rays.inp 1 p (Rays.reflect 1 p) i
  have he : Hb.sign i = Stencil.sign i := by fin_cases i <;> rfl
  rw [flat, he, Rays.inp, show Rays.speed 1 i = 1 by fin_cases i <;> rfl, Rays.ray_one]
  fin_cases i <;> simp [Stencil.corner, Rays.dir, Rays.reflect, hxp, hyp]

end Boost

public theorem successful_stencil [ReducedAPI] [GeometryAPI] :
    ∃ s : Stencil, Success s := by
  obtain ⟨_,p,hp,hp',hq,hv⟩ := Rays.exists_dirs 1
  obtain ⟨n,hn⟩ := Rays.forward_nonzero pure_core hp hp' hq hv
  let P := Rays.write (p n) (Rays.reflect 1 (p n))
  have hg := Rays.write_good (hv n)
  have hw : Witness P.four := ⟨hg.write, 3, P.unit, hg.unit_lor, hn⟩
  obtain ⟨s,x,y,hx,hy,e⟩ := Boost.of_write (hv n)
  exact ⟨s, Boost.success s (by rw [e]; exact hw) hx hy⟩

/-!
## Opposite-frequency quadratic interaction

This is the collinear calculation near the end of `Cc.Stress`, here needed at
a general background rather than Minkowski. The input frequencies are ζ and
-ζ and the jet factors use i; plus we take the **source**, hence obtain the
positively signed pairing with `emit`.
-/

theorem Bsource_transpose (u ζ A z y) :
    Bsource u ζ A z ⬝ᵥ y = z ⬝ᵥ binary (tab u) ζ (-ζ) A y := by
  have e : y = ∑ j, y j • Pi.single j (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, dotProduct_sum, map_sum, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dotProduct_smul, dotProduct_single, mul_one, map_smul, dotProduct_smul]
  rfl

public theorem Bsource_dot [ReducedAPI] {ζ A w y} (h : Good u)
    (hn : quadChar (body u) ζ = 0) (ha : lorOK u ζ A) (hy : lorOK u ζ y) :
    Bsource u ζ A w ⬝ᵥ y = ttPair u A y * (w ⬝ᵥ cVec (emit u ζ)) := by
  rw [Bsource_transpose, binary_opposite h hn ha hy, dotProduct_smul]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Cross
