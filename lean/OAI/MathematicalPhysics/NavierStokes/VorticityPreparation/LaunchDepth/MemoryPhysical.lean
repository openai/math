module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Normal
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.FoldEstimatesAndAlignment

/-! # Axis matrices on space and on plots

Synthetic formulas for a Jacobian and its inverse (`A`, `B`), at a visit
(with admissible depth and nearly internal angle record).
Unit-scale frame bounds from `Normal` apply at absolute angles (any label longitude).
When we account also for column scales and angle variation with longitude,
at depth a and base dilation of sharp norm one, we can use norm-loss
`L = ‖m^a‖` for both the matrix and the inverse. They're analytic on scale
`L⁻¹`. And we know the dilation on horizontal vectors. See `AxisOK`,
`axis_ok`.

At physical visits, inner strip: `A` is the Jacobian of the nominal
placement, by explicit computation (`jac_eq`). -/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField Asymptotic.Wind
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

variable {M : Memory}
variable {I : Type} {I₀ : ℕ → Type} [Model I I₀] {S : Set I}

namespace Visit

open Memory

theorem ni_atZ {v : Visit} (hn : NearlyInternal v.angle) {s : Single} (fit : s.fits v.depth) (p : 𝓡) :
    NearlyInternal (v.atZ s p).angle :=
  hn.add (Lens.ni_gridPhase (.const _) (fun _ _ => fit) (.const _) .id)

theorem Family.family_atZ {v} (hv : Visit.Family v S) {s : Single}
    (fit : ∀ i ∈ S, s.fits (v i).depth) {p} (hp : NearlyInternalOn p S) :
    Visit.Family (fun i => (v i).atZ s (p i)) S where
  depth := hv.depth
  time := hv.time
  angle := hv.angle.add
    (Lens.ni_gridPhase
      (hv.depth.comp NearlyInternalOn.id.fst (fun _ h => h.1)) (fun _ h => fit _ h.1)
      (hp.comp NearlyInternalOn.id.fst (fun _ h => h.1))
      NearlyInternalOn.id.snd)

theorem slide_const {v : Visit} (hn : NearlyInternal v.angle) {w} (hw : 0 ≤ w) :
    Visit.Slide (fun _ => v) v.depth w :=
  ⟨fun _ _ => rfl, fun _ _ => hn, fun _ _ => Varies.const _ zero_le_one,
    Varies.const _ hw⟩

theorem Slide.slide_atZ {v a w} (hv : Visit.Slide v a w)
    {s : Single} (fit : s.fits a) {p : 𝓡 → 𝓡}
    (hp : BDisc (fun z => p z - p 0) ‖s.len a‖⁻¹) :
    Visit.Slide (fun z => (v z).atZ s (p z)) a w where
  depth := hv.depth
  ni z hz := ni_atZ (hv.ni z hz) (by rwa [hv.depth z hz]) _
  angle t le := by
    have b : ‖s.len t‖ * ‖s.len a‖⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (s.norm_len_mono fit le) (norm_nonneg _)
    refine ((hv.angle t le).add_same ((hp.const_smul (s.len t)).weaken b)).congr fun z hz => ?_
    rw [Visit.atZ_angle, Visit.atZ_angle, hv.depth z hz, hv.depth 0 (by simp),
      min_eq_left le, smul_eq_mul, mul_sub, add_sub_add_comm]
  time := hv.time

theorem Same.same_atZ {μ v w} (eqv : Visit.Same μ v w)
    {s : Single} (fit : s.fits v.depth) {z z' : 𝓡} (hz : z - z' ∈ cInt) :
    Visit.Same μ (v.atZ s z) (w.atZ s z') where
  depth := eqv.depth
  time := eqv.time
  angle t le h := by
    change t ≤ v.depth at le
    rw [Visit.atZ_angle, Visit.atZ_angle, ← eqv.depth, min_eq_left le,
      add_sub_add_comm, ← mul_sub]
    exact cInt.add_mem (eqv.angle t le h) (cInt.mul_mem (s.len_int (fit.mono le)) hz)

end Visit

namespace Memory

open Visit

/-- Axis part of scene basic bounds. -/
structure AxisOK (M : Memory) (base : 𝓡) (μ : Mask) (v : Visit) (L : ℝ) : Prop where
  bA (room) : Band L⁻¹ (M.A base μ v room) L
  bB (room) : Band L⁻¹ (M.B base μ v room) L
  h_pos : 0 < M.h base v.depth
  h_le : ‖M.h base v.depth‖ ≤ L
  h_inv : ‖(M.h base v.depth)⁻¹‖ ≤ L
  horiz (room) (p : AsymptoticVector3) (w : AsymptoticVector3) : w 2 = 0 →
    ‖M.A base μ v room p *ᵥ w‖ = ‖M.h base v.depth‖ * ‖w‖
  inv (room p) : M.B base μ v room p = (M.A base μ v room p)⁻¹
  det (room p) : (M.A base μ v room p).det = base ^ 3

section
variable {k : Hyper ℕ}

private theorem h_ni {k} (hk : NearlyInternalOn k S) (fit : ∀ i ∈ S, M.s.fits (k i)) (base) :
    NearlyInternalOn (fun i => M.h base (k i)) S :=
  ((NearlyInternalOn.const _).mul (M.s.ni_size.comp hk fit)).mul (M.s.ni_wid.after hk)

private theorem scale_ni {k} (hk : NearlyInternalOn k S) (fit : ∀ i ∈ S, M.s.fits (k i)) (base j) :
    NearlyInternalOn (fun i => M.scale base (k i) j) S := by
  unfold scale
  split
  · exact ((NearlyInternalOn.const _).mul (M.s.ni_size.comp hk fit)).mul (M.s.ni_len.comp hk fit)
  · exact h_ni hk fit _

private theorem scale_ne (fit : M.s.fits k) {base} (hb : base ≠ 0) (j) :
    M.scale base k j ≠ 0 := by
  have h := mul_ne_zero hb (M.s.size_pos fit).ne'
  unfold scale
  split
  · exact mul_ne_zero h (M.s.len_pos fit).ne'
  · exact mul_ne_zero h (M.s.wid_pos fit).ne'

private theorem scale_inv_ni {k} (hk : NearlyInternalOn k S)
    (fit : ∀ i ∈ S, M.s.fits (k i)) (base j) :
    NearlyInternalOn (fun i => (M.scale base (k i) j)⁻¹) S := by
  by_cases hb : base = 0
  · simp only [hb, scale, h, zero_mul, ite_self]
    exact NearlyInternalOn.const _
  exact (scale_ni hk fit base j).inv fun i hi => scale_ne (fit i hi) hb _

private theorem scale_le (fit : M.s.fits k) {base} (hb : ‖base‖ = 1) (j) :
    ‖M.scale base k j‖ ≤ ‖M.s.len k‖ := by
  have t : ‖base * M.s.size k‖ = 1 := by rw [norm_mul, hb, M.s.norm_size fit, one_mul]
  unfold scale h
  split <;> rw [norm_mul, t, one_mul]
  exact (M.s.norm_wid_le _).trans (M.s.norm_len_ge fit)

private theorem scale_inv_le (fit : M.s.fits k) {base} (hb : ‖base‖ = 1) (j) :
    ‖(M.scale base k j)⁻¹‖ ≤ ‖M.s.len k‖ := by
  have t : ‖base * M.s.size k‖ = 1 := by rw [norm_mul, hb, M.s.norm_size fit, one_mul]
  have hl := M.s.norm_len_ge fit
  unfold scale h
  split <;> rw [norm_inv, norm_mul, t, one_mul]
  · exact (inv_le_one_of_one_le₀ hl).trans hl
  · rw [← one_div, div_le_iff₀ (norm_pos_iff.mpr (M.s.wid_pos fit).ne'), mul_comm]
    exact (M.s.balance fit).ge.trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (norm_nonneg _) (M.s.norm_wid_le _) (by decide)) (norm_nonneg _))

private theorem scale_prod (fit : M.s.fits k) (base) :
    ∏ j, M.scale base k j = base ^ 3 := by
  simp [Fin.prod_univ_three, scale, h]
  conv_rhs => rw [← mul_one (base ^ 3), ← M.s.det_pow fit]
  ring

end

theorem A_diagonal (M : Memory) (base μ v room p) :
    M.A base μ v room p = M.frame μ (v.atZ M.s (p 2)) room (hor p) *
      Matrix.diagonal (M.scale base v.depth) := by
  ext; simp [A]

private theorem B_diagonal (M : Memory) (base μ v room p) :
    M.B base μ v room p = Matrix.diagonal (fun j => (M.scale base v.depth j)⁻¹) *
      (M.frame μ (v.atZ M.s (p 2)) room (hor p)).adjugate := by
  ext; simp [B]

theorem A_horizontal (M : Memory) (base μ v room p) (w : AsymptoticVector3) (hw : w 2 = 0) :
    M.A base μ v room p *ᵥ w =
      M.h base v.depth • (M.frame μ (v.atZ M.s (p 2)) room (hor p) *ᵥ w) := by
  rw [A_diagonal, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  ext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = 2
  · simp [hj, hw]
  · simp [scale, hj]

namespace Good

section
variable (hM : M.Good)
include hM

private theorem axis_inv {base} (hb : base ≠ 0) {v : Visit} (fit : M.s.fits v.depth)
    (μ room p) :
    M.B base μ v room p = (M.A base μ v room p)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [A_diagonal, B_diagonal, ← mul_assoc, mul_assoc _ (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (scale_ne fit hb _), Matrix.diagonal_one, mul_one]
  exact mul_adj_cancel (axes_det hM ..)

private theorem axis_ni' {μ : I → Mask} {v} {p : I → AsymptoticVector3}
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S) (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (hp : NearlyInternalOn p S) (base room) :
    NearlyInternalOn (fun i => M.A base (μ i) (v i) room (p i)) S ∧
    NearlyInternalOn (fun i => M.B base (μ i) (v i) room (p i)) S := by
  have h := frame_ni hM hm (Family.family_atZ hv fit (hp.apply 2)) fit room
    (hp.linear hor.toLinearMap)
  exact ⟨NearlyInternalOn.of_entry fun i j => (h.entry i j).mul (scale_ni hv.depth fit base j),
    NearlyInternalOn.of_entry fun i j => (scale_inv_ni hv.depth fit base i).mul
      (h.adjugate.entry i j)⟩

theorem axis_ni {μ : I → Mask} {v}
    (hm : NearlyInternalOn μ S) (hv : Visit.Family v S) (fit : ∀ i ∈ S, M.s.fits (v i).depth)
    (base room) :
    NearlyInternalOn (fun q => M.A base (μ q.1) (v q.1) room q.2) (S ×ˢ univ) ∧
    NearlyInternalOn (fun q => M.B base (μ q.1) (v q.1) room q.2) (S ×ˢ univ) ∧
    NearlyInternalOn (fun i => M.h base (v i).depth) S := by
  have h : MapsTo Prod.fst (S ×ˢ (univ : Set AsymptoticVector3)) S := fun _ h => h.1
  obtain ⟨ha, hb⟩ := axis_ni' hM (hm.comp NearlyInternalOn.id.fst h)
    (hv.comp NearlyInternalOn.id.fst h)
    (fun _ h => fit _ h.1) NearlyInternalOn.id.snd base room
  exact ⟨ha, hb, h_ni hv.depth fit _⟩

theorem axis_congr {μ v w} (eqv : Visit.Same μ v w) (fit : M.s.fits v.depth) (base) :
    M.A base μ v = M.A base μ w ∧ M.B base μ v = M.B base μ w := by
  have h (z : 𝓡) : M.frame μ (v.atZ M.s z) = M.frame μ (w.atZ M.s z) :=
    frame_congr hM (Same.same_atZ eqv fit (by simp)) fit
  constructor <;> funext room p
  · rw [A_diagonal, A_diagonal, h, eqv.depth]
  · rw [B_diagonal, B_diagonal, h, eqv.depth]

omit hM in
private theorem hor_z (p : AsymptoticVector3) : hor (p + asymptoticUnitVec 2) = hor p := by
  rw [map_add, hor_asymptoticUnitVec_two, add_zero]

private theorem axis_per {v : Visit} (fit : M.s.fits v.depth) (base μ room) :
    Function.Periodic (M.A base μ v room) (asymptoticUnitVec 2) ∧
    Function.Periodic (M.B base μ v room) (asymptoticUnitVec 2) := by
  have ev : Visit.Same μ v v := ⟨rfl, rfl, by simp⟩
  have h (p : AsymptoticVector3) :
      M.frame μ (v.atZ M.s ((p + asymptoticUnitVec 2 : AsymptoticVector3) 2)) =
        M.frame μ (v.atZ M.s (p 2)) :=
    frame_congr hM (Same.same_atZ ev fit (by simp [asymptoticUnitVec])) fit
  constructor <;> intro p
  · rw [A_diagonal, A_diagonal, h, hor_z]
  · rw [B_diagonal, B_diagonal, h, hor_z]

omit hM in
private theorem varies_hor {p : 𝓡 → AsymptoticVector3} (hp : Varies p 1) :
    Varies (fun z => hor (p z)) 1 :=
  (BDisc.contract hp hor.toLinearMap norm_hor_le).congr (fun _ _ => map_sub hor ..)

theorem frame_band {v : Visit} (fit : M.s.fits v.depth) (ni : NearlyInternal v.angle) (μ room) :
    Band 1 (fun p => M.frame μ v room (hor p)) 1 where
  pos := zero_lt_one
  periodic p := by simp only [hor_z]
  ni := frame_ni hM (.const _) (.const ni) (fun _ _ => fit) room
    (NearlyInternalOn.id.linear hor.toLinearMap)
  line p _ hd := fun _ hr =>
    (frame_plot hM fit (slide_const ni hM.backdrop.pos.le) μ room
      (varies_hor (Varies.line p _ hd))).tate hr
  bound p := axes_bound hM room _ _ (slope_bound fit ni _) _

private theorem axis_disc {v a} (fit : M.s.fits a) (hv : Visit.Slide v a M.b.width)
    {p} (hp : Varies p ‖M.s.len a‖⁻¹) {base : 𝓡} {L : ℝ}
    (ha : ∀ j, ‖M.scale base a j‖ ≤ L) (hb : ∀ j, ‖(M.scale base a j)⁻¹‖ ≤ L)
    (μ room) :
    BDisc (fun z => M.A base μ (v z) room (p z)) L ∧
    BDisc (fun z => M.B base μ (v z) room (p z)) L := by
  have st := Slide.slide_atZ hv fit (p := fun z => p z 2) (BDisc.apply hp 2)
  have hf := frame_plot hM fit st μ room (varies_hor
    (BDisc.weaken hp (inv_le_one_of_one_le₀ (M.s.norm_len_ge fit))))
  have l₀ := (norm_nonneg _).trans (ha 0)
  constructor
  · refine BDisc.of_entry l₀ fun i j =>
      (((hf.entry i j).mul (BDisc.const' (ha j))).weaken (one_mul _).le).congr fun z hz => ?_
    rw [A, Matrix.of_apply, hv.depth z hz]
  · refine BDisc.of_entry l₀ fun i j =>
      (((BDisc.const' (hb i)).mul ((disc_adj hf).entry i j)).weaken (mul_one _).le).congr
        fun z hz => ?_
    rw [B, Matrix.of_apply, hv.depth z hz]

theorem axis_plot {v a} (fit : M.s.fits a) (hv : Visit.Slide v a M.b.width)
    (base μ room p) :
    Disc (fun z => M.A base μ (v z) room p) ∧ Disc (fun z => M.B base μ (v z) room p) := by
  let L := max ‖M.scale base a‖ ‖fun j => (M.scale base a j)⁻¹‖
  have ha (j) : ‖M.scale base a j‖ ≤ L := le_max_of_le_left (norm_le_pi_norm _ j)
  have hb (j) : ‖(M.scale base a j)⁻¹‖ ≤ L :=
    le_max_of_le_right (norm_le_pi_norm (fun j => (M.scale base a j)⁻¹) j)
  obtain ⟨da, db⟩ := axis_disc hM fit hv (Varies.const p (by positivity)) ha hb μ room
  exact ⟨fun _ hr => da.tate hr, fun _ hr => db.tate hr⟩

private theorem axis_band {base : 𝓡} (hb : ‖base‖ = 1)
    {v : Visit} (fit : M.s.fits v.depth) {L} (hl : ‖M.s.len v.depth‖ ≤ L)
    (ni : NearlyInternal v.angle) (μ room) :
    Band L⁻¹ (M.A base μ v room) L ∧ Band L⁻¹ (M.B base μ v room) L := by
  have lt := zero_lt_one.trans_le (M.s.norm_len_ge fit)
  have pos := inv_pos.mpr (lt.trans_le hl)
  obtain ⟨ap, bp⟩ := axis_per hM fit base μ room
  obtain ⟨an, bn⟩ := axis_ni' (S := univ) hM (.const μ) (.const ni)
    (fun _ _ => fit) .id base room
  have test {p} (hp : Varies p ‖M.s.len v.depth‖⁻¹) :=
    axis_disc hM fit (slide_const ni hM.backdrop.pos.le) hp
      (fun j => (scale_le fit hb j).trans hl) (fun j => (scale_inv_le fit hb j).trans hl) μ room
  have const (p) := test (Varies.const p (by positivity))
  have line (p) {d} (hd : ‖d‖ ≤ L⁻¹) :=
    test (Varies.line p d (hd.trans ((inv_le_inv₀ (lt.trans_le hl) lt).mpr hl)))
  exact ⟨⟨pos, ap, an, fun p _ hd _ hr => (line p hd).1.tate hr,
      fun p => (const p).1.norm_zero_le⟩,
    ⟨pos, bp, bn, fun p _ hd _ hr => (line p hd).2.tate hr,
      fun p => (const p).2.norm_zero_le⟩⟩

theorem axis_ok {base : 𝓡} (pos : 0 < base) (hb : ‖base‖ = 1)
    {v : Visit} (fit : M.s.fits v.depth) {L} (hl : ‖M.s.len v.depth‖ ≤ L)
    (ni : NearlyInternal v.angle) (μ) : AxisOK M base μ v L where
  bA room := (axis_band hM hb fit hl ni μ room).1
  bB room := (axis_band hM hb fit hl ni μ room).2
  h_pos := mul_pos (mul_pos pos (M.s.size_pos fit)) (M.s.wid_pos fit)
  h_le := (scale_le fit hb 0).trans hl
  h_inv := (scale_inv_le fit hb 0).trans hl
  horiz room p w hw := by
    rw [A_horizontal _ _ _ _ _ _ w hw, norm_smul]
    rw [frame_iso hM (v := v.atZ _ _) fit (ni_atZ ni fit _)]
  inv := axis_inv hM pos.ne' fit μ
  det room p := by
    rw [A_diagonal, Matrix.det_mul, frame, axes_det hM, Matrix.det_diagonal, scale_prod fit,
      one_mul]

end

/-! ## Identification on physical sightings

At a sighting with no suppressions, visit angles are the actual phases
(modulo turns). On strip 19/20 the transverse mark agrees with the cumulative
fold's horizontal output. The slope is exactly the longitudinal
derivative of that output per unit folded longitude. Thus frame and
scale give the true Jacobian through the backdrop map.
-/

variable {v : Visit} {l : Hyper (List Ang)} {θ δ : 𝓡} {p : AsymptoticVector3}

private theorem ancestor (hv : v.Sighting M.s l θ δ) (z) {t} (ht : t < l.length) :
    ∃ n ∈ cInt, (v.atZ M.s z).angle t =
      (M.s.len t * (z + δ) + (Asymptotic.Hyper.colAng (l.get t))) + n :=
  ⟨_, hv.ancestors ht, by rw [Visit.atZ_angle, hv.depth, min_eq_left ht.le]; ring⟩

private theorem final_angle (hv : v.Sighting M.s l θ δ) (p : AsymptoticVector3) :
    ∃ n ∈ cInt, (v.atZ M.s (p 2)).angle v.depth =
      shift θ (M.s.fold l (shift δ p)) 2 + n := by
  refine ⟨_, hv.here, ?_⟩
  rw [Visit.atZ_angle, hv.depth, min_self, shift_z, Fold.apply_z, Single.fold_f, shift_z]
  ring

private theorem sat_id (hM : M.Good) (hp : p ∈ strip (19/20)) : M.P.sat (hor p) = hor p := by
  apply hM.profile.sat_id
  intro i; fin_cases i
  · exact hp.1
  · exact hp.2

theorem mark_eq (hM : M.Good) (hv : v.Sighting M.s l θ δ) (fit : M.s.fits v.depth)
    (hp : p ∈ strip (19/20)) :
    M.mark Mask.clear (v.atZ M.s (p 2)) (hor p) = hor (M.s.fold l (shift δ p)) := by
  rw [mark, sat_id hM hp, Visit.atZ_depth, hv.depth, Fold.hor_apply, Single.fold_h,
    hor_shift, Single.fold_c, shift_z]
  rw [hv.depth] at fit
  refine congrArg (_ + ·) (Hyper.sum_congr fit.small.poly.card_range fun t ht => ?_)
  obtain ⟨n, hn, eq⟩ := ancestor hv (p 2) (Hyper.mem_range.mp ht)
  dsimp only
  rw [ite_eq_right (Mask.not_hides_clear _), eq, M.s.periodic_c hn]

theorem sight_eq (hM : M.Good) (hv : v.Sighting M.s l θ δ) (fit : M.s.fits v.depth)
    (hp : p ∈ strip (19/20)) (base room) :
    M.b.sight M.s base l θ δ v.time room p =
      let a := v.atZ M.s (p 2)
      (base * M.s.size v.depth) •
        M.b.ψ room v.time (mk3 (M.mark Mask.clear a (hor p)) (a.angle v.depth)) := by
  obtain ⟨n, hn, eq⟩ := final_angle hv p
  dsimp only
  rw [mark_eq hM hv fit hp, eq, hv.depth, mk3_add_height, ← hor_shift θ, mk3_hor]
  exact congrArg (_ • ·) (hM.backdrop.periodic room _ n hn _).symm

private theorem slope_eq (hv : v.Sighting M.s l θ δ) (fit : M.s.fits l.length) (z) :
    M.slope Mask.clear (v.atZ M.s z) =
      dirDerivWithin univ (M.s.len l.length)⁻¹ (M.s.memory l) (z + δ) := by
  rw [M.s.dirDerivWithin_memory fit, slope, Visit.atZ_depth, hv.depth]
  refine Hyper.sum_congr fit.small.poly.card_range fun t ht => ?_
  obtain ⟨n, hn, eq⟩ := ancestor hv z (Hyper.mem_range.mp ht)
  dsimp only
  rw [ite_eq_right (Mask.not_hides_clear _), eq, adh_periodic (M.s.periodic_c hn),
    adh, ite_eq_left rfl, dirDerivWithin_univ]

private theorem frame_eq (hM : M.Good) (law : M.s.Law) (hv : v.Sighting M.s l θ δ)
    (fit : M.s.fits v.depth) (hp : p ∈ strip (19/20)) (room) :
    M.frame Mask.clear (v.atZ M.s (p 2)) room (hor p) =
      jacobianWithin univ (M.b.ψ room v.time) (shift θ (M.s.fold l (shift δ p))) *
        shear (M.slope Mask.clear (v.atZ M.s (p 2))) := by
  have mem := law.fold_strip (l := l) (by rwa [← hv.depth]) (by norm_num)
    (by norm_num) (shift_mem_strip δ hp)
  obtain ⟨n, hn, eq⟩ := final_angle hv p
  rw [frame, mark_eq hM hv fit hp, Visit.atZ_depth, Visit.atZ_time, eq, axes_periodic hM _ _ _ _ hn,
    axes, sat_id hM mem, ← hor_shift θ, mk3_hor]

private theorem sight_dirDerivWithin (hM : M.Good) (law : M.s.Law) (fit : M.s.fits l.length)
    (base θ δ time room p w) :
    dirDerivWithin univ w (M.b.sight M.s base l θ δ time room) p =
      (base * M.s.size l.length) •
        dirDerivWithin univ (dirDerivWithin univ w (M.s.fold l) (shift δ p)) (M.b.ψ room time)
          (shift θ (M.s.fold l (shift δ p))) := by
  refine (dirDerivWithin_comp_add_right (M.b.Y M.s base l θ time room) (mk3 0 δ) w).trans ?_
  let g x := M.s.fold l x + mk3 0 θ
  have hg : RegularAt g (shift δ p) := (law.good fit).reg.atPoint.add (RegularAt.const _)
  have hψ := ((b_arc hM room).regular_slice time).atPoint (x := g (shift δ p))
  refine ((hψ.comp hg).cdr.dirDerivWithin_const_smul _ _).trans ?_
  rw [hψ.cdr.dirDerivWithin_after hg.cdr]
  unfold g
  rw [dirDerivWithin_add_const]
  rfl

private theorem shear_action (d : AsymptoticVector2) (w : AsymptoticVector3) :
    shear d *ᵥ w = w + w 2 • mk3 d 0 := by
  rw [shear, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

private theorem diagonal_action (M : Memory) (base a w) :
    Matrix.diagonal (M.scale base a) *ᵥ w =
      (base * M.s.size a) • mk3 (M.s.wid a • hor w) (M.s.len a * w 2) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec_diagonal, scale, h, mul_assoc]

private theorem fold_action (law : M.s.Law) (hv : v.Sighting M.s l θ δ)
    (fit : M.s.fits l.length) (base p w) :
    shear (M.slope Mask.clear (v.atZ M.s (p 2))) *ᵥ
        (Matrix.diagonal (M.scale base v.depth) *ᵥ w) =
      (base * M.s.size l.length) • dirDerivWithin univ w (M.s.fold l) (shift δ p) := by
  have hc : (M.s.fold l).h = fun _ => M.s.wid l.length := rfl
  rw [diagonal_action, hv.depth, Matrix.mulVec_smul, shear_action, slope_eq hv fit,
    mk3_two, ← mk3_smul, mul_zero, ← mk3_add, add_zero,
    (law.good fit).dirDerivWithin_apply, hc, dirDerivWithin_const,
      zero_smul, zero_add, Single.fold_c, shift_z,
    Single.fold_g, ← dirDerivWithin_smul_dir]
  have hf : (M.s.len l.length * w 2) • (M.s.len l.length)⁻¹ = w 2 := by
    rw [smul_eq_mul, mul_comm _ (w 2), mul_inv_cancel_right₀ (M.s.len_pos fit).ne']
  rw [hf]

theorem jac_eq (hM : M.Good) (law : M.s.Law) (hv : v.Sighting M.s l θ δ)
    (fit : M.s.fits v.depth) (hp : p ∈ strip (19/20)) (base room) :
    M.A base Mask.clear v room p = jacobianWithin univ (M.b.sight M.s base l θ δ v.time room) p := by
  have hl : M.s.fits l.length := hv.depth ▸ fit
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [A_diagonal, frame_eq hM law hv fit hp,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, fold_action law hv hl,
    Matrix.mulVec_smul, jacobianWithin_mulVec, jacobianWithin_mulVec, sight_dirDerivWithin hM law hl]

end Good
end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
