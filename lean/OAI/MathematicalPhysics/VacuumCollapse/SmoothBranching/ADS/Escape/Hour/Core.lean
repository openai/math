module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour.Tile

/-!
# Frequency modification on core tiles

Part of the escape function construction (ADS `yescape`).

Here we make `Ticket` (see `Tile`) in the core case. We pass to
scaled coordinates on the tile, including the transformation law
for transport. Evaluate our base frequency on an approximately
conserved momentum, using the phase correction contract. Apply also
the gauge of `Tile` to absorb drift errors.

Our conclusions are on each tile, with a deterministic construction
given an internal factory of corrected momenta (see `Pole.ticket`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix Ultra.Auction Ultra.JPrice
open Action WGeo.Ray Micro RM Ultra Years Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Linear canonical change of variables -/

namespace Affine

variable (s : V 4) (R : ℝ) (A B : Mat 4 4)

/-- Cotangent map, with an extra dilation in the base. -/
def map (z : PS 4) : PS 4 :=
  (s + R • (Aᵀ *ᵥ z.1), B *ᵥ z.2)

def lin (z : PS 4) : PS 4 :=
  (R • (Aᵀ *ᵥ z.1), B *ᵥ z.2)

lemma tan (z v : PS 4) : HasTan z v (map s R A B) (lin R A B v) := by
  let d := HasTan.id z v
  simpa only [zero_mulVec,zero_add,zero_smul] using!
    ((HasTan.const z v s).add ((HasTan.const z v R).smul
      ((HasTan.const z v Aᵀ).mulVec d.fst))).prod ((HasTan.const z v B).mulVec d.snd)

variable {s R A B} {F G F' G' : PS 4 → ℝ} {z : PS 4}

lemma diff (hf : DifferentiableAt ℝ F (map s R A B z))
    (e : F' =ᶠ[𝓝 z] F ∘ map s R A B) (v : PS 4) :
    fderiv ℝ F' z v = fderiv ℝ F (map s R A B z) (lin R A B v) := by
  rw [e.fderiv_eq]
  exact ((tan ..).comp (HasTan.of_diff hf)).eq

lemma field (hf : DifferentiableAt ℝ F (map s R A B z))
    (e : F' =ᶠ[𝓝 z] F ∘ map s R A B) :
    let v := hvec F (map s R A B z)
    hvec F' z = (Bᵀ *ᵥ v.1, R • (A *ᵥ v.2)) := by
  ext i
  · dsimp only [hvec]
    rw [pξ,diff hf e,expand_PS]
    simp [lin,mulVec,dotProduct]
  · dsimp only [hvec]
    rw [px,diff hf e,expand_PS]
    simp [lin,mulVec,dotProduct,Finset.mul_sum,mul_assoc]

lemma transport (hf : DifferentiableAt ℝ F (map s R A B z))
    (hg : DifferentiableAt ℝ G (map s R A B z))
    (ef : F' =ᶠ[𝓝 z] F ∘ map s R A B)
    (eg : G' =ᶠ[𝓝 z] G ∘ map s R A B) (h : B*A = 1) :
    fderiv ℝ G' z (hvec F' z) =
      R * fderiv ℝ G (map s R A B z) (hvec F (map s R A B z)) := by
  rw [diff hg eg,field hf ef,lin]
  simp only [mulVec_smul,mulVec_mulVec, ← transpose_mul,h,transpose_one,one_mulVec]
  exact map_smul (fderiv ℝ G _) R (hvec F _)

end Affine

/-! ### Scaled Hamiltonian -/

namespace Pole
open SmoothBranching.Extensions

abbrev e : V 4 := Pi.single 0 1

lemma block_time (t : ℝ) (A : Mat 3 3) (v : V 4) :
    (Patch.block t A *ᵥ v) 0 = t * v 0 := by
  change vecT t 0 ⬝ᵥ v = _
  rw [dot_vecT,zero_dotProduct,add_zero]

lemma block_e (t : ℝ) (A : Mat 3 3) :
    Patch.block t A *ᵥ e = t • e := by
  ext i
  rw [mulVec, dotProduct_single, mul_one]
  cases i using Fin.cases <;> simp [Patch.block,e,vecT_zero,vecT_succ]

variable (C : Cabin)

/-- Flat covector from frame. -/
def flatFreq (y ζ : V 4) := (C.J y)ᵀ *ᵥ ζ

lemma flat_eq (y ζ : V 4) :
    flatFreq C y ζ = C.s.freq C.seat *ᵥ C.s.cot (C.coord y) *ᵥ ζ := by
  rw [flatFreq,Cabin.J,transpose_mul,transpose_transpose,transpose_transpose,mulVec_mulVec]

lemma flat_time (y ζ : V 4) : flatFreq C y ζ 0 = ζ 0 := by
  rw [flat_eq,Patch.freq,Patch.cot,block_time,block_time]
  ring

lemma flat_e (y : V 4) : (C.J y)ᵀ *ᵥ e = e := by
  rw [← flatFreq,flat_eq,Patch.freq,Patch.cot,block_e,mulVec_smul,block_e,smul_smul]
  norm_num

lemma flat_sp (y ζ : V 4) :
    vecT 0 (space (flatFreq C y ζ)) = (C.J y)ᵀ *ᵥ vecT 0 (space ζ) := by
  have h (p : V 4) : vecT 0 (space p) = p - p 0 • e := by
    ext i; cases i using Fin.cases <;> simp [e,vecT_zero,vecT_succ,space]
  rw [h,h,mulVec_sub,mulVec_smul,flat_e,flat_time]; rfl

lemma hroot_scale {c : ℝ} (hc : 0 < c) (G : Mat 4 4) (s : Sense) (ξ : V 3) :
    hroot (c⁻¹ • G) s ξ = hroot G s ξ := by
  have h : (c⁻¹ • (1 : Mat 4 4))⁻¹ = c • (1 : Mat 4 4) :=
    inv_eq_right_inv (by rw [smul_mul_assoc, Matrix.one_mul,inv_smul_smul₀ hc.ne'])
  have e : (c⁻¹ • G)⁻¹ = c • G⁻¹ := by
    rw [show c⁻¹ • G = c⁻¹ • (1 : Mat 4 4) * G from by rw [smul_mul_assoc,Matrix.one_mul],
      Matrix.mul_inv_rev,h,mul_smul_comm,Matrix.mul_one]
  simp only [hroot,e,Matrix.smul_apply,smul_mulVec,Pi.smul_apply,dotProduct_smul,smul_eq_mul]
  rw [mul_pow,mul_mul_mul_comm c,← sq, ← mul_sub,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le,mul_left_comm s.val, ← mul_sub, ← mul_neg,
    mul_div_mul_left _ _ hc.ne']

section
variable [LocalGeoAPI]

lemma pull (G : Mat 4 4) (s : Sense) (y ζ : V 4) :
    hroot ((C.J y)ᵀ * G * C.J y) s (space (flatFreq C y ζ)) =
      hroot G s (space ζ) := by
  let D := (C.J y)ᵀ * G * C.J y
  have h : IsUnit (C.J y).det := by
    rw [Cabin.J,det_mul,det_transpose,det_transpose]
    exact (isUnit_det_of_right_inverse (C.s.cot_freq _)).mul
      (isUnit_det_of_right_inverse (C.s.freq_cot _))
  have h' : IsUnit (C.J y)ᵀ.det := by rw [det_transpose]; exact h
  have q (v w : V 4) :
      ((C.J y)ᵀ *ᵥ v) ⬝ᵥ D⁻¹ *ᵥ (C.J y)ᵀ *ᵥ w = v ⬝ᵥ G⁻¹ *ᵥ w := by
    rw [mulVec_transpose, ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
    unfold D
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc (C.J y),
      mul_nonsing_inv _ h,Matrix.one_mul,Matrix.mul_assoc,nonsing_inv_mul _ h',Matrix.mul_one]
  have p (w : V 4) : (D⁻¹ *ᵥ (C.J y)ᵀ *ᵥ w) 0 = (G⁻¹ *ᵥ w) 0 := by
    have := q e w
    rw [flat_e] at this
    simpa [e] using this
  have a : D⁻¹ 0 0 = G⁻¹ 0 0 := by
    have := p e
    rw [flat_e] at this
    simpa [mulVec,e] using this
  change hroot D _ _ = _
  simp only [hroot, flat_sp, p, q, a]

end

abbrev unfoldMap := Affine.map C.seat C.R (C.s.freq C.seat) (C.s.cot C.seat)

def down (y ξ : V 4) : V 4 :=
  C.s.freq (C.coord y) *ᵥ C.s.cot C.seat *ᵥ ξ

def lifted (F : Weight) (z : PS 4) :=
  F (C.plot z.1) (down C z.1 z.2)

section
variable [LocalGeoAPI]

lemma down_flat (y ζ : V 4) : down C y (flatFreq C y ζ) = ζ := by
  rw [down,flat_eq,mulVec_mulVec _ (C.s.cot _),C.s.cot_freq,one_mulVec,
    mulVec_mulVec,C.s.freq_cot,one_mulVec]

lemma flat_down (y ξ : V 4) : flatFreq C y (down C y ξ) = ξ := by
  rw [flat_eq,down,mulVec_mulVec _ (C.s.cot _),C.s.cot_freq,one_mulVec,
    mulVec_mulVec,C.s.freq_cot,one_mulVec]

variable [SymbolAlg]

/-- Transfer to tile coordinates; the transport gains the radius factor. -/
lemma transport {g : ESU → Mat 4 4} {F : Weight} {y ξ : V 4}
    {G K : PS 4 → ℝ}
    (hg : Clean g (C.plot y) (down C y ξ))
    (hf : ContDiffAt ℝ 1 (over C.s F) (C.coord y, down C y ξ))
    (eh : G =ᶠ[𝓝 (y,ξ)] lifted C (H g))
    (ef : K =ᶠ[𝓝 (y,ξ)] lifted C F) :
    C.R * ride g F (C.plot y) (down C y ξ) =
      fderiv ℝ K (y,ξ) (hvec G (y,ξ)) := by
  let z := unfoldMap C (y,ξ)
  have dh := Clean.cd (x := C.coord y) hg
  refine (congrArg (C.R * ·) (poisson_chart C.s z dh hf).symm).trans ?_
  exact (Affine.transport ((cd_chart (z := z) dh).differentiableAt one_ne_zero)
    ((cd_chart (z := z) hf).differentiableAt one_ne_zero) eh ef (C.s.cot_freq _)).symm

end

def cone (g : Gauge.MetricFn) (z : PS 4) :=
  z.2 0 + hroot (g z.1) .pos (space z.2)

/-- Because the Jacobian respects unit time, the two Hamiltonians match,
including that the conformal factor in the metric is irrelevant. -/
lemma cone_lift [LocalGeoAPI] {g : Gauge.MetricFn} {y : V 4} {a : Legs}
    (h : g y = model C a y) (hz : ESU.z (C.plot y) ≠ 0) (ξ : V 4) :
    cone g (y,ξ) = lifted C (H (cloth a (face C.c))) (y,ξ) := by
  dsimp only [cone,lifted,H]
  conv_lhs =>
    rw [h,model,hroot_scale (sq_pos_of_ne_zero hz), ← flat_down C y ξ, flat_time,pull]

/-- Flat momentum diagnostic needed to match the drift in phase construction. -/
lemma ray {g : Gauge.MetricFn} {y ξ : V 4}
    (hg : RootReg (g y)) (nz : space ξ ≠ 0)
    (dc : DifferentiableAt ℝ (cone g) (y,ξ)) :
    (hvec (cone g) (y,ξ)).1 = rootRay (g y) .pos (space ξ) ∧
    space (hvec (cone g) (y,ξ)).2 =
      fun i => -pd i.succ (fun z => Sense.pos.val * hroot (g z) .pos (space ξ)) y := by
  constructor
  · funext i
    let v : V 4 := Pi.single i 1
    exact (((HasTan.const ξ v y).prod (.id ..)).comp (.of_diff dc)).eq.symm.trans
      ((tan_H_freq _ ξ v hg nz).eq.trans ((single_dotProduct ..).trans (one_mul _)))
  · funext i
    let v : V 4 := Pi.single i.succ 1
    have h := (((HasTan.id y v).prod (.const _ _ ξ)).comp (.of_diff dc)).eq
    simp only [cone,fderiv_const_add] at h
    simp only [space,hvec,px,Sense.val,one_mul,pd]
    exact congrArg Neg.neg h.symm

/-! ### Frequency formula -/

/-- Inverse tile coordinates. -/
def here (p : ESU) : V 4 :=
  C.R⁻¹ • ((C.s.cot C.seat)ᵀ *ᵥ (C.s.loc p - C.seat))

lemma here_plot [LocalGeoAPI] (h : 0 < C.R) (y : V 4) :
    here C (C.plot y) = y := by
  rw [here,Cabin.plot,C.s.loc_pt,Cabin.coord,add_sub_cancel_left,mulVec_smul,
    inv_smul_smul₀ h.ne', mulVec_mulVec, ← transpose_mul, C.s.freq_cot,transpose_one,one_mulVec]

def ratio (ξ : V 4) := 64 * (space ξ ⬝ᵥ space ξ) / (ξ 0)^2

def cut (ξ : V 4) := step (ratio ξ - 2)

lemma ratio_cd {ξ : V 4} (h : ξ 0 ≠ 0) : ContDiffAt ℝ ∞ ratio ξ :=
  let d := cd_space (x := ξ) (k := ∞) contDiffAt_id
  (contDiffAt_const.mul (d.dotProduct d)).div
    ((contDiffAt_pi.mp contDiffAt_id 0).pow 2) (pow_ne_zero _ h)

def nullify (η : V 3) := rootCov ESU.eta .pos η

/-- Weight on spatial momentum. The view is frozen at the center and
on the Minkowski shell. -/
def view (F : Weight) (η : V 3) := F C.c (nullify η)

variable (F : Weight) (B : Gauge.Momentum) (u : V 4 → ℝ)

def main (z : PS 4) := (1-u z.1) * view C F (B (z.1, space z.2))

def profile (z : PS 4) := cut z.2 * main C F B u z

/-- The modified frequency. We only need to use corrected momenta
in a cone region avoiding zero spatial frequency. -/
def freq : Weight := fun p ζ =>
  profile C F B u (here C p, flatFreq C (here C p) ζ)

/-- Away from the transition the lift is just the desired formula. -/
lemma main_lift [LocalGeoAPI] (h : 0 < C.R) {z : PS 4}
    (r : 3 < ratio z.2) (nz : z.2 0 ≠ 0) :
    main C F B u =ᶠ[𝓝 z] lifted C (freq C F B u) := by
  filter_upwards [((ratio_cd nz).comp z contDiffAt_snd).continuousAt.eventually
    (lt_mem_nhds r)] with z r
  change 3 < ratio z.2 at r
  rw [lifted,freq,here_plot C h,flat_down,profile,cut,step_right (by aprice [r]),one_mul]

lemma null_time (η : V 3) : nullify η 0 = -rad η := by
  rw [nullify,rootCov,vecT_zero,hroot_eta]; simp [Sense.val]

lemma hom {p : ESU} (hf : scales (F C.c))
    (hb : ∀ η : V 3, η ≠ 0 → B (here C p,η) ≠ 0 ∧
      ∀ r : ℝ, 0 < r → B (here C p,r • η) = r • B (here C p,η)) :
    scales (freq C F B u p) := by
  intro ζ hz a ha
  let y := here C p
  let ξ := flatFreq C y ζ
  have sm : space (a • ξ) = a • space ξ := rfl
  have rc : cut (a • ξ) = cut ξ := by
    unfold cut ratio
    rw [sm,smul_dotProduct,dotProduct_smul,Pi.smul_apply]
    simp only [smul_eq_mul]
    rw [mul_pow,← mul_assoc a, ← sq, mul_left_comm 64,
      mul_div_mul_left _ _ (pow_ne_zero _ ha.ne')]
  have e : flatFreq C (here C p) (a • ζ) = a • ξ := mulVec_smul ..
  dsimp only [freq,profile,main,view]
  rw [e,rc,sm]
  by_cases n : space ξ = 0
  · have t : cut ξ = 0 := by
      unfold cut ratio; apply step_left; rw [n,zero_dotProduct]; norm_num
    rw [t,zero_mul,zero_mul,mul_zero]
  have neg : nullify (B (here C p, space ξ)) 0 < 0 :=
    (null_time _).trans_lt (neg_lt_zero.mpr
      ((norm_pos_iff.mpr (hb _ n).1).trans_le (norm_le_rad _)))
  have nu (v : V 3) : nullify (a • v) = a • nullify v := rootCov_smul _ _ ha.le _
  rw [(hb _ n).2 _ ha,nu,hf _ neg _ ha,mul_left_comm _ a,mul_left_comm _ a]

lemma main_diff {g : Gauge.MetricFn} {y ξ : V 4}
    (hg : RootReg (g y)) (nz : space ξ ≠ 0) (dg : ContDiffAt ℝ 1 g y)
    (dv : DifferentiableAt ℝ (view C F) (B (y, space ξ)))
    (db : DifferentiableAt ℝ B (y, space ξ))
    (du : DifferentiableAt ℝ u y) :
    fderiv ℝ (main C F B u) (y,ξ) (hvec (cone g) (y,ξ)) =
      -(fderiv ℝ u y (rootRay (g y) .pos (space ξ))) * view C F (B (y, space ξ)) +
        (1-u y) * fderiv ℝ (view C F) (B (y, space ξ)) (FL.drift g .pos B y (space ξ)) := by
  have dc : ContDiffAt ℝ 1 (cone g) (y,ξ) :=
    (contDiffAt_pi.mp contDiffAt_snd 0).add
      (hg.base.cd_hroot (A := fun z : PS 4 => g z.1) (x := (y,ξ)) _
        (dg.comp _ contDiffAt_fst) (cd_space contDiffAt_snd) nz)
  obtain ⟨r,s⟩ := ray hg nz (dc.differentiableAt one_ne_zero)
  let d := HasTan.id (y,ξ) (hvec (cone g) (y,ξ))
  have p := ((HasTan.const _ _ 1).sub (d.fst.comp (.of_diff du))).mul
    (((d.fst.prod d.snd.sp).comp (.of_diff db)).comp (.of_diff dv))
  change sp _ = _ at s
  rw [zero_sub,r,s] at p
  exact p.eq

end Pole

/-! ### Geometry and estimates on a core tile -/

public lemma loc_jet [LocalGeoAPI] (s t : Hy Patch) {x : Hy (V 4)} (hx : Roomy x)
    (hv : Ev (t.valid (s.pt x))) (ht : Roomy (t.loc (s.pt x))) :
    AllJetAt .base 1 (fun y => t.loc (s.pt y)) x := by
  have h := SPatch.jet_transition s.sp t.sp .base
    (hx.mono fun h => (Costs.spatial x).1.trans h) hv
    (ht.mono fun h => (Costs.spatial (t.loc (s.pt x))).1.trans h)
  have h' : AllJetAt .base 1 (fun y => t.sp.loc (s.sp.pt (space y))) x :=
    (Stable.smooth contDiff_sp hx.size).jet.comp_left h
  let c : Hy ℝ := t.loc (s.pt x) 0
  have hc : c ≲ 1 := by unfold c; hprice [ht.size]
  have j : AllJetAt .base 1
      (fun y : V 4 => vecT (c + (y-x) 0) (t.sp.loc (s.sp.pt (space y)))) x := by
    apply AllJetAt.pi
    intro i; cases i using Fin.cases with
    | zero => simp only [vecT_zero]; ajprice [hx.size,hc]
    | succ i => simp only [vecT_succ]; ajprice [h']
  refine j.congr (.of_forall (.of_forall fun y => ?_))
  dsimp only [Patch.loc,Patch.pt,c,vecT_zero,Pi.sub_apply]
  congr 1
  ring

namespace Pole

structure Setup [Request] [Design] [Scene] [Pace] [Stage] [Span]
    (C : Hy Cabin) (F : Hy Weight) : Prop where
  valid : Valid C
  core : Ev C.Core
  base : Base F

variable [Request] [Design] [Scene] [Pace] [Stage] [Span]
variable {C : Hy Cabin} {F : Hy Weight}

namespace Setup
variable (h : Setup C F)
include h

lemma seat : Roomy C.seat := h.valid.shape.mono fun q => q.seat.trans (by norm_num)
lemma seated [LocalGeoAPI] : Ev (C.s.pt C.seat = C.c) :=
  h.valid.shape.mono fun q => C.s.pt_loc q.chart

variable [CabinAPI] [GoodSpan]

lemma prec : Ev C.Precise := CabinAPI.precise h.valid h.core

lemma pole {p : Hy ESU} (hp : Ev (aboard C p)) :
    Ev (0.9 < |ESU.z p|) :=
  (h.prec.and hp).mono fun q => q.1.pole _ q.2.near

lemma wall (a : Hy Legs) (T : Hy Ticket) :
    Ev (∀ p, aboard C p → ESU.z p = 0 → Rail a F T p) := by
  filter_upwards [h.prec] with i r
  intro p hp z; have e := r.pole _ hp.near; exfalso; aprice [z,e]

lemma same {p : Hy ESU} (hp : Ev (aboard C p)) {b : Bool} (hs : Ev (onSide b p)) :
    Ev (face C.c = b) := by
  filter_upwards [h.valid.shape,h.prec,hp,hs] with i v r hp hs
  have e := face_core v r p hp.near
  cases b <;> cases f : face C.c <;> first | rfl | simp [onSide,f] at e hs; exfalso; aprice [e,hs]

variable {y : Hy (V 4)}

lemma loc (hy : Ev (‖y‖ ≤ 1)) : Roomy (C.coord y) :=
  (h.prec.and hy).mono fun q => (q.1.coord _ q.2).trans (by norm_num)

variable [LocalGeoAPI]

lemma spot {p : Hy ESU} (hp : Ev (aboard C p)) :
    Ev (‖here C p‖ ≤ 0.000004 ∧ C.plot (here C p) = p) := by
  filter_upwards [h.valid.shape,h.prec,hp] with i v r hp
  obtain ⟨y,b,e⟩ := r.spot p hp.spot
  rw [← e,here_plot C v.pos]; exact ⟨b,rfl⟩

omit [CabinAPI] [GoodSpan] in
lemma coord (hy : Ev (‖y‖ ≤ 1)) : AllJetAt .base 1 C.coord y := by
  unfold Cabin.coord
  have b : ‖(C.s.freq C.seat)ᵀ‖ ≲ 1 := by hprice [(Patch.jet_freq C.s .base h.seat).val]
  ajprice [radius h.valid,h.seat.size,b,hy]

omit [LocalGeoAPI] in
lemma J (hy : Ev (‖y‖ ≤ 1)) : AllJetAt .base 1 C.J y := by
  simpa only [sub_add_cancel] using
    ((CabinAPI.jet h.valid h.core y hy).mono (B := 1) (by aprice [radius h.valid])).add
      (AllJetAt.const (c := 1) (by aprice []))

open scoped Years.TimePrice RM.BudgetPrice
variable [Sparse]

omit [LocalGeoAPI] in
lemma tiny : C.R ≺ N ^ (-50*kap) := by
  price [radius h.valid,CabinAPI.small h.valid h.core]

omit [LocalGeoAPI] in
lemma flat_small (hy : Ev (‖y‖ ≤ 1)) {ζ : Hy (V 4)} (hz : Nice ζ) :
    ‖ζ - flatFreq C y ζ‖ ≺ N ^ (-50*kap) := by
  have e : Ev (ζ - flatFreq C y ζ = -(((C.J y - 1)ᵀ) *ᵥ ζ)) :=
    .of_forall (by intro; rw [transpose_sub,transpose_one,sub_mulVec,one_mulVec,neg_sub]; rfl)
  hprice [sz e,(CabinAPI.jet h.valid h.core y hy).val,hz.size,h.tiny]

omit [LocalGeoAPI] in
lemma flat (hy : Ev (‖y‖ ≤ 1)) {ζ : Hy (V 4)} (hz : Nice ζ) :
    Nice (flatFreq C y ζ) := hz.near (by price [h.flat_small hy hz])

lemma near_seat (hy : Ev (‖y‖ ≤ 1)) :
    ‖C.coord y - C.seat‖ ≺ N ^ (-50*kap) := by
  simp only [Cabin.coord,add_sub_cancel_left]
  hprice [hy,h.tiny,(Patch.jet_freq C.s .base h.seat).val]

lemma here_jet [Timing] {s : Hy Patch} {x : Hy (V 4)} (hx : Roomy x)
    (hp : Ev (aboard C (s.pt x))) :
    AllJetAt coarse 1 (fun x => here C (s.pt x)) x := by
  have q : Ev (C.s.valid (s.pt x) ∧ ‖C.s.loc (s.pt x)‖ ≤ 25/64) := by
    have b := h.spot hp
    filter_upwards [b,h.prec] with i b r
    rw [← b.2,Cabin.plot,C.s.loc_pt]
    exact ⟨C.s.valid_pt _,(r.coord _ (by aprice [b.1])).trans (by norm_num)⟩
  unfold here
  have b : ‖(C.s.cot C.seat)ᵀ‖ ≲ 1 := by hprice [(Patch.jet_cot C.s .base h.seat).val]
  jprice [b,h.seat.size,radius_coarse h.valid,loc_jet s _ hx q.left q.right]

omit [Sparse] in
lemma model_jet (hy : Ev (y ∈ FL.inner)) {a : Hy Legs} (d : Deck a) :
    JetAt coarse 2 1 (model C a) y := by
  change Ev (‖y‖ ≤ 0.00001) at hy
  have hy' : Ev (‖y‖ ≤ 1) := by aprice [hy]
  have b : Ev (0.9 < |ESU.z (C.plot y)|) := by
    filter_upwards [h.valid.shape,h.prec,hy] with i v r hy
    exact r.pole _ (box_dist v r (hy.trans (by norm_num)))
  have j := h.loc hy'
  have z : AllJetAt .base 1 (fun y => ESU.z (C.plot y)) y :=
    (h.coord hy').comp_left (z_jet _ j)
  obtain ⟨k,e⟩ : ∃ k : Bool, Ev (face C.c = k) := by
    by_cases e : Ev (face C.c = true)
    · exact ⟨_,e⟩
    exact ⟨false,(ev_not.mpr e).mono fun h => by simpa using h⟩
  have m : JetAt coarse 2 1 (fun y => cloth a (face C.c) (C.plot y)) y :=
    ((show JetAt coarse 2 1 C.coord y from by ajprice [h.coord hy']).comp_left
      (d.metric_jet k C.s j) (.const _)).congr (e.mono fun e => .of_forall fun _ => by rw [e]; rfl)
  unfold model
  ajprice [z,b,m,h.J hy']

end Setup

section
omit [Request] [Design] [Scene] [Pace] [Stage] [Span]

lemma nice_null {η : Hy (V 3)} (hv : ‖η‖ ≐ 1) : Nice (nullify η) := by
  have r : Ev (nullify η 0 = -rad η) := .of_forall (null_time _)
  have s : Ev (space (nullify η) = η) := .of_forall (space_rootCov ..)
  exact ⟨by hprice [r,hv],by hprice [r,hv],by hprice [r,hv,sz s]⟩

lemma jet_null {η : Hy (V 3)} (hv : ‖η‖ ≐ 1) :
    AllJetAt .base 1 nullify η := by
  obtain ⟨_,ha,n⟩ := find_unit hv
  exact .of_near (RootOpen.cd_rootCov (A := fun _ => ESU.eta) (by exact eta_reg.base)
    _ contDiffAt_const contDiffAt_id n) ha

lemma stable_cut {ξ : Hy (V 4)} (hz : Nice ξ) : Stable cut ξ := by
  obtain ⟨v,hv⟩ := find_near hz.size
  have hv' := hv.map_nhds (continuous_apply 0).continuousAt
  exact ⟨_,hv,smooth_step.contDiffAt.comp v
    ((ratio_cd (by aprice [hz.time,near_iff.mp hv'])).sub contDiffAt_const)⟩

end

lemma Setup.view_jet [LocalGeoAPI] (h : Setup C F) {η : Hy (V 3)} (hv : ‖η‖ ≐ 1) :
    AllJetAt faint 1 (view C F) η := by
  have j : AllJetAt faint 1 (fun v => (C.seat,nullify v)) η := by
    ajprice [h.seat.size,jet_null hv]
  refine (j.comp_left (h.base.jet C.s _ _ h.seat (nice_null hv))).congr ?_
  exact h.seated.mono fun e => .of_forall fun _ => by dsimp only [view,over]; rw [e]

/-- Case with the packet bounds in core coordinates. -/
structure Live (a : Hy Legs) (C : Hy Cabin) (F : Hy Weight) (g : Hy Gauge.MetricFn)
    (B : Hy Gauge.Momentum) (u : Hy (V 4 → ℝ)) extends Setup C F where
  deck : Deck a
  licensed : FL.Licensed C.Λ g
  metric : Ev (Set.EqOn g (model C a) FL.box)
  corrected : FL.Corrected g .pos B
  good : Gauge.Good g B u

namespace Live

variable [Sparse]
variable {a : Hy Legs} {g : Hy Gauge.MetricFn} {B : Hy Gauge.Momentum} {u : Hy (V 4 → ℝ)}
variable (h : Live a C F g B u)

abbrev Inside (y : Hy (V 4)) := Ev (‖y‖ ≤ 0.000004)

variable {y ξ : Hy (V 4)}

omit [Request] [Design] [Scene] [Pace] [Stage] [Span] [Sparse] in
lemma inner (hy : Inside y) : Ev (y ∈ FL.inner) :=
  hy.mono fun q => q.trans (by norm_num)

open scoped Years.TimePrice RM.BudgetPrice

include h

lemma back (hy : Inside y) {v : Hy (V 3)} (hv : ‖v‖ ≐ 1) :
    ‖B (y, v)‖ ≐ 1 ∧ ‖B (y, v) - v‖ ≲ N ^ (-50*kap) := by
  have nz : Ev (v ≠ 0) := (show Ev (‖v‖ ≠ 0) by aprice [hv]).mono norm_ne_zero_iff.mp
  have e := (h.corrected.output.and ((inner hy).and nz)).mono fun q => q.1.close _ q.2.1 _ q.2.2
  unfold FL.error at e
  hprice [hv,e]

omit [Sparse] in
lemma back_jet (hy : Inside y) {v : Hy (V 3)} (hv : ‖v‖ ≐ 1) :
    AllJetAt coarse 1 B (y,v) := by
  refine full_jet ?_ (h.corrected.jet _ (inner hy) _ hv)
  have nz : Ev (‖v‖ ≠ 0) := by aprice [hv]
  filter_upwards [h.corrected.output,inner hy,nz] with i out hy nz using
    out.smooth _ hy _ (norm_ne_zero_iff.mp nz)

variable [LocalGeoAPI]

lemma profile_jet (hy : Inside y) (hz : Nice ξ) :
    AllJetAt coarse 1 (profile C F B u) (y,ξ) := by
  by_cases e : Ev (ratio ξ < 1)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [e,hz.neg] with i e n
    filter_upwards [((ratio_cd n.ne).comp (y,ξ) contDiffAt_snd).continuousAt.eventually
      (gt_mem_nhds e)] with z hz
    change ratio z.2 < 1 at hz
    rw [profile,cut,step_left (by aprice [hz]),zero_mul]
  have v : ‖space ξ‖ ≐ 1 := by
    unfold ratio at e
    hprice [e,hz.time,hz.size]
  have s : AllJetAt .base 1 space ξ := (Stable.smooth contDiff_sp hz.size).jet
  have bound : ‖(y,ξ)‖ ≲ 1 := by hprice [hy,hz.size]
  unfold profile main
  jprice [bound,(stable_cut hz).jet,s,h.back_jet hy v,
    h.view_jet (h.back hy v).1,h.good.jet y]

variable [CabinAPI] [GoodSpan]

lemma hom :
    Ev (∀ p, aboard C p → scales (freq C F B u p)) := by
  have er : Ev (FL.error < 1) := by unfold FL.error; price []
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
  filter_upwards [inner (h.spot hp).left,h.base.hom,h.corrected.output,er]
    with i hy hf hb e
  refine Pole.hom _ _ _ _ (hf _) fun η nz => ⟨?_,hb.scaling _ hy _ nz⟩
  intro z
  have c := hb.close _ hy _ nz
  rw [z,zero_sub,norm_neg] at c
  aprice [norm_pos_iff.mpr nz,e,c]

variable [Timing]

lemma jet {s : Hy Patch} {x ζ : Hy (V 4)} (hx : Roomy x) (hz : Nice ζ)
    (hp : Ev (aboard C (s.pt x))) :
    AllJetAt coarse 1 (over s (freq C F B u)) (x,ζ) := by
  have hy := (h.spot hp).left
  have hy' : Ev (‖here C (s.pt x)‖ ≤ 1) := by aprice [hy]
  let loc : Hy (V 4 → V 4) := fun x => here C (s.pt x)
  have j : AllJetAt coarse 1 loc x := h.here_jet hx hp
  have b : ‖(x,ζ)‖ ≲ 1 := by hprice [hx.size,hz.size]
  have d : AllJetAt coarse 1 (fun z => (loc z.1,flatFreq C (loc z.1) z.2)) (x,ζ) := by
    unfold flatFreq
    have j' : AllJetAt .base 1 C.J (loc x) := h.J hy'
    ajprice [b,j,j']
  unfold over freq
  have e := d.comp_left (h.profile_jet hy (h.flat hy' hz))
  exact e

end Live

/-! ### Transport estimate during a core visit -/

/-- Visit to a normalized shell point, keeping coordinates in both frames. -/
structure Visit (a : Hy Legs) (C : Hy Cabin) (F : Hy Weight) (g : Hy Gauge.MetricFn)
    (B : Hy Gauge.Momentum) (u : Hy (V 4 → ℝ)) (b : Bool)
    (p : Hy ESU) (ζ y ξ : Hy (V 4)) extends Live a C F g B u where
  hp : Ev (aboard C p)
  hs : Ev (onSide b p)
  hz : Ev (Key (cloth a b p) ζ)
  hy : Live.Inside y
  co : Ev (C.plot y = p)
  up : Ev (flatFreq C y ζ = ξ)

namespace Visit
variable {a : Hy Legs} {g : Hy Gauge.MetricFn} {B : Hy Gauge.Momentum} {u : Hy (V 4 → ℝ)}
variable {b : Bool} {p : Hy ESU} {ζ y ξ : Hy (V 4)}
variable (h : Visit a C F g B u b p ζ y ξ)
include h

lemma small : Ev (‖y‖ ≤ 1) := by aprice [h.hy]
lemma box : Ev (y ∈ FL.box) := h.hy.mono fun q => q.trans (by norm_num)
lemma shore : Shore (cloth a b p) ζ := h.deck.shore _ (h.hs.mono on_side) h.hz
lemma g_close : Ev (‖g y - ESU.eta‖ ≤ N ^ (-1000*kap)) :=
  (h.licensed.input.and h.box).mono fun q => q.1.small _ q.2
lemma time : Ev (ξ 0 = -1) :=
  (h.up.and h.hz).mono fun q => by rw [← q.1,flat_time,q.2.time]

variable [LocalGeoAPI]

lemma low : Ev (down C y ξ = ζ) := h.up.mono fun q => by rw [← q,down_flat]

variable [CabinAPI] [GoodSpan]

lemma cone_eq : Ev (cone g =ᶠ[𝓝 (y,ξ)] lifted C (H (cloth a b))) := by
  filter_upwards [h.same h.hp h.hs,h.hy,h.metric,h.valid.shape,h.prec] with i e t g v r
  rw [← e]
  have n : ∀ᶠ z : PS 4 in 𝓝 (y,ξ), ‖z.1‖ < 0.00002 :=
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds (t.trans_lt (by norm_num)))
  refine n.mono fun z hz => cone_lift _ (g hz.le) ?_ _
  exact abs_pos.mp ((by norm_num : (0:ℝ) < 0.9).trans (r.pole _ (box_dist v r hz.le)))

lemma key : Ev (Key (g y) ξ) := by
  filter_upwards [h.cone_eq,h.time,h.co,h.low,h.hz] with i e t c d z
  refine ⟨t,e.self_of_nhds.trans ?_⟩
  dsimp only [lifted]
  rw [c,d]; exact z.root

open scoped Years.TimePrice RM.BudgetPrice

variable [Sparse]

lemma ashore : Shore (g y) ξ :=
  ⟨near_iff.mpr (by price [h.g_close]),h.key.mono Key.sheet⟩

variable [DispersionAPI]

lemma usable : Ev (Gauge.usable (space ξ) ∧ 3 < ratio ξ) := by
  have r : Ev (0.4 ≤ rad (space ξ) ∧ rad (space ξ) ≤ 3) := h.ashore.wide.left
  have e : Ev (rad (space ξ)^2 = space ξ ⬝ᵥ space ξ) := .of_forall (rad_sq _)
  unfold Gauge.usable ratio
  have f : Ev (‖space ξ‖ ≤ rad (space ξ) ∧ rad (space ξ) ≤ √(3:ℕ) * ‖space ξ‖) :=
    .of_forall (Costs.radial _)
  have b : Ev (1/100 ≤ ‖space ξ‖ ∧ ‖space ξ‖ ≤ 100) := by
    aprice [r,f,(show √(3:ℕ) ≤ (2:ℝ) by rw [Real.sqrt_le_iff]; norm_num)]
  exact b.and (by aprice [e,r,h.time])

/-- Mapping the momentum over, correcting it and returning via
the flat shell approximation: still close to our starting point. -/
lemma momentum :
    ‖ζ - nullify (B (y,space ξ))‖ ≲ N ^ (-50*kap) := by
  let f : Mat 4 4 × V 3 → V 4 := fun z => rootCov z.1 .pos z.2
  have g' {G : Hy (Mat 4 4)} {η : Hy (V 3)} (c : Close G) (v : ‖η‖ ≐ 1) :
      Stable f (G,η) :=
    let ⟨_,hv,n⟩ := find_unit v
    ⟨_,c.prodMk hv, RootOpen.cd_rootCov (by exact eta_reg.base)
      _ contDiffAt_fst contDiffAt_snd n⟩
  have v := h.ashore.spatial
  have back := h.back h.hy v
  have d := (g' (.const _) back.1).diff (g' h.ashore.1 v)
  have e : Ev (f (g y, space ξ) = ξ) := by
    filter_upwards [h.key] with i k
    dsimp only [f,rootCov,Sense.val]
    rw [one_mul, ← eq_neg_of_add_eq_zero_left k.root,vecT_space]
  have q : Ev (ζ - nullify (B (y,space ξ)) =
      (ζ-flatFreq C y ζ) - (f (ESU.eta,B (y,space ξ))-f (g y,space ξ))) :=
    (h.up.and e).mono fun q => by rw [q.1,q.2,sub_sub_sub_cancel_right]; rfl
  simp only [Prod.mk_sub_mk] at d
  have r : Ev (‖ESU.eta-g y‖ ≤ N ^ (-1000*kap)) :=
    h.g_close.mono fun q => by rw [norm_sub_rev]; exact q
  hprice [r,back.2,d,sz q,h.flat_small h.small h.shore.nice]

/-- View thus gives a value close to the local base value. -/
lemma compare :
    F p ζ - view C F (B (y,space ξ)) ≲[faint] N ^ (-50*kap) := by
  let v : Hy (V 4) := nullify (B (y,space ξ))
  have d := mvt (x := (C.coord y,ζ)) (y := (C.seat,v))
    (b := faint) (A := 1) (f := over C.s F) fun z hz => by
      have near : Nice z.2 := h.shore.nice.near (by
        have r := segment_start (hz.mono snd_segment)
        dsimp only [v] at r
        price [r,h.momentum])
      exact h.base.jet C.s _ _
        ((h.loc h.small).segment h.seat (hz.mono fst_segment)) near
  have e : Ev (F p ζ - view C F (B (y,space ξ)) =
      over C.s F (C.coord y,ζ) - over C.s F (C.seat,v)) := by
    filter_upwards [h.co,h.seated] with i c s
    dsimp only [over]
    rw [s, ← c]; rfl
  simp only [v,Prod.mk_sub_mk] at d e
  hprice [d,e,h.momentum,h.near_seat h.small]

lemma viewJ : AllJetAt faint 1 (view C F) (B (y,space ξ)) :=
  h.view_jet (h.back h.hy h.ashore.spatial).1

lemma forward :
    Ev (0 < view C F (B (y,space ξ))) ∧ view C F (B (y,space ξ)) ≐[faint] 1 := by
  price [h.base.pole p ζ (h.pole h.hp) h.shore.nice,h.compare,h.viewJ.val]

lemma main_eq :
    Ev (main C F B u =ᶠ[𝓝 (y,ξ)] lifted C (freq C F B u)) := by
  filter_upwards [h.valid.shape,h.usable.right,h.ashore.nice.neg] with i v r n using
    main_lift _ _ _ _ v.pos r n.ne

omit [LocalGeoAPI] [CabinAPI] [GoodSpan] [Sparse] [DispersionAPI] in
lemma small_u : Ev (|u y| ≤ N ^ (-30*kap)) :=
  h.good.small.mono fun q => q y

lemma cost :
    Ev (|freq C F B u p ζ - F p ζ| ≤ N ^ (-10*kap)) := by
  have e : Ev (freq C F B u p ζ - F p ζ =
      - (F p ζ - view C F (B (y,space ξ))) - u y * view C F (B (y,space ξ))) := by
    filter_upwards [h.main_eq,h.co,h.low] with i m c d
    have t := m.self_of_nhds
    dsimp only [main,lifted] at t
    rw [c,d] at t; rw [← t]
    ring
  price [h.compare,h.small_u,h.forward,e]

variable [SymbolAlg] [Timing]

lemma identity :
    Ev (C.R * ride (cloth a b) (freq C F B u) p ζ =
      -(fderiv ℝ u y (rootRay (g y) .pos (space ξ))) * view C F (B (y,space ξ)) +
        (1-u y) * fderiv ℝ (view C F) (B (y,space ξ)) (FL.drift g .pos B y (space ξ))) := by
  have hp : Ev (aboard C (C.plot y)) :=
    (h.hp.and h.co).mono fun q => by rw [q.2]; exact q.1
  have j := h.jet (s := C.s) (h.loc h.small) h.shore.nice hp
  have nz : Ev (‖space ξ‖ ≠ 0) := by aprice [h.ashore.spatial]
  filter_upwards [h.deck.clean b h.shore,cd1 j,h.co,h.low,h.cone_eq,h.main_eq,
    h.ashore.1.ev eta_reg.base.eventually,nz,h.licensed.input,h.box,
    cd1 h.viewJ,cd1 (h.back_jet h.hy h.ashore.spatial),cd1 (h.good.jet y)]
    with i c j co lo e m r n inp box v k w
  rw [← co,← lo] at c ⊢
  rw [← lo] at j
  rw [transport _ c j e m]
  exact main_diff _ _ _ _ (r.reg (inp.symm _ box)) (norm_ne_zero_iff.mp n)
    ((inp.smooth _ box).of_le (by simp)) (v.differentiableAt one_ne_zero)
    (k.differentiableAt one_ne_zero) (w.differentiableAt one_ne_zero)

/-- Applying gauge gain to the exact drift identity. -/
lemma gain :
    Ev (C.R * ride (cloth a b) (freq C F B u) p ζ ≤ N ^ (-50*kap)) := by
  have g' := (h.good.gain.and (h.hy.and h.usable.left)).mono fun q =>
    q.1 y (q.2.1.trans (by norm_num)) _ q.2.2
  hprice [h.identity,g',h.forward,h.small_u,h.viewJ.fderiv.val]

end Visit

/-! ### Core ticket -/

variable [Sparse] [LocalGeoAPI] [CabinAPI] [GoodSpan] [DispersionAPI] [Timing]

open scoped Years.TimePrice RM.BudgetPrice in
lemma Live.ready [SymbolAlg] {a : Hy Legs} {g : Hy Gauge.MetricFn}
    {B : Hy Gauge.Momentum} {u : Hy (V 4 → ℝ)}
    (h : Live a C F g B u) :
    Ready a C F ⟨freq C F B u, dues C, 1⟩ where
  charge := dues_charge h.valid
  wall := h.wall _ _
  hom := h.hom
  jet _ _ _ := fun hx hz hp => h.jet hx hz hp
  trip b p ζ hp hs hz := by
    have t : Visit a C F g B u b p ζ (here C p) (flatFreq C (here C p) ζ) :=
      ⟨h,hp,hs,hz,(h.spot hp).left,(h.spot hp).right,.of_forall rfl⟩
    have f := h.base.pole _ _ (h.pole hp) t.shore.nice
    refine ⟨f.2,f.1.and (t.cost.and ?_)⟩
    have d := ((dues_charge h.valid).floor.and hp).mono fun q => q.1 _ q.2
    dsimp only
    price [t.gain,d,radius h.valid,f.1,iota_pos,sigma_rate]

end Pole

public lemma ride_congr {g g' : ESU → Mat 4 4} {p : ESU} (h : g =ᶠ[𝓝 p] g')
    (F : Weight) (ζ : V 4) : ride g F p ζ = ride g' F p ζ := by
  have v : H g p = H g' p := by unfold H; rw [h.self_of_nhds]
  have d (i : Fin 4) :
      Ederiv i (fun p => H g p ζ) p = Ederiv i (fun p => H g' p ζ) p := by
    have e : (fun p => H g p ζ) =ᶠ[𝓝 p] (fun p => H g' p ζ) :=
      h.mono fun _ q => by dsimp only [H]; rw [q]
    unfold Ederiv frD
    rw [mderiv_congr e]
  simp only [ride,poisson,d,v]

variable [Request] [Design]

section
variable [Scene] [Pace] [Stage] {a : Hy Legs} {C : Hy Cabin} {F : Hy Weight}

/-- Readiness follows from eventual equality of tickets. -/
public lemma Ready.congr {T T' : Hy Ticket} (h : Ready a C F T)
    (e : Ev (T' = T)) : Ready a C F T' where
  charge := {
    small := fun t ht => ((h.charge.small t ht).and e).mono fun q => by rw [q.2]; exact q.1
    jet := fun t ht => (h.charge.jet t ht).congr
      (e.mono fun q => .of_forall fun _ => by rw [q])
    nonneg := (h.charge.nonneg.and e).mono fun q => by rw [q.2]; exact q.1
    floor := (h.charge.floor.and e).mono fun q => by rw [q.2]; exact q.1
  }
  wall := (h.wall.and e).mono fun q => by rw [q.2]; exact q.1
  hom := (h.hom.and e).mono fun q => by rw [q.2]; exact q.1
  jet s x ζ hx hz hp :=
    (h.jet s x ζ hx hz hp).congr (e.mono fun q => .of_forall fun _ => by rw [q])
  trip b p ζ hp hs hz :=
    let t := h.trip b p ζ hp hs hz
    ⟨t.1,(t.2.and e).mono fun q => by rw [q.2]; exact q.1⟩

end

namespace Pole

/-- Deterministic core ticket, given a phase correction factory. -/
public def ticket [Moment] [Horizon] [Tempo] [StagePt]
    (maker : FL.Factory) (a : Legs) (C : Cabin) (g : Gauge.MetricFn) (F : Weight) :
    Ticket := by
  classical
  let B := maker C.Λ g .pos
  exact ⟨if Still a C then F else freq C F B (Gauge.clock g B), dues C, 1⟩

variable [Scene] [Pace] [Stage] [Span] {a : Hy Legs} {C : Hy Cabin}
variable {F : Hy Weight}

open scoped RM.BudgetPrice

variable [Sparse] [Timing] [GoodSpan] [CabinAPI]

lemma bare (h : Setup C F) (ha : Ev (Still a C)) : Ready a C F ⟨F, dues C, 1⟩ where
  charge := dues_charge h.valid
  wall := h.wall _ _
  hom := h.base.hom.mono fun q p _ => q p
  jet s x ζ hx hz _ := by dsimp only; jprice [h.base.jet s x ζ hx hz]
  trip b p ζ hp hs hz := by
    have e : Ev (cloth a b =ᶠ[𝓝 p] splitMetric b) := by
      filter_upwards [h.same hp hs,ha,h.valid.shape,hp] with i e q v w
      rw [← e]
      filter_upwards [w.eventually v.pos] with t ht
      have r : a (face C.c) t = splitSolder (face C.c) t := sub_eq_zero.mp (q t ht)
      rw [cloth,r]; rfl
    have sh := (hz.and e).mono fun q =>
      (show Sheet (splitMetric b p) ζ by rw [← q.2.self_of_nhds]; exact q.1.sheet)
    have f := h.base.high b p ζ hs sh
    refine ⟨f.2,f.1.and ?_⟩
    dsimp only
    filter_upwards [hs,sh,cabin_hearth h.valid hp,h.base.drift,sigma_rate.1,f.1,
      (dues_charge h.valid).nonneg,e] with i hs sh ht d s f u e
    rw [ride_congr e]
    aprice [d b p ζ hs ht sh,s,f,u p.1,N_pos,iota_pos]

variable [LocalGeoAPI] [SymbolAlg] [DispersionAPI]

/-- Core modification, including transport and wall estimates. -/
public theorem ready (base : Base F) (deck : Deck a)
    {g : Hy Gauge.MetricFn} (load : Load a C g) (core : Ev C.Core)
    {maker : Hy FL.Factory}
    (hm : FL.Licensed C.Λ g → FL.Corrected g .pos (maker C.Λ g .pos)) :
    Ready a C F (ticket maker a C g F) := by
  have q : Setup C F := ⟨load.valid, core, base⟩
  by_cases e : Ev (Still a C)
  · exact (bare q e).congr (e.mono fun h => by simp [ticket,h])
  have ne := ev_not.mpr e
  obtain ⟨l,t⟩ := load.core core ne
  let B : Hy Gauge.Momentum := maker C.Λ g .pos
  have d : Gauge.Stock C.Λ g B := by
    refine ⟨l,hm l,fun y hy => (q.model_jet hy deck).congr ?_⟩
    filter_upwards [hy,t] with i hy t
    exact (continuous_norm.continuousAt.eventually
      (gt_mem_nhds (show ‖y‖ < 0.00002 from lt_of_le_of_lt hy (by norm_num)))).mono
        fun z hz => t hz.le
  have h : Live a C F g B (Gauge.clock g B) := ⟨q,deck,l,t,hm l,d.good⟩
  exact h.ready.congr (ne.mono fun n => by simp [ticket,n,B])

end Pole

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Hour
