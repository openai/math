module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Loading
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PolarMotion

/-!
# Room and cell

Fixed parameters and one address. Cells are the closed boxes inside the
address chart. Analyticity (`RigOn`) from uniform derivative symbol bounds
on a cell; applications to the chart, its shifts, pitched phases and
their variation on shifts. The cells are external and clopen. We
take exact images under the address map and modulo the spool period,
and lift small translations and leaf motions from there, also analytically.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.Tropical OAI.LinearAlgebra.CrossProduct
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField Asymptotic.Wind Set Filter Function
open scoped Topology FastCol FastMatrix

variable [Scale]

lemma Address.Works.tighten {a : Address} {K d h G H}
    (w : a.Works K d h G) (he : h ≤ H) (HG : H ≤ G) :
    a.Works K d H H := by
  have sub := SupplementaryPaths.widths_antitone (one_pos.trans_le w.hd)
    (one_pos.trans_le w.hh) le_rfl he
  refine { w with
    hh := w.hh.trans he
    boxes := fun b _ hp _ hx => w.boxes b hp (sub hx)
    jet := fun b _ hp => (w.jet b hp).mono_set sub
    leaf := fun b => ?_ }
  obtain ⟨T, tp, hl⟩ := w.leaf b
  exact ⟨T, tp, fun p hp t ht hs => (hl p hp t ht hs).trans (by trop [w.hh, w.hd, he, HG])⟩

/-- One of the two spool rooms, bundling rates and address. -/
structure Room where
  d : ℝ
  H : ℝ
  a : Address
  K : Set AsymptoticVector3
  w : a.Works K d H H
  b : Bool

namespace Room

variable (R : Room)

abbrev zone := R.a.zone R.b
abbrev q := R.a.q R.b
abbrev k := R.a.k

abbrev wide := widths R.d R.H
/-- Spool width for slow envelopes. -/
abbrev r := (R.d * R.H)⁻¹
def leaf := (R.w.leaf R.b).choose

lemma periodic : R.leaf.Periodic := (R.w.leaf R.b).choose_spec.1
lemma openZone : IsOpen R.zone := (R.w.openRep _).isOpen
lemma reg : RegularOn R.q R.zone := R.w.reg _
lemma inj {x y} : x ∈ R.zone → y ∈ R.zone → Same (R.q x) (R.q y) → x = y :=
  R.w.inj R.b

lemma nk : ‖R.k‖ = R.d ^ 2 := R.w.gearing
lemma axial {x y} : x ∈ R.zone → y ∈ R.zone →
    R.q x 2 - R.q y 2 = R.k * (x 2 - y 2) := R.w.axial _

@[scoped trop_rule] theorem d_trigger : Trop.Trigger R.d (1 ≤ R.d) := R.w.hd
@[scoped trop_rule] theorem H_trigger : Trop.Trigger R.H (1 ≤ R.H) := R.w.hh

lemma dpos : 0 < R.d := one_pos.trans_le R.w.hd
lemma Hpos : 0 < R.H := one_pos.trans_le R.w.hh
lemma rp : 0 < R.r := inv_pos.mpr (mul_pos R.dpos R.Hpos)
lemma r1 : R.r ≤ 1 := by unfold r; trop
lemma kne : R.k ≠ 0 := norm_pos_iff.mp (by rw [R.nk]; exact pow_pos R.dpos _)

open SupplementaryPaths in
lemma gauge : ∃ A : AsymptoticVector3 ≃L[𝓡] AsymptoticVector3, ∀ v, ‖A v‖ ≤ 1 ↔ v ∈ R.wide := by
  have t := tariffRate.pos R.dpos R.Hpos
  choose k hk using fun i => NormSurj.exists_eq (K := 𝓡) (t i)
  have ne i : k i ≠ 0 := norm_pos_iff.mp (by rw [hk]; exact t i)
  exact ⟨(LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfNeZero 𝓡 𝓡 _ (ne i)).toContinuousLinearEquiv, fun _ =>
    ⟨cap_widths R.dpos R.Hpos (fun i => (hk i).ge), widths_cap R.dpos R.Hpos (fun i => (hk i).le)⟩⟩

lemma disk : IsDisk R.wide := by
  obtain ⟨A, h⟩ := R.gauge
  have e : R.wide = A ⁻¹' Metric.closedBall 0 1 := by ext; simp [h]
  rw [e]
  exact (IsDisk.closedBall zero_le_one).preimage A.toContinuousLinearMap

lemma wide_nhds : R.wide ∈ 𝓝 0 :=
  have o : IsOpen R.wide := by simpa [box] using SupplementaryPaths.box_open R.dpos R.Hpos 0
  o.mem_nhds R.disk.zero

end Room

open scoped Room

/-- One cell of the partition of the zone by boxes. -/
@[ext] structure Cell (R : Room) where
  S : Set AsymptoticVector3
  nonempty : S.Nonempty
  here : S ⊆ R.zone
  mem_iff {x y} : x ∈ S → (y ∈ S ↔ y - x ∈ R.wide)

def Room.cell (R : Room) {p} (hz : p ∈ R.zone) : Cell R where
  S := box R.d R.H p
  here := R.w.boxes _ hz
  nonempty := ⟨p, by simpa [box] using R.disk.zero⟩
  mem_iff {x y} (hx : x - p ∈ R.wide) :=
    ⟨fun hy => sub_sub_sub_cancel_right y x p ▸ R.disk.sub hy hx,
     fun hy => show y - p ∈ R.wide from sub_add_sub_cancel y x p ▸ R.disk.add hy hx⟩

variable {R : Room}

lemma Room.mem_cell (R : Room) {p} (hz : p ∈ R.zone) :
    p ∈ (R.cell hz).S := by
  change _ - _ ∈ R.wide
  simpa using R.disk.zero

namespace Cell

variable (C : Cell R) {x y v : AsymptoticVector3}

lemma self_box (hx : x ∈ C.S) : C.S = box R.d R.H x :=
  Set.ext fun _ => C.mem_iff hx

lemma eq {C D : Cell R} (hx : x ∈ C.S) (hx' : x ∈ D.S) : C = D :=
  Cell.ext ((C.self_box hx).trans (D.self_box hx').symm)

lemma sub (hx : x ∈ C.S) (hy : y ∈ C.S) : x - y ∈ R.wide := (C.mem_iff hy).mp hx
lemma add (hx : x ∈ C.S) (hv : v ∈ R.wide) : x + v ∈ C.S :=
  (C.mem_iff hx).mpr (by simpa using hv)

lemma region : DiscRegion 𝓡 C.S R.wide :=
  ⟨R.wide_nhds, fun _ _ hx hv _ ht => C.add hx (R.disk.smul ht.le hv)⟩

lemma isOpen : IsOpen C.S := C.region.isOpen
lemma reg : RegularOn R.q C.S := R.reg.mono C.here
lemma axial (hx : x ∈ C.S) (hy : y ∈ C.S) :
    R.q x 2 - R.q y 2 = R.k * (x 2 - y 2) := R.axial (C.here hx) (C.here hy)

end Cell

/-! ## View in box units -/

namespace Cell

variable (C : Cell R)
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]
variable {f : AsymptoticVector3 → Y} {B : ℝ}

variable [CompleteSpace Y] [IsUltrametricDist Y]

-- Composition on the anisotropic box, by changing to unit-ball coordinates.
lemma rig_disc (h : DiscMap 𝓡 C.S R.wide f B) : RigOn f C.S := by
  obtain ⟨A, hA⟩ := R.gauge
  have pull {v} (hv : ‖v‖ ≤ 1) : A.symm v ∈ R.wide :=
    (hA _).mp (by rw [A.apply_symm_apply]; exact hv)
  intro p dp hp
  have h0 := hp 0 (by simp)
  have disc : DiscMap 𝓡 (Metric.ball 0 1) {v | ‖v‖ ≤ 1} (fun x => f (p 0 + A.symm x)) B := by
    intro x hx v hv
    simp only [map_add, map_smul, ← add_assoc]
    exact h (C.add h0 (pull (mem_ball_zero_iff.mp hx).le)) (pull hv)
  have shift : BDisc (fun t => A (p t - p 0)) 1 :=
    ((dp.sub (.const _)).map A.toContinuousLinearMap).bdisc
      (fun t ht => (hA _).mpr (C.sub (hp t ht) h0))
  simpa only [A.symm_apply_apply, add_sub_cancel] using
    (disc.bdisc_comp (discRegion_ball one_pos le_rfl) shift (by simp)).disc

lemma rig (hr : RegularOn f C.S) (hj : ∀ x ∈ C.S, JetBound R.wide f x B) : RigOn f C.S :=
  C.rig_disc (DiscMap.of_cjet C.region hr hj)

lemma hor_disc : DiscMap 𝓡 C.S R.wide (hor ∘ R.q) 1 :=
  DiscMap.of_cjet C.region (C.reg.clm hor) (fun _ hx => R.w.jet _ (C.here hx))

lemma rig_q : RigOn R.q C.S := by
  have h := C.rig_disc C.hor_disc
  obtain ⟨p, hp⟩ := C.nonempty
  have v : RigOn (fun x => R.q x 2) C.S :=
    ((RigOn.const (R.q p 2)).add ((RigOn.const R.k).mul
      ((rigOn_apply 2).sub (.const (p 2))))).congr
      (fun _ hx => by dsimp only; rw [← C.axial hx hp, add_sub_cancel])
  exact ((h.prodMk v).map pair3).congr (fun _ _ => mk3_hor _)

end Cell

/-! ## Pitched phase estimates -/

namespace Cell

/-- A phase with horizontal and vertical frequency caps `F` and `Z`.
The phase can be large in value. -/
structure PitchBound (C : Cell R) (ψ : AsymptoticVector3 → 𝓡) (F Z : ℝ) : Prop where
  reg : RegularOn ψ C.S
  bounds : ∀ x ∈ C.S,
    JetBound R.wide (hor ∘ cgrad univ ψ) x F ∧ JetBound R.wide (fun y => cgrad univ ψ y 2) x Z

namespace PitchBound

variable {C : Cell R} {ψ : AsymptoticVector3 → 𝓡} {F Z : ℝ} {x y : AsymptoticVector3}

lemma cdJet (b : C.PitchBound ψ F Z) (hx : x ∈ C.S) (v) :
    JetBound R.wide (dirDerivWithin univ v ψ) x (max (‖hor v‖ * F) (‖v 2‖ * Z)) := by
  have eq : dirDerivWithin univ v ψ = fun t =>
      hor v ⬝ᵥ hor (cgrad univ ψ t) + v 2 * cgrad univ ψ t 2 :=
    funext fun t => by rw [← dotProduct_cgrad, dotProduct_hor]
  rw [eq]
  obtain ⟨h, vb⟩ := b.bounds _ hx
  exact ((JetBound.const _).dot h).add ((JetBound.const _).mul vb)

lemma lip (b : C.PitchBound ψ F Z) (hx : x ∈ C.S) (hy : y ∈ C.S) :
    ‖ψ x - ψ y‖ ≤ max (‖hor (x - y)‖ * F) (‖(x - y) 2‖ * Z) := by
  have seg (t) (ht : t ∈ Icc (0 : 𝓡) 1) : y + t • (x - y) ∈ C.S :=
    C.add hy (R.disk.smul (by simpa using dc_norm_step (Icc_subset_uIcc ht)) (C.sub hx hy))
  conv_lhs => rw [← add_sub_cancel y x]
  refine b.reg.ni.segment_le b.reg.diff seg (fun t ht => ?_)
  rw [dirDerivWithin_of_mem_nhds (C.isOpen.mem_nhds (seg t ht))]
  exact (b.cdJet (seg t ht) _).norm

private lemma size (b : C.PitchBound ψ F Z) {v : AsymptoticVector3} (hv : v ∈ R.wide) :
    max (‖hor v‖ * F) (‖v 2‖ * Z) ≤ max (R.H⁻¹ * F) ((R.d ^ 2)⁻¹ * Z) :=
  let ⟨_, hx⟩ := C.nonempty
  max_le_max
    (mul_le_mul_of_nonneg_right hv.1 (b.bounds _ hx).1.nonneg)
    (mul_le_mul_of_nonneg_right hv.2 (b.bounds _ hx).2.nonneg)

lemma variation (b : C.PitchBound ψ F Z) (hx : x ∈ C.S) (hy : y ∈ C.S) :
    ‖ψ x - ψ y‖ ≤ max (R.H⁻¹ * F) ((R.d ^ 2)⁻¹ * Z) :=
  (b.lip hx hy).trans (b.size (C.sub hx hy))

lemma rig (b : C.PitchBound ψ F Z) : RigOn ψ C.S := by
  obtain ⟨y, hy⟩ := C.nonempty
  refine C.rig b.reg (B := max _ ‖ψ y‖) fun x hx =>
    JetBound.of_dirDerivWithin (b.reg.regAt (C.isOpen.mem_nhds hx)) ?_
      (fun v hv => (b.cdJet hx v).mono (le_max_of_le_left (b.size hv)))
  conv_lhs => rw [← sub_add_cancel (ψ x) (ψ y)]
  exact um_add (le_max_of_le_left (b.variation hx hy)) (le_max_right ..)

lemma unit (b : C.PitchBound ψ R.H (R.d ^ 2)) (hx : x ∈ C.S) (hy : y ∈ C.S) :
    ‖ψ x - ψ y‖ ≤ 1 := by
  simpa [R.Hpos.ne', R.dpos.ne'] using b.variation hx hy

end PitchBound

/-- A phase whose horizontal frequency dominates horizontal cost
on this cell, and will become dominant also over vertical frequency
(up to ties) upon folding into spool coordinates. -/
structure Fast (C : Cell R) (ψ : AsymptoticVector3 → 𝓡) (F : ℝ) : Prop where
  high : R.H < F
  pitch : C.PitchBound ψ F (F * R.d ^ 3)
  grad : ∀ x ∈ C.S, ‖hor (cgrad univ ψ x)‖ = F

end Cell

/-! ## Block-triangular Jacobian -/

open scoped Matrix Matrix.Norms.Elementwise

namespace Room

variable (R : Room) {p : AsymptoticVector3}

lemma regAt (hp : p ∈ R.zone) : RegularAt R.q p :=
  R.reg.regAt (R.openZone.mem_nhds hp)

lemma dirDerivWithin_axial (hp : p ∈ R.zone) (v) :
    dirDerivWithin univ v R.q p 2 = R.k * v 2 := by
  let L : AsymptoticVector3 →L[𝓡] 𝓡 := R.k • ContinuousLinearMap.proj 2
  have h : (fun x => R.q x 2) =ᶠ[𝓝 p] fun x => L x + (R.q p 2 - R.k * p 2) := by
    filter_upwards [R.openZone.mem_nhds hp] with x hx
    rw [sub_eq_iff_eq_add.mp (R.axial hx hp), mul_sub, sub_add_eq_add_sub, add_sub_assoc]
    rfl
  rw [← (R.regAt hp).cdr.dirDerivWithin_apply, dirDerivWithin, fderivWithin_univ,
    h.fderiv_eq, fderiv_add_const, L.fderiv]
  rfl

abbrev jac := jacobianWithin univ R.q

lemma jac_axial (hp : p ∈ R.zone) (v) : (R.jac p *ᵥ v) 2 = R.k * v 2 := by
  rw [jacobianWithin_mulVec]; exact R.dirDerivWithin_axial hp _

lemma row (hp : p ∈ R.zone) :
    (R.jac p)ᵀ *ᵥ asymptoticUnitVec 2 = R.k • asymptoticUnitVec 2 := by
  rw [asymptoticUnitVec, Matrix.mulVec_single_one]
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  change dirDerivWithin univ (asymptoticUnitVec i) R.q p 2 = _
  rw [R.dirDerivWithin_axial hp]
  congr 1
  simp [asymptoticUnitVec, Pi.single_apply, eq_comm]

lemma scale (hp : p ∈ R.zone) {v : AsymptoticVector3} (hv : v 2 = 0) :
    ‖R.jac p *ᵥ v‖ = R.d⁻¹ * ‖v‖ := by
  rw [jacobianWithin_mulVec]; exact R.w.scale _ hp _ hv

lemma solve (hp : p ∈ R.zone) (v) : (R.jac p *ᵥ v) 2 = 0 →
    v 2 = 0 ∧ ‖v‖ = R.d * ‖R.jac p *ᵥ v‖ := by
  rw [R.jac_axial hp]
  intro h
  have hv := (mul_eq_zero.mp h).resolve_left R.kne
  exact ⟨hv, by rw [R.scale hp hv, mul_inv_cancel_left₀ R.dpos.ne']⟩

lemma unit (hp : p ∈ R.zone) : IsUnit (R.jac p).det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply n; simpa [e] using (R.solve hp v (by rw [e]; rfl)).2

lemma cancel (hp : p ∈ R.zone) (v) : R.jac p *ᵥ ((R.jac p)⁻¹ *ᵥ v) = v :=
  mulVec_inv _ (R.unit hp) _

lemma inverse (hp : p ∈ R.zone) {v : AsymptoticVector3} (hv : v 2 = 0) :
    ((R.jac p)⁻¹ *ᵥ v) 2 = 0 ∧ ‖(R.jac p)⁻¹ *ᵥ v‖ = R.d * ‖v‖ := by
  revert hv
  simpa only [R.cancel hp] using R.solve hp ((R.jac p)⁻¹ *ᵥ v)

/-- The Jacobian has horizontal scale d⁻¹; the determinant combines
horizontal area scaling with the axial scaling d². -/
lemma det_jac (hp : p ∈ R.zone) : ‖(R.jac p).det‖ = 1 := by
  have h0 : (asymptoticUnitVec 0 : AsymptoticVector3) 2 = 0 := rfl
  have h1 : (asymptoticUnitVec 1 : AsymptoticVector3) 2 = 0 := rfl
  have e2 : (asymptoticUnitVec 0 : AsymptoticVector3) ⨯₃ asymptoticUnitVec 1 =
    asymptoticUnitVec 2 := cross_asymptoticUnitVec 2
  -- For upper and lower bounds respectively, take cross products
  -- of the horizontal columns of the Jacobian and of its inverse.
  apply le_antisymm
  · have e := adj_mulVec (R.jac p)ᵀ (asymptoticUnitVec 2)
    rw [Matrix.det_transpose, R.row hp, Matrix.mulVec_smul] at e
    have b := norm_crossProduct_le (R.jac p *ᵥ asymptoticUnitVec 0) (R.jac p *ᵥ asymptoticUnitVec 1)
    rw [CrossMatrix.cross_mulVec, e2, R.scale hp h0, R.scale hp h1,
      norm_asymptoticUnitVec, norm_asymptoticUnitVec] at b
    apply_fun norm at e
    rw [norm_smul, R.nk, norm_smul, norm_asymptoticUnitVec] at e
    trop [e, b]
  · have e := transpose_cross_pair (R.jac p)
      ((R.jac p)⁻¹ *ᵥ asymptoticUnitVec 0) ((R.jac p)⁻¹ *ᵥ asymptoticUnitVec 1)
    have b := norm_crossProduct_le ((R.jac p)⁻¹ *ᵥ asymptoticUnitVec 0)
      ((R.jac p)⁻¹ *ᵥ asymptoticUnitVec 1)
    rw [R.cancel hp, R.cancel hp, e2, R.row hp] at e
    rw [(R.inverse hp h0).2, (R.inverse hp h1).2, norm_asymptoticUnitVec, norm_asymptoticUnitVec] at b
    apply_fun norm at e
    rw [norm_smul, R.nk, norm_asymptoticUnitVec, norm_smul] at e
    trop [e, b]

lemma reg_inv : RegularOn (fun p => (R.jac p)⁻¹) R.zone :=
  (R.reg.jacobianWithin_univ R.openZone).matInv (fun _ hp => (R.unit hp).ne_zero)

end Room

namespace Cell

variable (C : Cell R)

lemma rig_dirDerivWithin (v : AsymptoticVector3) : RigOn (dirDerivWithin univ v R.q) C.S := by
  obtain ⟨_, h, _⟩ := C.hor_disc.exists_cds C.region (C.reg.clm hor).ni [v]
  change DiscMap 𝓡 C.S R.wide (dirDerivWithin univ v (hor ∘ R.q)) _ at h
  refine (((C.rig_disc h).prodMk (.const (R.k * v 2))).map pair3).congr fun p hp => ?_
  change mk3 (dirDerivWithin univ v (fun p => hor (R.q p)) p) (R.k * v 2) = _
  rw [(R.regAt (C.here hp)).cdr.dirDerivWithin_clm, ← R.dirDerivWithin_axial (C.here hp), mk3_hor]

lemma rig_jac : RigOn R.jac C.S := fun _ dp hp =>
  Disc.of_entry fun i j => (C.rig_dirDerivWithin (asymptoticUnitVec j) dp hp).apply i

lemma rig_inv : RigOn (fun p => (R.jac p)⁻¹) C.S := fun _ dp hp =>
  (C.rig_jac dp hp).matInv_of_norm_le fun z hz => by
    rw [R.det_jac (C.here (hp z hz)), R.det_jac (C.here (hp 0 (by simp)))]

end Cell

variable {p h : AsymptoticVector3}

/-! ## Solve small translations -/

namespace Room

variable (R : Room)

/-- Shift corresponding to axial move `t`. -/
def up (t : 𝓡) := shift (t / R.k)

/-- After the axial move, solve the horizontal affine problem. -/
def step (h p : AsymptoticVector3) :=
  let p' := R.up (h 2) p
  (R.jac p')⁻¹ *ᵥ (R.q p + h - R.q p')

/-- Translate in the spool coordinates and lift to material labels. -/
def slide (h p : AsymptoticVector3) := R.up (h 2) p + R.step h p

lemma up_diff (t : 𝓡) (p : AsymptoticVector3) :
    R.up t p = p + t • mk3 0 R.k⁻¹ := by
  rw [up, shift, ← mk3_smul, smul_zero, div_eq_mul_inv]

lemma vertical : mk3 0 R.k⁻¹ ∈ R.wide := by
  constructor
  · rw [hor_mk3, norm_zero]; exact inv_nonneg.mpr R.Hpos.le
  · rw [mk3_two, norm_inv, R.nk]

end Room

namespace Cell

variable (C : Cell R) {t : 𝓡}

lemma up (hp : p ∈ C.S) (ht : ‖t‖ < 1) : R.up t p ∈ C.S := by
  rw [R.up_diff]
  exact C.region.add_smul hp R.vertical ht

lemma up_small (hp : p ∈ C.S) (ht : ‖t‖ < 1) :
    ‖hor (R.q (R.up t p)) - hor (R.q p)‖ ≤ ‖t‖ := by
  rw [R.up_diff]
  simpa using (C.hor_disc hp R.vertical).norm_sub_le ht (y := 0) (by simp)

lemma up_h (hp : p ∈ C.S) (hh : ‖h‖ < R.r) : R.up (h 2) p ∈ C.S :=
  C.up hp ((norm_le_pi_norm h 2).trans_lt (hh.trans_le R.r1))

lemma step (hp : p ∈ C.S) (hh : ‖h‖ < R.r) :
    R.step h p 2 = 0 ∧ ‖hor (R.step h p)‖ ≤ R.d * ‖h‖ := by
  have hu := C.up_h hp hh
  have v : (R.q p + h - R.q (R.up (h 2) p)) 2 = 0 := by
    rw [Pi.sub_apply, Pi.add_apply, sub_eq_iff_eq_add.mp (C.axial hu hp),
      Room.up, shift, Pi.add_apply, mk3_two, add_sub_cancel_left,
      mul_div_cancel₀ _ R.kne, add_comm, sub_self]
  obtain ⟨horz, eq⟩ := R.inverse (C.here hu) v
  have hv := norm_le_pi_norm h 2
  have hb := (C.up_small hp (hv.trans_lt (hh.trans_le R.r1))).trans hv
  refine ⟨horz, (norm_hor_le _).trans (eq.trans_le (mul_le_mul_of_nonneg_left ?_ R.dpos.le))⟩
  rw [norm_asymptoticVector3, v, norm_zero, map_sub, map_add, add_comm, ← sub_sub_eq_add_sub]
  exact max_le (um_sub (norm_hor_le h) hb) (norm_nonneg _)

lemma slide (hp : p ∈ C.S) (hh : ‖h‖ < R.r) : R.slide h p ∈ C.S := by
  obtain ⟨horz, le⟩ := C.step hp hh
  refine C.add (C.up_h hp hh) ⟨le.trans (by unfold Room.r at hh; trop [hh]), ?_⟩
  rw [horz, norm_zero]; positivity

lemma slide_eq (hp : p ∈ C.S) (hh : ‖h‖ < R.r) :
    R.q (R.slide h p) = R.q p + h := by
  have hu := C.here (C.up_h hp hh)
  have e := R.w.flat _ hu (C.here (C.slide hp hh))
    (by simp [Room.slide, (C.step hp hh).1])
  refine (sub_eq_iff_eq_add.mp e).trans ?_
  change dirDerivWithin univ _ R.q _ + R.q _ = _
  rw [Room.slide, add_sub_cancel_left, ← jacobianWithin_mulVec,
    show jacobianWithin univ R.q = R.jac from rfl, Room.step, R.cancel hu, sub_add_cancel]

lemma neg_slide (hp : p ∈ C.S) (hh : ‖h‖ < R.r) :
    R.slide (-h) (R.slide h p) = p := by
  have hn : ‖-h‖ < R.r := (norm_neg _).trans_lt hh
  refine R.inj (C.here (C.slide (C.slide hp hh) hn)) (C.here hp) ?_
  rw [C.slide_eq (C.slide hp hh) hn, C.slide_eq hp hh, add_neg_cancel_right]
  exact Same.refl _

/-- Fast phase variation at spindle displacement scale. -/
lemma Fast.slide_le {C : Cell R} {ψ F} (f : C.Fast ψ F) (hp : p ∈ C.S) (hh : ‖h‖ < R.r) :
    ‖ψ (R.slide h p) - ψ p‖ ≤ (R.d * F) * ‖h‖ := by
  refine (f.pitch.lip (C.slide hp hh) hp).trans ?_
  obtain ⟨horz, le⟩ := C.step hp hh
  rw [Room.slide, Room.up, shift, add_assoc, add_sub_cancel_left, map_add, hor_mk3, zero_add,
    Pi.add_apply, mk3_two, horz, add_zero, norm_div, R.nk]
  trop [le, norm_le_pi_norm h 2, f.high]

lemma reg_slide (hh : ‖h‖ < R.r) : RegularOn (R.slide h) C.S := by
  have u : RegularOn (R.up (h 2)) C.S := RegularOn.id.add (.const _)
  have m : MapsTo (R.up (h 2)) C.S R.zone := fun _ hp => C.here (C.up_h hp hh)
  exact u.add ((R.reg_inv.comp u m).mulVec ((C.reg.add (.const _)).sub (R.reg.comp u m)))

lemma disc_up (R : Room) {x : 𝓡 → AsymptoticVector3} {t : 𝓡 → 𝓡} (dx : Disc x) (dt : Disc t) :
    Disc (fun z => R.up (t z) (x z)) := by
  simp only [R.up_diff]
  exact dx.add (dt.smul (.const _))

lemma disc_slide {x h : 𝓡 → AsymptoticVector3} (dx : Disc x) (dh : Disc h)
    (hx : ∀ z, ‖z‖ < 1 → x z ∈ C.S) (hh : ∀ z, ‖z‖ < 1 → ‖h z‖ < R.r) :
    Disc (fun z => R.slide (h z) (x z)) := by
  have u := disc_up R dx (dh.apply 2)
  have m z hz := C.up_h (hx z hz) (hh z hz)
  exact u.add ((C.rig_inv u m).mulVec (((C.rig_q dx hx).add dh).sub (C.rig_q u m)))

/-! ## Spindle -/

/-- Spool image of cell, including periodic shifts. -/
abbrev spindle := Fold.Sat R.q C.S

variable {x y : AsymptoticVector3}

lemma spindle_slide (hp : p ∈ C.S) (hx : Same (R.q p) x) (hh : ‖h‖ < R.r) :
    Same (R.q (R.slide h p)) (x + h) := by
  obtain ⟨n, hn, rfl⟩ := hx
  rw [C.slide_eq hp hh]
  exact ⟨n, hn, add_right_comm _ _ _⟩

lemma spindle_add (hx : x ∈ C.spindle) (hh : ‖h‖ < R.r) : x + h ∈ C.spindle := by
  obtain ⟨_, hp, e⟩ := hx
  exact ⟨_, C.slide hp hh, C.spindle_slide hp e hh⟩

lemma spindle_off (hx : x ∉ C.spindle) (hh : ‖h‖ < R.r) : x + h ∉ C.spindle :=
  fun h' => hx (add_neg_cancel_right x h ▸ C.spindle_add h' ((norm_neg h).trans_lt hh))

lemma eq_spindle {C D : Cell R} (hx : x ∈ C.spindle) (hx' : x ∈ D.spindle) : C = D := by
  obtain ⟨_, hp, e⟩ := hx
  obtain ⟨_, hq, e'⟩ := hx'
  cases R.inj (C.here hp) (D.here hq) (e.trans e'.symm)
  exact eq hp hq

/-! ## Fly -/

lemma fly_up (hp : p ∈ C.S) (ht : ‖t‖ < 1) :
    ‖R.leaf.fly t (R.q p) - R.q (R.up t p)‖ < R.r :=
  ((R.w.leaf R.b).choose_spec.2 p (C.here hp) t ht (C.here (C.up hp ht))).trans_lt
    (by unfold Room.r; trop [ht])

-- Flying from spindle: first move up, then lift the small correction.
lemma spindle_fly (hx : x ∈ C.spindle) :
    ∃ l, Disc l ∧ ∀ t, ‖t‖ < 1 → l t ∈ C.S ∧ Same (R.q (l t)) (R.leaf.fly t x) := by
  obtain ⟨p, hp, n, hn, rfl⟩ := hx
  let h t := R.leaf.fly t (R.q p) - R.q (R.up t p)
  have u := disc_up R (.const p) Disc.id
  have dh : Disc h :=
    ((LaunchDepth.Polar.fly R.leaf).disc _).sub (C.rig_q u (fun _ => C.up hp))
  refine ⟨_, C.disc_slide u dh (fun _ => C.up hp) (fun _ => C.fly_up hp), fun t ht => ?_⟩
  have small : ‖h t‖ < R.r := C.fly_up hp ht
  refine ⟨C.slide (C.up hp ht) small, n, hn, ?_⟩
  rw [C.slide_eq (C.up hp ht) small, add_sub_cancel, Fold.fly_shift R.periodic ht hn]

lemma no_fly (hx : x ∉ C.spindle) (ht : ‖t‖ < 1) :
    R.leaf.fly t x ∉ C.spindle := by
  rintro ⟨p, hp, n, hn, e⟩
  have hu := C.up hp ((norm_neg t).trans_lt ht)
  have hh := C.fly_up hu ht
  have eq : R.up t (R.up (-t) p) = p := by
    rw [Room.up, Room.up, ← shift_add, neg_div, add_neg_cancel, shift_zero]
  rw [eq] at hh

  let y := shift n (R.q (R.up (-t) p))
  have near : ‖y - x‖ < R.r := by
    rw [← dist_eq_norm, ← ((LaunchDepth.Polar.fly
      R.leaf).isometry ht).dist_eq y x]
    unfold y
    rw [Fold.fly_shift R.periodic ht hn, ← e, shift, shift, dist_add_right, dist_eq_norm]
    exact hh
  have hy : y ∈ C.spindle := ⟨_, hu, n, hn, rfl⟩
  exact hx (add_sub_cancel y x ▸ C.spindle_add hy ((norm_sub_rev x y).trans_lt near))

end Cell
end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
