module

public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Canvas
public import OAI.Analysis.AsymptoticField.Vacuum
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Piola

/-!
# Passing projected fields through passive gaps

On the tail we'd like to take our momentum from the actual placement
straight to the virtual one. They agree on active labels, so they give
the same physical momenta and emissions (`same_slice`).
But to use as the right piece in a leaf (Canvas.lean), our momentum
needs the regularity and spectrum requirements on the virtual stage.
These include requirements for the **velocity**, even on passive
labels where the two placements can differ.

The passive join geometry (`Joins`) lets us remap such points back
to the actual placement, preserving angle independence of velocity.
What doesn't follow immediately is the width for horizontal steps.
Here we use that the physical field projected from a section, viewed
near the image point, has zero curl and divergence. Its tangential data
allow recovery of full jets at suitable width. Then there's room to
change the section's germ (using a matched pair of points): this is
`Crossing.jet`. The full transfer is `Sleeve.surf`.

Note the use of the asymptotic field: we can do the normal recovery
even through all derivative orders without losing any constants.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise
open Relay hiding Ang probe

variable [Scale]

/-! ## Completing tangential data in jets -/

section

open Matrix

open VacuumStrain

variable {x : AsymptoticVector3} {P : Set AsymptoticVector3} {C : ℝ}

open scoped DiffRules MatRules

/-- G is J after deleting its rank-one contribution in the
normal direction. Tangential data are obtained after multiplication
by T to place the frame. -/
lemma rotate_basis (J T : AsymptoticMatrix3) (h : IsUnit T.det) (t n : AsymptoticVector3) :
    J * T * (1 - vecMulVec t n) * T⁻¹ =
      J - vecMulVec ((J * T) *ᵥ t) (n ᵥ* T⁻¹) := by
  rw [mul_sub, mul_one, sub_mul, mul_assoc J T T⁻¹, mul_nonsing_inv _ h, mul_one,
    mul_vecMulVec, vecMulVec_mul]

/-- Complete tangential control under rotation/distortion of
the frame T (identity at base, unit cost in jets). -/
lemma normal_completion {J T : AsymptoticVector3 → AsymptoticMatrix3}
    (f : JetBound P T x 1) (e : T x = 1)
    (free : ∀ᶠ y in nhds x, VacuumStrain (J y))
    {t n : AsymptoticVector3} (hn : ‖n‖ = 1)
    (g : JetBound P (fun y => J y * T y * (1 - vecMulVec t n)) x C) :
    JetBound P J x C := by
  have nz : (T x).det ≠ 0 := by rw [e, det_one]; exact one_ne_zero
  have i : JetBound P (fun y => (T y)⁻¹) x 1 :=
    (f.matInv nz (by simp [e])).mono (by simp)
  refine recover_jetNorm ((g.matMul i).mono (by simp))
    (((JetBound.const n).vecMul i).mono (by simp [hn])) (by simp [e, hn]) ?_
  filter_upwards [free, f.det.reg.diff.continuousAt.eventually_ne nz] with y hy h
  exact ⟨hy, _, rotate_basis _ _ (isUnit_iff_ne_zero.mpr h) _ _⟩

end

/-! ## Sweeping tangential control into the normal -/

section

variable {M : AsymptoticVector3 → AsymptoticVector3} {y : AsymptoticVector3}

/-- Field div- and curl-free near the point. -/
structure Free (M : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) : Prop where
  reg : RegularAt M y
  still : ∀ᶠ z in nhds y, cdiv univ M z = 0 ∧ ccurl univ M z = 0

lemma Free.sym (h : Free M y) :
    ∀ᶠ z in nhds y, VacuumStrain (jacobianWithin univ M z) := by
  filter_upwards [h.still] with z hz
  refine ⟨?_, hz.1⟩
  change Matrix.IsSymm _
  rw [← axial_eq_zero, ← ccurl_eq_axial]
  exact hz.2

lemma Free.derivative (h : Free M y) (v) : Free (dirDerivWithin univ v M) y := by
  refine ⟨h.reg.cd v, ?_⟩
  filter_upwards [h.reg.eventually, h.still.eventually_nhds] with z r a
  rw [← r.dirDerivWithin_cdiv, ← r.dirDerivWithin_ccurl]
  exact ⟨(dirDerivWithin_congr_near (a.mono fun _ h => h.1) v).trans (dirDerivWithin_const _ _),
    (dirDerivWithin_congr_near (a.mono fun _ h => h.2) v).trans (dirDerivWithin_const _ _)⟩

/-- Horizontal width R. -/
def flat (R : ℝ) := {v : AsymptoticVector3 | v 2 = 0 ∧ ‖v‖ ≤ R}

/-- A section of the placement through x. Bounds on the relative
frame T; A the inverse frame at x. -/
structure Ribbon (R : ℝ) (Y : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (A : AsymptoticMatrix3) : Prop where
  width : 0 < R
  reg : RegularAt Y x
  base : jacobianWithin univ Y x * A = 1
  spin : JetBound (flat R) (fun y => jacobianWithin univ Y y * A) x 1

namespace Ribbon

variable {Y : AsymptoticVector3 → AsymptoticVector3}
  {R C : ℝ} {x : AsymptoticVector3} {A : AsymptoticMatrix3}
variable (f : Ribbon R Y x A)
include f

lemma norm_posA : 0 < ‖A‖ := by
  have b := f.base
  refine norm_pos_iff.mpr fun h => ?_
  rw [h, mul_zero] at b
  exact zero_ne_one b

lemma size : 0 < R / ‖A‖ := div_pos f.width f.norm_posA

/-- Recover ambient Jacobian in horizontal jets. The factor per
derivative is ‖A‖/R. -/
lemma jac (m : Free M (Y x)) (j : JetBound (flat R) (M ∘ Y) x C) :
    JetBound (flat R) (fun y => jacobianWithin univ M (Y y)) x (C / (R / ‖A‖)) := by
  obtain ⟨t, n, ht, hn, k⟩ := tangent_choice A
  obtain ⟨z, ez⟩ := exists_norm_col_eq f.size
  have nz : z ≠ 0 := norm_pos_iff.mp (f.size.trans_eq ez.symm)
  -- By symmetry and trace we need only read tangential columns.
  refine normal_completion f.spin f.base
    (f.reg.diff.continuousAt.eventually m.sym)
    (t := t) hn (JetBound.of_entry (div_nonneg j.nonneg f.size.le) ?_)
  intro i l
  let v := A *ᵥ ((1 - Matrix.vecMulVec t n) *ᵥ asymptoticUnitVec l)
  have hv : z • v ∈ flat R := by
    refine ⟨?_, ?_⟩
    · rw [Pi.smul_apply, show v 2 = _ from k l, smul_zero]
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (tangent_le A ht hn.le l)
        (norm_nonneg _)).trans_eq (by rw [ez, div_mul_cancel₀ _ f.norm_posA.ne'])
  -- These come from differentiating the composition.
  have i' := (j.dirDerivWithin_of_smul_mem nz hv).apply i

  rw [← ez]
  refine i'.congr ?_
  filter_upwards [f.reg.eventually, f.reg.diff.continuousAt.eventually m.reg.eventually] with u a b
  dsimp only [v]
  rw [← jacobianWithin_mulVec, jacobianWithin_comp b.diff a.diff,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    mul_assoc _ _ A, asymptoticUnitVec, Matrix.mulVec_single_one]
  rfl

/-- Charge an ambient derivative; can now iterate on another Free field. -/
lemma next (m : Free M (Y x)) (j : JetBound (flat R) (M ∘ Y) x C)
    {v : AsymptoticVector3} (hv : ‖v‖ ≤ R / ‖A‖) :
    JetBound (flat R) ((dirDerivWithin univ v M) ∘ Y) x C := by
  change JetBound _ (fun y => dirDerivWithin univ v M (Y y)) _ _
  simp only [← jacobianWithin_mulVec]
  refine ((f.jac m j).mulVec (.const _)).mono ?_
  exact (mul_le_mul_of_nonneg_left hv (div_nonneg j.nonneg f.size.le)).trans_eq
    (div_mul_cancel₀ C f.size.ne')

/-- Ambient fields after also allowing an independent
motion by a small physical vector. -/
abbrev move (Y M : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3 × AsymptoticVector3) := M (Y p.1 + p.2)

lemma move_reg (m : Free M (Y x)) : RegularAt (move Y M) (x, 0) :=
  RegularAt.comp (g := M) (f := fun p : AsymptoticVector3 × AsymptoticVector3 => Y p.1 + p.2)
    (by simpa only [add_zero] using m.reg)
    (f.reg.liftLeft.add RegularAt.id.snd)

lemma move_dirDerivWithin (m : Free M (Y x)) (v) :
    dirDerivWithin univ (0, v) (move Y M) =ᶠ[nhds (x, 0)] move Y (dirDerivWithin univ v M) := by
  filter_upwards [(f.move_reg m).eventually]
  rintro ⟨u, w⟩ hu
  rw [← hu.dirDerivWithin_right]
  dsimp only [move, dirDerivWithin]
  rw [fderivWithin_univ, fderivWithin_univ, fderiv_comp_add_left]

/-- Normal recovery: full jet in label and independent ambient shifts. -/
lemma move_jet (m : Free M (Y x)) (j : JetBound (flat R) (M ∘ Y) x C) :
    JetBound (flat R ×ˢ cdome (R / ‖A‖)) (move Y M) (x, 0) C := by
  refine JetBound.combine (P := flat R ×ˢ {0}) (Q := {0} ×ˢ cdome (R / ‖A‖)) ?_
    (fun v hv => ⟨(v.1, 0), ⟨hv.1, rfl⟩, (0, v.2), ⟨rfl, hv.2⟩, by simp⟩)
  -- Induct on physical derivatives.
  intro vs
  induction vs using List.reverseRecOn generalizing M with
  | nil =>
    refine fun _ => (f.move_reg m).ofJetLeft ?_
    simpa only [move, add_zero, Function.comp_def] using j
  | append_singleton vs v ih =>
    intro h

    have hv := h v (by simp)
    refine (ih (m.derivative v.2) (f.next m j hv.2)
      (fun u hu => h u (List.mem_append_left _ hu))).congr ?_
    filter_upwards [(f.move_dirDerivWithin m v.2).eventually_nhds] with p hp
    rw [cds_append, cds_singleton, ← cds_congr_nhds hp]
    rw [show (0, v.2) = v from Prod.ext hv.1.symm rfl]

end Ribbon

end

/-! ## Transport on flat jets -/

section

variable [Params]

abbrev breadth := Real.exp (-horiz)
abbrev level := flat breadth

lemma level_zero : (0 : AsymptoticVector3) ∈ level := ⟨rfl, norm_zero.trans_le (Real.exp_pos _).le⟩

lemma level_hop {x} (a : x ∈ level) : (x, 0) ∈ hops :=
  ⟨a.1, a.2, fun _ => norm_zero.trans_le (Real.exp_pos _).le⟩

lemma level_thick : JetThick level level := by
  intro x hx v hv r hr
  have a := hops_add (level_hop hx) (hops_smul (level_hop hv) hr.le)
  exact ⟨a.1, a.2.1⟩

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Unpriced horizontal jets in a flat label chart.
Work on an open set so we can price using interpolation. -/
def Trim (f : AsymptoticVector3 → E) : Prop :=
  (∃ W, IsOpen W ∧ level ⊆ W ∧ RegularOn f W) ∧ ∃ C, ∀ v ∈ level, JetBound level f v C

namespace Trim

lemma jet [ModelVectorSpace E E₀] {f : AsymptoticVector3 → E}
    (h : Trim f) {C} (b : ∀ v ∈ level, ‖f v‖ ≤ C) :
    JetBound level f 0 C :=
  let ⟨⟨_, o, i, r⟩, _, j⟩ := h
  r.interp o i level_thick.step j b 0 level_zero

lemma reg {f : AsymptoticVector3 → E} (h : Trim f) : RegularAt f 0 :=
  let ⟨_, j⟩ := h.2
  (j 0 level_zero).reg

lemma sub [ModelVectorSpace E E₀] {f g : AsymptoticVector3 → E} (a : Trim f) (b : Trim g) :
    Trim (fun v => f v - g v) :=
  let ⟨⟨_, o, i, r⟩, _, j⟩ := a
  let ⟨⟨_, p, k, s⟩, _, l⟩ := b
  ⟨⟨_, o.inter p, subset_inter i k,
    (r.mono inter_subset_left).sub (s.mono inter_subset_right)⟩,
    _, fun _ hv => (j _ hv).sub (l _ hv)⟩

lemma scale {F : AsymptoticVector3 → AsymptoticMatrix3} (a : Trim F) (A : AsymptoticMatrix3) :
    Trim (fun v => F v * A) :=
  let ⟨⟨_, o, i, r⟩, _, j⟩ := a
  ⟨⟨_, o, i, r.matMul (.const _)⟩, _, fun _ hv => (j _ hv).matMul (.const _)⟩

end Trim

/-- Two sections agreeing at center; their difference fits in
the first one's normal-recovery radius, including through horizontal
steps (hence by interpolation also through horizontal jets).
Thus we can switch sections without worsening horizontal cost. -/
lemma Ribbon.join {Y Z M : AsymptoticVector3 → AsymptoticVector3} {A C}
    (f : Ribbon breadth Y 0 A)
    (trim : Trim Y) (other : Trim Z) (match0 : Z 0 = Y 0)
    (near : ∀ v ∈ level, ‖Z v - Y v‖ * ‖A‖ ≤ breadth)
    (m : Free M (Y 0)) (h : JetBound level (M ∘ Y) 0 C) :
    JetBound level (M ∘ Z) 0 C := by
  let u (v : AsymptoticVector3) := (v, Z v - Y v)
  have j : JetBound (level ×ˢ cdome (breadth / ‖A‖)) (move Y M) (u 0) C := by
    simpa only [u, match0, sub_self] using f.move_jet m h
  refine (j.comp (f := u) ((PositiveOrderJetBound.refl _ level_zero).prod
    (((other.sub trim).jet (fun v hv => (le_div_iff₀ f.norm_posA).mpr (near v hv))).map))).congr ?_
  exact Eventually.of_forall (fun _ => congrArg M (add_sub_cancel ..).symm)

/-- The ratio bound in a passive join gives the relative frame
in jets. Its values away from the base point can be any continuation
of the frame. -/
lemma Trim.ribbon {Y : AsymptoticVector3 → AsymptoticVector3} (r : Trim Y)
    {F} (j : Trim F)
    (e : jacobianWithin univ Y =ᶠ[nhds 0] F) {A}
    (i : F 0 * A = 1)
    (h : ∀ v ∈ level, ‖F v * A - 1‖ < 1) :
    Ribbon breadth Y 0 A where
  width := Real.exp_pos _
  reg := r.reg
  base := by rw [e.self_of_nhds, i]
  spin := by
    refine ((j.scale A).jet (fun v hv => ?_)).congr (e.mono fun _ hv => congrArg (· * A) hv)
    exact um_pass (h v hv).le (by simp)

variable {x : AsymptoticVector3}

/-- At offset v in labels, angle zero. -/
abbrev eye (x : AsymptoticVector3) (v : AsymptoticVector3) : XA := (x + v, 0)

lemma eye_map (x v : AsymptoticVector3) : PositiveOrderJetBound level (eye x) v hops := by
  refine (((PositiveOrderJetBound.refl _ level_zero).clm
    (ContinuousLinearMap.inl 𝓡 AsymptoticVector3 Relay.Ang)
      (fun _ hv => level_hop hv)).add_const (x, 0)).congr ?_
  exact Eventually.of_forall fun w => Prod.ext (add_comm x w) (add_zero _).symm

variable [ModelVectorSpace E E₀] {f : XA → E}

lemma Room.trim {S} (r : Room S) (hx : x ∈ S)
    (freg : RegularOn f (S ×ˢ univ))
    {C} (j : ∀ x ∈ S, JetBound hops f (x, 0) C) :
    Trim (f ∘ eye x) := by
  have i : level ⊆ (x + ·) ⁻¹' S := fun v hv => r.2 x hx v (level_hop hv)
  exact ⟨⟨_, r.1.preimage (continuous_const.add continuous_id), i,
    freg.comp (((RegularOn.const x).add .id).prod (.const _)) (fun _ h => ⟨h, trivial⟩)⟩,
    C, fun _ hv => (j _ (i hv)).comp (f := eye x) (eye_map ..)⟩

lemma eye_jet {C} (j : JetBound hops f (x, 0) C) :
    JetBound level (f ∘ eye x) 0 C :=
  JetBound.comp (f := eye x) (g := f) (by simpa only [eye, add_zero] using j) (eye_map _ _)

lemma eye_reverse {C} (j : JetBound level (f ∘ eye x) 0 C)
    (quiet : ∀ᶠ y in nhds x, ∀ θ θ', f (y, θ) = f (y, θ')) (θ) :
    JetBound hops f (x, θ) C := by
  let z (u : XA) := u.1 + -x
  have m : PositiveOrderJetBound hops z (x, θ) level :=
    (positiveOrderJetBound_fst level_zero (fun _ hv => ⟨hv.1, hv.2.1⟩)).add_const _
  rw [← show z (x, θ) = 0 from add_neg_cancel _] at j
  refine (j.comp m).congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually quiet] with u hu
  simpa only [Function.comp_apply, eye, z, ← sub_eq_add_neg, add_sub_cancel] using hu u.2 0

end

/-! ## Looking through a passive gap -/

open MovingDomain
open scoped DiffRules MatRules

variable {s : Scene} {p : Placement} {t : 𝓡} {k : PacketField}
variable [param : Params] {x : AsymptoticVector3}

/-- Sample through x, with angle zero. We'll use in quiet gaps. -/
abbrev peephole {E : Type} (f : Pt → E) (t : 𝓡) (x : AsymptoticVector3) :=
  MovingDomain.freeze f t ∘ eye x

/-- Offset-zero projected velocity. -/
abbrev ppn (s : Scene) (p : Placement) (k : PacketField) (t : 𝓡) :=
  NearlyInternal.cLeray (slice s p k t 0)

lemma Still.hole (f : Still s p k t) (hx : x ∈ s.g.W)
    (gap : ∀ᶠ y in nhds x, y ∉ s.active) (β) :
    slice s p k t β =ᶠ[nhds (cutAt s t β p.Y x)] fun _ => 0 := by
  have a : s.g.W \ s.active ∈ nhds x := inter_mem (f.isOpen.mem_nhds hx) gap
  obtain ⟨r, hr, i⟩ := Metric.mem_nhds_iff.mp a
  have chart := (f.chart β).mono (.ball x r) (fun _ hy => (i hy).1)
  filter_upwards [chart.opImage.isOpen.mem_nhds
    (mem_image_of_mem _ (Metric.mem_ball_self hr))]
  rintro _ ⟨y, hy, rfl⟩
  exact (f.at_slice k β (i hy).1).trans (f.onboard.density_zero p (i hy) _)

lemma Still.free [NearlyInternal.ColKernelTheory] (f : Still s p k t) (hx : x ∈ s.g.W)
    (gap : ∀ᶠ y in nhds x, y ∉ s.active) :
    Free (ppn s p k t) (cutAt s t 0 p.Y x) where
  reg := (f.projected _).regAt univ_mem
  still := by
    filter_upwards [(f.hole hx gap 0).eventually_nhds] with z hz
    rw [ppn, NearlyInternal.cdiv_cLeray (f.slice_regular _) (f.bounded _),
      NearlyInternal.ccurl_cLeray (f.slice_regular _) (f.bounded _), ccurl_congr hz]
    simp

/-- No nearby active labels or angle dependence of position. -/
def Shut (s : Scene) (p : Placement) (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  ∀ᶠ y in nhds x, y ∉ s.active ∧ ∀ θ θ', p.Y (t, y, θ) = p.Y (t, y, θ')

/-- In a gap, the frame can be read at angle zero, because
position agrees there independently of how one varies the angle. -/
lemma Shut.jac (a : Shut s p t x) (f : Float s p t) (hx : x ∈ s.g.W) :
    jacobianWithin univ (peephole p.Y t x) =ᶠ[nhds 0] peephole p.F t x := by
  have m : Tendsto (x + ·) (nhds 0) (nhds x) := (map_add_left_nhds_zero x).le
  filter_upwards [m.eventually a.eventually_nhds, m.eventually (f.isOpen.mem_nhds hx)]
    with v hv vx
  let β := -s.g.phase (x + v)
  have e : peephole p.Y t x =ᶠ[nhds v] (fun w => cutAt s t β p.Y (x + w)) :=
    ((continuous_const.add continuous_id').continuousAt.eventually hv).mono (fun _ hy => hy.2 _ _)
  rw [jacobianWithin_congr e]
  have i : cutAt s t β p.F (x + v) = peephole p.F t x v := by
    simp only [cutAt, address, β, add_neg_cancel]; rfl
  rw [← i, ← f.jac β _ vx]
  ext
  rw [jacobianWithin_apply, jacobianWithin_apply, dirDerivWithin,
    dirDerivWithin, fderivWithin_univ, fderivWithin_univ, fderiv_comp_add_left]

omit [Params] in
lemma Shut.center (a : Shut s p t x) :
    peephole p.Y t x 0 = cutAt s t 0 p.Y x := by
  simp only [peephole, Function.comp_apply, eye, add_zero]
  exact a.self_of_nhds.2 _ _

omit [Params] in
lemma Shut.projected (a : Shut s p t x)
    (o : IsOpen s.g.W) (hx : x ∈ s.g.W) (b : BlankAt s (selfVel s p k) t) :
    ppn s p k t ∘ peephole p.Y t x =ᶠ[nhds 0] peephole (selfVel s p k) t x := by
  have m : Tendsto (x + ·) (nhds 0) (nhds x) := (map_add_left_nhds_zero x).le
  filter_upwards [m.eventually a, m.eventually (o.mem_nhds hx)] with v av vu
  have e : peephole p.Y t x v = cutAt s t 0 p.Y (x + v) := av.2 _ _
  rw [Function.comp_apply, e, ppn, ← cutAt_selfVel]
  exact b _ ⟨vu, av.1⟩ _ _

lemma Rig.look {r : Watch} (f : Rig s p r) (ht : t ∈ r.span) (hx : x ∈ s.g.W) :
    Trim (peephole p.Y t x) ∧ Trim (peephole p.F t x) :=
  let ⟨_, a⟩ := f.Y.jet
  let ⟨_, b⟩ := f.F.jet
  ⟨f.room.trim hx (f.float ht).Y (fun _ hy => a t ht _ hy 0),
   f.room.trim hx (f.float ht).F (fun _ hy => b t ht _ hy 0)⟩

/-- Slice transfer certificate, before checking horizontal control
in the virtual placement. -/
structure Crossing (s : Scene) (k : PacketField) (t : 𝓡) : Prop extends House s where
  time : t ∈ s.tail.span
  actual : Still s s.actual k t
  other : Still s s.virtual k t
  off : BlankAt s (selfVel s s.actual k) t

namespace Crossing

variable (f : Crossing s k t)
include f

lemma match_point {y} (e : ∀ θ, s.virtual.Y (t, x, θ) =
      s.actual.Y (t, y, s.g.phase y + (θ - s.g.phase x))) (θ) :
    selfVel s s.virtual k (t, x, θ) =
      selfVel s s.actual k (t, y, s.g.phase y + (θ - s.g.phase x)) := by
  rw [vel_at, vel_at, f.same_slice f.time f.actual f.other, e,
    add_sub_cancel_left]

lemma match_self (e : ∀ θ, s.actual.Y (t, x, θ) = s.virtual.Y (t, x, θ)) (θ) :
    selfVel s s.virtual k (t, x, θ) = selfVel s s.actual k (t, x, θ) := by
  rw [vel_at, vel_at, f.same_slice f.time f.actual f.other, e]

lemma active_vel (hx : x ∈ s.active) (θ) :
    selfVel s s.virtual k (t, x, θ) = selfVel s s.actual k (t, x, θ) :=
  f.match_self (f.agree _ f.time x hx) θ

/-- Angle independence off active labels transfers to the virtual stage. -/
lemma blankVel : BlankAt s (selfVel s s.virtual k) t := by
  intro x hx θ η
  rcases f.joins _ f.time x hx.1 with r | ⟨a, y, hy, b, m, -⟩
  · rw [f.match_self r.self_of_nhds, f.match_self r.self_of_nhds, f.off x hx θ η]
  · have e : ∀ θ, s.virtual.Y (t, x, θ) =
        s.actual.Y (t, y, s.g.phase y + (θ - s.g.phase x)) := fun _ =>
      (a.self_of_nhds.2 _ 0).trans (m.trans (b.self_of_nhds.2 _ _))
    rw [f.match_point e, f.match_point e]
    exact f.off y ⟨hy, b.self_of_nhds.1⟩ _ _

variable [NearlyInternal.ColKernelTheory] {C : ℝ}

/-- Recover horizontal velocity control after the join.
In gaps: work with the zero-offset projection, which suffices
by angle independence. -/
lemma jet (j : ∀ y ∈ s.g.W, ∀ θ,
    JetBound hops (MovingDomain.freeze (selfVel s s.actual k) t) (y, θ) C)
    (hx : x ∈ s.g.W) (θ) :
    JetBound hops (MovingDomain.freeze (selfVel s s.virtual k) t) (x, θ) C := by
  rcases f.joins _ f.time x hx with r | ⟨a, y, hy, b, m, k'⟩
  · refine (j x hx θ).congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually r] with _ e
    exact f.match_self e _
  refine eye_reverse ?_ ?_ θ
  swap
  · filter_upwards [a, f.room.1.mem_nhds hx] with z hz wz
    exact f.blankVel z ⟨wz, hz.1⟩
  change Shut s s.virtual t x at a
  change Shut s s.actual t y at b
  have free : Free (ppn s s.actual k t) (peephole s.actual.Y t y 0) := by
    rw [b.center]
    exact f.actual.free hy (b.mono fun _ h => h.1)
  obtain ⟨r, c⟩ := f.rig.look (f.tail_rough f.time) hy
  obtain ⟨d, _⟩ := f.rigDeck.look (f.tail_deck f.time) hx

  have i : peephole s.actual.F t y 0 * (s.actual.F (t, y, 0))⁻¹ = 1 := by
    simp only [peephole, Function.comp_apply, eye, add_zero]
    exact Matrix.mul_nonsing_inv _ (f.actual.unit hy _)
  have m' : peephole s.virtual.Y t x 0 = peephole s.actual.Y t y 0 := by
    simpa only [peephole, Function.comp_apply, eye, add_zero] using m
  have ribbon := r.ribbon c (b.jac f.actual.toFloat hy) i
    (fun u hu => (k' u (level_hop hu)).2)
  -- Actual horizontal estimate as input. Output at virtual.
  have out := ribbon.join r d m' (fun u hu => (k' u (level_hop hu)).1) free
    ((eye_jet (j y hy 0)).congr (b.projected f.room.1 hy f.off))
  have pn : ppn s s.actual k t = ppn s s.virtual k t :=
    congrArg NearlyInternal.cLeray (f.same_slice f.time f.actual f.other 0)
  rw [pn] at out
  exact out.congr (a.projected f.room.1 hx f.blankVel).symm

end Crossing

/-- The full low piece on the actual placement. -/
structure Sleeve (s : Scene) (k : PacketField) : Prop
    extends Piece s s.actual s.rough k where
  quiet : ∀ t ∈ s.rough.span, BlankAt s (selfVel s s.actual k) t

/-- Use actual momentum as right piece of a leaf. -/
lemma Sleeve.surf [NearlyInternal.ColKernelTheory] (a : Sleeve s k) (h : House s) :
    Surf s k := by
  have b : Boat s s.virtual s.tail k :=
    ⟨h.rigDeck.mono h.tail_deck, (a.toBoat.mono h.tail_rough).skiff⟩
  have f t (ht : t ∈ s.tail.span) : Crossing s k t :=
    ⟨h, ht, a.still (h.tail_rough ht), b.still ht, a.quiet t (h.tail_rough ht)⟩
  obtain ⟨C, j⟩ := a.voice.jet
  refine ⟨a.toBoat, b, a.letter.watch h.tail_rough, ⟨b.vel_mild,
      ⟨C, fun t ht _ hx => (f t ht).jet (j t (h.tail_rough ht)) hx⟩, ?_, ?_⟩, ?_⟩
  · intro t ht x hx θ i
    by_cases e : x ∈ s.active
    · rw [(f t ht).active_vel e, (f t ht).active_vel e]
      exact a.voice.periodic t (h.tail_rough ht) x hx θ i
    · exact (f t ht).blankVel x ⟨hx, e⟩ _ _
  · intro t ht x hx θ θ'
    by_cases e : x ∈ s.active
    · rw [(f t ht).active_vel e, (f t ht).active_vel e]
      exact a.voice.quiet t (h.tail_rough ht) x hx θ θ'
    · exact (f t ht).blankVel x ⟨hx.1, e⟩ _ _
  · intro t ht x hx θ i
    by_cases e : x ∈ s.active
    · simp only [Deck.cycle, (f t ht).active_vel e]
      exact a.voice.tame t (h.tail_rough ht) x hx θ i
    · simp only [Deck.cycle, (f t ht).blankVel x ⟨hx, e⟩ (θ + _) θ]
      exact StdBandR.const _

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
