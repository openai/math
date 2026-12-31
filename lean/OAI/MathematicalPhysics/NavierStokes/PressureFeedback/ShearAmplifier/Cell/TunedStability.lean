module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.VelocityPorts

/-!
# Scene geometry; tuned stability

After Ports we identify the post-shear geometry (and its prices) on the
active stage, in preparation for both velocity synthesis and a priori
bounds. Then the latter: reduce stability with general pitch and
discounted memory (`Tine`) to scalar stability plus pointwise estimates.
Thus `tuned` (active stage) and `still` (no final shear).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField SeedResponse Set
open scoped Matrix Matrix.Norms.Elementwise FastCol
open Velocity
open scoped Estimates Prices Sharp.Rules

variable [Scale]

/-!
## Leg and frame geometry of a scene

At the final shear the snapshot leg used by the velocity reconstruction
has indeed the Gram parameters read off from the slope and the pre-shape.
The two orthogonal basis directions in physical space are unchanged by
the shear. We also record the shear velocities themselves, and identify
the spin. Includes a skew-form helper usable in the absence of a shear.
-/

namespace Velocity

lemma skew_of_axial {T : GramTriple} {B : AsymptoticMatrix3} (h : T.Valid)
    (ha : Bᵀ = -B) (hd : B *ᵥ T.d = 0) :
    Skew T B (T.x ⬝ᵥ (B *ᵥ T.y)) := by
  have ht (u v) : (Bᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (B *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hs (u v) : u ⬝ᵥ (B *ᵥ v) = -(v ⬝ᵥ (B *ᵥ u)) := by
    rw [← ht, ha, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hz (u) : u ⬝ᵥ (B *ᵥ u) = 0 := by linear_combination (hs u u) / 2
  have row (u) : Bᵀ *ᵥ u =
      (u ⬝ᵥ (B *ᵥ T.x)) • T.kx + (u ⬝ᵥ (B *ᵥ T.y)) • T.ky := by
    rw [← h.expansion_dual (Bᵀ *ᵥ u), ht, ht, ht, hd, dotProduct_zero, zero_smul, add_zero]
  constructor
  · intro a; rw [dot_act, row, hz, zero_smul, zero_add, smul_dot]
  · intro a; rw [dot_act, row, hz, zero_smul, add_zero, smul_dot, hs, map_neg, neg_mul]
  · intro a; rw [dot_act, ha, Matrix.neg_mulVec, hd, neg_zero]
    change cVec 0 ⬝ᵥ a = 0; rw [map_zero, zero_dotProduct]

lemma spin {T : GramTriple} (h : T.Ω = -1) (w : 𝓡) : Skew T (crossHat (w • T.d)) w := by
  have hw : T.x ⬝ᵥ (crossHat (w • T.d) *ᵥ T.y) = w := by
    rw [crossHat_mulVec, ← cross_anticomm, map_smul, dotProduct_neg,
      dotProduct_smul, ← GramTriple.Ω, h, smul_eq_mul, mul_neg_one, neg_neg]
  have hv : T.Valid := by rw [GramTriple.Valid, h]; norm_num
  have g := skew_of_axial hv (transpose_crossHat (w • T.d)) (by
    rw [crossHat_mulVec, ← cross_anticomm, map_smul]
    simp)
  rwa [hw] at g

lemma columns_mount [p : Params] [Separated p] {e : AsymptoticVector2} (he : e ⬝ᵥ e = 1) :
    Columns (GramTriple.mount e α₂) := by
  constructor
  · rw [Loom.mount_x]; trop [Sharp.norm_unit he]
  · rw [Loom.mount_y, norm_asymptoticUnitVec]
  · have E : (GramTriple.mount e α₂).d = Sharp.axis e := by
      rw [Sharp.axis, Loom.mount_d, Loom.mount_d]
    rw [E, Sharp.norm_axis he]

end Velocity

namespace Scene
variable [p : Params]

/-- Physical triad after the shear. -/
def post (s : Scene) (t y) := s.tri.push (s.film.F t y)

/-- Variation of the shape clock in the direction of a matrix field. -/
def clock (s : Scene) (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  PlaneKinematics.Shape.clock (fun t => (s.pre t).dshape (M t)) s.start t

/-- Scene with pitch selected. -/
def rack (s : Scene) (k : Pitch) : Rack :=
  ⟨s.toChannel, s.tri, k, s.film.F, fun _ => s.spinAt⟩

private abbrev load (w : 𝓡) : AsymptoticVector3 := (w / α₂) • asymptoticUnitVec 2

namespace Ready
variable {s : Scene} {I} (h : s.Ready I) {t : 𝓡}

private lemma load_x (w) : load w ⬝ᵥ s.tri.x = w := Sharp.load_x s.e w

include h

lemma tri_valid : s.tri.Valid := Loom.mount_valid h.unit _

lemma pre_valid (ht : t ∈ I) : (s.pre t).Valid :=
  h.tri_valid.push (h.det _ ht)

lemma skew (t y) : Skew s.tri (s.film.B t y) (s.spinAt y) :=
  Velocity.spin (show s.tri.Ω = -1 by rw [tri, Loom.mount_Ω, h.unit]) _

private lemma axis (w) : Stroke.Axis s.tri (s.flash w).k (load w) :=
  Sharp.load_axis h.unit w

/-- The shear velocity calculation (used for both velocity and its second derivative). -/
lemma speed (ht : t ∈ I) (w) :
    (s.flash w).N t = (w * (s.s t).Q) • (s.pre t).X := by
  calc (s.flash w).N t
    _ = ((load w ⬝ᵥ s.tri.x) * (s.pre t).shape.Q) • (s.pre t).X :=
      Stroke.Axis.N_eq (s := s.flash w) (h.axis w) (h.det t ht) rfl
    _ = _ := by rw [load_x, h.shape_pre _ ht]; rfl

lemma speed₀ (ht : t ∈ I) (y) :
    s.film.v t y = (s.P y * (s.s t).Q) • (s.pre t).X :=
  h.speed ht _

lemma speed₂ (ht : t ∈ I) (y) :
    s.film.v'' t y = (s.edge y * (s.s t).Q) • (s.pre t).X :=
  h.speed ht _

lemma shear (ht : t ∈ I) (y) : s.Sound t y := by
  have hv := h.pre_valid ht
  constructor
  · rw [h.speed₀ ht, dotProduct_smul, dotProduct_comm, hv.X_d, smul_zero]
  · have e : (s.pre t).x ⬝ᵥ (s.pre t).X = (s.pre t).xx :=
      (dotProduct_comm ..).trans ((s.pre t).dot_proj _ hv.X_d).symm
    have q : (s.pre t).xx⁻¹ = (s.s t).Q := congrArg PlaneKinematics.Shape.Q (h.shape_pre t ht)
    rw [h.speed₂ ht, dotProduct_smul, e, ← q, smul_eq_mul, mul_assoc,
      inv_mul_cancel₀ hv.xx_pos.ne', mul_one]

private lemma stroke_axis (y) : Stroke.Axis s.tri (s.stroke y).k (load (s.W y)) := h.axis _

lemma stroke (y) : (s.stroke y).Good I :=
  Stroke.good_flash h.unique h.ord h.reg h.det _ _

lemma post_X (t y) : (s.post t y).X = (s.pre t).X :=
  (h.stroke_axis y).child_X _ _

private lemma amp (y) :
    Stroke.amp s.tri (s.stroke y).k (load (s.W y)) = s.W y :=
  show (load (s.W y) ⬝ᵥ s.tri.x) * (s.tri.ky ⬝ᵥ s.tri.y) = s.W y from
    by rw [h.tri_valid.ky_y, load_x, mul_one]

omit h in
private lemma charge (y) : (s.stroke y).Flash I (load (s.W y)) := fun _ _ => rfl

private lemma clock_eq (ht : t ∈ I) (y) :
    PlaneKinematics.Shape.clock
      (fun t => (s.tri.push ((s.stroke y).F t)).shape) s.start t = (s.s t).T := by
  rw [h.clock_pre t ht]
  exact intervalIntegral_congr fun _ hu => congrArg PlaneKinematics.Shape.Q
    (h.shape_pre _ (h.ord.uIcc_subset h.start ht hu))

lemma post_Y (ht : t ∈ I) (y) :
    (s.post t y).Y = (s.pre t).Y + ((s.s t).T * s.W y) • (s.pre t).X := by
  have a := h.stroke_axis y
  have k : (s.stroke y).k ⬝ᵥ s.tri.y = 1 := h.tri_valid.ky_y
  have e := a.child_Y (h.stroke y) h.start ht
  rw [k, a.coeff_l (h.stroke y) (charge y) h.start ht, load_x, one_mul,
    h.clock_eq ht, mul_comm] at e
  exact e

/-- The scene parameters used in velocity reconstruction have the post-shear geometry. -/
lemma leg (p) (ht : t ∈ I) (y) : ((s.desk p t).leg y).Valid := by
  refine ⟨h.tri_valid, (h.stroke y).child_det h.start ht, ?_⟩
  have e := (h.stroke_axis y).child_shape (h.stroke y) (charge y) h.start ht
  rw [PlaneKinematics.Shape.hor, h.amp, h.clock_eq ht] at e
  change (s.post t y).shape = (s.pre t).shape.shift _ at e
  rw [h.shape_pre t ht, mul_comm] at e
  exact e

lemma dshape {M} (hm : NearlyInternalOn M I) (ht : t ∈ I) (y) :
    (s.post t y).dshape ((s.stroke y).carry s.start M t) =
      ((s.pre t).dshape (M t)).shift (s.W y * s.clock M t) := by
  have e := (h.stroke_axis y).child_dshape (h.stroke y) (charge y) h.start h.start hm ht
  rw [PlaneKinematics.Shape.hor, h.amp] at e
  exact e

/-!
## Regularity and prices on the active scene

Including the post-frame. Control the final stroke tangent via the
speed formula in pre-geography. This also gives the bounds on speed
and differentiated speed relevant for calibration.
-/

lemma niPre : NearlyInternalOn s.pre I :=
  ((h.reg.ni.mulVec (.const _)).prod (h.reg.ni.mulVec (.const _))).prod
    (h.reg.ni.mulVec (.const _))

lemma niX : NearlyInternalOn (fun t => (s.pre t).X) I :=
  GramTriple.reg_X.ni.comp h.niPre fun _ => h.pre_valid

lemma niQ : NearlyInternalOn (fun t => (s.s t).Q) I := h.ni.fst.fst.fst

lemma speed_wrap {g} (lg : Loop g) : Wrap I (fun t y => (s.flash (g y)).N t) :=
  ((Wrap.liftY lg |>.mul (.liftT h.niQ)).smul (.liftT h.niX)).congr fun _ ht =>
    funext fun _ => h.speed ht _

private lemma n_eq (ht : t ∈ I) (y) :
    (s.stroke y).n t = (s.F t)⁻¹ *ᵥ (s.stroke y).N t := by
  change _ = _ *ᵥ (s.F t *ᵥ _)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [h.det t ht]; exact isUnit_one),
    Matrix.one_mulVec]

private lemma stroke_wrap : Wrap I (fun t y => (s.stroke y).n t) :=
  let invF := h.reg.ni.matInv fun t ht => (h.det t ht).symm ▸ one_ne_zero
  ((Wrap.liftT invF).reVec (h.speed_wrap h.loopW)).congr fun _ ht => funext (h.n_eq ht)

lemma frame_wrap : Wrap I s.film.F :=
  let l := h.stroke_wrap.prim h.start h.ord
  let H := l.map (φ := fun u => 1 + Matrix.vecMulVec u s.tri.ky)
    (.add (.const _) (.vecMulVec .id (.const _)))
  (Wrap.liftT h.reg.ni).mapPair H (· * ·) (NearlyInternalOn.id.fst.matMul NearlyInternalOn.id.snd)

lemma spin_loop : Loop s.spinAt := .add (.const _) h.loopW

lemma rack_good {k : Pitch} (hp : 0 < k.ν) : (s.rack k).Good I :=
  ⟨h.fitted.toOK, hp, h.frame_wrap, .liftY h.spin_loop⟩

lemma desk_valid {k : Pitch} (hp : 0 < k.ν) (ht : t ∈ I) : (s.desk k t).Valid :=
  ⟨h.fitted.bed, h.pos t ht, hp, h.leg k ht, h.frame_wrap.loop ht, h.spin_loop,
    fun y => (h.dW y).const_add _⟩

lemma Q_fee (ht : t ∈ I) : ‖(s.s t).Q‖ ≤ cap 811.66 := by
  change ‖(s.s t).1.1.1‖ ≤ _
  trop [h.shape t ht]

lemma X_fee (ht : t ∈ I) : ‖(s.pre t).X‖ ^ 2 ≤ cap 811.66 := by
  have q : (s.pre t).xx⁻¹ = (s.s t).Q := congrArg PlaneKinematics.Shape.Q (h.shape_pre t ht)
  rw [← GramTriple.norm_xx, ← inv_inv (s.pre t).xx, q]
  trop [h.shape t ht]

lemma edge_fee (y) : ‖s.edge y‖ ≤ cap 742 := by trop [h.bed_price y]

variable [Separated p]

lemma speed_fee (ht : t ∈ I) {w} (hw : ‖w‖ ≤ cap 742) :
    ‖(s.flash w).N t‖ ≤ cap 811.67 := by
  rw [h.speed ht]
  trop [h.Q_fee ht, h.X_fee ht, hw]

private lemma stroke_fee (ht : t ∈ I) (y) : ‖(s.stroke y).n t‖ ≤ cap 811.68 := by
  have N : ‖(s.stroke y).N t‖ ≤ cap 811.67 :=
    h.speed_fee ht (by trop [h.bed_price y])
  rw [h.n_eq ht]
  trop [N, h.cost t ht, congrArg norm (h.det t ht), norm_inv_matrix_le (s.F t)]

private lemma ky_fee : ‖s.tri.ky‖ ≤ 1 := by
  rw [tri, Sharp.final_ky h.unit, Sharp.final]
  trop [Sharp.norm_unit h.unit]

lemma frame_fee (ht : t ∈ I) (y) : ‖s.film.F t y‖ ≤ collar := by
  have sub := h.ord.uIcc_subset h.start ht
  have l : ‖(s.stroke y).l s.start t‖ ≤ cap 811.68 :=
    norm_intervalIntegral_le_short ((h.stroke_wrap.time y).mono sub) (h.short t ht _ h.start)
      fun _ hu => h.stroke_fee (sub hu) y
  change ‖s.F t * (1 + Matrix.vecMulVec ((s.stroke y).l s.start t) s.tri.ky)‖ ≤ _
  trop [l, h.ky_fee, h.cost t ht]

/-- The desk assumptions including prices hold at every time. -/
lemma tariff {k} (hp : Audible k) (ht : t ∈ I) : (s.desk k t).Tariff :=
  ⟨h.desk_valid hp.pitch ht, columns_mount h.unit, hp.loud, h.frame_fee ht,
    fun y => by
      change ‖s.spin + s.W y‖ ≤ _
      trop [h.strength, h.bed_price y],
    h.edge_fee⟩

end Ready
end Scene

/-!
## Tine reduction, also with discounted primitives

Common to the active scene and no final shear. A rack whose
individual desks are valid suffices (no rack jointly regular
assumption). Take the contour variable from the velocity memory,
hence transfer directly to a stability requirement in terms of
scalar evolution with the computed source. The Tine normal
is the ky leg; the Tine shift has kx, ky coordinates ν, ρ.
-/

namespace Velocity

open Vertical

def shift (T : GramTriple) (p : Pitch) := p.ν • T.kx + p.ρ • T.ky

namespace Desk

variable (d : Desk)

lemma shift_vec :
    cI • cVec (shift d.tri d.p) = d.p.j • cVec d.tri.kx + d.ζ • cVec d.tri.ky := by
  rw [shift, map_add, cVec.map_smulₛₗ, cVec.map_smulₛₗ, smul_add, smul_smul, smul_smul]
  rfl

lemma launch_zero (q : Coast) : d.Launch q 0 (d.Y q) := by
  refine ⟨fun y => dot_zero _, fun y => ?_⟩
  unfold seatX
  simpa [Dz, seatY, dot_zero] using hasDerivAt_const y (0 : 𝓒)

lemma tine_div {a : Coast} (ha : Regular a)
    (h : ∀ y, cI * (cVec (shift d.tri d.p) ⬝ᵥ a y) + cVec d.tri.ky ⬝ᵥ deriv a y = 0) :
    d.Div a 0 := by
  intro y
  unfold Dz
  have da := (differentiableOn_univ.mp ha.diff y).hasDerivAt
  convert! (dotL d.tri.ky).hasFDerivAt.comp_hasDerivAt y da using 1
  have h := h y
  rw [← smul_eq_mul, ← smul_dotProduct, shift_vec, add_dotProduct,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  change d.p.j * d.X a y + d.ζ * d.Y a y + dotL d.tri.ky (deriv a y) = 0 at h
  rw [Pi.zero_apply]
  linear_combination -h

lemma tine_momentum {B : 𝓡 → AsymptoticMatrix3} {a q b : Coast} {φ : Row} (hφ : Regular φ)
    (h : ∀ y, act (d.leg y).G (a y) + act (B y) (q y) +
      ((cI * φ y) • cVec (shift d.tri d.p) + deriv φ y • cVec d.tri.ky) = b y) :
    d.Momentum B (fun y => (b y, 0)) a q 0 (-φ) := by
  intro y
  refine ⟨-(deriv φ y + d.ζ * φ y), ?_, ?_⟩
  · unfold Dz
    convert! (differentiableOn_univ.mp hφ.diff y).hasDerivAt.neg using 1
    simp
  · dsimp only
    rw [← h y, mul_comm cI, ← smul_smul, shift_vec, Pi.zero_apply, Pi.neg_apply]
    module

lemma Div.scale {d : Desk} {a : Coast} (h : d.Div a 0) (c : 𝓡) :
    d.Div (fun y => c • a y) 0 := by
  intro y
  have e v x : SeedResponse.dot v (c • a x) = c * SeedResponse.dot v (a x) := by
    rw [← Algebra.smul_def]
    exact (dotL v).map_smul _ _
  unfold X Y
  simp only [e]
  convert! (h y).left c using 1
  simp only [Pi.zero_apply, X]
  ring

lemma div_memory {l t} {δ : 𝓡 → 𝓡} {a : Source}
    (n : NearlyInternalOn δ (uIcc l t)) (w : Wrap (uIcc l t) a)
    (h : ∀ u ∈ uIcc l t, d.Div (a u) 0) :
    d.Div (fun y => intervalIntegral l t fun u => δ u • a u y) 0 := by
  have m := d.mem_div ((Wrap.liftT n).smul w) (.const 0) fun u hu => (h u hu).scale _
  simp only [intervalIntegral_const, smul_zero] at m
  exact m

end Desk

lemma ribbon_wrap {E : Type} {E₀} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {I} {f : Cloth E} (r : Principal.Ribbon I f) : Wrap I f :=
  ⟨r.ni, r.periodic⟩

namespace Rack
variable (r : Rack)

def gram (t y) := (r.F t y)ᵀ * r.F t y

variable [Params]

/-- A sufficient test in terms of displacement and pointwise recovery.
Uses only instantaneous source (zero divergence memory). -/
def Stable (w : Relay.Watch) (W : 𝓡 → ℝ) (δ : Cloth 𝓡) :=
  ∀ {b : Lag} {f} {M}, Wrap w.span b → Wrap w.span f →
    (∀ t ∈ w.span, ∀ y, ‖b t y‖ ≤ M * W t) →
    (∀ t ∈ w.span, ∀ y, f t y = intervalIntegral w.start t fun u => δ t u •
      (r.drive r.p f u y + (r.desk u).source (b u) 0 y)) →
    ∀ t ∈ w.span, ∀ y, ‖(r.desk t).vel (b t) 0 (f t) y‖ ≤ cap 811.82 * M * W t

/-- The memory reduction: reconstruct instant by instant using desk algebra,
then apply the stability test through the scalar contour equation. -/
lemma tine {w : Relay.Watch} {W δ B}
    (v : ∀ t ∈ w.span, (r.desk t).Valid)
    (c : ∀ t ∈ w.span, (r.desk t).Compatible (B t))
    (n : ∀ t, NearlyInternalOn (δ t) (Iic t)) (s : r.Stable w W δ) :
    Tine w r.tri.ky (shift r.tri r.p) r.gram B W δ := by
  intro a q b φ ra rq rb rφ mem div mom M cost
  let g : Lag := fun t y => (b t y, 0)
  let f t y := SeedResponse.dot r.tri.ky (q t y)
  have wa := ribbon_wrap ra
  have wg : Wrap w.span g := (ribbon_wrap rb).prod (.const _)
  have wf : Wrap w.span f := .mixed (.const _) (ribbon_wrap rq)
  have da t (ht : t ∈ w.span) := (r.desk t).tine_div (ra.reg t ht) (div t ht)
  have sub {t} (ht : t ∈ w.span) : uIcc w.start t ⊆ w.span := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have nd {t} (ht : t ∈ w.span) : NearlyInternalOn (δ t) (uIcc w.start t) := by
    rw [uIcc_of_le ht.1]; exact (n t).mono Icc_subset_Iic_self
  have dq t (ht : t ∈ w.span) : (r.desk t).Div (q t) 0 := by
    rw [funext (mem t ht)]
    exact (r.desk t).div_memory (nd ht) (wa.mono (sub ht)) fun _ hu => da _ (sub ht hu)
  have recon t (ht : t ∈ w.span) : (r.desk t).vel (g t) 0 (f t) = a t :=
    (v t ht).reconstruct (wg.loop ht) (.const 0) (wf.loop ht) (c t ht)
      (dq t ht) ((r.desk t).launch_zero _) (wa.loop ht) (da t ht)
      ((r.desk t).tine_momentum (rφ.reg t ht) (mom t ht))

  intro t ht y
  rw [← recon t ht]
  apply s wg wf _ _ t ht
  · intro u hu x
    change ‖(b u x, (0 : 𝓒))‖ ≤ _
    simpa using cost u hu x
  · intro u hu x
    change SeedResponse.dot _ (q u x) = _
    rw [mem u hu, ← dot_intervalIntegral _ ((nd hu).smul ((wa.time x).mono (sub hu)))]
    refine intervalIntegral_congr fun z hz => ?_
    have hz' := sub hu hz
    rw [← recon z hz']
    exact ((dotL r.tri.ky).map_smul _ _).trans
      (congrArg (δ u z • ·) ((v z hz').motion ..))

end Rack

/-!
## Tuned stability and no-shear test

Reduce both to `Rack.Stable`. For the active scene use resilience.
In still conditions the geometry may be irregular in time; here we
only need instantaneous elliptic velocity reconstruction because
the charge vanishes.
-/

lemma Desk.mute (d : Desk) (e : d.bed.edge = 0) (b h f) :
    d.vel b h f = d.vel b h 0 := by
  have eq : d.bed.charge f = d.bed.charge 0 := by
    ext
    simp [Bed.charge, e]
  unfold vel mix port
  rw [eq]

lemma swift_shift [Params] {e} (he : e ⬝ᵥ e = 1) (m ρ) :
    shift (GramTriple.mount e α₂) (swift m ρ) = twist e m ρ := by
  rw [shift, Sharp.mount_kx he, Sharp.final_ky he]
  ext i
  fin_cases i <;> simp [swift, twist, Sharp.final] <;> ring

variable [p : Params] [Separated p]

section active
variable {s : Scene} {I} (h : s.Ready I) {q k w δ}
include h

lemma stable_active (sub : Icc s.start q ⊆ I)
    (r : s.toRig.Resilient q k w δ) :
    (s.rack k).Stable ⟨s.start, q⟩ w δ := by
  intro b f M wb wf cb eqn
  let K := Icc s.start q
  let g t := (s.desk k t).source (b t) 0
  have v {t} (ht : t ∈ K) := h.tariff (k := k) ⟨r.pitch, r.norm⟩ (sub ht)
  have wg : Wrap K g := ((h.rack_good r.pitch).mono sub).source wb (.const 0)
  have cg t (ht : t ∈ K) y : ‖g t y‖ ≤ startFee * M * w t := by
    rw [mul_assoc]
    exact (v ht).source_fee (cb t ht)
      (fun x => by simpa using ((norm_nonneg _).trans (cb t ht x)))
      (wb.loop ht) (.const 0) y
  intro t ht y
  have cf := r.bound wg wf cg eqn t ht
  have mb := (norm_nonneg _).trans (cb t ht y)
  have M₀ := nonneg_of_mul_nonneg_left mb (zero_lt_one.trans_le (r.one t))
  let C := cap 811.72 * (startFee * M) * w t
  have le : M * w t ≤ C := by dsimp [C]; trop [M₀, r.one t]
  exact ((v ht).velocity_fee (fun x => (cb t ht x).trans le)
    (fun _ => by simpa using mb.trans le)
    (wb.loop ht) (.const 0) (wf.loop ht) cf y).trans (by trop [M₀, r.one t])

lemma tine_active {m ρ} (hq : q ∈ Icc s.start s.stop)
    (r : s.toRig.Resilient q (swift m ρ) w δ) :
    Tine ⟨s.start, q⟩ (Vertical.wave s.e) (twist s.e m ρ) s.film.G s.film.B w δ := by
  have sub : Icc s.start q ⊆ I :=
    (Icc_subset_Icc_right hq.2).trans (h.ord.out h.start h.stop)
  let a := s.rack (swift m ρ)
  have ky : a.tri.ky = Vertical.wave s.e := Sharp.final_ky h.unit
  rw [← ky, ← swift_shift h.unit]
  exact a.tine (fun t ht => h.desk_valid r.pitch (sub ht))
    (fun t _ => h.skew t) r.disc_ni (stable_active h sub r)

/-- Stability on active scene, via its scalar resilience for both pitch regimes. -/
lemma tuned (a : s.toRig.Armored) :
    Tuned ⟨s.start, s.stop⟩ s.e s.focus s.film.G s.film.B :=
  ⟨fun q hq n hn ρ hρ =>
    tine_active h hq (a q hq _ _ _ (.std n hn) ρ hρ),
   fun q hq m _ lo hi ρ hρ =>
    tine_active h hq (a q hq _ _ _ (.high m lo hi) ρ hρ)⟩

end active

lemma stable_still (a : Rack) {r : Relay.Watch} {w δ}
    (v : ∀ t ∈ r.span, (a.desk t).Tariff)
    (e : a.edge = 0) :
    a.Stable r w δ := by
  intro b f M wb _ cb _ t ht y
  rw [Desk.mute _ e]
  have mb := (norm_nonneg _).trans (cb t ht y)
  refine ((v t ht).velocity_fee (cb t ht) (fun _ => by simpa using mb)
    (wb.loop ht) (.const 0) (.const 0) (fun _ => by simpa using mb) y).trans ?_
  rw [mul_assoc (cap 811.82)]
  exact mul_le_mul_of_nonneg_right (by trop []) mb

/-- Stability in still conditions (no final shear), at positive standard harmonics. -/
lemma still {e : AsymptoticVector2} {r : Relay.Watch} {F B : 𝓡 → AsymptoticMatrix3}
    (unit : e ⬝ᵥ e = 1)
    (cost : ∀ t ∈ r.span, (F t).det = 1 ∧ Panel.Axial e (B t) ∧
      ‖F t‖ ≤ collar ∧ ‖B t‖ ≤ collar)
    (w : 𝓡 → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Tine r (Vertical.wave e) (twist e n 0)
      (fun t _ => (F t)ᵀ * F t) (fun t _ => B t) w (fun _ _ => 1) := by
  let T := GramTriple.mount e α₂
  have valid : T.Valid := Loom.mount_valid unit _
  have col : Columns T := columns_mount unit
  let a : Rack := {
    tri := T
    p := harmonic n
    P := 0
    W := 0
    edge := 0
    s := fun t => ((T.push (F t)).shape, 0)
    F := fun t _ => F t
    Ω := fun t _ => T.x ⬝ᵥ (B t *ᵥ T.y)
  }
  have bed : a.toBed.OK :=
    ⟨.const _, .const _, .const _, fun y => hasDerivAt_const y 0, fun y => hasDerivAt_const y 0⟩
  have k : Audible a.p := harmonic_audible hn
  have v t (ht : t ∈ r.span) : (a.desk t).Tariff := by
    obtain ⟨det, -, f, b⟩ := cost t ht
    let g := (T.push (F t)).shape
    have leg y : ((a.desk t).leg y).Valid := by
      refine ⟨valid, det, ?_⟩
      change g = ((g.Q, g.η + 0 * 0), g.D)
      rw [zero_mul, add_zero]; rfl
    refine ⟨⟨bed, (valid.push det).shape_pos, k.pitch, leg, .const _, .const _,
      fun y => hasDerivAt_const y _⟩, col, k.loud, fun _ => f, fun y => ?_, fun y => ?_⟩
    · change ‖T.x ⬝ᵥ (B t *ᵥ T.y)‖ ≤ _
      trop [b, col.x, col.y]
    · change ‖(0 : 𝓡)‖ ≤ _
      trop []

  have ak : a.p = swift n 0 := by change harmonic _ = _; simp [harmonic, swift]
  have ky : a.tri.ky = Vertical.wave e := Sharp.final_ky unit
  rw [← ky, ← swift_shift unit, ← ak]
  refine a.tine (fun t ht => (v t ht).toValid) ?_ (fun _ => .const _) (stable_still a v rfl)
  intro t ht y
  have axial := (cost t ht).2.1
  exact skew_of_axial valid axial.1 axial.2

end Velocity

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
