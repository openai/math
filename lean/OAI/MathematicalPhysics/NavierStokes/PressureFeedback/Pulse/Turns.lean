module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.AxialAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Protocol
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.CIWidth

/-!
# Pulse turns
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Definitions

/-!
## One Darboux turn in a pulse sleeve

Definitions for single-particle calculations. The stem contains
the deformation state after an arbitrary prefix and retains
the reference label basis. A port identifies a lattice tangent;
at it we either probe (possibly tilted), or turn into a child
state by an axial stroke.

Here are also clock identities on the child columns in this notation.
-/

variable [Scale]

open Route
open scoped Rates

structure Stem (r : Route) (l : Lattice) where
  basis : GramTriple
  F : Path

structure Port (r : Route) (l : Lattice) where
  stem : Stem r l
  j : 𝓡

structure Turn (r : Route) (l : Lattice) extends Port r l where
  w : 𝓡

def Scene.root (s : Scene) (l : Lattice) (x : AsymptoticVector3) :
    Stem s.run l := ⟨s.basis x, s.path x⟩

variable {r : Route} {l : Lattice}

def Stem.frame (z : Stem r l) (t) := z.basis.push (z.F t)

namespace Port

variable (z : Port r l)

/-- Label frame at that port (x tangent, y and d as before). -/
def base := leanBy z.stem.basis (l.b z.j)
/-- Physical frame at that port. -/
def box (t) := z.base.push (z.stem.F t)

def wave (c) := l.wave z.stem.basis z.j c

def K (c t) := (z.stem.F t)⁻¹ᵀ *ᵥ z.wave c
def probe (c) := Stroke.flash z.stem.F (z.wave c) z.stem.basis.kx
def slip (c) := (z.probe c).N

/-- Probe stress. -/
def atom (c : 𝓡) : Path := fun t => vecMulVec (z.slip c t) (z.slip c t)

theorem kx : z.base.kx = z.stem.basis.kx := leanBy_kx ..
theorem box_eq (t) : z.box t = leanBy (z.stem.frame t) (l.b z.j) := leanBy_push ..
theorem d (t) : (z.box t).d = (z.stem.frame t).d :=
  (congrArg GramTriple.d (z.box_eq t)).trans (leanBy_d ..)
theorem Y (t) : (z.box t).Y = (z.stem.frame t).Y :=
  (congrArg GramTriple.Y (z.box_eq t)).trans (leanBy_Y ..)

end Port

namespace Turn

variable (z : Turn r l)

def g := (z.w / l.ν z.j) • z.stem.basis.kx

def stroke := Stroke.flash z.stem.F (z.wave 0) z.g

def child : Stem r l := ⟨z.stem.basis, z.stroke.child r.launch⟩

/-- Same grid key, but after the stroke. -/
def port : Port r l := ⟨z.child, z.j⟩

def pass := z.stroke.pass r.launch

def clock (t) := intervalIntegral r.launch t fun u => (z.box u).shape.Q

end Turn

def Stem.turn (z : Stem r l) (j w : 𝓡) : Turn r l := ⟨⟨z, j⟩, w⟩

variable {A B R : ℝ} {t : 𝓡}

theorem Balance.leanBy {d m n} (h : Balance A R d m n) {b} (hb : ‖b‖ ≤ 1) :
    Balance A R d (leanBy m b) (leanBy n b) := by
  refine ⟨h.price, h.depth, leanBy_valid _ _ h.left_valid,
    leanBy_valid _ _ h.right_valid, ?_, h.y, h.d⟩
  change charge d (m.x + b • m.y) (n.x + b • n.y) ≤ _
  trop [hb, h.x, h.y, h.ok]

variable [p : Params]

structure Stem.Good (z : Stem r l) (A : ℝ) : Prop where
  price : 1 ≤ A
  run : r.Good
  lattice : l.Good
  basis : z.basis.Valid
  span : Span r.U z.F
  frame : Poise r A z.frame

structure Port.Good (z : Port r l) (A : ℝ) : Prop extends stem : Stem.Good z.stem A where
  key : z.j ∈ l.keys

structure Turn.Good (z : Turn r l) (A : ℝ) : Prop extends portGood : Port.Good z.toPort A where
  w : ‖z.w‖ ≤ A

theorem Scene.Good.root [Separated p] {s : Scene} (h : s.Good) (hl : l.Good)
    {x} (hx : x ∈ s.run.Ω) :
    (s.root l x).Good (cost 307 ^ 2) :=
  ⟨by tfast, h.run, hl, h.valid hx, h.span hx, h.poise hx⟩

namespace Stem.Good

variable {z : Stem r l} (h : z.Good A)
include h

theorem mono (ha : A ≤ B) : z.Good B :=
  { h with price := h.price.trans ha, frame := h.frame.mono ha }

theorem turn {j w} (hj : j ∈ l.keys) (hw : ‖w‖ ≤ A) :
    (z.turn j w).Good A := ⟨⟨h, hj⟩, hw⟩

theorem det (ht : t ∈ r.U) : (z.F t).det = 1 := h.span.det _ ht

end Stem.Good

namespace Port.Good

variable {z : Port r l} (h : z.Good A)
include h

theorem base : z.base.Valid := leanBy_valid _ _ h.basis

theorem box_valid (ht : t ∈ r.U) : (z.box t).Valid := h.base.push (h.det ht)

theorem probe (c) : (z.probe c).Good r.U := h.span.flash ..

theorem wave_d : z.wave 0 ⬝ᵥ z.base.d = 0 :=
  (l.wave_d h.basis z.j 0).trans (zero_mul _)

theorem wave_y (c) : z.wave c ⬝ᵥ z.base.y = l.ν z.j := l.wave_y h.basis _ c

theorem K_y (ht : t ∈ r.U) (c) : z.K c t ⬝ᵥ (z.box t).y = l.ν z.j :=
  (GramTriple.duality (h.det ht) (z.wave c) z.base.y).trans (h.wave_y c)

theorem K_d (ht : t ∈ r.U) (c) : z.K c t ⬝ᵥ (z.box t).d = c * l.α :=
  (GramTriple.duality (h.det ht) (z.wave c) z.base.d).trans (l.wave_d h.basis z.j c)

theorem slip (ht : t ∈ r.U) (c) :
    z.slip c t = Stroke.projector (z.K c t) *ᵥ (z.box t).kx := by
  rw [Port.box, h.base.push_kx (h.det ht), z.kx]
  exact Stroke.push_L (s := z.probe c) (h.det ht) z.stem.basis.kx

variable [Separated p]

theorem poise : Poise r A z.box := by
  intro R t u ht hu
  rw [z.box_eq, z.box_eq]
  exact (h.frame ht hu).leanBy (h.lattice.b h.key)

theorem unit : ‖l.ν z.j‖ = 1 := h.lattice.unit h.key
theorem ν : l.ν z.j ≠ 0 := (h.lattice.ν_pos h.key).ne'

theorem wave_x (c) : z.wave c ⬝ᵥ z.base.x = 0 :=
  l.tangent h.ν h.basis c

theorem axis_of {g} (hg : g ⬝ᵥ z.base.d = 0) : Stroke.Axis z.base (z.wave 0) g :=
  ⟨h.base, l.ne_zero h.ν h.basis _, h.wave_x _, h.wave_d, hg⟩

theorem K_x (ht : t ∈ r.U) (c) : z.K c t ⬝ᵥ (z.box t).x = 0 :=
  (GramTriple.duality (h.det ht) (z.wave c) z.base.x).trans (h.wave_x c)

theorem K_parts (ht : t ∈ r.U) (c) :
    z.K c t = l.ν z.j • (z.box t).ky + (c * l.α) • (z.box t).kd := by
  rw [← (h.box_valid ht).expansion_dual (z.K c t), h.K_x ht, h.K_y ht, h.K_d ht, zero_smul, zero_add]

theorem slip_zero (ht : t ∈ r.U) :
    z.slip 0 t = (z.box t).shape.Q • (z.box t).X := by
  have a : Stroke.Axis z.base (z.probe 0).k z.stem.basis.kx :=
    h.axis_of z.stem.basis.kx_d
  have e := a.N_eq (t := t) (s := z.probe 0) (h.det ht) rfl
  rw [show z.stem.basis.kx ⬝ᵥ z.base.x = 1 by rw [← z.kx, h.base.kx_x], one_mul] at e
  exact e

end Port.Good

namespace Turn.Good

variable {z : Turn r l} (h : z.Good A)
include h

theorem stroke : z.stroke.Good r.U := h.span.flash ..

theorem child_span : Span r.U z.child.F :=
  Pulse.child_span h.span.openness h.stroke h.run.launch

theorem g_x : z.g ⬝ᵥ z.base.x = z.w / l.ν z.j := by
  rw [g, smul_dotProduct, ← z.kx, h.base.kx_x, smul_eq_mul, mul_one]

theorem child_d (t) : (z.child.frame t).d = (z.stem.frame t).d :=
  z.stroke.child_tangent _ _ h.wave_d

variable [Separated p]

theorem axis : Stroke.Axis z.base z.stroke.k z.g := by
  apply h.axis_of
  rw [g, smul_dotProduct, ← z.kx, z.base.kx_d, smul_zero]

theorem K (ht : t ∈ r.U) :
    z.stroke.K t = l.ν z.j • (z.box t).ky := by
  change z.K 0 t = _
  rw [h.K_parts ht, zero_mul, zero_smul, add_zero]

theorem N (ht : t ∈ r.U) :
    z.stroke.N t = (z.w / l.ν z.j * (z.box t).shape.Q) • (z.box t).X := by
  rw [h.axis.N_eq (h.det ht) rfl, h.g_x]; rfl

theorem child_X (t) : (z.port.box t).X = (z.box t).X :=
  h.axis.child_X ..

/-- Exact shear of projected columns in the changed flag. -/
theorem child_Y (ht : t ∈ r.U) :
    (z.child.frame t).Y = (z.stem.frame t).Y + (z.w * z.clock t) • (z.box t).X := by
  have e := h.axis.child_Y h.stroke h.run.launch ht
  rw [h.axis.coeff_l h.stroke (fun _ _ => rfl) h.run.launch ht, h.g_x,
    show z.stroke.k ⬝ᵥ z.base.y = _ from h.wave_y 0,
    ← _root_.mul_assoc, mul_div_cancel₀ _ h.ν] at e
  change (z.port.stem.frame t).Y = _
  rw [← z.port.Y t, ← z.Y t]
  exact e

end Turn.Good

namespace Port.Good

variable [Separated p] {z : Port r l} (h : z.Good A)
include h

theorem low_K (ht : r.At R t) (c) : R / A ≤ ‖z.K c t‖ := by
  have a := h.poise ht ht
  have e : ‖z.K c t ⬝ᵥ (z.box t).y‖ = 1 := by rw [h.K_y ht.mem, h.unit]
  trop [e, a.left.y, a.ok]

theorem low_Ksq (ht : r.At R t) (c) :
    (R / A) ^ 2 ≤ ‖z.K c t ⬝ᵥ z.K c t‖ := by
  trop [h.low_K ht c, (h.poise ht ht).ok]

theorem Ksq_ne (ht : t ∈ r.U) (c) : z.K c t ⬝ᵥ z.K c t ≠ 0 :=
  norm_pos_iff.mp (by
    have ht' := at_depth (r := r) ht
    trop [h.low_Ksq ht' c, (h.poise ht' ht').ok])

variable {u c : 𝓡} (ht : r.At R t) (hu : r.At R u) (hc : ‖c‖ ≤ 1)
include ht hu hc

theorem fee_K :
    fee t u (z.K c) ≤ A ^ 5 * R := by
  have a := h.poise ht hu
  rw [fee, h.K_parts ht.mem, h.K_parts hu.mem]
  trop [a.ky, a.kd, a.ok, h.unit, hc, h.lattice.tilt]

theorem fee_KsqInv :
    fee t u (fun t => (z.K c t ⬝ᵥ z.K c t)⁻¹) ≤ A ^ 14 / R ^ 2 := by
  trop [h.fee_K ht hu hc, h.low_Ksq ht c, h.low_Ksq hu c, (h.poise ht hu).ok]

theorem fee_projector :
    fee t u (fun t => Stroke.projector (z.K c t)) ≤ A ^ 24 := by
  unfold Stroke.projector
  trop [h.fee_K ht hu hc, h.fee_KsqInv ht hu hc, (h.poise ht hu).ok]

theorem fee_slip :
    fee t u (z.slip c) ≤ A ^ 29 / R ^ 2 := by
  rw [fee, h.slip ht.mem, h.slip hu.mem]
  have a := h.poise ht hu
  trop [h.fee_projector ht hu hc, a.kx, a.ok]

end Port.Good

end Definitions

section Bounds

/-!
## Depth bounds for the pulse turns

If F has the depth bounds pairwise (`Stem.Good`) and the rate is
bounded then so does its child, with constants that are just explicit
powers of the original bound. Similarly a depth-priced stress (`Guard`)
stays depth-priced when passed through. In each retarded integral we
split in the depth basis; see `fee_l` and `fee_feed`. For example,
`fee_l` prices F(t)∫n. At integration depth Q ≥ observation depth R,
the integrand in the kx direction (of the reference label basis)
costs 1/Q⁴ because both physical kx and physical slip N cost 1/Q²;
thus even after multiplying by R² for physical x here we get 1/R².
The ky and kd components at Q are larger (physical ky and kd cost Q,
not 1/Q²) but multiply columns of price 1/R, so also work.
-/

variable [Scale] [p : Params]

open Route
open scoped Rates

/-- Stress path with depth bound through same-depth pairs. -/
structure Guard (r : Route) (S : Path) (A : ℝ) : Prop where
  price : 0 ≤ A
  ni : NearlyInternalOn S r.U
  symm : ∀ t ∈ r.U, (S t).IsSymm
  through {R t u} : r.At R t → r.At R u → fee t u S ≤ A / R ^ 4

variable {r : Route} {l : Lattice} {A B R : ℝ} {t u : 𝓡} {S : Path}

section
omit [Params]

theorem Guard.value (h : Guard r S A) (ht : r.At R t) :
    ‖S t‖ ≤ A / R ^ 4 := fee_left (h.through ht ht)

theorem Guard.mono (h : Guard r S A) (hab : A ≤ B) :
    Guard r S B :=
  { h with price := h.price.trans hab
           through := fun ht hu => (h.through ht hu).trans
             (div_le_div_of_nonneg_right hab (by positivity)) }
end

/-- Two-point bound on a retarded integral. Move the final frame matrix
inside to see depth cancellation. -/
theorem Route.Good.retard (h : r.Good) (F : Path) {f : 𝓡 → AsymptoticVector3}
    (hf : NearlyInternalOn f r.U) (ht : r.At R t) (hu : r.At R u)
    (hb : ∀ {Q x}, r.At Q x → R ≤ Q → fee t u (fun v => F v *ᵥ f x) ≤ A) :
    fee t u (fun v => F v *ᵥ intervalIntegral r.launch v f) ≤ A := by
  have ni v := (NearlyInternalOn.const (F v)).mulVec hf
  have T := h.fee_intervalIntegral (ni t) ht hu (fun _ hx he => fee_left (hb (at_depth hx) he))
  have U := h.fee_intervalIntegral (ni u) ht hu (fun _ hx he => fee_right (hb (at_depth hx) he))
  have sub := h.ord.uIcc_subset h.launch hu.mem
  simp only [fee, ← intervalIntegral_const_mulVec (hf.mono sub),
    ← intervalIntegral_const_mulVec (hf.mono (h.ord.uIcc_subset h.launch ht.mem))]
  change fee t u (fun v => intervalIntegral r.launch v (fun x => F v *ᵥ f x)) ≤ _
  refine fee_le (fee_left T) (fee_right U) (um_trans (fee_sub T) ?_)
  rw [← intervalIntegral_sub ((ni t).mono sub) ((ni u).mono sub)]
  exact h.intervalIntegral_bound ((ni t).sub (ni u)) h.launch hu.mem
    (fun _ hx => fee_sub (hb (at_depth (sub hx)) (h.earlier hu hx)))

variable [Separated p]

namespace Turn.Good

variable {z : Turn r l} (h : z.Good A) (ht : r.At R t) (hu : r.At R u)
include h

section
include ht hu

theorem fee_Kturn : fee t u z.stroke.K ≤ A ^ 5 * R :=
  h.fee_K ht hu (c := 0) (by simp)

theorem fee_proj :
    fee t u (fun t => Stroke.projector (z.stroke.K t)) ≤ A ^ 24 :=
  h.fee_projector ht hu (c := 0) (by simp)

theorem fee_N : fee t u z.stroke.N ≤ A ^ 48 / R ^ 2 := by
  rw [fee, h.N ht.mem, h.N hu.mem]
  have a := h.poise ht hu
  trop [a.X, a.Q, a.ok, h.w, h.unit]

private theorem fee_l :
    fee t u (fun t => z.stroke.F t *ᵥ z.stroke.l r.launch t) ≤ A ^ 54 / R ^ 2 := by
  apply h.run.retard z.stroke.F h.stroke.nreg.ni ht hu
  intro Q y hy he
  have e (x : 𝓡) (v) :
      z.stroke.F x *ᵥ v =
      (z.stem.basis.kx ⬝ᵥ v) • (z.stem.frame x).x +
      (z.stem.basis.ky ⬝ᵥ v) • (z.stem.frame x).y +
      (z.stem.basis.kd ⬝ᵥ v) • (z.stem.frame x).d := by
    conv_lhs => rw [← h.basis.expansion v]
    simp only [mulVec_add, mulVec_smul]
    rfl
  simp only [e]
  have d (k : AsymptoticVector3) :
      k ⬝ᵥ z.stroke.n y = ((z.stem.F y)⁻¹ᵀ *ᵥ k) ⬝ᵥ z.stroke.N y :=
    (GramTriple.duality (h.det hy.mem) k _).symm
  simp only [d, ← h.basis.push_kx (h.det hy.mem), ← h.basis.push_ky (h.det hy.mem),
    ← h.basis.push_kd (h.det hy.mem)]
  have a := h.frame ht hu
  have b := h.frame hy hy
  unfold Stem.frame at *
  trop [a.x, a.y, a.d, a.ok, fee_left b.kx, fee_left b.ky, fee_left b.kd, b.ok,
    fee_left (h.fee_N hy hy), he]

end

theorem child : z.child.Good (A ^ 54) := by
  refine ⟨by trop [h.price], h.run, h.lattice, h.basis, h.child_span, ?_⟩
  intro R t u ht hu
  have a := h.frame ht hu
  refine ⟨by trop [h.price], a.depth, h.basis.push (h.child_span.det _ ht.mem),
    h.basis.push (h.child_span.det _ hu.mem), ?_, ?_, ?_⟩
  · have e (t) :
        (z.child.frame t).x = (z.stem.frame t).x +
        (-(z.j / l.m)) • z.stroke.F t *ᵥ z.stroke.l r.launch t := by
      rw [← l.wave_x h.basis z.j 0]
      exact z.stroke.child_vec ..
    rw [e, e]
    trop [a.x, h.fee_l ht hu, a.ok, Lattice.ratio h.key]
  · have e (t) :
        (z.child.frame t).y = (z.stem.frame t).y +
        l.ν z.j • z.stroke.F t *ᵥ z.stroke.l r.launch t := by
      rw [← l.wave_y h.basis z.j 0]
      exact z.stroke.child_vec ..
    rw [e, e]
    trop [a.y, h.fee_l ht hu, a.ok, h.unit]
  · rw [h.child_d, h.child_d]
    trop [a.d, a.ok]

theorem port_valid : z.port.Good (A ^ 54) := ⟨h.child, h.key⟩

variable (hs : Guard r S B)
include hs

section
include ht hu

private theorem fee_feed :
    fee t u (fun t => (z.stroke.F t)⁻¹ᵀ *ᵥ z.stroke.feed r.launch S t) ≤ B * A ^ 11 / R ^ 3 := by
  apply h.run.retard _ (h.stroke.column_ni hs.ni) ht hu
  intro Q y hy he
  have e {x} (hx : x ∈ r.U) (v) :
      (z.stroke.F x)⁻¹ᵀ *ᵥ v =
      (z.stem.basis.x ⬝ᵥ v) • (z.stem.frame x).kx +
      (z.stem.basis.y ⬝ᵥ v) • (z.stem.frame x).ky +
      (z.stem.basis.d ⬝ᵥ v) • (z.stem.frame x).kd := by
    conv_lhs =>
      rw [← h.basis.expansion_dual v]
      simp only [mulVec_add, mulVec_smul, dotProduct_comm v]
    rw [Stem.frame, h.basis.push_kx (h.det hx),
      h.basis.push_ky (h.det hx), h.basis.push_kd (h.det hx)]
    rfl
  simp only [fee, e ht.mem, e hu.mem]
  have d (k : AsymptoticVector3) :
      k ⬝ᵥ z.stroke.column S y = (z.stem.F y *ᵥ k) ⬝ᵥ S y *ᵥ z.stroke.K y := by
    rw [Stroke.column, dotProduct_mulVec, vecMul_transpose]
    rfl
  simp only [d, ← GramTriple.push_x, ← GramTriple.push_y, ← GramTriple.push_d]
  have a := h.frame ht hu
  have b := h.frame hy hy
  unfold Stem.frame at *
  trop [a.kx, a.ky, a.kd, a.ok, b.left.x, b.left.y, b.left.d, b.ok, he,
    hs.price, hs.value hy, fee_left (h.fee_Kturn hy hy)]

private theorem fee_pass : fee t u (z.pass S) ≤ B * A ^ 83 / R ^ 4 := by
  rw [fee, pass, Stroke.pass, Stroke.via, Stroke.via, Stroke.instant, Stroke.instant,
    Stroke.push_L (h.stroke.det _ ht.mem), Stroke.push_L (h.stroke.det _ hu.mem)]
  unfold DifferentialLayer.odot
  trop [h.fee_feed ht hu hs, h.fee_N ht hu, h.fee_proj ht hu, hs.through ht hu, (h.frame ht hu).ok,
    hs.price]

end

theorem pass : Guard r (z.pass S) (B * A ^ 83) where
  price := by trop [hs.price, h.price]
  ni := h.stroke.pass_ni h.run.launch hs.ni
  symm _ ht := Stroke.via_symm _ _ _ (hs.symm _ ht)
  through ht hu := h.fee_pass ht hu hs

end Turn.Good

section
omit [Params]

/-- Stress column on unnormalized d. -/
def Stem.pitch (z : Stem r l) (S : Path) (t : 𝓡) :=
  S t *ᵥ (z.frame t).d

/-- Corresponding axial component. -/
def Stem.top (z : Stem r l) (S : Path) (t : 𝓡) :=
  (z.frame t).d ⬝ᵥ z.pitch S t

/-- Transfer of pitch through one turn. -/
def Turn.listen (z : Turn r l) (f : 𝓡 → AsymptoticVector3) (t : 𝓡) :=
  f t + (z.w * (z.box t).shape.Q *
    intervalIntegral r.launch t (fun x => (z.box x).ky ⬝ᵥ f x)) • (z.box t).X

end

section
omit [Separated p]

theorem Stem.Good.reg {z : Stem r l} (h : z.Good A) :
    RegularOn z.frame r.U := GramTriple.reg_push (.const _) h.span.reg

theorem Stem.Good.pitch_ni {z : Stem r l} (h : z.Good A) (hs : NearlyInternalOn S r.U) :
    NearlyInternalOn (z.pitch S) r.U := hs.mulVec h.reg.snd.ni

theorem Port.Good.box_reg {z : Port r l} (h : z.Good A) :
    RegularOn z.box r.U := GramTriple.reg_push (.const _) h.span.reg

theorem Port.Good.box_Q {z : Port r l} (h : z.Good A) :
    NearlyInternalOn (fun t => (z.box t).shape.Q) r.U :=
  (GramTriple.reg_shape.ni.comp h.box_reg.ni (fun _ => h.box_valid)).fst.fst

theorem Port.Good.box_ky {z : Port r l} (h : z.Good A) :
    NearlyInternalOn (fun t => (z.box t).ky) r.U := Family.ky h.box_reg.ni

end

namespace Turn.Good

variable {z : Turn r l} (h : z.Good A) (ht : t ∈ r.U)
include h ht

theorem top :
    z.stem.top (z.pass S) t = z.child.top S t := by
  simp only [Stem.top, Stem.pitch, h.child_d]
  exact Stroke.via_axial (h.axis.N_dot (h.det ht) rfl) _ _ _

/-- Exact transfer of mixed-plus-axial column. After expanding F L (feed),
testing against the physical axis just gives (reference axis) · feed,
which only listens for the mixed-plus-axial column of S. -/
theorem listen (hs : Guard r S B) :
    z.stem.pitch (z.pass S) t = z.listen (z.child.pitch S) t := by
  have sub := h.run.ord.uIcc_subset h.run.launch ht
  have ni := h.box_ky.dot (h.child.pitch_ni hs.ni)
  have pitch {u} (hu : u ∈ r.U) :
      (S u)ᵀ *ᵥ (z.stroke.F u *ᵥ z.base.d) = z.child.pitch S u := by
    rw [(hs.symm _ hu).eq, Stem.pitch, h.child_d]; rfl
  have key {u} (hu : u ∈ r.U) :
      z.stroke.K u ⬝ᵥ (S u)ᵀ *ᵥ (z.stroke.F u *ᵥ z.base.d) =
        l.ν z.j • ((z.box u).ky ⬝ᵥ z.child.pitch S u) := by
    rw [pitch hu, h.K hu, smul_dotProduct]
  rw [Stem.pitch, ← ((h.pass hs).symm _ ht).eq]
  rw [Turn.pass, show (z.stem.frame t).d = z.stroke.F t *ᵥ z.base.d from rfl,
    Stroke.pass_axis (h.stroke.det _ ht) h.wave_d (h.axis.N_dot (h.det ht) rfl),
    pitch ht, h.stroke.feed_dot h.run.launch hs.ni ht,
    intervalIntegral_congr (fun _ he => key (sub he)),
      intervalIntegral_smul (ni.mono sub), smul_eq_mul,
    h.N ht, smul_smul, Turn.listen, mul_right_comm, ← _root_.mul_assoc,
    mul_div_cancel₀ _ h.ν]

end Turn.Good

/-- Approximation by a theoretical pitch. -/
structure Echo (z : Stem r l) (S : Path) (f : 𝓡 → AsymptoticVector3) (C : ℝ) : Prop where
  price : 0 ≤ C
  ni : NearlyInternalOn f r.U
  err {R : ℝ} {t : 𝓡} : r.At R t → ‖z.pitch S t - f t‖ ≤ C / R ^ 5

variable {z : Turn r l} {f g : 𝓡 → AsymptoticVector3} {C : ℝ}

omit [Params] in
theorem Echo.congr {z : Stem r l} (h : Echo z S f C) (e : EqOn f g r.U) :
    Echo z S g C where
  price := h.price
  ni := h.ni.congr e.symm
  err ht := by rw [← e ht.mem]; exact h.err ht

namespace Turn.Good
variable (h : z.Good A)
include h

omit [Separated p] in
theorem listen_fix (hf : ∀ t ∈ r.U, (z.box t).ky ⬝ᵥ f t = 0) :
    EqOn (z.listen f) f r.U := by
  intro t ht
  rw [Turn.listen, intervalIntegral_eq_zero_of_uIcc
    (fun _ he => hf _ (h.run.ord.uIcc_subset h.run.launch ht he)),
    mul_zero, zero_smul, add_zero]

omit [Separated p] in
theorem ni_listen (hf : NearlyInternalOn f r.U) : NearlyInternalOn (z.listen f) r.U := by
  have x := GramTriple.reg_X.ni.comp h.box_reg.ni (fun _ => h.box_valid)
  have k := (h.box_ky.dot hf).intervalIntegral_right h.run.ord h.run.launch
  exact hf.add ((((NearlyInternalOn.const z.w).mul h.box_Q).mul k).smul x)

/-- Transfer of an approximate mixed column; no estimates on errors in other
columns needed. -/
theorem echo (hs : Guard r S B) (he : Echo z.child S f C) :
    Echo z.stem (z.pass S) (z.listen f) (C * A ^ 53) where
  price := by trop [he.price, h.price]
  ni := h.ni_listen he.ni
  err {R t} ht := by
    let d x := (z.box x).ky ⬝ᵥ z.child.pitch S x - (z.box x).ky ⬝ᵥ f x
    have sub := h.run.ord.uIcc_subset h.run.launch ht.mem
    have nx := h.box_ky.dot (h.child.pitch_ni hs.ni)
    have ny := h.box_ky.dot he.ni
    rw [h.listen ht.mem hs, Turn.listen, Turn.listen, add_sub_add_comm, ← sub_smul, ← mul_sub,
      ← intervalIntegral_sub (nx.mono sub) (ny.mono sub)]
    have a := h.poise ht ht
    have bound : ‖intervalIntegral r.launch t d‖ ≤ C * A ^ 5 / R ^ 4 := by
      apply h.run.intervalIntegral_bound (nx.sub ny) h.run.launch ht.mem
      intro x hx
      rw [← dotProduct_sub]
      have e := at_depth (sub hx)
      trop [he.err e, fee_left (h.poise e e).ky, h.run.earlier ht hx, a.ok, he.price]
    trop [he.err ht, bound, fee_left a.X, fee_left a.Q, h.w, a.ok, he.price]

end Turn.Good

section
omit [Params]

theorem Guard.congr (h : Guard r S A) {T} (e : EqOn T S r.U) :
    Guard r T A where
  price := h.price
  ni := h.ni.congr e
  symm _ ht := by rw [e ht]; exact h.symm _ ht
  through ht hu := by rw [fee, e ht.mem, e hu.mem]; exact h.through ht hu

theorem Echo.transfer {z : Stem r l} (h : Echo z S f C) {T} (e : EqOn T S r.U) :
    Echo z T f C where
  price := h.price
  ni := h.ni
  err ht := by rw [Stem.pitch, e ht.mem]; exact h.err ht

end

namespace Turn.Good

omit [Separated p]
variable (h : z.Good A) (ht : t ∈ r.U) (hs : NearlyInternalOn S r.U)
include h ht hs

theorem pass_sub {T} (hg : NearlyInternalOn T r.U) :
    z.pass (fun t => S t - T t) t = z.pass S t - z.pass T t := by
  exact eq_sub_iff_add_eq.mpr
    (h.stroke.pass_add h.run.launch (hs.sub hg) hg (C := S)
      (fun _ _ => (sub_add_cancel _ _).symm) ht).symm

theorem pass_smul (c : 𝓡) :
    z.pass (fun t => c • S t) t = c • z.pass S t := by
  exact h.stroke.pass_scale h.run.launch hs (fun _ _ => rfl) ht

end Turn.Good

end Bounds

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
