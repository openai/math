module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EnergyPaymentForClockProbe
public import OAI.Analysis.AsymptoticField.MovingDomain.HigherDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedPairGeometry
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Analysis.AsymptoticField MovingDomain Orr Set Matrix
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

variable [Scale]

namespace Wire

/-! ## Ribbon, values, quotes -/
section

variable {g : Chart}

/-- Tilted path prices, maintaining validity and det one, with room to lose fees. -/
structure Ribbon (g : Chart) (ε : ℝ) (f : 𝓡 → GramTriple)
    (F : 𝓡 → AsymptoticMatrix3) : Prop extends TiltedPathEstimates g ε f F where
  nonneg : 0 ≤ ε
  tiny : ε * g.k < 1
  det (z : 𝓡) (hz : z ∈ slit) : (F z).det = 1
  valid (z : 𝓡) (hz : z ∈ slit) : (f z).Valid

variable {ε : ℝ}

/-- Quotes at the center. -/
structure Value (g : Chart) (v : GramTriple) : Prop where
  ok : g.OK
  valid : v.Valid
  d : 1 / (g.r * g.k) ≤ ‖v.shape.D‖ ∧ ‖v.shape.D‖ ≤ g.k / g.r
  q : g.m / (g.r * g.k) ≤ ‖v.q‖ ∧ ‖v.q‖ ≤ g.k * g.m / g.r
  Q : ‖v.shape.Q‖ ≤ g.k * g.pace ∧ g.pace ≤ g.k * ‖v.shape.Q‖
  r : ‖v.shape.r‖ ≤ g.k * g.gap ∧ g.gap ≤ g.k * ‖v.shape.r‖
  η : ‖v.shape.η‖ ≤ g.k * g.slope
  huge : g.b ≤ g.r → g.b ^ 3 ≤ g.k * max ‖v.shape.η‖ ‖v.shape.r‖

attribute [local trop_rule] norm_dotProduct_le norm_dotProduct_self

lemma x_norm {v : GramTriple} (h : v.Valid) : ‖v.hat.x‖ = 1 := by trop [congrArg norm h.hat_xx]

lemma y_norm {v : GramTriple} (h : v.Valid) : ‖v.hat.y‖ = 1 := by trop [congrArg norm h.hat_yy]

lemma readQ (v : GramTriple) : v.shape.Q = v.q⁻¹ * v.q⁻¹ := by rw [← sq, inv_pow, v.q_sq]; rfl

private lemma read_x {v : GramTriple} (h : v.Valid) (u : AsymptoticVector3) :
    v.hat.x ⬝ᵥ v.proj u = v.hat.x ⬝ᵥ u :=
  v.dot_proj _ (by rw [h.hat_d, dotProduct_smul, h.hat_xd, smul_zero])

private lemma readη {v : GramTriple} (h : v.Valid) : v.shape.η = v.q⁻¹ * (v.hat.x ⬝ᵥ v.y) := by
  rw [← read_x h v.y, ← GramTriple.Y, h.hat_xY, inv_mul_cancel_left₀ h.q_pos.ne']

private lemma readq {v : GramTriple} (h : v.Valid) : v.hat.x ⬝ᵥ v.x = v.q := by
  rw [← read_x h v.x, ← GramTriple.X, h.hat_X, dotProduct_smul, h.hat_xx, smul_eq_mul, mul_one]

section

variable {f : GramTriple} {F : AsymptoticMatrix3} (h : Sits g f F)
local notation "R" => (GramTriple.push f F)
include h

private lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Sits.speed :
    ‖(R).shape.Q‖ ≤ g.c ^ 2000 * g.pace ∧ g.pace ≤ g.c ^ 2000 * ‖(R).shape.Q‖ := by
  rw [readQ]
  constructor <;> trop [h.ok.base, g.ok_m, h.detail.q]

private lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Sits.gap :
    ‖(R).shape.r‖ ≤ g.c ^ 3000 * g.gap ∧ g.gap ≤ g.c ^ 3000 * ‖(R).shape.r‖ := by
  rw [PlaneKinematics.Shape.r, show (R).shape.D = (R).D from rfl]
  constructor <;> trop [h.ok.base, h.detail.d, h.speed, g.ok_m]

private lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Sits.huge
    (hr : g.b ≤ g.r) :
    g.b ^ 3 ≤ g.k * max ‖(R).shape.η‖ ‖(R).shape.r‖ := by
  -- If leverage is large the horizontal component is small
  -- compared with q. Test the x decomposition against the unit direction.
  have a : ‖(R).x - f.x 2 • (R).y‖ ≤ g.c ^ 2 / g.r := h.const.shear.center
  have b : ‖(R).q - f.x 2 * ((R).q * (R).shape.η)‖ ≤ g.c ^ 2 / g.r := by
    have e := norm_dotProduct_le (R).hat.x ((R).x - f.x 2 • (R).y)
    rw [x_norm h.valid, one_mul, dotProduct_sub, readq h.valid, dotProduct_smul,
      ← read_x h.valid (R).y, ← GramTriple.Y, h.valid.hat_xY] at e
    exact e.trans a
  have m : g.m = (g.r / g.b) ^ 3 := by unfold Chart.m; trop [h.ok.base, hr]
  trop [h.ok.base, g.ok_m, h.detail.q.1, h.gap.2, h.tilt.x, b, m]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Sits.value :
    Value g R where
  ok := h.ok
  valid := h.valid
  d := by
    rw [show (R).shape.D = (R).D from rfl]
    constructor <;> trop [h.ok.base, h.detail.d]
  q := by constructor <;> trop [h.ok.base, g.ok_m, h.detail.q]
  Q := by constructor <;> trop [h.ok.base, h.speed, g.ok_m]
  r := by constructor <;> trop [h.ok.base, g.ok_m, h.gap]
  η := by
    have y : ‖(R).y‖ ≤ g.c * g.Y / g.r := h.const.y.center
    rw [readη h.valid]
    trop [h.ok.base, g.ok_m, h.detail.q, y, h.ok.column.1, x_norm h.valid]
  huge := h.huge

end

/-- Arc quotes. The two lengths D and q and directions x-hat and y-hat,
as well as speed and gap,
come with *relative* precision `δ` (see `Quote.Q`, `Quote.r`);
the intercept uses a fixed scale instead. -/
structure Quote (g : Chart) (δ : ℝ) (R : 𝓡 → GramTriple) : Prop where
  nonneg : 0 ≤ δ
  tiny : δ < 1
  center : Value g (R 0)
  D : TwinExact δ (fun z => (R z).shape.D)
  q : TwinExact δ (fun z => (R z).q)
  axis : TwinFare δ (fun z => (R z).hat.x) 1
  flank : TwinFare δ (fun z => (R z).hat.y) 1
  η : TwinFare δ (fun z => (R z).shape.η) (g.k * g.slope)

namespace Quote

variable {δ : ℝ} {R : 𝓡 → GramTriple} (h : Quote g δ R)
include h

lemma iq : TwinExact δ (fun z => (R z).q⁻¹) :=
  h.q.inv h.nonneg h.tiny h.center.valid.q_pos.ne'

lemma iD : TwinExact δ (fun z => (R z).shape.D⁻¹) :=
  h.D.inv h.nonneg h.tiny h.center.valid.shape_pos.2.ne'

lemma Q : TwinExact δ (fun z => (R z).shape.Q) :=
  (h.iq.mul h.iq).congr fun _ _ => readQ _

lemma iQ : TwinExact δ (fun z => (R z).shape.Q⁻¹) :=
  h.Q.inv h.nonneg h.tiny h.center.valid.shape_pos.1.ne'

lemma r : TwinExact δ (fun z => (R z).shape.r) :=
  (h.Q.mul h.iD).congr fun _ _ => div_eq_mul_inv ..

end Quote

namespace Ribbon

/-- Project at full price if the normal is known to relative precision. -/
private lemma proj {R : 𝓡 → GramTriple} {C : ℝ}
    (he : 0 ≤ ε) (ht : ε < 1) (v : (R 0).Valid)
    (d : TwinExact ε (fun z => (R z).d)) (x : TwinFare ε (fun z => (R z).x) C) :
    TwinFare ε (fun z => (R z).X) C := by
  have l : TwinExact ε (fun z => (R z).D) := d.length he ht v.d_ne
  have i := (l.mul l).inv he ht (mul_ne_zero v.D_pos.ne' v.D_pos.ne')
  refine (x.sub ?_).mono (max_le le_rfl le_rfl)
  refine ((((d.dot x).mul i).smul d).mono ?_).congr ?_
  · simp only [norm_inv, norm_mul, GramTriple.norm_D]
    trop [x.nonneg]
  · intro z _
    dsimp only
    rw [GramTriple.axial, ← sq, GramTriple.D_sq, div_eq_mul_inv]

variable {f : 𝓡 → GramTriple} {F : 𝓡 → AsymptoticMatrix3} (h : Ribbon g ε f F)
include h

private lemma relative :
    let R z := (f z).push (F z)
    TwinExact (ε * g.k) (fun z => (R z).d) ∧ TwinExact (ε * g.k) (fun z => (R z).X) := by
  intro R
  have ok := h.sits.ok.base
  have e := h.nonneg
  have k0 : 0 ≤ ε * g.k := by trop [ok, e]
  let δ := ε * g.c ^ 1002
  have a : ε ≤ δ := by trop [ok, e]
  have b : δ ≤ ε * g.k := by trop [ok, e]
  have pos := e.trans a
  have t := b.trans_lt h.tiny
  have d := h.d.exact_at e pos t.le (by
    rw [← GramTriple.norm_D]
    trop [ok, e, h.sits.detail.d])
  refine ⟨d.loosen pos b, ?_⟩
  refine (proj (R := R) pos t h.sits.valid d (h.x.loosen e a)).exact_at pos k0 h.tiny.le ?_
  rw [← GramTriple.norm_q]
  trop [ok, e, h.sits.detail.q, g.ok_m]

lemma quote : Quote g (ε * g.k) (fun z => (f z).push (F z)) := by
  let R z := (f z).push (F z)
  have ok := h.sits.ok.base
  have p : ε ≤ ε * g.k := by trop [ok, h.nonneg]
  have n := h.nonneg.trans p
  have v := h.sits.valid
  obtain ⟨d, x⟩ := h.relative
  have D : TwinExact _ (fun z => (R z).D) := d.length n h.tiny v.d_ne
  have q : TwinExact _ (fun z => (R z).q) := x.length n h.tiny v.X_ne
  have i := D.inv n h.tiny v.D_pos.ne'
  have j := q.inv n h.tiny v.q_pos.ne'
  have axis : TwinExact _ (fun z => (R z).hat.x) := j.smul x
  have a : TwinFare _ _ 1 := axis.mono (x_norm v).le
  refine ⟨n, h.tiny, h.sits.value, D, q, a, ?_, ?_⟩
  · -- For the other unit direction, price the orientation factor
    -- via *launch* triad.
    have b : TwinFare (ε * g.k) (fun z => (R z).Ω) 1 := by
      let basis := h.basis
      have e : TwinFare ε (fun z => (R z).Ω) (g.c * (‖asymptoticUnitVec 2‖ * g.c)) :=
        (basis.x.dot ((TwinFare.const ε _).cross basis.d)).congr fun z hz => by
          rw [GramTriple.push_Ω, h.det z hz, one_mul, GramTriple.Ω, (basis.fixed z hz).1]
      exact (e.exact_at h.nonneg n h.tiny.le (by
        rw [norm_asymptoticUnitVec, v.norm_Ω]; trop [h.nonneg, ok])).mono v.norm_Ω.le
    change TwinFare _ (fun z => ((R z).Ω / (R z).D) • ((R z).d ⨯₃ (R z).hat.x)) 1
    simp only [div_eq_mul_inv]
    refine ((b.mul i).smul (d.cross a)).mono ?_
    rw [norm_inv, GramTriple.norm_D]
    trop []
  · refine ((TwinFare.mul j (a.dot (h.y.loosen h.nonneg p))).mono ?_).congr ?_
    · rw [norm_inv]
      trop [ok, g.ok_m, h.sits.ok.column.1, h.sits.detail.q]
    · intro z hz
      exact readη ((h.valid z hz).push (h.det z hz))

end Ribbon

end

/-! ## Fanning: dual vertical as normal

For three horizontal axes (the d legs), factor each transverse wedge
through the squared length of the normal; both factors invertible
through rays.
-/

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.horizontal_cross
    {u v : AsymptoticVector3} (hu : u 2 = 0) (hv : v 2 = 0) :
    u ⨯₃ v = ((u ⨯₃ v) 2) • asymptoticUnitVec 2 := by
  ext i
  fin_cases i <;> simp [cross_apply, hu, hv, asymptoticUnitVec]

def head (F : AsymptoticMatrix3) := F.adjugateᵀ *ᵥ asymptoticUnitVec 2

private lemma head_columns (F : AsymptoticMatrix3) :
    head F = (F *ᵥ asymptoticUnitVec 0) ⨯₃ (F *ᵥ asymptoticUnitVec 1) :=
  cofactor_col F 2

lemma dualHead {F : AsymptoticMatrix3} (h : F.det = 1) :
    head F = F⁻¹ᵀ *ᵥ asymptoticUnitVec 2 := by rw [inv_of_det_one h, head]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.axis_wedge
    {F : AsymptoticMatrix3} (hd : F.det = 1)
    {u v : AsymptoticVector3} (hu : u 2 = 0) (hv : v 2 = 0) :
    let n := F⁻¹ᵀ *ᵥ asymptoticUnitVec 2
    (F *ᵥ u) ⬝ᵥ (n ⨯₃ (F *ᵥ v)) = ((v ⨯₃ u) 2) * (n ⬝ᵥ n) := by
  rw [← dualHead hd]
  dsimp only
  rw [triple_product_permutation, cross_mulVec, ← adjugate_transpose]
  nth_rw 1 [horizontal_cross hv hu]
  rw [mulVec_smul, dotProduct_smul]
  rfl

private lemma inverse {g : Chart} {ε R : ℝ} (ok : g.OK)
    (nn : 0 ≤ ε) (tiny : ε * g.k < 1) (pay : g.k * g.r ^ 100 ≤ R)
    {v : 𝓡 → 𝓡} (h : TwinFare ε v (g.c ^ 6 / g.r ^ 4))
    (low : 1 / (g.c ^ 3 * g.r ^ 4) ≤ ‖v 0‖) :
    v 0 ≠ 0 ∧ Fare (fun z => (v z)⁻¹) R :=
  have nz : v 0 ≠ 0 := norm_ne_zero_iff.mp (by trop [low, ok.base])
  have d : 0 ≤ ε * g.k := by trop [nn, ok.base]
  have e := h.exact_at nn d tiny.le (by trop [nn, ok.base, low])
  ⟨nz, (e.inv d tiny nz).fare.mono (by trop [pay, ok.base, low])⟩

section
variable {g : Chart} {ε : ℝ} {F : 𝓡 → AsymptoticMatrix3} {f f' : 𝓡 → GramTriple}
variable (h : Ribbon g ε f F)
include h

private lemma normal_twin :
    TwinFare ε (fun z => head (F z)) (g.c ^ 2 / g.r ^ 2) :=
  ((h.hor 0 (by decide)).cross (h.hor 1 (by decide)) |>.mono
    (by rw [← sq, div_pow])).congr fun z _ => head_columns _

private lemma normal_bound :
    1 / (g.c * g.r ^ 2) ≤ ‖head (F 0)‖ := by
  rw [head_columns]; exact h.sits.shape.wedge

variable {R : ℝ} (pay : g.k * g.r ^ 100 ≤ R)

include pay

lemma angle_ray (h' : Ribbon g ε f' F)
    (turn : g.c⁻¹ ≤ ‖(f' 0).d ⨯₃ (f 0).d‖) :
    let v z := ((f z).push (F z)).d ⬝ᵥ (head (F z) ⨯₃ ((f' z).push (F z)).d)
    v 0 ≠ 0 ∧ Fare (fun z => (v z)⁻¹) R := by
  apply inverse h.sits.ok h.nonneg h.tiny pay
    ((h.d.dot ((normal_twin h).cross h'.d)).mono (by trop [h.sits.ok.base]))
  rw [GramTriple.push_d, GramTriple.push_d, dualHead h.sits.det,
    axis_wedge h.sits.det h.sits.tilt.d h'.sits.tilt.d,
    ← dualHead h.sits.det, norm_mul, norm_dotProduct_self]
  rw [horizontal_cross h'.sits.tilt.d h.sits.tilt.d,
    norm_smul, norm_asymptoticUnitVec, mul_one] at turn
  trop [normal_bound h, turn, h.sits.ok.base]

lemma head_ray :
    let n z := head (F z)
    let v z := n z ⬝ᵥ n z
    Fare n R ∧ v 0 ≠ 0 ∧ Fare (fun z => (v z)⁻¹) R := by
  have d := normal_twin h
  refine ⟨d.fare.mono (by trop [h.sits.ok.base, pay]), ?_⟩
  apply inverse h.sits.ok h.nonneg h.tiny pay ((d.dot d).mono (by trop [h.sits.ok.base]))
  rw [norm_dotProduct_self]
  trop [normal_bound h, h.sits.ok.base]

end

/-! ## Clock and intercept -/

/-- Drift of the intercept at an instantaneous frame. -/
def drift (v : GramTriple) (A : AsymptoticMatrix3) :=
  v.shape.r * (v.hat.x ⬝ᵥ (A *ᵥ v.hat.y) + v.hat.y ⬝ᵥ (A *ᵥ v.hat.x))

lemma eta_deriv {s : Seat} {D : Set 𝓡} (h : s.Good D) {t} (ht : t ∈ D) :
    HasDerivAt (fun u => (s.shape u).η) (drift (s.frame t) (s.grad t)) t :=
  (h.evolves_η ht).hasDerivAt

lemma eta_elapsed {s : Seat} {D : Set 𝓡} (h : s.Good D) {u t} (hu : u ∈ D) (ht : t ∈ D) :
    (s.shape t).η - (s.shape u).η = intervalIntegral u t (fun v => drift (s.frame v) (s.grad v)) :=
  have sub := h.ord.uIcc_subset hu ht
  (intervalIntegral_eq_sub (h.shape.fst.snd.ni.mono sub)
    fun _ hv => (eta_deriv h (sub hv)).hasDerivWithinAt).symm

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
variable {D : Set 𝓡} {S : Set X} {a : 𝓡} {s : X → Seat}

/-- Jointly nearly-internal data (even if launches are elsewhere). -/
structure Track (D : Set 𝓡) (S : Set X) (s : X → Seat) : Prop where
  valid {p} : p ∈ D ×ˢ S → ((s p.2).frame p.1).Valid
  frame : NearlyInternalOn (fun p => (s p.2).frame p.1) (D ×ˢ S)
  grad : NearlyInternalOn (fun p => (s p.2).grad p.1) (D ×ˢ S)

namespace Track
variable (h : Track D S s)
include h

lemma hat : NearlyInternalOn (fun p => ((s p.2).frame p.1).hat) (D ×ˢ S) :=
  GramTriple.reg_hat.ni.comp h.frame (fun _ hp => h.valid hp)

lemma shape : NearlyInternalOn (fun p => (s p.2).shape p.1) (D ×ˢ S) :=
  GramTriple.reg_shape.ni.comp h.frame (fun _ hp => h.valid hp)

lemma iq : NearlyInternalOn (fun p => ((s p.2).frame p.1).q⁻¹) (D ×ˢ S) :=
  (GramTriple.reg_q.ni.comp h.frame (fun _ hp => h.valid hp)).inv (fun _ hp => (h.valid hp).q_pos.ne')

lemma iD : NearlyInternalOn (fun p => ((s p.2).shape p.1).D⁻¹) (D ×ˢ S) :=
  h.shape.snd.inv fun _ hp => (h.valid hp).D_pos.ne'

lemma iQ : NearlyInternalOn (fun p => ((s p.2).shape p.1).Q⁻¹) (D ×ˢ S) :=
  h.shape.fst.fst.inv fun _ hp => (h.valid hp).shape_pos.1.ne'

lemma drifting : NearlyInternalOn (fun p => drift ((s p.2).frame p.1) ((s p.2).grad p.1)) (D ×ˢ S) :=
  let x := h.hat.fst.fst
  let y := h.hat.fst.snd
  (h.shape.fst.fst.div h.shape.snd (fun _ hp => (h.valid hp).D_pos.ne')).mul
    ((x.dot (h.grad.mulVec y)).add (y.dot (h.grad.mulVec x)))

end Track

/-- A family with common launch and jointly nearly-internal pose data. -/
structure Series (D : Set 𝓡) (S : Set X) (a : 𝓡) (s : X → Seat) : Prop extends Track D S s where
  start : a ∈ D
  launch : ∀ x ∈ S, (s x).launch = a
  scene : ∀ x ∈ S, (s x).Good D

namespace Series
variable (h : Series D S a s)
include h

lemma time : NearlyInternalOn (fun p => (s p.2).time p.1) (D ×ˢ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (NearlyInternalOn.const 0).congr (fun _ hp => (notMem_empty _ hp.2).elim)
  exact (h.shape.fst.fst.intervalIntegral_joint_left (h.scene x hx).ord h.start).congr fun p hp => by
    rw [Seat.time, PlaneKinematics.Shape.clock, h.launch p.2 hp.2]
    rfl

lemma line {v : 𝓡 → X} (n : NearlyInternalOn v slit) (m : MapsTo v slit S) :
    Series D slit a (fun z => s (v z)) :=
  ⟨⟨fun {p} hp => h.valid (p := (p.1, v p.2)) ⟨hp.1, m hp.2⟩,
    h.frame.compRight n m, h.grad.compRight n m⟩,
    h.start, fun _ hz => h.launch _ (m hz), fun _ hz => h.scene _ (m hz)⟩

end Series

/-- Relative oscillation estimate under positive-mass integration. -/
private lemma positiveIntegral {f : 𝓡 → 𝓡 → 𝓡} {δ : ℝ} {b : 𝓡}
    (d0 : 0 ≤ δ) (d1 : δ ≤ 1)
    (h : ∀ t ∈ uIcc a b, TwinExact δ (fun z => f z t))
    (n : NearlyInternalOn (fun p => f p.1 p.2) (slit ×ˢ uIcc a b))
    (p : ∀ t ∈ uIcc a b, 0 ≤ f 0 t) :
    TwinExact δ (fun z => intervalIntegral a b (f z)) := by
  have nz (z) (hz : z ∈ slit) : NearlyInternalOn (f z) (uIcc a b) :=
    n.holdLeft hz
  have n0 := nz _ zero_mem_slit
  obtain ⟨M, hM⟩ := (kSet_uIcc.image n0).isBounded.exists_norm_le
  let g z t := f z t - f 0 t
  have nd : NearlyInternalOn (fun p => g p.1 p.2) (slit ×ˢ uIcc a b) :=
    n.sub n0.liftRight
  have hd : ∀ t ∈ uIcc a b, Fare (fun z => g z t) (δ * M) :=
    fun t ht => ((h t ht).diff d0).mono (mul_le_mul_of_nonneg_left (hM _ ⟨_, ht, rfl⟩) d0)
  apply TwinExact.mk _ d0 d1
  refine ((arc_intervalIntegral (f := g) nd hd).fare ?_).congr
    (fun z hz => (intervalIntegral_sub (nz z hz) n0).symm)
  intro z hz
  exact norm_intervalIntegral_le_norm_intervalIntegral
    ((niOn_arc' (f := g) nd hd).holdLeft hz)
    n0 p d0 (fun t ht => ((h t ht).diff d0).norm_arc hz)

/-- Arc prices moving over a full clock. -/
structure Sweep (D : Set 𝓡) (a : 𝓡) (s : 𝓡 → Seat) (g : 𝓡 → Chart)
    (δ : ℝ) : Prop extends Series D slit a s where
  quote {t} (ht : t ∈ D) : Quote (g t) δ (fun z => (s z).frame t)

/-- Arc prices through a day. -/
structure Exposure (s : Seat) (D : Set 𝓡) (t w : 𝓡) (g : Chart) (δ : ℝ) : Prop where
  scene : s.Good D
  moves : ∀ z ∈ slit, t + z * w ∈ D
  quote : Quote g δ (fun z => s.frame (t + z * w))
  fee : Fare (fun z => s.grad (t + z * w)) g.c

variable {δ : ℝ} {t u : 𝓡}

lemma Quote.wind {g : Chart} {R : 𝓡 → GramTriple} (h : Quote g δ R)
    {A : 𝓡 → AsymptoticMatrix3} {e c : ℝ} (p : TwinFare e A c) (le : δ ≤ e) :
    TwinFare e (fun z => drift (R z) (A z)) (‖(R 0).shape.r‖ * c) := by
  have x := h.axis.loosen h.nonneg le
  have y := h.flank.loosen h.nonneg le
  simpa only [drift, max_self, one_mul, mul_one] using (h.r.loosen h.nonneg le).mul
    ((x.dot (p.mulVec y)).add (y.dot (p.mulVec x)))

namespace Sweep

variable {g : 𝓡 → Chart} {s : 𝓡 → Seat} (h : Sweep D a s g δ)
include h

lemma elapsed (ht : t ∈ D) (hu : u ∈ D) : TwinExact δ (fun z => (s z).time t - (s z).time u) := by
  have sub := (h.scene _ zero_mem_slit).ord.uIcc_subset hu ht
  have q := h.quote ht
  let f z v := ((s z).shape v).Q
  have n := h.shape.fst.fst.swapPair.mono (prod_mono_right sub)
  have p := positiveIntegral (a := u) (b := t) (f := f) q.nonneg q.tiny.le
    (fun _ hv => (h.quote (sub hv)).Q) n
    (fun _ hv => ((h.scene _ zero_mem_slit).Q_pos (sub hv)).le)
  exact p.congr fun z hz => (h.scene z hz).elapsed hu ht

lemma clock (ht : t ∈ D) : TwinExact δ (fun z => (s z).time t) :=
  (h.elapsed ht h.start).congr fun z hz => by
    simp [Seat.time, PlaneKinematics.Shape.clock, h.launch z hz]

lemma displacement (ht : t ∈ D) (hu : u ∈ D) {R c : ℝ} (length : ‖t - u‖ ≤ 1)
    (p : ∀ v ∈ uIcc u t, TwinFare δ (fun z => (s z).grad v) c)
    (gap : ∀ v ∈ uIcc u t, ‖((s 0).shape v).r‖ ≤ R) :
    TwinFare δ (fun z => ((s z).shape t).η - ((s z).shape u).η) (R * c) := by
  have sub := (h.scene _ zero_mem_slit).ord.uIcc_subset hu ht
  have n := h.drifting.swapPair.mono (prod_mono_right sub)
  let g' z v := drift ((s z).frame v) ((s z).grad v)
  have hd (v) (hv : v ∈ uIcc u t) : TwinFare δ (fun z => g' z v) (R * c) :=
    ((h.quote (sub hv)).wind (p _ hv) le_rfl).mono
      (mul_le_mul_of_nonneg_right (gap _ hv) (p _ hv).nonneg)
  exact ((TwinFare.integrate (f := g') n hd).mono
    (mul_le_of_le_one_left (hd _ left_mem_uIcc).nonneg length)).congr
    (fun z hz => eta_elapsed (h.scene z hz) hu ht)

end Sweep

namespace Exposure

variable {s : Seat} {w : 𝓡} {g : Chart} (h : Exposure s D t w g δ)
include h

lemma clock : Fare (fun z => s.time (t + z * w) - s.time t) (‖w‖ * ‖(s.shape t).Q‖) := by
  refine LineExtensionBound.fare_prim_gap (f := fun u => (s.shape u).Q) ?_ h.scene.time.ni
    (fun _ hu => h.scene.time_deriv hu) h.moves
  exact h.quote.Q.fare.mono (by simp; exact le_rfl)

lemma displacement :
    Fare (fun z => (s.shape (t + z * w)).η - (s.shape t).η) (‖w‖ * (‖(s.shape t).r‖ * g.c)) := by
  have k := (h.quote.wind (TwinFare.of_fare h.fee) h.quote.tiny.le).fare
  refine LineExtensionBound.fare_prim_gap ?_ h.scene.shape.fst.snd.ni
    (fun _ hu => eta_deriv h.scene hu) h.moves
  exact k.mono (by simp; exact le_rfl)

end Exposure

end Wire

/-! ## Duties -/
namespace Almanac

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  {S : Sheet X} {ok : S.OK} {w : Set (X → X)} {C B : ℝ}

private lemma i_len {v : X → AsymptoticVector3} (d : Duty ok w v C)
    (nv : ∀ x ∈ S.dom, v x ≠ 0)
    (i : LineExtensionBound S (fun x => (clen (v x))⁻¹) B) (c : 1 ≤ C) (b : 1 ≤ B) :
    Duty ok w (fun x => (clen (v x))⁻¹) (C ^ 2 * B ^ 3) := by
  refine ⟨i.mono (by trop [c, b]), fun u hu => ?_⟩
  refine (((((d.loan.dot (d.rate u hu)).mul i).mul (i.pow 2)).neg).mono
    (by trop [c, b])).congr fun x hx => ?_
  have n := nv x hx
  have k := (d.cdAt hx (u x)).clen n
  dsimp only
  rw [(k.inv (clen_pos.mpr n).ne').eqn, inv_pow, div_eq_mul_inv, div_eq_mul_inv]

lemma body (R : X → GramTriple) (hv : ∀ p ∈ S.dom, (R p).Valid) (hc : 1 ≤ C)
    (dd : Duty ok w (fun p => (R p).d) (C ^ 2))
    (x : Duty ok w (fun p => (R p).x) (C ^ 2))
    (d : LineExtensionBound S (fun p => (R p).D⁻¹) C)
      (q : LineExtensionBound S (fun p => (R p).q⁻¹) C) :
    Duty ok w (fun p => (R p).D⁻¹) (C ^ 7) ∧
    Duty ok w (fun p => (R p).axial (R p).x) (C ^ 18) ∧
    Duty ok w (fun p => (R p).X) (C ^ 20) ∧
    Duty ok w (fun p => (R p).q⁻¹) (C ^ 43) := by
  have l : Duty ok w (fun p => (R p).D⁻¹) (C ^ 7) :=
    (i_len dd (fun p hp => (hv p hp).d_ne) d (by trop [hc]) hc).mono (by trop [hc])
  have a : Duty ok w (fun p => (R p).axial (R p).x) (C ^ 18) :=
    (((dd.dot x).mul (l.mul l)).mono (by trop [hc])).congr fun _ _ => by
      rw [GramTriple.axial, div_eq_mul_inv, ← GramTriple.D_sq, ← inv_pow, sq]
  have e : Duty ok w (fun p => (R p).X) (C ^ 20) :=
    (x.sub (a.smul dd)).mono (by trop [hc])
  exact ⟨l, a, e, (i_len e (fun p hp => (hv p hp).X_ne) q
    (by trop [hc]) hc).mono (by trop [hc])⟩

end Almanac
end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
