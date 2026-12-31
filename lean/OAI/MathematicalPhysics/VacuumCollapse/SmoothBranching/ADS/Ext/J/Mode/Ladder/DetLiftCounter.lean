module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder.PolySolver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory

/-!
# Counterterm on the ideal leg

It too has a packet-compatible expansion. In the counterterm
formula, the undifferentiated modulation terms cancel each other.
The remaining product of wave jets has at most one differentiation
between them, so integrating and normalizing gives a Cash scalar
even in tight grade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Det
open scoped Matrix ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast] {g : Setup}

namespace Row

variable (r : Row g)

def wave : MF := g.p.wave r.note

/-- Slope normalization. -/
def amp : K := g.s.ideal.r₀ r.r

theorem tau_pos (g : Setup) : 0 < g.s.τ :=
  g.valid.frame.drift.τ_pos

variable [ModeTheory]

theorem ideal : IdealLaw g.s r.r := (ModeTheory.ensemble g.valid).ideal_law r.test

theorem amp_eq : r.amp = (K.sqrt (2 * |r.q| * g.s.τ))⁻¹ := by
  rw [amp, Keyboard.r₀, r.ideal.slope, abs_mul, abs_mul, abs_of_pos (tau_pos g),
    abs_of_pos (show (0 : K) < 2 from by norm_num)]

theorem amp_sq : r.amp ^ 2 = (2 * |r.q| * g.s.τ)⁻¹ := by
  have t := tau_pos g
  rw [r.amp_eq, inv_pow, K.sq_sqrt (by positivity)]

theorem amp_ne : r.amp ≠0 := by
  suffices r.amp ^2 ≠0 from fun e => this (by rw [e]; simp)
  rw [r.amp_sq]
  exact inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr r.ne)) (tau_pos g).ne')

theorem via {L} (h : Bud g.s 0 L) :
    g.s.ideal.a L r.r = couple L (g.s.ideal.counter r.r) :=
  ((ModeTheory.ensemble g.valid).ideal.insertions.reed
    (.of_uniform h.twig.uniform) (Flo.still h.twig.flo) r.test).via_counter

end Row

namespace Counter
open scoped DPrice

section
omit [Request] [Design] [Forecast]

variable [ArcTheory]

theorem D_map {f : K4→KC} (hf : Reg f) (L : KC →ₗ[K] KC) (i : Fin 4) :
    Cal.D i (fun X => L (f X)) = fun X => L (Cal.D i f X) :=
  funext fun X => (hf.holAt X).difZ_linear L _

variable [TransferTheory] [FilterTheory]

theorem jet_map {f f' : MF} (hf : Reg f) (L : KC →ₗ[K] KC)
    (h : ∀ X i j, f' X i j = L (f X i j)) (X : K4) (a : Invoice.Spot) :
    jet4 f' X a = L (jet4 f X a) := by
  cases a <;>
    simp only [jet4, EE.Spot.dm, EE.Spot.ddm, Matrix.of_apply, h, D_map (hf.entry _ _),
      D_map ((hf.entry _ _).D _)]

private def conjugate : KC →ₗ[K] KC where
  toFun := conj
  map_add' := map_add _
  map_smul' := by intro _ _; simp [KC.smul_def]

/-- Jets of a real constant multiple, optionally conjugated. -/
theorem jet_bar_scale {f : MF} (hf : Reg f) (X : K4) (a : Invoice.Spot) (c : K) :
    jet4 (bar (c • f)) X a = c * conj (jet4 f X a) :=
  jet_map hf ((LinearMap.mulLeft K (c : KC)).comp conjugate)
    (fun Y i j => by simp [bar_apply, KC.smul_def, conjugate]) X a

theorem jet_scale {f : MF} (hf : Reg f) (X : K4) (a : Invoice.Spot) (c : K) :
    jet4 (c • f) X a = c * jet4 f X a :=
  jet_map hf (LinearMap.mulLeft K (c : KC)) (fun _ _ _ => KC.smul_def ..) X a

end

/-- Modulation. -/
def m (g : Setup) (X : K4) : KC := g.p.θ (X 3) • KC.I

theorem m_conj (g : Setup) (X : K4) : conj (m g X) = -m g X := by simp [m, KC.smul_def]

def aux (r : Row g) : MF := fun X => m g X • r.wave X

def jet (r : Row g) (X : K4) := jet4 r.wave X

def spur (r : Row g) (X : K4) (a : Invoice.Spot) :=
  jet4 (aux r) X a - m g X * jet r X a

theorem counter0 [ModeTheory] (r : Row g) :
    g.s.ideal.counter r.r =
      let u := r.amp • r.wave
      let v := (g.s.τ * r.amp) • aux r
      (-((2 * (r.q / |r.q|))⁻¹)) •
        (g.p.rest.D2 v (bar u) + g.p.rest.D2 u (bar v)) := by
  have e := r.ideal.counter
  dsimp only at e
  have w : g.s.ideal.X (g.s.baseNote r.r) = r.amp • r.wave := r.ideal.X
  have t : (fun Z => ((g.s.τ * g.s.θ (Z 3)) • KC.I) • (r.amp • r.wave) Z) =
      (g.s.τ * r.amp) • aux r := by
    funext Z
    rw [mul_smul, Pi.smul_apply, smul_comm _ r.amp, smul_assoc, mul_comm g.s.τ r.amp, mul_smul]
    rfl
  rw [w, t] at e
  exact e

theorem cost [ModeTheory] (r : Row g) :
    (((-((2 * (r.q / |r.q|))⁻¹)) * (g.s.τ * r.amp) * r.amp : K) : KC) =
      (-4 : KC)⁻¹ * (r.q :KC)⁻¹ := by
  have a := (Row.tau_pos g).ne'
  have b := r.ne
  have c := abs_ne_zero.mpr b
  rw [← mul_assoc, mul_assoc _ r.amp, ← pow_two, r.amp_sq]
  suffices -((2 * (r.q / |r.q|))⁻¹) * g.s.τ * (2* |r.q| * g.s.τ)⁻¹ = (-4)⁻¹ * r.q⁻¹ by
    rw [this]; simp
  field_simp
  ring

variable [PlaneTheory]

theorem regM (g : Setup) : Reg (m g) :=
  angle_reg ((Reg.of_uniform g.calculus.θ_uniform).smul (.const KC.I))

omit [PlaneTheory] in
theorem regW [LightTheory] (r : Row g) : Reg r.wave := r.analysis.wave_profile.reg

variable [ArcTheory]

/-- The first derivatives have material coefficients even though
the modulation itself isn't periodic. -/
theorem Dm (g : Setup) (k : Fin 4) : Material g 0 0 (Cal.D k (m g)) := by
  by_cases h : 3 = k
  · subst k
    have i : Material g 0 0 (fun _ => KC.I) := .const₀ (by dprice [])
    refine (((Material.seed g.seedClock).mul0 i)).cong fun X => ?_
    symm
    rw [Cal.D_zoom]
    trans difZ (fun t => g.p.θ t • KC.I) (X 3) 1
    · refine difZ_congr_line (.of_forall fun b => ?_); simp [m]
    rw [((Reg.of_uniform g.calculus.θ_uniform).holAt _).difZ_smul ((Reg.const KC.I).holAt _),
      difZ_const, smul_zero, add_zero, KC.smul_def, g.calculus.θ_dif, Plane.clockRate,
      div_div, mul_comm _ g.p.Φ]
  · refine Material.zero.cong fun X => ?_
    symm
    rw [Cal.D_zoom]
    refine Eq.trans ?_ (difZ_const (m g X) X (Pi.single k 1))
    refine difZ_congr_line (.of_forall fun b => ?_); simp [m, h]

variable [TransferTheory] [FilterTheory] [LightTheory]

theorem expand [ModeTheory] (r : Row g) (X : K4) (i j) :
    g.s.ideal.counter r.r X i j =
      ∑ a, ∑ b, ((-4)⁻¹ * (r.q : KC)⁻¹) * Invoice.Bc a b (g.p.rest.base X) i j *
        (spur r X a * conj (jet r X b) + jet r X a * conj (spur r X b)) := by
  have hv : Reg (aux r) := (regM g).smul (regW r)
  rw [counter0]
  dsimp only
  simp only [Pi.smul_apply, Pi.add_apply, Matrix.smul_apply, Matrix.add_apply, Rest.expand_D2,
    jet_scale hv, jet_scale (regW r), jet_bar_scale hv, jet_bar_scale (regW r),
    ← Finset.sum_add_distrib, KC.smul_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [← cost]
  simp only [KC.ofK_mul, spur, jet, map_sub, map_mul, m_conj]
  ring

variable [ElemTheory]

theorem atom (i j) :
    Packet g 0 2 (fun r X => r.wave X i j)
      (fun z => principalWave g.p g.σ z i j) :=
  Tensor.wave.part i j

def jp (a : Invoice.Spot) : Family g :=
  fun r X => jet r X a / (r.q :KC) ^ a.weight

def sp (a : Invoice.Spot) : Family g :=
  fun r X => r.q * spur r X a / (r.q :KC) ^ a.weight

theorem pieceJ (a : Invoice.Spot) : Piece g 0 6 (jp a) := by
  cases a with
  | v i j =>
    refine ⟨_, ((atom i j).mono (by decide)).cong (fun _ _ => ?_) (fun _ => rfl)⟩
    rw [jp, Invoice.Spot.weight, pow_zero, div_one]
    rfl
  | d k i j =>
    refine ⟨_, (((atom i j).deriv k).mono (by decide)).cong (fun _ _ => ?_) (fun _ => rfl)⟩
    rw [jp, Invoice.Spot.weight, pow_one]; rfl
  | dd k l i j => exact ⟨_, (atom i j).deriv2 k l⟩

omit [ElemTheory] [LightTheory] [TransferTheory] [FilterTheory] in
theorem product (g : Setup) {f : K4 → KC} (hf : Reg f) (k : Fin 4) :
    Cal.D k (fun X => m g X * f X) =
      fun X => Cal.D k (m g) X * f X + m g X * Cal.D k f X :=
  funext fun X => ((regM g).holAt X).difZ_mul (hf.holAt X) _

theorem pieceS (a : Invoice.Spot) : Piece g 0 4 (sp a) := by
  cases a with
  | v i j =>
    refine Piece.zero.cong fun r X => ?_
    simp [sp, spur, jet, jet4, aux]
  | d k i j =>
    have p := (Dm g k).op.act0 (atom i j)
    refine ⟨_, ((p.mono (by decide)).cong (fun r X => ?_) (fun _ => rfl))⟩
    simp only [sp, spur, aux, jet, jet4, EE.Spot.dm, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Invoice.Spot.weight]
    rw [product _ ((regW r).entry i j), add_sub_cancel_right, pow_one, mul_div_cancel_left₀ _ r.cne]
  | dd k l i j =>
    have p := ((Dm g l).op.act0 (atom i j)).deriv k
    have q := (Dm g k).op.act0 ((atom (g := g) i j).deriv l)
    refine ⟨_, (p.add q).cong (fun r X => ?_) (fun _ => rfl)⟩
    simp only [sp, spur, aux, jet, jet4, EE.Spot.ddm, EE.Spot.dm, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Invoice.Spot.weight]

    have f := (regW r).entry i j
    rw [product _ f, D_add (((regM g).D l).fun_mul f) ((regM g).fun_mul (f.D l)),
      product _ (f.D l)]
    have n := r.cne
    field_simp
    ring

variable [IntegrationTheory] [GenericTheory]

theorem cash [ModeTheory] {L : MF} (h : Bud g.s 0 L) :
    Cash g 640 (fun r => g.s.ideal.a L r.r) := by
  simp only [fun r : Row g => r.via h, couple, EE.pair, expand, Finset.mul_sum, pave_sum]
  refine .sum fun i _ => .sum fun j _ => .sum fun a _ => .sum fun b _ => ?_
  by_cases hw : 2 < a.weight + b.weight
  · simp only [(Invoice.kernel_B a b i j).zero_of_lt hw, mul_zero, zero_mul, pave_zero]
    exact .zero
  let n := 2 - (a.weight + b.weight)
  have c : Price 0 (-4 : KC)⁻¹ := by dprice []
  have m := ((((Material.ofBud h i j).mul0 (Material.const₀ (d := 0) c)).mul0
    (Material.Bc a b i j)).op).mul0
    (Op.inv.pow n)
  obtain ⟨_, jb⟩ := pieceJ (g := g) b
  obtain ⟨_, sa⟩ := pieceS (g := g) a
  obtain ⟨_, ja⟩ := pieceJ (g := g) a
  obtain ⟨_, sb⟩ := pieceS (g := g) b
  refine (((jb.pair (m.act0 sa)).mono (by omega)).add ((sb.pair (m.act0 ja)).mono (by omega))).cong
    (fun r => ?_)
  rw [← pave_add]
  refine congrArg pave (funext fun X => ?_)
  simp only [jp, sp, map_div₀, map_mul, map_pow, KC.conj_ofK]
  have q := r.cne
  unfold n
  rw [inv_pow_sub₀ q (le_of_not_gt hw), pow_add]
  field_simp
  ring

end Counter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode.Ladder
