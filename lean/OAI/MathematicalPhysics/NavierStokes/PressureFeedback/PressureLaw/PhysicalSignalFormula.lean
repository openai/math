module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureInducedByStress
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.GateAlgebra
public import OAI.Analysis.AsymptoticField.FlatAt

/-!
# The physical signal formula

Re-express a gate in physical coordinates: split pressure into a pure
Newton part and a scalar gauge part, plus we also have a normal ("shield")
term. See `Shot.OK.resonance_formula` and `gate_signal`. For gate order
at least three, only the pure Newton pressure survives (`gate_cube`).

Also some basic tools for painting a candidate emission.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick
set_option autoImplicit false

variable [Scale]

namespace Shot

/-- Birth tensor field specified by a direction field and a pair of coefficients. -/
def paint (s : Shot) (u : AsymptoticVector3 → AsymptoticVector3)
    (c : AsymptoticVector3 → Duo) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  (s x).L.birth (u x) (c x)

theorem OK.paint_source {s : Shot} {Ω} (hs : s.OK Ω) {u} (hu : RegularOn u Ω)
    {c} (hc : Source Ω c) : Source Ω (s.paint u c) :=
  hc.map (reg_birth hs.regL hu hc.reg) fun _ _ e => by rw [paint, e, Lamp.birth_zero]

end Shot

/-! ## Pressure calculus in physical coordinates -/

/-- Hessian of scalar field (physical coordinates). -/
def hess (f : AsymptoticVector3 → 𝓡) : AsymptoticVector3 →
    AsymptoticMatrix3 := jacobianWithin univ (cgrad univ f)

theorem hess_apply {f : AsymptoticVector3 → 𝓡} {x} (h : RegularAt f x) (i j) :
    hess f x i j = cds univ [asymptoticUnitVec i, asymptoticUnitVec j] f x :=
  (h.cgrad.cdr.dirDerivWithin_apply i (asymptoticUnitVec j)).symm.trans (h.dirDerivWithin_comm _ _)

theorem hess_symm {f : AsymptoticVector3 → 𝓡} {x} (h : RegularAt f x) :
    (hess f x)ᵀ = hess f x := by
  ext i j
  rw [Matrix.transpose_apply, hess_apply h, hess_apply h]
  exact h.dirDerivWithin_comm _ _

theorem trace_hess {f : AsymptoticVector3 → 𝓡} {x} (h : RegularAt f x) :
    (hess f x).trace = clap univ f x :=
  (trace_jacobianWithin ..).trans h.cdiv_cgrad

theorem contract_sum (A B : AsymptoticMatrix3) :
    contract A B = ∑ i, ∑ j, A i j * B i j := by
  rw [Finset.sum_comm]
  rfl

/-! ## Physical formula for a signal -/

namespace Shot

def normalPart (s : Shot) (Ω : Set AsymptoticVector3) : AsymptoticVector3 → AsymptoticMatrix3 :=
  s.push Ω (fun y => (s y).L.normal)

def current (s : Shot) (Ω : Set AsymptoticVector3)
    (T : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticVector3 → AsymptoticVector3 :=
  s.push Ω (s.div T)

def shield (s : Shot) (Ω : Set AsymptoticVector3) (S : AsymptoticVector3 → AsymptoticMatrix3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  s.normalPart Ω x *ᵥ s.current Ω (s.reduce S) x

def glaze (s : Shot) (Ω : Set AsymptoticVector3)
    (S : AsymptoticVector3 → AsymptoticMatrix3) : AsymptoticVector3 → 𝓡 :=
  s.push Ω (s.gauge S)

/-- Resonant Hessian and local terms. -/
def resonance (s : Shot) (Ω : Set AsymptoticVector3)
    (S : AsymptoticVector3 → AsymptoticMatrix3) (x : AsymptoticVector3) : AsymptoticMatrix3 :=
  jacobianWithin univ (s.shield Ω S) x + (hess (s.psi Ω S) x + hess (s.glaze Ω S) x)

namespace OK
variable {s : Shot} {Ω : Set AsymptoticVector3}
  {W S : AsymptoticVector3 → AsymptoticMatrix3} {x : AsymptoticVector3}
variable (hs : s.OK Ω) (ho : OpenRep Ω)
include hs ho

theorem reg_normalPart (hx : x ∈ Ω) : RegularAt (s.normalPart Ω) (s.Y x) :=
  let r := hs.regL.snd.snd.snd
  (hs.toIsChange ho).regularAt_put (r.vecMulVec r) hx

theorem regular_current (h : Source Ω S) : Regular (s.current Ω S) :=
  hs.regular_push ho (hs.div_adj ho h).src

theorem reg_shield (h : Source Ω S) (hx : x ∈ Ω) :
    RegularAt (s.shield Ω S) (s.Y x) :=
  (hs.reg_normalPart ho hx).mulVec
    (RegularOn.regAt (hs.regular_current ho (hs.reduce_source h)) Filter.univ_mem)

theorem regular_glaze (h : Source Ω S) : Regular (s.glaze Ω S) :=
  hs.regular_push ho (hs.gauge_source h)

variable [NearlyInternal.ColKernelTheory] [Projection]

private theorem tr_formula (h : Source Ω S) :
    EqOn (s.tr Ω (-s.divT (s.reduce S)))
      ((-(s.shield Ω S + (cgrad univ (s.psi Ω S) + cgrad univ (s.glaze Ω S)))) ∘ s.Y) Ω := by
  let T := s.reduce S
  let m := s.div T
  have d : EqOn (-s.divT T) ((-1 : 𝓡) • m) Ω := by
    rw [neg_one_smul]
    exact fun _ hx => congrArg Neg.neg ((hs.div_reduce ho S hx).symm)
  have r : Source Ω m := (hs.div_adj ho (hs.reduce_source h)).src
  have a := hs.tr_shot ho
  refine (a.congr d).trans ((a.smul r _).trans (fun x hx => ?_))
  have b : s.psi Ω T = fun y => s.psi Ω S y + s.glaze Ω S y := hs.psi_reduce ho h
  have f := RegularOn.regAt (hs.regular_psi ho h) (x := s.Y x) Filter.univ_mem
  have g := RegularOn.regAt (hs.regular_glaze ho h) (x := s.Y x) Filter.univ_mem
  have z : s.leray Ω m x = s.push Ω m (s.Y x) + cgrad univ (s.psi Ω T) (s.Y x) := rfl
  simp only [Function.comp_apply, Pi.neg_apply, Pi.add_apply]
  rw [neg_one_smul, Pi.neg_apply, tr, z, b, f.cgrad_add g, Lamp.proj, Matrix.sub_mulVec,
      Matrix.one_mulVec, shield, normalPart, current]
  change -(_ - _) = -((s.push Ω _ _ *ᵥ s.push Ω m _) + _)
  rw [hs.push_apply ho m hx, hs.push_apply ho _ hx]
  abel

/-- Physical formula. -/
theorem resonance_formula (h : Source Ω S) (hx : x ∈ Ω)
    (wk : W x *ᵥ (s x).L.N = 0) :
    s.signal Ω W (s.reduce S) x = -contract (W x) (s.resonance Ω S (s.Y x)) := by
  let A := s.shield Ω S
  let B := cgrad univ (s.psi Ω S)
  let C := cgrad univ (s.glaze Ω S)
  have a : RegularAt A (s.Y x) := hs.reg_shield ho h hx
  have b : RegularAt B (s.Y x) := (RegularOn.regAt (hs.regular_psi ho h) Filter.univ_mem).cgrad
  have c : RegularAt C (s.Y x) := (RegularOn.regAt (hs.regular_glaze ho h) Filter.univ_mem).cgrad
  have d : RegularAt (B + C) (s.Y x) := b.add c
  let F := A + (B + C)
  have f : RegularAt F (s.Y x) := a.add d
  have neg : jacobianWithin univ (-F) (s.Y x) = -jacobianWithin univ F (s.Y x) := by
    ext i j; exact congrFun (f.cdr.dirDerivWithin_neg (asymptoticUnitVec j)) i
  rw [signal, hs.watch hx wk, ← hs.jacAt hx]
  have g : RegularAt (-F) (s.Y x) := f.neg
  rw [MovingDomain.jacAt_congr .rfl
    ((hs.tr_formula ho h).eventuallyEq_of_mem (ho.isOpen.mem_nhds hx)),
      (hs.toIsChange ho).jacAt_comp hx g, neg]
  dsimp only [F]
  rw [jacobianWithin_add a.diff d.diff, jacobianWithin_add b.diff c.diff,
    contract, mul_neg, Matrix.trace_neg]
  rfl

end OK
end Shot

/-! ## High-commutator formula -/

namespace Scatter.Console

def chord (x e z : AsymptoticVector3) := e ⬝ᵥ (x - z)

theorem reg_chord (x e) : RegularOn (chord x e) univ :=
  (RegularOn.const e).dot ((RegularOn.const x).sub RegularOn.id)

theorem dirDerivWithin_chord (x e v) :
    dirDerivWithin univ v (chord x e) = fun _ => -(e ⬝ᵥ v) := funext fun _ =>
  (((HasRegularDerivAlongAt.const e).dot
    ((HasRegularDerivAlongAt.const x).sub HasRegularDerivAlongAt.id)).eqn).trans (by simp)

theorem flat_chord (x e) : FlatAt 1 (chord x e) x :=
  .one ((reg_chord x e).regAt Filter.univ_mem) (by simp [chord])

end Scatter.Console

namespace Shot

/-- Emitted stress with a fixed evaluation point in physical coordinates. -/
def chord (s : Shot) (e p : AsymptoticVector3) (j : ℕ)
    (M : AsymptoticVector3 → AsymptoticMatrix3) (y : AsymptoticVector3) : AsymptoticMatrix3 :=
  (e ⬝ᵥ (p - s.Y y)) ^ j • M y

namespace OK
variable {s : Shot} {Ω : Set AsymptoticVector3}
  {S M : AsymptoticVector3 → AsymptoticMatrix3} {x : AsymptoticVector3} {n : ℕ}
variable (hs : s.OK Ω) (ho : OpenRep Ω)

private abbrev lampField (s : Shot) (Ω) := s.push Ω (fun y => (s y).L)

include hs ho

private theorem reg_lampField (hx : x ∈ Ω) : RegularAt (lampField s Ω) (s.Y x) :=
  (hs.toIsChange ho).regularAt_put hs.regL hx

private theorem glaze_eq (S : AsymptoticVector3 → AsymptoticMatrix3) :
    s.glaze Ω S = fun z =>
      (lampField s Ω z).C ⬝ᵥ (s.push Ω S z *ᵥ (lampField s Ω z).N) := by
  refine (hs.toIsChange ho).put_unique ?_ ?_
  · intro y hy; unfold lampField
    rw [hs.push_apply ho _ hy, hs.push_apply ho _ hy]
    rfl
  · intro z hz
    rw [push_off S hz, Matrix.zero_mulVec, dotProduct_zero]

theorem top_glaze (hx : x ∈ Ω) (h : FlatAt n (s.push Ω S) (s.Y x))
    {vs : List AsymptoticVector3} (hv : vs.length ≤ n) :
    cds univ vs (s.glaze Ω S) (s.Y x) =
      (s x).L.C ⬝ᵥ (cds univ vs (s.push Ω S) (s.Y x) *ᵥ (s x).L.N) := by
  have r := (hs.reg_lampField ho hx).snd
  have b : RegularAt (fun z => (lampField s Ω z).N) (s.Y x) := r.fst
  have c : RegularAt (fun z => (lampField s Ω z).C) (s.Y x) := r.snd.fst
  rw [hs.glaze_eq ho, (h.right_mulVec b).top_left_dot c hv,
    h.top_right_mulVec b hv]
  unfold lampField
  rw [hs.push_apply ho _ hx]

theorem flat_reduce (hx : x ∈ Ω) (h : FlatAt n (s.push Ω S) (s.Y x)) :
    FlatAt n (s.push Ω (s.reduce S)) (s.Y x) := by
  have r := (hs.reg_lampField ho hx).snd
  have e : s.push Ω (s.reduce S) = fun z => (lampField s Ω z).lead (s.push Ω S z) := by
    refine (hs.toIsChange ho).put_unique ?_ ?_
    · intro y hy; unfold lampField
      rw [hs.push_apply ho _ hy, hs.push_apply ho _ hy]
      rfl
    · intro z hz
      rw [push_off S hz]
      simp [Lamp.lead, wedge]
  rw [e]
  have c := r.snd.fst
  have t := h.right_mulVec r.fst
  have o := (t.left_dot c).right_smul (.const (1 : AsymptoticMatrix3))
  exact (h.sub ((FlatAt.of_rows (.pi fun i => (t.apply i).right_smul c)).sub
    (FlatAt.of_rows (.pi fun i => t.left_smul (c.apply i))))).sub o

theorem flat_current (hsr : Source Ω S) (h : FlatAt n (s.push Ω S) (s.Y x)) :
    FlatAt (n - 1) (s.current Ω S) (s.Y x) := by
  refine .pi fun i => ?_
  unfold Shot.current
  rw [hs.push_div ho hsr i]
  exact (h.rows.apply i).cdiv

/-- If the emission vanishes through two derivatives, only the pure
Newton term contributes. -/
theorem corner [NearlyInternal.ColKernelTheory] [Projection] (hsr : Source Ω S) (hx : x ∈ Ω)
    (h : FlatAt 3 (s.push Ω S) (s.Y x)) (W : AsymptoticVector3 → AsymptoticMatrix3) {B}
    (hw : W x = (s x).L.lead B) :
    s.signal Ω W (s.reduce S) x = -contract B (hess (s.psi Ω S) (s.Y x)) := by
  have wk : W x *ᵥ (s x).L.N = 0 := by
    rw [hw]; exact (hs.spot _ hx).lamp.lead_mul_N B
  have r : RegularAt (s.psi Ω S) (s.Y x) := RegularOn.regAt (hs.regular_psi ho hsr) Filter.univ_mem
  have t : STF (hess (s.psi Ω S) (s.Y x)) := by
    refine ⟨hess_symm r, ?_⟩
    rw [trace_hess r, hs.clap_psi ho hsr, Pi.neg_apply, neg_eq_zero]
    exact (hs.flat_current ho hsr h).cdiv.val (by decide)
  have g : RegularAt (s.glaze Ω S) (s.Y x) :=
    RegularOn.regAt (hs.regular_glaze ho hsr) Filter.univ_mem
  have g0 : hess (s.glaze Ω S) (s.Y x) = 0 := by
    ext i j
    rw [hess_apply g, hs.top_glaze ho hx h (by simp), h.van _ (by simp)]
    simp
  have a := hs.flat_current ho (hs.reduce_source hsr) (hs.flat_reduce ho hx h)
  have b := a.left_mulVec (hs.reg_normalPart ho hx)
  have b0 : jacobianWithin univ (s.shield Ω S) (s.Y x) = 0 := by
    ext i j
    exact congrFun (b.van [asymptoticUnitVec j] (by simp)) i
  rw [hs.resonance_formula ho hsr hx wk, resonance, hw, g0, b0, zero_add, add_zero, t.contract_lead]

omit ho in
theorem chord_source (hm : Source Ω M) (e p j) :
    Source Ω (s.chord e p j M) :=
  hm.smul_left (((RegularOn.const e).dot ((RegularOn.const p).sub hs.regY)).pow j)

theorem push_chord (e p j) (M : AsymptoticVector3 → AsymptoticMatrix3) :
    s.push Ω (s.chord e p j M) = fun z => (e ⬝ᵥ (p - z)) ^ j • s.push Ω M z :=
  (hs.toIsChange ho).put_unique
    (fun _ hy => by rw [hs.push_apply ho M hy]; rfl)
    (fun _ hz => by rw [push_off M hz, smul_zero])

variable [Projection]
    {u v : AsymptoticVector3 → AsymptoticVector3}
      {c d : AsymptoticVector3 → Duo} {f : AsymptoticVector3 → 𝓡}

theorem gate_signal (hu : RegularOn u Ω) (hv : RegularOn v Ω)
    (hc : Source Ω c) (hd : Source Ω d) (e j) (hf : RegularOn f Ω) (hx : x ∈ Ω) :
    s.gate Ω u v c d e j f x =
      s.signal Ω (s.lead v d) (s.reduce
        (s.chord e (s.Y x) j (fun y => f y • s.paint u c y))) x := by
  rw [(hs.runs ho hu hv hc hd e j).anchored hf hx]
  refine congrArg (fun S => s.signal Ω (s.lead v d) S x) ?_
  funext y
  rw [reduce, chord, Lamp.lead_smul, Lamp.lead_smul, dotProduct_sub, mul_smul]
  rfl

theorem gate_cube [NearlyInternal.ColKernelTheory] (hu : RegularOn u Ω) (hv : RegularOn v Ω)
    (hc : Source Ω c) (hd : Source Ω d) (e) {j : ℕ} (hj : 3 ≤ j)
    (hf : RegularOn f Ω) (hx : x ∈ Ω) :
    s.gate Ω u v c d e j f x = -contract (s.paint v d x)
      (hess (s.psi Ω
        (s.chord e (s.Y x) j (fun y => f y • s.paint u c y))) (s.Y x)) := by
  rw [hs.gate_signal ho hu hv hc hd e j hf hx]
  have a := (hs.paint_source hu hc).smul_left hf
  refine hs.corner ho (hs.chord_source a _ _ _) hx ?_ _ rfl
  rw [hs.push_chord ho]
  have l : FlatAt 1 (fun z => e ⬝ᵥ (s.Y x - z)) (s.Y x) :=
    Scatter.Console.flat_chord _ _
  exact ((l.pow_one j).mono hj).right_smul
    (RegularOn.regAt (hs.regular_push ho a) Filter.univ_mem)

end OK
end Shot
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
