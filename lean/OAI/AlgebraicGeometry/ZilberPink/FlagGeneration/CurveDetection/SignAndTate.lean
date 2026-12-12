module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitQuotients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitSign
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist
import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Sign characters and Tate twists of limit quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace Sparks
open Coefficients Sign Tangent Filter _root_.Topology

variable {S H D U : Hall} {C : Coast D U} {j : Hom S D}

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec GrowthBounds

section
variable (f : Pass U H) (a : H.Aˣ) (z : U.Aˣ)
  {n : Type} [DecidableEq n] [Fintype n] (L : Coeff H n)

lemma ne (u : U.Mark) : ratio f a z u ≠ 0 :=
  div_ne_zero (root_ne _ _) (z.isUnit.map _).ne_zero

def scaled : Coeff U n :=
  { (L.twist a).pull f with
    P := fun u => Units.mk0 _ (ne f a z u) • L.P (f.lift u) }

lemma tateNormalization : TateNormalization z.val (scaled f a z L) ((L.twist a).plus.pull f) where
  grade _ := rfl
  tr x y p := by
    rw [Coeff.pull_toArithmeticSystem,ArithmeticSystem.pull_tr,Coeff.plus_tr_val,f.chi_sendLift]; rfl
  cmp x := by
    rw [Coeff.pull_P,Coeff.plus_P_val,Coeff.twist_P]
    change tatePeriod • (_ : Matrix n n ℂ) =
      U.eval x z.val • ratio f a z x • (L.P _).val
    rw [smul_smul tatePeriod,mul_inv_cancel₀ tatePeriod_ne_zero,one_smul,
      smul_smul,ratio,mul_div_cancel₀ _ (z.isUnit.map (U.eval x)).ne_zero]

lemma scaled_tr (x y p) :
    ((scaled f a z L).tr x y p).val =
      eps a _ _ (f.sendLift x y p) • ((L.pull f).tr x y p).val := rfl

variable {f a z} [Current]

def BoundarySign.pulse (σ : BoundarySign C j f a z) : MetricVelocity C.edge j (scaled f a z L) (L.pull f) where
  dR := 1
  filt := ShiftGE.one
  β s α := σ.val s α • 1
  onto s α := by
    rcases σ.cases_ s α with e|e
    · rw [e,one_smul]
      exact msurj_one
    · rw [e,neg_smul,one_smul]
      exact fun v => ⟨-v,by rw [Matrix.neg_mulVec,Matrix.one_mulVec,neg_neg]⟩
  ar s t α β r := by
    rw [Matrix.map_smul _ _ (map_zsmul _ _),Matrix.map_smul _ _ (map_zsmul _ _),
      Matrix.map_one,Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul,scaled_tr,
      smul_smul,mul_comm,σ.ar] <;> simp
  turn s α := by
    rw [Matrix.map_smul _ _ (map_zsmul _ _),Matrix.map_one,
      Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul,scaled_tr,σ.turn,one_smul] <;> simp
  cmp s α := by
    have h : (σ.val s α : ℂ) * (σ.val s α : ℂ) = 1 := by
      rcases σ.cases_ s α with e|e <;> simp [e]
    rw [Matrix.map_one] <;> [skip; simp; simp]
    have q := (tendsto_const_nhds (x := (σ.val s α : ℂ))).mul (σ.limit s α)
    rw [h] at q
    have r := q.smul (tendsto_const_nhds (x := (1 : Matrix n n ℂ)))
    rw [one_smul] at r
    refine r.congr fun i => ?_

    rw [Matrix.map_smul _ _ (map_zsmul _ _),Matrix.map_one,
      Matrix.mul_smul,mul_one,Matrix.smul_mul] <;> [skip; simp; simp]
    rw [mul_smul, Int.cast_smul_eq_zsmul]
    change _ = σ.val _ _ • (_ * (ratio f a z _ • ((L.pull f).P _).val))
    rw [Matrix.mul_smul,Units.inv_mul]
    rfl

end

lemma beacon [Current] {k : Type} [DecidableEq k] [Fintype k]
    {V : Panel 2 S k} {f : Pass U H} {a : H.Aˣ} {z : U.Aˣ}
    {n : ℕ → FI} {L : ∀ m, Coeff H (n m)}
    (b : C.F.Aˣ) (fac : f.ψ a.val = C.loc.ψ b.val * z.val ^ 2)
    (dry : (C.base.comp j).ψ b.val = 1)
    (rel : LimitQuotients C.edge n (fun m => (L m).pull f) j V) :
    GateAmplification C.edge z.val n (fun m => ((L m).twist a).plus.pull f) j V := by
  obtain ⟨σ⟩ := signal b fac dry
  obtain ⟨g,cheapD,cheapB⟩ := rel
  refine ⟨fun m => scaled f a z (L m),fun _ => tateNormalization ..,
    fun m => (g m).pre (σ.pulse (L m)),?_,?_⟩
  · start_ticket
    intro m
    change WithinBound _ ((g m).dR * 1) _
    rw [Matrix.mul_one]
    exact cheapD.pay m
  · intro s α
    start_ticket
    intro m
    change WithinBound _ ((g m).β s α * (σ.val s α • 1)) _
    rw [Matrix.mul_smul,Matrix.mul_one]
    apply WithinBound.mat
    intro i j
    rw [Matrix.smul_apply,zsmul_eq_mul]
    exact .mul .fixed (((cheapB s α).pay m).entry i j)
