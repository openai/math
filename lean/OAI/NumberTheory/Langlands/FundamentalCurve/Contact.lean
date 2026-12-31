module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Witness
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# Scalar band contact (axes:contact)

Width-independent local formulas; also the
degree budget and sharp killing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Vertical Filter _root_.MeasureTheory Topology
open scoped Ac

namespace Band

abbrev Scalar := Profile Unit

def atTime (a : ℝ) : TimeGroup Unit := (Multiplicative.ofAdd a, ())

def τ (P : Scalar) (a : ℝ) := P (atTime a)

def Cutoff (P Q : Scalar) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ s t : ℝ, ∀ᵐ a : ℝ,
    τ P a ≤ s ∧ τ Q a ≤ t ∧ (0 < τ Q a → Real.exp a * (s+t) ≤ d)

/-- Diagonal interval (or cell) covering horizontal minus vertical support, a.e. -/
def Covers (U : Profile.Cell Unit) (P Q : Scalar) : Prop :=
  ∀ᵐ z : ℝ, atTime z ∈ U ∨ ∀ᵐ a : ℝ, τ Q a * τ P (a+z) = 0

/-- Density in the duration variable, at thicknesses b,c. -/
structure Ramp (b c : ℝ) (k : ℝ → ℝ) : Prop where
  mono : MonotoneOn k (Set.Ici 0)
  concave : ConcaveOn ℝ (Set.Ici 0) k
  slope : Tendsto (fun t ↦ k t / t) (𝓝[>] 0) (𝓝 (min b c))
  zero : b*c = 0 → ∀ t, 0 ≤ t → k t = 0
  short {t} : 0 ≤ t → t ≤ |b-c| → k t = t * min b c
  long {t} : b+c ≤ t → k t = b*c

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (A : T.Atlas) [A.Valid]
    {J : Type} [Finite J] (y i : J)

def wall (w : NNReal) (P : Scalar) : (T.prod J).pred (A.tapeWire w) :=
  A.kernel i w.property (P.pull 1)

def length (w : NNReal) (P Q : Scalar) (z : T.Z) (d : ℝ) : ℝ :=
  let p := T.diagRead y i z d
  rk (⊤ : p.pred (A.tapeWire w)) -
    rk (p.sp (wall A i w P) ⊔ p.sp (wall A y w Q))

def fee (k : ℝ → ℝ → ℝ → ℝ) (P Q : Scalar) (x d a : ℝ) :=
  Real.exp a * k (τ P (a + x)) (τ Q a) (d * Real.exp (-a))

structure Formula (k : ℝ → ℝ → ℝ → ℝ)
    (w : NNReal) (P Q : Scalar) (z : T.Z) : Prop where
  integrable {d : ℝ} : 0 ≤ d → Integrable (fee k P Q z.1.toAdd d)
  eq_integral {d} : 0 ≤ d →
    length A y i w P Q z d = ∫ a, fee k P Q z.1.toAdd d a
  slope : Tendsto (fun d ↦ length A y i w P Q z d / d) (𝓝[>] 0)
    (𝓝 (∫ a, min (τ P (a+z.1.toAdd)) (τ Q a)))
  long {d} : Cutoff P Q d →
    length A y i w P Q z d = ∫ a, Real.exp a * τ Q a * τ P (a+z.1.toAdd)

section Budget

variable {R : Arith} (F : TFun B.R.N R.B)
  (x a : ∀ w, (F.bundle (A.tapeWire w)).Cut)

def walls (w) : Sb (F.bundle (A.tapeWire w)).obj :=
  let V := F.bundle (A.tapeWire w)
  V.sat (x w) ⊔ V.sat (a w)

/-- Integral version in the coherent category. `line` specifies
the negative profile on the diagonal. `radix` says the map
induces an iso on quotients (pullback equality and cokernel zero).
Killing means annihilation of quotient by the shadow ideal.
-/
structure Budget (line : Scalar → R.UnitForm) (P Q : Scalar) : Prop where
  budget {w : NNReal} : P.mass + Q.mass < w →
    let V := F.bundle (A.tapeWire w)
    let M := (walls A F x a w).quot
    V.Rational (x w) ∧ V.Rational (a w) ∧
      R.rk M = 0 ∧ R.deg M = P.mass * Q.moment
  radix (p) {w u : NNReal} : P.mass + Q.mass < w → w ≤ u →
    let f : Mor (F.bundle (A.tapeWire w)).obj (F.bundle (A.tapeWire u)).obj :=
      R.obj.map (F.map (A.rad p w.property u.property))
    f.pull (walls A F x a u) = walls A F x a w ∧ f.push ⊤ ⊔ walls A F x a u = ⊤
  kill {w : NNReal} {U : Profile.Cell Unit} {d : ℝ} :
    P.mass + Q.mass < w → Covers U P Q → Cutoff P Q d →
      let I := line (U.layer d)
      I ≤ 0 ∧ ((walls A F x a w).quot ◁ₐ (R.unit.shadow I).incl) = 0

end Budget

variable {y i}

/-- Profile supported at the given diagonal. -/
def here (L : T.Level) (_hi : i ≠ y) (r : Scalar) : Label y L .all := by
  classical
  let p := r.pull (1 : T.K →ₜ* Unit)
  exact .all
    { val := fun j => if j.1 = i then -p.toFun else 0
      good := by intro; split; exact p.isSignal.neg; exact .zero }
    (by
      intro j z z' h
      dsimp [p]
      split
      · simp only [Pi.neg_apply, Profile.pull_apply]
        have hh : TimeGroup.map (1 : T.K →ₜ* Unit) z = TimeGroup.map (1 : T.K →ₜ* Unit) z' :=
          have h' := congrArg Prod.fst h
          Prod.ext h' (Subsingleton.elim _ _)
        rw [hh]
      · rfl)

structure Contact (k : ℝ → ℝ → ℝ → ℝ) (hi : i ≠ y) : Prop where
  formula {P Q : Scalar} {w : NNReal} (hw : P.mass + Q.mass < w) (z : T.Z) :
    Formula A y i k w P Q z
  axis (j : J) (w : NNReal) (P : Scalar) :
    ∃ x : T.unary.pred (A.tapeWire w),
      T.D.sub.incl x = (A.label.post 1).kernel w P ∧ T.axis j x = wall A j w P
  congr_ae (j : J) (w : NNReal) {P Q : Scalar}
      (hpq : τ P =ᵐ[volume] τ Q) : wall A j w P = wall A j w Q
  realized {P Q : Scalar} (hq : (A.label.post 1).Regular Q)
      (hc : LowerSemicontinuous Q.toFun)
      {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good] :
    Budget A e.F
      (fun w => e.cut (wall A i w P))
      (fun w => e.cut (wall A y w Q))
      (fun r => d.negative i hi (r.pull 1)) P Q
  scene {P Q : Scalar} (hq : (A.label.post 1).Regular Q)
      (hc : LowerSemicontinuous Q.toFun)
      {e : T.Active y} [e.Valid] (d : e.Diagonal) [d.Good]
      {L : T.Level} (S : Scene y L .all) (hs : S.Good) (hwit : ∃ f, S.Witness d f) :
    ∃ x a, Budget A S.F x a (fun r => S.line (here L hi r)) P Q ∧
      (∀ w, S.see (x w) = wall A i w P) ∧
      (∀ w, S.see (a w) = wall A y w Q)

end Band

class HaveContactDensity : Prop where
  density {B : Base} [B.Valid] [B.R.NeutralTensor]
      {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
      (A : T.Atlas) [A.Valid] [A.Unit] :
    ∃ k : ℝ → ℝ → ℝ → ℝ,
      Continuous (fun x : ℝ × ℝ × ℝ => k x.1 x.2.1 x.2.2) ∧
      (∀ {b c}, 0 ≤ b → 0 ≤ c → Band.Ramp b c (k b c)) ∧
      ∀ {J : Type} [Finite J] {y i : J} (hi : i ≠ y), Band.Contact A k hi

end OAI.NumberTheory.Langlands.FundamentalCurve
