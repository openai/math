module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.CoarseReturns
public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.SeedBounds
import all OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Test
public import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Two-packet test

Following and using Seeds/Probe; here translating to wire-side arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open ArithmeticOrbits InsertionMatch

local notation "O" => ℤ_[2]

variable {I : Type} [DecidableEq I] [Fintype I]

structure Cast (I : Type) where
  P : I → Matrix (I × I) I O
  q : Matrix (I × I) Unit O

def Send (c T r : ℕ) (a : Cast I) (g : GL I O) : Prop :=
  ∃ x : I → Matrix I Unit ℤ,
    (∀ i j, 2^(c*r) * (x i j ()).natAbs ≤ 2^(T*r)) ∧
    let h := PadicInt.toZModPow (p:=2) (T*r+r)
    (∑ i, a.P i * g⁻¹.val * (x i).map Int.cast).map h =
      ((2^(T*r) : O) • a.q).map h

def Catch (a : Cast I) (g : GL I O) : Prop :=
  ∃ y : Matrix Unit (I × I) O, IsUnit ((y * a.q) () ()) ∧
    ∀ i j, (y * (a.P i * g⁻¹.val)) () j = if i = j then 1 else 0

variable {Γ : Subgroup (GL I O)} {c T : ℕ} {A : Card Γ}

private def castOf (A : Card Γ) : Cast I :=
  ⟨fun i => (slice A.P i)ᵀ, Matrix.of (fun j _ => A.q j)⟩

private lemma sliceP (g : GL I O) (i) :
    (castOf A).P i * g⁻¹.val = (slice ((board g).val * A.P) i)ᵀ := by
  rw [slice_act, transpose_mul, transpose_transpose]
  rfl

private lemma send (w : Win c T A) {g} (ha : A.color g = A.color 1) :
    Send c T A.r (castOf A) g.val := by
  obtain ⟨x,bound,e⟩ := w.launch _ ha
  refine ⟨fun i => Matrix.of fun j _ => x (i,j),fun _ _ => bound _,?_⟩
  simp only [sliceP]
  change (∑ i, _ * (part x i)ᵀ).map _ = _
  simp only [←transpose_mul, ←transpose_sum, parts]
  ext i ⟨⟩
  exact congrFun e i

private lemma receive (w : Win c T A) {g} (ha : A.color g = A.color A.spot) :
    Catch (castOf A) g.val := by
  obtain ⟨u,m,f⟩ := w.receives _ ha
  refine ⟨Matrix.of fun _ => u,show IsUnit (u ⬝ᵥ A.q) by rwa [dotProduct_comm], fun i j => ?_⟩
  rw [sliceP, mul_apply]
  have t := congrFun m (i,j)
  rw [mulVec,dotProduct_comm,dot,one_apply] at t
  exact t

open ArithmeticOrbits HodgeBounds SchwarzBounds

variable {i : FI} {X : AffineSystem i} {Z : Hall} {f : Pass Z X.H}
    {e : TensorExpr} {m : Z.Mark} {C : ℝ} {J : Type}

local notation "ρ" => gammaOn X f e

def squares (X : AffineSystem i) (e : TensorExpr) :=
  Fintype.card (e.idx X.n × e.idx X.n)

variable (X f m C e) in
def PacketPair (c T r : ℕ) : Prop :=
  ∃ b : MarkedOrbitBranch Z Bool,
    Mail X f m C (2 ^ (r * squares X e)) b ∧
    ∃ a, (∀ p : Pick b.leaf false, Send c T r a (journey X f e b p).val) ∧
      (∀ q : Pick b.leaf true, Catch a (journey X f e b q).val)

def horizon (n c : ℕ) := 2 * (c * n + c) + c

lemma ReturnContext.volley (h : ReturnContext X f m C) (g : X.Good)
    {c r T} (hc : 1 ≤ c) (hr : 1 ≤ r) (ht : horizon (squares X e) c ≤ T) :
    DyadicSpan (fun t (p : e.idx X.n × e.idx X.n) => (ρ t).val p.1 p.2)
      (yieldBound (squares X e) c (2^r)) ∨
    ∃ s ≥ r, PacketPair X f e m C c T s := by
  apply (outlook ρ hc hr ht).imp_right
  rintro ⟨A,a,w⟩
  obtain ⟨b,bm,z⟩ := h.mail g A.color A.lc (fun _ _ k t => A.stable t k)
    (fun j => if j then A.spot else 1) ⟨false,rfl⟩
  rw [card_residueArrays] at bm
  exact ⟨A.r,a,b,bm,castOf A,fun p => send w (z _ p),fun q => receive w (z _ q)⟩

def mast (e : TensorExpr) := TensorExpr.plus .one e

lemma ReturnContext.outlook (h : ReturnContext X f m C) (g : X.Good)
    {c r T} (hc : 1 ≤ c) (hr : 1 ≤ r) (ht : horizon (squares X (mast e)) c ≤ T) :
    TranslateBasis ρ (yieldBound (squares X (mast e)) c (2^r)) ∨
    ∃ s ≥ r, PacketPair X f (mast e) m C c T s :=
  h.volley g hc hr ht

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
