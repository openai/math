module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Doubling
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Loop

/-!
Click speed and gauge calculus.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit

open Tangent OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Real Matrix Adapter
open scoped Alphabet

open LocalStep PeriodCalibration HodgeBounds ShearCalibration Arena OAI.NumberTheory.Transcendence.Schanuel Circuit Filter
open scoped _root_.Topology UpperHalfPlane
open Jet
open scoped Matrix.Norms.L2Operator

variable {L : TensorBand} {O : VariationTuple} {E : IntermediateField ℚ ℂ}
  {m : PlaneChart O E} {V : TensorPresentation O L.n} {Φ : Set Move} {φ : Move}
variable {x y : MatrixFamily L} {σ τ : Token L}

lemma token_one : token L 1 = 1 := by
  funext l i d
  rw [token,map_one,Equiv.pmat_one]
  rfl

lemma token_mul (σ τ : Token L) : token L (σ*τ) = token L σ * token L τ := by
  funext l i d
  rw [token,map_mul]
  exact Equiv.pmat_trans (thump τ) (thump σ)

def stamp (L : TensorBand) (l i d) : Token L →* Equiv.Perm (L.strip l i d) := thump

/-- *Arithmetic estimates* Click acceleration criterion. -/
def Rapid (x : MatrixFamily L) (σ : Token L) : Prop :=
  ∃ n : ℕ, ∀ᶠ K in atTop, ∀ l i (d : ℕ) p,
    HodgeBounds.Trail (Click K d) n p (stamp L l i d σ * p) (x l i d)

lemma Rapid.mul (h : Rapid x σ) (g : Rapid y τ) : Rapid (x*y) (σ*τ) := by
  obtain ⟨n,h⟩ := h; obtain ⟨m,g⟩ := g
  refine ⟨n+m, ?_⟩
  filter_upwards [h,g] with K h g l i d p
  rw [map_mul,mul_assoc]
  exact (h ..).mul (g ..)

lemma rapid (g : LocalStep.Quick x (token L σ)) : Rapid x σ := by
  obtain ⟨a,g⟩ := g
  refine ⟨1,(eventually_ge_atTop a).mono (fun k hk l i d p => HodgeBounds.Trail.single ?_)⟩
  rw [Click,mul_inv_cancel_right]
  exact (g ..).trans (mul_le_mul_of_nonneg_right hk (exp_pos _).le)

lemma rapid_one (g : LocalStep.Quick x 1) : Rapid x 1 := rapid (by rwa [token_one])

lemma rapid_token (σ : Token L) : Rapid (token L σ) σ :=
  rapid ⟨0,fun _ _ _ => by rw [sub_self,norm_zero,zero_mul]⟩

variable (u v w : High L)

def coat (u v : High L) (x : MatrixFamily L) :=
  token L (stripe L v) * x * token L (stripe L u⁻¹)

lemma coat_mul (x y : MatrixFamily L) :
    coat v w x * coat u v y = coat u w (x*y) := by
  have h : token L (stripe L v⁻¹) * token L (stripe L v) = 1 := by
    rw [← token_mul, ← map_mul,inv_mul_cancel,map_one,token_one]
  unfold coat
  simp only [mul_assoc]
  rw [← mul_assoc (token L (stripe L v⁻¹)),h,one_mul]

lemma coat_plain (x : MatrixFamily L) : coat 1 1 x = x := by simp [coat, token_one]

lemma coat_warm (e : stripe L v * σ = σ * stripe L u) :
    coat u v (token L σ) = token L σ := by
  rw [coat, ← token_mul, ← token_mul,e,map_inv,mul_inv_cancel_right]

lemma FourierArray.coat {c} (R : FourierArray m V c) {s w z} {x y : Frame R.F}
    (h : Plane.Lit (field φ) s w x) (k : Plane.Lit (field φ) s z y) :
    R.step (R.F.push u x) (R.F.push v y) = coat u v (R.step x y) :=
  R.reliable.deck h k u v

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit
