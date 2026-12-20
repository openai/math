module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

/-- Nonnegative gains, moderate at wave precision. -/
structure Gain where
  val : ℝˢ
  nn : 0 ≤ val
  small : polish.Mod val

namespace Gain
instance : Law Gain (internalSpace Dyn.{0}) := Law.pull val
instance : AllLegal Gain := ⟨fun a => by change Legal a.val; legal⟩

@[legal] theorem legal_val : Legal val := by legal_intro I x hx; exact hx
@[legal] theorem legal_mk : Legal @mk := by
  legal_intro I x hx h _h k _k; exact hx

@[scoped trop_trigger val] theorem cost (g : Gain) :
    0 ≤ g.val ∧ polish.Mod g.val := ⟨g.nn,g.small⟩

variable (g h : Gain)

def mul : Gain := ⟨g.val*h.val,by trop,by trop⟩
instance : Mul Gain := ⟨mul⟩
@[legal] theorem legal_mul : Legal (· * · : Gain → _ → _) := by
  change Legal mul; unfold mul; legal

@[simp, scoped trop_trigger val] theorem val_mul : (g*h).val = g.val*h.val := rfl

variable (G) in
theorem mod : G.Mod g.val := by trop

def cash (G : Scale) [Deep G] := G.res' g.val (g.mod G)
attribute [scoped trop_unfold] cash

def curve (G : Scale) [Deep G] : Curve G where
  run x := g.val*x
  mono := fun _ _ k => mul_le_mul_of_nonneg_left k g.nn
  mod := by intros; trop
  legal := by legal

def on (X : E.Ray) := X.bend (g.curve G)

theorem tame : (g.curve G).Tame (peak G) := by
  unfold curve; intro x m; dsimp; rtrop

@[legal] theorem legal_curve : Legal (curve (G:=G)) := by unfold curve; legal
@[legal] theorem legal_cash : Legal (cash (G:=G)) := by unfold cash; legal
@[legal] theorem legal_on : Legal (on (E:=E)) := by unfold on; legal

variable (X Y : E.Ray)

@[labEval] theorem open_on (w) : (g.on X) w = (X.bend (g.curve G)) w := rfl

theorem on_scale : g.on X = X.scale g.val (g.mod G) := by
  pilot E; intro w; stage (X w) (X w); intros; dsimp [curve]; rw [max_eq_left g.nn]

theorem pair : (g.on X).pair Y = g.cash G * X.pair Y := by
  unfold cash; pilot E; intro w; stage (X w) (Y w); intros; dsimp [curve]; ring

@[simp] theorem on_add : g.on (X+Y) = g.on X + g.on Y := by simp [on_scale]
@[simp] theorem on_zero : g.on (0:E.Ray) = 0 := by simp [on_scale]

theorem d2 : (g.on X).d2 (g.on Y) = g.cash G ^ 2 * X.d2 Y := by
  unfold cash; pilot E; intro w; stage (X w) (Y w); intros; dsimp [curve]; ring

theorem energy : (g.on X).energy = g.cash G ^ 2 * X.energy := by simpa using g.d2 X 0

theorem mul_on : (g*h).on X = g.on (h.on X) := by
  pilot E; intro w; stage (X w) (X w); intros; dsimp [curve]; ring

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
theorem pull (f) (X : (room Ω pos).Ray) : (g.on X).pull f = g.on (X.pull f) := rfl

variable {X Y} {F : Bay E (peak G)}

theorem near (e : X ≈ᵣ[peak G] Y) : g.on X ≈ᵣ[peak G] g.on Y := by rtrop only [e,g.d2 X Y]
theorem mild (m : X.Mild (peak G)) : (g.on X).Mild (peak G) := by rtrop only [m,g.energy X]

theorem beam (x : F.Beam X Y) : F.Beam (g.on X) (g.on Y) := by
  rw [on_scale,on_scale]; exact x.scale _ (by rtrop)
theorem span (x : F.Span X) : F.Span (g.on X) := (g.beam x.choose_spec).span

theorem fold {n} {a : HFin n → E.Ray} {P : ℕˢ → E.Ray}
    (f : Fold (peak G) a P) :
    Fold (peak G) (fun i => g.on (a i)) (fun i => g.on (P i)) where
  leg := by have : Legal a := f.leg; legal
  legal := by have : Legal P := f.legal; legal
  zero := by simpa using g.near f.zero
  mild i b := g.mild (f.mild i b)
  step i := by simpa using g.near (f.step i)

end Gain
open Gain

/-- Base unit. -/
def cool : Gain := ⟨K⁻¹,by trop,by trop⟩
@[simp, scoped trop_trigger Gain.val] theorem cool_val : cool.val = K⁻¹ := rfl

/-- Variance unit. -/
def dry : Gain := ⟨(K^2)⁻¹,by trop,by trop⟩
@[simp, scoped trop_trigger Gain.val] theorem dry_val : dry.val = (K^2)⁻¹ := rfl

/-- Averaging factor for bank. -/
def pool : Gain := ⟨(N : ℝˢ)⁻¹,by trop,by trop⟩
@[simp, scoped trop_trigger Gain.val] theorem pool_val : pool.val = (N : ℝˢ)⁻¹ := rfl

end OAI.NumberTheory.RankCircuits.XTR.Player
