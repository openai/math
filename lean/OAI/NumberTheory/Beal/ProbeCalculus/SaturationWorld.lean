module
public import OAI.NumberTheory.Beal.ProbeCalculus.SaturationChart

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
open Saturation

namespace Saturation.Chart

def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L :=
  (c.proj.surj i t).choose

@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t :=
  (c.proj.surj i t).choose_spec

/-- Evaluate a world value in chart coordinates. -/
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)

/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω

/-- Lift a chart value to the sample space. -/
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i :=
  x i (c.proj.map i ω)

theorem eval_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.eval (c.lift x) = x := by funext; simp [eval, lift]

theorem recovers_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.Recovers (c.lift x) := by
  unfold Recovers
  rw [eval_lift]
  exact .of_forall fun _ _ => rfl

end Saturation.Chart

/-- A chart determines a saturated world. -/
structure World (L : Series u) where
  root : Chart L
  offset : ι → Plane

namespace World

def ofCtx (Γ : Ctx L C) : World L :=
  ⟨Chart.root Γ, 0⟩

def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  ⟨W.root, W.offset + s⟩

def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

abbrev Ω (_W : World L) := Samples L

abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

def generic (Γ : Ctx L C) : (ofCtx Γ).Val C :=
  (ofCtx Γ).root.proj.map

/-- Filter of sufficiently large charts. -/
def charts (W : World L) : Filter (Chart L) :=
  map (Subtype.val : Set.Ici W.root → _) atTop

def ctx (W : World L) (c : Chart L) : Ctx L c.C :=
  c.ctx.shift W.offset

def Adm (W : World L) (x : W.Val X) : Prop :=
  ∀ᶠ c in W.charts, c.Recovers x

def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval x)

def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)

def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)

def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)

def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)

/-- A body is free on a given value (occurrence). -/
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
