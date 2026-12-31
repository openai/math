module

public import OAI.Geometry.Langlands.EF.Tile.Setup.Train
import OAI.Geometry.Langlands.EF.Rewire.Repack
import OAI.Geometry.Langlands.EF.DSLOps
import Mathlib.Tactic.Ring

/-!
# Path and column pins
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Tile.Setup

open Currency.Param

variable (c : Setup)

abbrev Rope := BitVec (c.p.A * c.v)

theorem slice_exists :
    ∃ e : c.Catalyst ≃ (Bool → c.Addr → c.Rope), Rewire e ∧ Rewire e.symm := by
  apply Rewire.exists_equiv
  rw [width_bitVec, width_fun, width_fun, width_bitVec, c.card_addr]
  have h : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  rw [h]
  change 2 * c.p.A * c.v * c.m = _
  ring

def slice : c.Catalyst ≃ (Bool → c.Addr → c.Rope) :=
  c.slice_exists.choose

theorem slice_rewire : Rewire c.slice := c.slice_exists.choose_spec.1

def targets (t : c.Tags) : c.Addr → c.Addr := fun a => (t a).1

def payload (t : c.Tags) (b : Bool) (a : c.Addr) :=
  bif b then (t a).2.2 else (t a).2.1

def endpoint (x : c.Pins) (b : Bool) (a : c.Addr) : c.Port :=
  (c.payload x.2 b a, fun z => c.slice (x.1 z) b a)

def tip (σ : c.Perm) (b : Bool) : c.Perm := bif b then σ else Equiv.refl _

def arcPins (σ : c.Perm) (x : c.Pins) (a : c.Addr) (b : Bool) : c.Port :=
  c.endpoint x b (c.tip σ b a)

lemma demand_eq (σ : c.Perm) (x : c.Pins) (h : c.targets x.2 = σ) :
    (c.tile c.V).demand c.u x = ∏ᶠ a, demand (c.arcPins σ x a) := by
  unfold Param.demand tag demand
  rw [← iv_and, ← iv_forall]
  change iv ((∀ i, x.1 (i, false) = x.1 (i, true)) ∧
    Function.Bijective (c.targets x.2) ∧ ∀ i, (x.2 i).2.1 = (x.2 (c.targets x.2 i)).2.2) =
    iv (∀ a, (x.2 a).2.1 = (x.2 (σ a)).2.2 ∧
      ∀ b i, c.slice (x.1 (i,false)) b (c.tip σ b a) =
        c.slice (x.1 (i,true)) b (c.tip σ b a))
  rw [h]
  congr 1
  apply propext
  constructor
  · rintro ⟨e, _, g⟩ a
    exact ⟨g _, fun b i => by rw [e]⟩
  · intro H
    refine ⟨fun i => c.slice.injective ?_, σ.bijective, fun i => (H i).1⟩
    funext b y
    obtain ⟨a, rfl⟩ := (c.tip σ b).surjective y
    exact (H a).2 b i

abbrev PathPins (f : c.Fam) := c.Step f → Bool → c.Port

def pathPins (σ : c.Perm) (τ : c.Tokens) (x : c.Pins) (z : c.Key) : c.PathPins z.1 :=
  fun i => c.arcPins σ x (c.getArc σ τ z i)

/-- The pins visible locally in column j, using guessed destination masks D. -/
def incoming (x : c.Pins) (D : c.Layers) (f : c.Fam) :
    c.Col f → c.Addr → c.Port :=
  Fin.cases 0 (fun i r => c.endpoint x true (c.place (D f i) r))

def outgoing (x : c.Pins) (τ : c.Tokens) (f : c.Fam) :
    c.Col f → c.Addr → c.Port :=
  Fin.lastCases 0 (fun i r => c.endpoint x false (c.place (c.src τ f i) r))

def columnPins (x : c.Pins) (τ : c.Tokens) (D : c.Layers) (f : c.Fam)
    (j : c.Col f) (r : c.Addr) :=
  (c.incoming x D f j r, c.outgoing x τ f j r)

lemma columnPins_rowAt (σ τ x f j r) :
    c.columnPins x τ (c.dst σ τ) f j (c.rowAt σ τ f j r) =
      nodePorts (c.pathPins σ τ x (f,r)) j := by
  unfold columnPins nodePorts incoming outgoing
  congr 1
  · cases j using Fin.cases with
    | zero => rfl
    | succ i =>
        rw [Fin.cases_succ, Fin.cases_succ, dstArc]
        rfl
  · cases j using Fin.lastCases with
    | last => rw [Fin.lastCases_last, Fin.lastCases_last]; rfl
    | cast i => rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]; rfl

end OAI.Geometry.Langlands.EF.Tile.Setup
