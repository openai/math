module

public import OAI.Geometry.Langlands.EF.Shrink.ShapeAPI
public import OAI.Geometry.Langlands.EF.Shrink.Tile.Rule

/-!
# Applying rules in a shape
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Shape

variable {d k d' s : ℕ} (S : Shape d k d' s) {G : Base d k}

/-- One rule per tile kind. -/
abbrev Rules := ∀ i, (S.pat.tile i).Rule

def RulesOK (r : S.Rules) (C B : ℕ) : Prop :=
  ∀ i, (r i).OK C B

theorem RulesOK.mono {S : Shape d k d' s} {r : S.Rules} {C B C' B' : ℕ}
    (h : S.RulesOK r C B) (hc : C ≤ C') (hb : B ≤ B') :
    S.RulesOK r C' B' :=
  fun i => (h i).mono hc hb

/-- Widths demanded at an event, induced by old widths. -/
def demand (x : G.OldArc → ℕ) (t : S.pat.events.Obj G) (e : (S.pat.kind t).Dem) : ℕ :=
  x (S.chain G ⟨t,e⟩).1

abbrev SlotRec (r : S.Rules) (x : G.OldArc → ℕ) (t : S.pat.events.Obj G) :=
  Fin ((r (S.pat.events.key t)).records (S.demand x t))

/-- Choices of a record at each event. -/
abbrev Recs (r : S.Rules) (x : G.OldArc → ℕ) :=
  ∀ t, S.SlotRec r x t

theorem RulesOK.nonempty {S : Shape d k d' s} {r : S.Rules} {C B : ℕ}
    (h : S.RulesOK r C B) (x : G.OldArc → ℕ) :
    Nonempty (S.Recs r x) :=
  ⟨fun _ => ⟨0, (h _).records_pos _⟩⟩

variable {r : S.Rules} {x : G.OldArc → ℕ}

/-- Stamp (local tables and labels) at an event. -/
def stamp (i : S.Recs r x) (t : S.pat.events.Obj G) :
    (S.pat.kind t).Stamp (S.demand x t) :=
  (r _).stamp _ (i t)

def p (i : S.Recs r x) : ℕ := ∑ t, (S.stamp i t).p
def n (i : S.Recs r x) : ℕ := ∑ t, (S.stamp i t).n

/-- Supply widths. -/
def y (i : S.Recs r x) (e : S.pat.Sup G) : ℕ := (S.stamp i e.1).y e.2

def width (i : S.Recs r x) : ℕ := ∑ e, S.y i e

/-- Energy of supply kept (saved) by a placement. -/
def saved (i : S.Recs r x) (b : Bool) : ℕ :=
  ∑ t, ∑ e : (S.pat.kind t).Kept b, (S.stamp i t).y e.val ^ 2

/-- New widths, zero on arcs unused by the placement. -/
def outWidth (i : S.Recs r x) (b : Bool) : S.NewArc G → ℕ :=
  Function.extend (S.release b G) (fun e => S.y i (S.pat.forget e)) (fun _ => 0)

theorem outWidth_release (i : S.Recs r x) (b : Bool) (e) :
    S.outWidth i b (S.release b G e) = S.y i (S.pat.forget e) :=
  (S.release b G).injective.extend_apply _ _ _

theorem outWidth_zero (i : S.Recs r x) (b : Bool) (a)
    (ha : a ∉ Set.range (S.release b G)) :
    S.outWidth i b a = 0 :=
  Function.extend_apply' _ (fun _ => 0) _ ha

variable {M : Type*} [AddCommMonoid M]

theorem demand_sum (x : G.OldArc → ℕ) (f : ℕ → M) :
    ∑ t, ∑ e, f (S.demand x t e) = s • ∑ a, f (x a) := by
  have h : ∑ p : G.OldArc × Fin s, f (x p.1) = s • ∑ a, f (x a) := by
    simp [Fintype.sum_prod_type_right]
  rw [← h, ← (S.chain G).sum_comp, Fintype.sum_sigma]
  rfl

theorem outWidth_sum (i : S.Recs r x) (b : Bool) (f : ℕ → M) (hf : f 0 = 0) :
    ∑ e, f (S.outWidth i b e) =
      ∑ t, ∑ e : (S.pat.kind t).Kept b, f ((S.stamp i t).y e.val) := by
  have h : ∑ e : S.pat.Kept b G, f (S.y i (S.pat.forget e)) =
      ∑ e, f (S.outWidth i b e) :=
    Fintype.sum_of_injective (S.release b G) (S.release b G).injective _ _
      (fun a ha => by rw [S.outWidth_zero _ _ _ ha, hf])
      (fun e => by rw [outWidth_release])
  rw [← h, Fintype.sum_sigma]
  rfl

theorem outWidth_sum_sq (i : S.Recs r x) (b : Bool) :
    ∑ e, S.outWidth i b e ^ 2 = S.saved i b :=
  S.outWidth_sum i b (· ^ 2) rfl

end OAI.Geometry.Langlands.EF.Shrink.Shape
