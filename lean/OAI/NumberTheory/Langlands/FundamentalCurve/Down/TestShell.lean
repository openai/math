module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shell

/-! Testing zero fee via arbitrary exact faithful viewers. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac
open Spindle

universe u

variable {D : Ac.{u}} [Abel D] {Y : D}

/-- A nonpositive schedule with neutral ambient. -/
structure Calm (a : (c : Col) → Sb (c.eval Y) → EReal) : Prop extends Schedule a where
  free (c) : a c ⊤ = 0
  nonpos (c U) : a c U ≤ 0

variable {a : (c : Col) → Sb (c.eval Y) → EReal} [Measured D]

theorem Shell.graph_iff {G : Ac} [Abel G] [Measured G] {F : AF G D} {X : G} {x : Lens F X Y}
    {r : (c : Col) → Sb (c.eval Y) → Prop} (h : Shell x r) (f : Mor Y Y) :
    r (.plus .one .one) f.graph ↔ ∃ g, x.send x g = f := by
  rw [h.iff_range]
  constructor
  · rintro ⟨U,eq⟩
    exact x.exists_send x h.exact h.toTightAF.faithful _ eq
  · rintro ⟨g,rfl⟩
    exact ⟨_,x.cut_graph x h.exact g⟩

/-- Zero fee test by passing to arbitrary tight covers. -/
class ShellAPI : Prop where
  has {D : Ac.{u}} [Abel D] [Measured D] {Y : D}
    {a : (c : Col) → Sb (c.eval Y) → EReal} (h : Schedule a) :
    ∃ (C : Ac.{u}) (_ : Abel C) (_ : Measured C) (f : AF C D)
      (X : C) (x : Lens f X Y), Shell x (fun c U => a c U ≠ ⊥)

private def ice (z : EReal) : EReal := if 0 ≤ z then 0 else ⊥

private lemma ice_add {x y : EReal} (hx : x ≤ 0) (hy : y ≤ 0) :
    ice (x+y) = ice x + ice y := by
  suffices 0 ≤ x+y ↔ 0 ≤ x ∧ 0 ≤ y by
    by_cases p : 0 ≤ x <;> by_cases q : 0 ≤ y <;> simp [ice,this,p,q]
  exact ⟨fun h => ⟨h.trans (add_le_of_nonpos_right hy),h.trans (add_le_of_nonpos_left hx)⟩,
    fun p => add_nonneg p.1 p.2⟩

private lemma ice_mono : Monotone ice := by
  intro x y h
  by_cases p : 0 ≤ x
  · simp [ice,p,p.trans h]
  · simp [ice,p]

theorem Calm.has [ShellAPI.{u}] (h : Calm a) :
    ∃ (C : Ac.{u}) (_ : Abel C) (_ : Measured C) (f : AF C D)
      (X : C) (x : Lens f X Y), Shell x (fun c U => a c U = 0) := by
  have s : Schedule (fun c U => ice (a c U)) := {
    finite := by intros; unfold ice; split <;> simp
    bot := by simp [h.bot,ice]
    top := by simp [h.free,ice]
    super := by
      intros
      rw [← ice_add (h.nonpos ..) (h.nonpos ..), ← ice_add (h.nonpos ..) (h.nonpos ..)]
      exact ice_mono (h.super ..)
    prod := by intros; rw [h.prod,ice_add (h.nonpos ..) (h.nonpos ..)]
    swap := by intros; rw [h.swap]
    assoc := by intros; rw [h.assoc]
    diag := fun _ => ice_mono (h.diag _)
  }
  have : (fun c U => a c U = 0) = (fun c U => ice (a c U) ≠ ⊥) := by
    ext c U
    rw [le_antisymm_iff]
    simp [ice,h.nonpos]
  rw [this]
  exact ShellAPI.has s

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
