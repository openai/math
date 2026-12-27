module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr

/-!
# Origin of a cell

At the minimal window realizing a block, choose a representative of the
section cell. Its raw projective at the point of that window serves as
the default raw projective at that address (a cell and support block).

This file supplies the implementation for [Raw](../Raw.lean).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Log
namespace TCell.Origin

variable (X : TCell) (C : Context) (s : Set ℝ)

/-- Minimal box for a cell. -/
def box {C : Context} {s : Set ℝ} (hb : C.Block s) : (WX.basis hb).Box :=
  (WX.basis hb).pack () (WX.covers_basis hb).one X

lemma addr {C : Context} {s : Set ℝ} (hb : C.Block s)
    (hf : X.Fits C.R.ref s) :
    (box X hb).addr () = X :=
  WX.addr_pack _ _ _ X (hf.mono (WX.covers_basis hb).subset)


/-- Sound in all singleton windows. -/
def Ready : Prop :=
  ∀ {W : WX C} {i}, W.Covers s i →
    ∀ x : W.Box, x.addr i = X → x.Sound

/-- Zero sections in all singleton windows. -/
def Dark : Prop :=
  ∀ {W : WX C} {i}, W.Covers s i →
    ∀ x : W.Box, x.addr i = X → x.Blank ∧ IsZero x.sec


/-- Can the given raw projective be used at the origin? Even junk
cases are arranged with supported raw object. -/
structure Can (p : Raw C.R.A) : Prop where
  over : p.over (C.R.palette.live (C.model.spread s))
  realises : Ready X C s → X.Fits C.R.ref s →
    ∀ hb : C.Block s, ∃ v : (WX.basis hb).vp,
      v.raw () = p ∧ Nonempty ((box X hb).sec ≅ (reps _).obj v)


private lemma exists_can : ∃ p, Can X C s p := by
  by_cases h : Ready X C s ∧ X.Fits C.R.ref s ∧ C.Block s
  · obtain ⟨hr,hf,hb⟩ := h
    obtain ⟨v,⟨e⟩⟩ := (hr (WX.covers_basis hb) _ (addr X hb hf)).repr
    refine ⟨v.raw (), ?_, fun _ _ _ => ⟨v,rfl,⟨e.symm⟩⟩⟩
    rw [← WX.support_basis hb]
    exact v.over ()
  · exact ⟨Raw.mk 0 0 (mul_zero _), fun i j => zero_mem _,
      fun hr hf hb => (h ⟨hr,hf,hb⟩).elim⟩

/-- Choose such a projective. -/
noncomputable opaque projective : { p // Can X C s p } :=
  ⟨(exists_can X C s).choose,(exists_can X C s).choose_spec⟩

end TCell.Origin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
