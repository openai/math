module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftCore

/-!
# Subwindows of covers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

variable {C : Context} {V W : WX C} {s t : Set ℝ} {i : W.α}

namespace Covers

variable (c : W.Covers s i) (d : W.Covers t i)

/-- The minimal limb covering the specified axes. -/
def limb : W.Limb := c.basis.step.limb

lemma range_limb (j) : c.limb.wx.range j = s := range_basis c.block

lemma support_limb (j) : c.limb.wx.support j = C.model.spread s := support_basis c.block

lemma covers : c.limb.wx.Covers s i := ⟨c.one, (c.range_limb i).ge⟩

lemma apart (h : Disjoint s t) : c.limb.Apart d.limb := by
  intro j
  rw [c.support_limb, d.support_limb]
  exact C.model.spread_disjoint c.block.subset d.block.subset h

def link (f : W.Step V) {M : V.Limb} {j : V.α}
    (e : M.wx.Covers s j) : f.Link c.limb M where
  e := e.basis.step.e
  sub _ := e.basis.step.sub _
  square := ((c.basis.step.trans f).unique j (e.basis.step.trans M.step) rfl)

def under (h : s ⊆ t) : c.limb.Under d.limb :=
  let f := c.link (.refl _) (d.covers.mono h)
  ⟨f.e, f.sub, f.square.symm⟩

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
