module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Presentation

/-! Projective wires -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory P4

namespace Sheet
variable {C : Context}

/-- Projective wire. -/
abbrev lamp (D : Sheet C) := C.R.rectW.obj D.rect

variable {D E F : Sheet C}

def spread (d : D ≤ E) : D.lamp ⟶ E.lamp := P2.Box.inc _ (rect_mono d)

@[simp] lemma spread_refl (D : Sheet C) : spread (le_refl D) = 𝟙 _ :=
  P2.Box.inc_id ..

@[reassoc (attr := simp)] lemma spread_spread (d : D ≤ E) (e : E ≤ F) :
    spread d ≫ spread e = spread (d.trans e) :=
  P2.Box.inc_trans ..

lemma Split.lamp {i : ℝ} (h : Split i D E F) :
    P2.Box.IsSum (spread h.left) (spread h.right) :=
  P2.Box.Binary.split h.rect

end Sheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
