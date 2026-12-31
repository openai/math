module

public import OAI.NumberTheory.Langlands.AG.HeightTransport
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.ChartedDefs
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.QC.Sec.Zeros

/-!
# Representing a height by a model

API for vertical geometry.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {t : Parameter G}

namespace VHeight

abbrev ofBare (t : Parameter G) : VDiv t.bare →+ VHeight t := ofDiv t.bare

/-- The **negative** of the height is represented by a relatively
ample vertical line after clearing denominators. -/
def Polarized (h : VHeight t) (f : X ⟶ Y) : Prop :=
  ∃ (n : ℕ) (L : VLine t.bare), 0 < n ∧ ofBare t L.div = -(n • h) ∧ RelAmple f L.line.val

/-- A normal model. The domain need not be specified using a
groupoid. -/
structure IsModel (h : VHeight t) (f : Y ⟶ X) : Prop where
  charted : Charted Y
  normal : NormalP Y
  proper : PQPProper f
  iso : IsoAbove f t.sec.zeroSetᶜ
  dense : Dense (ptMap f ⁻¹' t.sec.zeroSetᶜ)
  polarized : Polarized (h.over f) f

lemma Polarized.represented {h : VHeight t} {f : X ⟶ Y} (p : h.Polarized f) : h.Represented := by
  obtain ⟨n, L, hn, hL, -⟩ := p
  exact ⟨n, hn, -L.div, by show ofBare t _ = _; rw [map_neg, hL, neg_neg]⟩

end VHeight

variable (k)

class HeightTransportAPI : Prop where
  transport {X Y : Space k} {G : GD X} {t : Parameter G} {f : Y ⟶ X}
    (hf : PQPProper f) (hy : Charted Y) (hx : Charted X) (hi : IsoAbove f t.sec.zeroSetᶜ) :
    t.Transport f

alias PQPProper.transport := HeightTransportAPI.transport

class HeightModelAPI : Prop where
  lift {X Y Z : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}
    {f : Y ⟶ X} (hf : h.IsModel f) (hx : Charted X)
    {I : GD Z} {v : Parameter I} {g : Z ⟶ X} (hz : Charted Z) (hn : NormalP Z)
    (hd : Dense v.sec.zeroSetᶜ) (a : v.Away t g)
    (hr : VHeight.Represented (VHeight.pull a h)) :
    ∃! i, i ≫ f = g
  verdant {X Y : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}
    {f : Y ⟶ X} (hp : (h.over f).Polarized f)
    (hx : Charted X) (hy : Charted Y) (hf : PQPProper f) (hi : IsoAbove f t.sec.zeroSetᶜ) :
    h.Verdant
  model {X : Space k} {G : GD X} {t : Parameter G} {h : VHeight t}
    (hv : h.Verdant) (hx : Charted X) (hn : NormalP X)
    (hd : Dense t.sec.zeroSetᶜ) :
    ∃ (Y : Space k) (f : Y ⟶ X), h.IsModel f

alias VHeight.IsModel.lift := HeightModelAPI.lift
alias VHeight.Polarized.verdant := HeightModelAPI.verdant
alias VHeight.Verdant.model := HeightModelAPI.model

end OAI.NumberTheory.Langlands.AG
