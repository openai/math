module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.OpWeft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Helpers for matrix comparisons

The compatibility conditions persist through restriction.
In the case of a pure spectator the Weft condition is already
implied by the Step condition for the left inclusion.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

variable {C : Context} {V W : WX C}

lemma Sonde.Zoned.restrict {t : W.Probe}
    {x y : W.α → Wrd W.I} {f : ∀ i, WOp (x i) (y i)} {r}
    {ps ps' : List (Cut W.T)} (h : t.Zoned W.dial ps f r)
    (p : W.station.Restr ps ps') :
    t.Zoned W.dial ps' f r :=
  ⟨h.wf,h.restr.trans (p t),h.fits⟩

namespace WX.Step

lemma Matches.restrict {s : W.Step V}
    {x y : W.α → Wrd W.I} {f : ∀ i, WOp (x i) (y i)}
    {z b : V.α → Wrd V.I} {g : ∀ i, WOp (z i) (b i)}
    {ps ps' : List (Cut W.T)} {qs qs' : List (Cut V.T)}
    (h : s.Matches ps qs f g)
    (p : W.station.Restr ps ps') (q : V.station.Restr qs qs') :
    s.Matches ps' qs' f g where
  zones t :=
    let ⟨r,hf,hg,e⟩ := h.zones t
    ⟨r,hf.restrict p,hg.restrict q,e⟩

end WX.Step

namespace WX.Limb
variable {L M : W.Limb}
variable {x x' : W.α → Wrd L.I} {z z' : W.α → Wrd W.I} {y : W.α → Wrd M.I}
variable {f : ∀ i, WOp (x i) (x' i)} {g : ∀ i, WOp (z i) (z' i)}
variable {ps ps' : List (Cut L.wx.T)} {rs rs' : List (Cut W.T)}

lemma Weft.Matches.restrict {w : Weft L M x y z} {w' : Weft L M x' y z'}
    (h : w.Matches w' ps rs f g)
    (p : L.wx.station.Restr ps ps') (q : W.station.Restr rs rs') :
    w.Matches w' ps' rs' f g where
  zones t :=
    let ⟨r,hf,hg,e⟩ := h.zones t
    ⟨r,hf.restrict p,hg.restrict q,e⟩

lemma Two.of_step_matches (w : Two L M x y z) (w' : Two L M x' y z')
    {hx : L.wx.Valid x} {hx' : L.wx.Valid x'} (m : L.step.Matches ps rs f g) :
    (w.weft hx).Matches (w'.weft hx') ps rs f g := by
  obtain ⟨_,rfl,rfl⟩ := w
  obtain ⟨_,_,rfl⟩ := w'
  refine ⟨fun t => ?_⟩
  obtain ⟨r,hf,hg,e⟩ := m.zones t
  refine ⟨r,hf,hg,fun ℓ a => ?_⟩
  erw [eq_of_heq (e ℓ a)]
  ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  simp [Matrix.kroneckerMap_apply]
  rfl

end WX.Limb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
