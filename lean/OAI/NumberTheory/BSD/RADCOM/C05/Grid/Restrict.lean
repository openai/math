module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws

/-!
# Restricting grid domains

Grid laws, regularity, cuts, and morphisms descend to subdomains.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05

variable {T : Tower} {C : Sheet} {D E : GridDom}

namespace GridDom

/-- Inclusion of grid domains. -/
structure Subdom (D E : GridDom) : Prop extends D.toWallDom.Subdom E.toWallDom where
  allows {H} : D.Allows H → E.Allows H
  node {F} : D.Node F → E.Node F

instance : LE GridDom := ⟨Subdom⟩

theorem Subdom.wall (h : D ≤ E) : D.toWallDom ≤ E.toWallDom := h.toSubdom

instance : Preorder GridDom where
  le_refl d := ⟨le_refl d.toWallDom, id, id⟩
  le_trans _ _ _ h g := ⟨h.wall.trans g.wall, g.allows ∘ h.allows, g.node ∘ h.node⟩

theorem Subdom.active (h : D ≤ E) {e : Grid.Edge T} (g : D.Active e) : E.Active e := by
  cases g with
  | wall hf hv hp => exact .wall (h.node hf) (h.valid hv) (h.step hp)
  | mark hf hv hp hu => exact .mark (h.node hf) (h.valid hv) (h.allows hp) hu
  | res hf hg hr hv => exact .res (h.node hf) (h.node hg) hr (h.valid hv)

end GridDom

namespace Grid

variable {W W' : Grid T C} {f : Face → HMat ℕ → C.Arr}

theorem Typed.restrict (L : W.Typed E) (h : D ≤ E) : W.Typed D :=
  fun _ he => L (h.active he)

theorem Hom.restrict (L : W.Hom E W' f) (h : D ≤ E) :
    W.Hom D W' f where
  on hf hv := L.on (h.node hf) (h.valid hv)
  comm he := L.comm (h.active he)

theorem Iso.restrict (L : W.Iso E W' f) (h : D ≤ E) :
    W.Iso D W' f where
  toHom := L.toHom.restrict h
  iso hf hv := L.iso (h.node hf) (h.valid hv)

theorem Stable.restrict {U} (L : W.Stable E U) (h : D ≤ E) :
    W.Stable D U where
  le hf hv := L.le (h.node hf) (h.valid hv)
  map he := L.map (h.active he)

theorem Cuts.restrict (L : W.Cuts E) (h : D ≤ E) : W.Cuts D :=
  fun _ _ _ hf hfp hv hp => L (h.node hf) (h.node hfp) (h.valid hv) (h.step hp)

variable [C.Linear KB]

theorem Laws.restrict (L : W.Laws E) (h : D ≤ E) : W.Laws D where
  wall hf := (L.wall (h.node hf)).restrict h.wall
  mark hf := (L.mark (h.node hf)).restrict h.wall (fun _ => h.allows)
  linear hf := (L.linear (h.node hf)).restrict h.wall
  res_on hf hg hr hv := L.res_on (h.node hf) (h.node hg) hr (h.valid hv)
  res_self hf hv := L.res_self (h.node hf) (h.valid hv)
  res_trans hf hg hi hr hs hv :=
    L.res_trans (h.node hf) (h.node hg) (h.node hi) hr hs (h.valid hv)
  res_d hf hg hr hv hp :=
    L.res_d (h.node hf) (h.node hg) hr (h.valid hv) (h.step hp)
  res_mark hf hg hr hv hp :=
    L.res_mark (h.node hf) (h.node hg) hr (h.valid hv) (h.allows hp)

theorem Regular.restrict (L : W.Regular E) (h : D ≤ E) : W.Regular D where
  toLaws := L.toLaws.restrict h
  lex hf := (L.lex (h.node hf)).restrict h.wall
  markLex hf := (L.markLex (h.node hf)).restrict h.wall (fun _ => h.allows)
  mem hf hv hp := L.mem (h.node hf) (h.valid hv) (h.step hp)
  alt hf hv hp hm hq := L.alt (h.node hf) (h.valid hv) (h.step hp) hm (h.step hq)

end Grid

end OAI.NumberTheory.BSD.RADCOM.C05
