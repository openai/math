module

public import OAI.NumberTheory.Langlands.Fock.Strand
public import OAI.NumberTheory.Langlands.Fock.Ladder.Footprint
public import OAI.NumberTheory.Langlands.Fock.TintMirror
import OAI.NumberTheory.Langlands.Fock.OrnLift
import OAI.NumberTheory.Langlands.MirrorControl
import OAI.NumberTheory.Langlands.DG.StableDiag

/-! From moves to strands by mirror. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {V : Type} {wire : V → V → Type}
    {A B : DGCat.{0}} {R : DG.Shape} {b : Palette wire B}
    {E : Ac.{0}} {X : Type} [Preorder X] {tick : X → X → Type}
    {w : Wallpaper E wire tick} {j : E ⥤ A.Obj} {l : Ladder tick R A}
    {π : Enh B (R ⤇ A)}

def Ladder.Shaded (l : Ladder tick R A) : Prop :=
  ∀ p, l.Mix p (p.shade R)

variable (k : Mirror b π) (c : l.Marks j (b.push π) w)

/-- A strand matching a move at generators. -/
structure Thread {m} (f : w.Move m) where
  weft : Weft j m
  tint : (b.push π).Tint j f (weft.prod.shade R)
  good : c.Good weft tint
  act : Bia A B B
  cell : Projection π π act (weft.prod.shade R)
  lifts : tint.Lifts cell
  gentle (x) : k.gentle (act.left (j.obj x))

variable {k c}

abbrev Thread.strand {m} {f : w.Move m} (q : Thread k c f) : Strand π :=
  ⟨q.weft.prod, q.act, q.cell⟩

variable [Stable A] [Stable B]

theorem Mirror.thread [j.Additive] (portal : Portal j) (test : l.Tests j) (mix : l.Shaded)
    {m} {f : w.Move m} (valid : f.Valid) (P : Weft j m)
    (h : ∀ x, k.lit (((P.prod.shade R).left (j.obj x)).comp π)) :
    Nonempty (Thread k c f) := by
  obtain ⟨t,g⟩ := c.tint test (mix P.prod) valid
  obtain ⟨F,s,p,e⟩ := k.tint t h portal
  exact ⟨P,t,g,F,p,e,s⟩

namespace Thread

variable (test : l.Tests j) (mix : l.Shaded) (d : Token.Detects j)
include test mix d

theorem pass
    {m₁ m₂ m₃ m₄} {P : Weft j m₁} {f : w.Move m₂} {g : w.Move m₃} {h : w.Move m₄}
    (q : Thread k c f) (r : Thread k c g) (s : Thread k c h)
    {α a} (cmp : Wallpaper.Assoc (m₁ := m₁) f g h α)
    (m : AssMatches P q.weft r.weft s.weft α a) :
    ∃ t, (Strand.scene P.prod q.strand r.strand s.strand a).Passes t := by
  let link := (m.valid.shade R).link
  have u := c.tinted test m.plots cmp (mix _) (mix _) q.good r.good s.good link
    (fun x y z i => a.shade_tip R x y z (l.v i))
  let := k.reflects
  exact ⟨_, Strand.valid m.valid, k.control_assoc d.pure P q.gentle r.gentle s.gentle,
    fun i => u.connect q.lifts r.lifts s.lifts link i.1.1 i.1.2 i.2⟩

theorem sturdy {Λ : Type} {L : Labels Λ} {m : Λ → BiAF E E E} {S : GrSym (L.mul m)}
    {f : ∀ i, w.Move (m i)} (coh : S.Coherent) (compat : Wallpaper.Compatible S f)
    (q : ∀ i, Thread k c (f i)) :
    Strand.Sturdy (fun i => (q i).strand) L := by
  let P : Ornaments.Wefts j (L.mul m) := fun p => (q (L.tag p)).weft
  obtain ⟨o,h⟩ := d.ornaments P coh
  exact ⟨o,h.firm d coh, fun p r s t =>
    pass test mix d (q _) (q _) (q _) (compat.assoc p r s t) (h.ass p r s t)⟩

end Thread
end OAI.NumberTheory.Langlands.Fock
