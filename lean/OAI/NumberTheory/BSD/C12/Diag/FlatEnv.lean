module

public import OAI.NumberTheory.BSD.Central.Deck.Sum
public import OAI.NumberTheory.BSD.C12.Diag.Flat
public import OAI.NumberTheory.BSD.C12.Diag.Neutral
import OAI.NumberTheory.BSD.C12.Diag.NeutralOps
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic

/-!
# Flattening neutral representatives

For a flattened environment, the intermediate and flattened squares
agree (`flat_sqn`). Thus flattening a row-wise neutral diagram, at
compatible generic fiber, gives a representative matching the neutral
one. We state this also for simultaneous rebasing through compatible
`view` links, as used for the anchor limit.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.Deck.Env.Sum

open Screen

variable {G : PhaseGroup} {D : Deck G} {I : Type} {J : I → Type}
variable {u : Ultrafilter I} {s : ∀ i, D.Env (J i)}
variable (S : Env.Sum u s) (f : Facet)
variable {Y : ∀ i, (s i).N.Obj} {y : S.env.N.Obj}

def clearOuter (n : S.PN.Link Y y) :
    S.outer.Link (fun i => (s i).B.nb ((s i).lift.obj (Y i)))
      (S.env.B.nb (S.env.lift.obj y)) :=
  (S.clear n).choose

theorem compat_clearOuter (n : S.PN.Link Y y) :
    S.sqn.Compat (fun i => (s i).view.root (Y i))
      (S.env.view.root y) n (S.clearOuter n).fiber :=
  (S.clear n).choose_spec

section

variable {X : ∀ i, J i → D.A.N.Obj}
variable (l : ∀ i, (s i).PN.Link (X i) (Y i))
variable (n : S.PN.Link Y y)

/-- Clear links compose. -/
theorem flatten_clear :
    S.flatten.link (X := fun k => D.A.nb (X k.1 k.2))
        (fun i => (s i).clearLink (l i)) (S.clearOuter n) =
      S.env.clearLink (S.flattenN.link (X := fun k => X k.1 k.2) l n) := by
  apply AC.Transport.Link.ext_fiber
  rw [(S.env.compat_clearLink _).eq_bottom]
  refine Eq.trans ?_ (S.flat_sqn (fun k => D.A.nG.root (X k.1 k.2))
    (fun i => (s i).view.root (Y i)) (S.env.view.root y) l n).symm
  exact congrArg₂ (S.flatten.G.link (X := fun k => D.A.nG.obj (X k.1 k.2)))
    (funext fun i => ((s i).compat_clearLink (l i)).eq_bottom)
    (S.compat_clearOuter n).eq_bottom

/-- Flatten the neutral representatives for specified presentations. -/
@[implicit_reducible]
def neutOfLink (n : S.PN.Link Y y) : S.toScreenSum.Link (fun i => (s i).neutOf f (l i)) (S.env.view.obj y) :=
  S.toScreenSum.plainLink f (fun i => (s i).clearLink (l i)) (fun _ _ => D.A.nb_neutral _)
    (S.clearOuter n)

theorem neutOfLink_rep :
    (S.neutOfLink f l n).rep =
      S.env.neutOf f (S.flattenN.link (X := fun k => X k.1 k.2) l n) := by
  rw [neutOfLink, Screen.Sum.plainLink_rep, S.flatten_clear l n]
  rfl

end

/-- Flatten the chosen neutral representatives. -/
@[implicit_reducible]
def neutLink (n : S.PN.Link Y y) :
    S.toScreenSum.Link (fun i => (s i).neut f (Y i)) (S.env.view.obj y) :=
  S.neutOfLink f (fun i => (s i).nLink (Y i)) n

theorem neutLink_goodIso [S.env.toScreen.Rules f] (n : S.PN.Link Y y) :
    (S.neutLink f n).rep.GoodIso (S.env.neut f y) (.refl _) := by
  rw [neutLink, neutOfLink_rep, ← Obj.Iso.symm_refl]
  exact (S.env.neut_neutOf f _).symm

variable {X : ∀ i, (s i).B.G.Obj} {x : S.B.G.Obj}
variable {g : ∀ i, (s i).view.Link (Y i) (X i)} {e : S.env.view.Link y x}
variable {n : S.PN.Link Y y} {l : S.outer.G.Link X x}

theorem clearOuter_rebase (h : S.sqn.Compat g e n l) :
    (S.clearOuter n).fiber.relIso l (fun i => (g i).iso) e.iso :=
  ((S.compat_clearOuter n).relIso h n.rel_refl
    (fun i => ((s i).view.root _).rel_relink (g i).iso)).mp
      ((S.env.view.root _).rel_relink e.iso)

/-- Flatten simultaneously with rebase. -/
@[implicit_reducible]
def neutRebaseLink (h : S.sqn.Compat g e n l) :
    S.toScreenSum.Link (fun i => ((s i).neut f (Y i)).rebase (g i).iso) x :=
  (S.neutLink f n).rebase (S.clearOuter_rebase h)

theorem neutRebaseLink_fiber (h : S.sqn.Compat g e n l) :
    (S.neutRebaseLink f h).fiber = l := rfl

theorem neutRebaseLink_goodIso [S.env.toScreen.Rules f] (h : S.sqn.Compat g e n l) :
    (S.neutRebaseLink f h).rep.GoodIso ((S.env.neut f y).rebase e.iso) (.refl _) := by
  rw [neutRebaseLink, Screen.Sum.Link.rebase_rep]
  have : S.screen.Rules f := show S.env.toScreen.Rules f from inferInstance
  apply Rep.GoodIso.rebase
  exact (S.neutLink_goodIso f n).trans ((S.env.neut f y).goodIso_rebase e.iso)

end OAI.NumberTheory.BSD.Deck.Env.Sum
