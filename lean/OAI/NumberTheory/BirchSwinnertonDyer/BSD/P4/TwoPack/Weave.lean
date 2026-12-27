module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack.Weft

/-!
# Constructing the double packing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
open CategoryTheory Log Pack

variable {C : Context} {R : Type*} [Ring R]

abbrev Pair (C) := Duo C × ℕ
abbrev Sample (C) := Pair C × ℕ

abbrev here (i : Pair C) := i.1.P.trialSet i.2
abbrev there (j : Sample C) := j.1.1.Q.trialSet j.2
abbrev scope (j : Sample C) := here j.1 ∪ there j
abbrev half (i : Pair C) := here i ∪ i.1.Q.supp

lemma thin (i : Pair C) : Disjoint (here i) i.1.Q.supp :=
  i.1.apart.mono_left (i.1.P.root_subset i.2)

section Right
variable (r : Rack C R)

lemma side :
    Side (fun i : Pair C => r.w i.1.Q) (fun i => r.pal (here i))
      (fun j => r.pal (there j)) (fun i => r.pal i.1.Q.supp)
      (fun j => r.pal (scope j)) (fun i => r.pal (half i)) :=
  r.armed.side _ _ thin

lemma ready :
    Ready r.plot (fun i : Pair C => r.w i.1.Q)
      (fun j => r.pal (scope j)) (fun i => r.pal (half i)) :=
  r.armed.readyLeft _ _ thin

variable {r} (a b : Strand r)

lemma fronts : r.plot.ShowsObj (.basic 0) (fun i => r.pal (here i))
    (fun i => a.x i.1.P i.2) :=
  a.aligned.loc.reindex (fun i : Pair C => (i.1.P,i.2))

lemma backs : Align r.plot (.basic 0)
    (fun j => r.pal (there j)) (fun i => r.pal i.1.Q.supp)
    (fun j => b.x j.1.1.Q j.2) (fun i => b.X i.1.Q)
    (W := fun i => r.w i.1.Q) (fun i => b.p i.1.Q) :=
  b.aligned.pull (fun i : Pair C => i.1.Q) (.refl _) (fun _ => le_rfl) (fun _ => le_rfl)

abbrev tile (j : Sample C) : Raw R :=
  (((side r).loc j).kron.obj ((fronts a).lift j.1) ((backs b).loc.lift j)).raw

abbrev mid (i : Pair C) : Raw R :=
  (((side r).glob i).kron.obj ((fronts a).lift i) ((backs b).glob.lift i)).raw

lemma aligns : Align r.plot (.basic 0)
    (fun j => r.pal (scope j)) (fun i => r.pal (half i))
    (tile a b) (mid a b) ((backs b).whisker (side r) (fronts a)) :=
  (backs b).whiskerLeft (side r) (fronts a)

end Right

variable (r : Rack C R)

private lemma flip₁ : (fun i : Pair C => r.pal (half i)) =
    fun i => r.pal (i.1.Q.supp ∪ here i) :=
  funext fun _ => congrArg r.pal.atSet (Set.union_comm ..)

private lemma flip₂ : (fun z : Duo C => r.pal z.supp) =
    fun z => r.pal (z.Q.supp ∪ z.P.supp) :=
  funext fun _ => congrArg r.pal.atSet (Set.union_comm ..)

lemma edge :
    Side (fun z : Duo C => r.w z.P) (fun z => r.pal z.Q.supp)
      (fun i => r.pal (here i)) (fun z => r.pal z.P.supp)
      (fun i => r.pal (half i)) (fun z => r.pal z.supp) := by
  rw [flip₁, flip₂]
  exact r.armed.side _ _ (fun z => z.apart.symm)

lemma primed :
    Ready r.plot (fun z : Duo C => r.w z.P)
      (fun i => r.pal (half i)) (fun z => r.pal z.supp) := by
  rw [flip₁, flip₂]
  exact r.armed.readyLeft Duo.P (fun z => z.Q.supp) (fun z => z.apart.symm)

variable {r} (a b : Strand r)

lemma near : Align r.plot (.basic 0)
    (fun i => r.pal (here i)) (fun z => r.pal z.P.supp)
    (fun i => a.x i.1.P i.2) (fun z => a.X z.P)
    (W := fun z => r.w z.P) (fun z => a.p z.P) :=
  a.aligned.pull Duo.P (.refl _) (fun _ => le_rfl) (fun _ => le_rfl)

lemma far : r.plot.ShowsObj (.basic 0) (fun z : Duo C => r.pal z.Q.supp)
    (fun z => b.X z.Q) :=
  b.aligned.glob.reindex Duo.Q

abbrev cloth (z : Duo C) : Raw R :=
  ((cross z r).kron.obj ((near a).glob.lift z) ((far b).lift z)).raw

lemma aligns' : Align r.plot (.basic 0)
    (fun i => r.pal (half i)) (fun z => r.pal z.supp)
    (mid a b) (cloth a b) ((near a).wing (edge r) (far b)) :=
  (near a).whiskerRight (edge r) (far b)

variable {a b} {c d : Strand r}

lemma weave (f : ∀ j, tile a b j ⟶ tile c d j)
    (hf : r.plot.Shows (.basic 0) (fun j => r.pal (scope j)) f) :
    ∃ F : ∀ z, cloth a b z ⟶ cloth c d z,
      r.plot.Shows (.basic 0) (fun z => r.pal z.supp) F ∧
      ∀ z, Loom z a b c d (fun i j => (f ((z,i),j)).matrix) (F z).matrix := by
  have mg := (ready r).shows (.basic _) (aligns a b) (aligns c d) hf
  refine ⟨_, (primed r).shows (.basic _) (aligns' a b) (aligns' c d) mg, fun z => ?_⟩
  exact ⟨_, fun i => ((ready r).has (.basic _) (aligns a b) (aligns c d) hf (z,i)).encodes,
    ((primed r).has (.basic _) (aligns' a b) (aligns' c d) mg z).encodes⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
