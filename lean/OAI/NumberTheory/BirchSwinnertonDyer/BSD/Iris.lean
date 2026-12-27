module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reprint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpStep

/-!
# Primary expansion at pane

Prism row, after projection to pane. We also check coherence on reindexing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {F : C ⥤ D} {τ : TMap T U}
variable {X X' X'' : Sh I T C} {Y Y' Y'' : Sh J U D}

lemma NatRel.horiz {S : Txn F τ X Y} {R : Txn F τ X' Y'} {R' : Txn F τ X'' Y''}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (h : S.NatRel R f g) (h' : R.NatRel R' f' g') :
    S.NatRel R' (f ≫ f') (g ≫ g') := by
  intro x
  rw [Γmap_comp, Γmap_comp, NatTrans.comp_app, NatTrans.comp_app,
    Functor.map_comp, Category.assoc, h' x, ← Category.assoc, h x, Category.assoc]

end BSD.P2.Txn

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat Skip

variable {C : Context} {W V : WX C} (s : W.Step V) {g : Glass C.R}
variable {x u : W.Tray} {y v : V.Tray}
variable (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y)
variable (hu : u.BlankG g) (hv : v.BlankG g) (k : s.MatchTray u v)

lemma skip_of_π {d d'} (ed : s.tm d = d')
    {f : x.slotG g ⟶ u.slotG g} {f' : y.slotG g ⟶ v.slotG g}
    (h : (s.slotTxnG hx hy e).NatRel (s.slotTxnG hu hv k) f f') :
    here ((Γmap (x.πG g ≫ f)).app d) ≫ₛ s.skip hu hv (k.box ed) =
      s.skip hx.leaf hy.leaf (e.toLeaf.box ed) ≫ₛ
        here ((Γmap (y.πG g ≫ f')).app d') := by
  rewrite [s.leaf_skip hx hy e]
  exact ((s.slotTxnG_π hx hy e).horiz h).square_skip ed

end BSD.P4.WX.Step


namespace BSD.P4.Bead.Scroll

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {S : Scroll C}
variable {s : Spec} {P : Width} {h : ℝ}
variable (V : Primary) (c : ℝ) (i : V.obj.ι)

namespace Run

variable (n : S.Run)

abbrev rowOp (a : S.α) : WOp (plus V c) 1 :=
  .prismRow V () c (n.t.atIndex a) i

lemma rowWorks : S.W.station.Works (.arch () n.t) 0 (n.rowOp V c i) :=
  S.W.works_prismRow S.light V () (c := fun _ => c) (.const ..) n.t i

lemma rowHas : S.W.station.Has [n.z] 0 (n.rowOp V c i) :=
  (n.rowWorks V c i).has

abbrev row : (n.paneTray (plus V c)).slot ⟶ (n.paneTray 1).slot :=
  S.W.station.eval0 [n.z] (n.rowOp V c i)

abbrev iris : S.room (plus V c) ⟶ (n.paneTray 1).slot :=
  (n.paneTray (plus V c)).πG (.clear _) ≫ n.row V c i

def sweep (A : Book C s (plus V c)) (hp : eaves C s (plus V c) ≤ P)
    (he : P infinity = h) :
    S.page A P ⟶ n.paneVP h :=
  (S.pageRep A hp).send (n.paneRep he) ((Γmap (n.iris V c i)).app (S.twist P))

lemma rel_sweep (A : Book C s (plus V c)) (hp : eaves C s (plus V c) ≤ P)
    (he : P infinity = h) :
    (S.pageRep A hp).Rel (n.paneRep he)
      ((Γmap (n.iris V c i)).app (S.twist P)) (n.sweep V c i A hp he) :=
  RepBy.rel_send ..

end Run

namespace Batch
variable (f : S.Batch) (n : S.Run)

lemma matches_row :
    f.step.Matches [n.z] [(f.run n).z]
      (n.rowOp V c i) ((f.run n).rowOp V c i) :=
  .of_works (n.rowWorks V c i) ((f.run n).rowWorks V c i)
    (fun _ => rfl) (fun _ _ _ _ => HEq.rfl)

lemma panes_match (w : Wrd Unit) :
    f.step.MatchTray (n.paneTray w) ((f.run n).paneTray w) :=
  (f.pane_match w n 0).toMatchTray

lemma sweep_pull (A : Book C s (plus V c)) (hp : eaves C s (plus V c) ≤ P)
    (he : P infinity = h) :
    (f.run n).sweep V c i A hp he = f.pull.map (n.sweep V c i A hp he) := by
  unfold Run.sweep
  have nr := (f.matches_row V c i n).natRel (n.rowHas V c i)
    ((f.run n).rowHas V c i) (f.panes_match n _) (f.panes_match n _)
  exact ((f.page_along A hp).rel (f.pane_along n he) (n.rel_sweep V c i A hp he)
    (f.step.skip_of_π (n.paneSolid _).blank ((f.run n).paneSolid _).blank (f.panes_match n _)
      (n.paneSolid _).blank ((f.run n).paneSolid _).blank (f.panes_match n _)
      (step_twist f.step P) nr)).send

end Batch

open Log

variable (S) in
abbrev steady (j : ℕ) : S.Run := ⟨fun _ => j, .const ..⟩

/-- Singleton scroll. -/
abbrev one (x : C.model.axes) : Scroll C :=
  ⟨Unit, .basic 0, fun _ => x, Budget.light_finite _⟩

variable (S) in
abbrev pick (a : S.α) : S.Batch :=
  ⟨Unit, .basic 0, fun _ => a, Budget.light_finite _, Budget.linLe_finite ..⟩

variable (A : Book C s (plus V c))

open Classical in
def flash (x : C.model.axes) (P : Width) (h : ℝ) (j : ℕ) :
    (A.vp P).raw x ⟶ (s.on C x).paneObj h j :=
  if p : eaves C s (plus V c) ≤ P ∧ P infinity = h then
    (((one x).steady j).sweep V c i A p.1 p.2).raw ()
  else 0

lemma Run.sweep_raw (n : S.Run) (hp : eaves C s (plus V c) ≤ P)
    (he : P infinity = h) (a : S.α) :
    (n.sweep V c i A hp he).raw a = flash V c i A (S.x a) P h (n.j a) := by
  rewrite [flash, dite_eq_left ⟨hp, he⟩]
  exact congrArg (fun u => u.raw ()) ((S.pick a).sweep_pull V c i n A hp he).symm

end BSD.P4.Bead.Scroll

end OAI.NumberTheory.BirchSwinnertonDyer
