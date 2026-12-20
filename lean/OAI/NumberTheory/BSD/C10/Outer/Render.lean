module

public import OAI.NumberTheory.BSD.C10.Outer.Scope
public import OAI.NumberTheory.BSD.C10.Outer.Merge
import OAI.NumberTheory.BSD.C08.Slot.Canonical
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Rendering in larger words

Installing in a larger word snapshots rendered for a smaller word gives the
rendering of the formula pushed to that word.

The key general lemma `Direct.cut_inject` says that assembly in a direct sum
and the slot action commute. We prove it by a literal backing calculation:
the projections and injections for the larger word are tensors of those
for the smaller one with those for the complement.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj

variable {C : Stage} [C.Tensor] {E F : C.Obj}
variable {ι κ : Type} [Finite ι] [Finite κ]

namespace Slot

private theorem tensFac_sq {A B A' B' S S' T : C.Obj}
    {i : A ⊗ₒ S ≅ₒ B} {i' : A' ⊗ₒ S' ≅ₒ B'}
    {f : A ⟶ₒ A'} {g : B ⟶ₒ B'} {s : S ⟶ₒ S'}
    (sq : Sq i.hom i'.hom (f ⊗ₕ s) g)
    (j : E ⊗ₒ T ≅ₒ F) :
    Sq (tensFac i j).hom (tensFac i' j).hom
      ((f ⊗ₕ E.id) ⊗ₕ s ⊗ₕ T.id) (g ⊗ₕ F.id) := by
  have mx := (assoc_sq E.id s T.id).vinv.vert
    (((braid_sq E.id s).tens (Sq.vid T.id)).vert (assoc_sq s E.id T.id))
  have h : Sq j.hom j.hom (E.id ⊗ₕ T.id) F.id := by
    rw [id_tens_id]
    exact Sq.hid j.hom
  exact (assoc_sq f E.id _).vert (((Sq.vid f).tens mx).vert
    ((assoc_sq f s _).vinv.vert (sq.tens h)))

variable {X Y : ι → C.Obj} (e : κ ↪ ι)

private theorem injectIso_sq (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (injectIso X e).hom (injectIso Y e).hom
      ((Hom.tensor fun j => f (e j)) ⊗ₕ Hom.tensor (fun j : {j // j ∉ Set.range e} => f j))
      (Hom.tensor f) :=
  ((tensorEquiv_sq (Equiv.ofInjective e e.injective) (fun j => f j.val)).tens (.vid _)).vert
    (tensorSubtype_sq _ f).vinv

variable [Core C] [C.TensorVol] [C.Strict]

theorem inject_map_le (p : Slot E F) (f : ∀ i, X i ⟶ₒ Y i)
    {U : ((Obj.tensor fun j => X (e j)) ⊗ₒ E).Cut}
    {V : ((Obj.tensor fun j => Y (e j)) ⊗ₒ E).Cut}
    (h : ((Hom.tensor fun j => f (e j)) ⊗ₕ E.id).map U ≤ V) :
    (Hom.tensor f ⊗ₕ F.id).map (((inject X e).tens p).cut U) ≤
      ((inject Y e).tens p).cut V := by
  obtain ⟨S, j, rfl⟩ := p.rep
  rw [inject_eq, inject_eq, tens_of, tens_of, of_cut, of_cut,
    ← (tensFac_sq (injectIso_sq e f) j).w_map]
  exact Hom.map_mono _ (Hom.map_tens_le_tens h le_top)

end Slot

namespace Direct

variable [Slot.Core C] [C.TensorVol] [C.Strict]
  {α : ι → Type} [∀ i, Finite (α i)] {X : ι → C.Obj} {Y : ∀ i, α i → C.Obj}

/-- The slot action takes block-diagonal cuts to block-diagonal cuts,
where it acts via the corresponding slot on each block. -/
theorem cut_inject (d : ∀ i, Direct (X i) (Y i)) (e : κ ↪ ι) (p : Slot E F)
    (W : ∀ a : ∀ j, α (e j), ((Obj.tensor fun j => Y (e j) (a j)) ⊗ₒ E).Cut) :
    ((Slot.inject X e).tens p).cut
        (((Direct.tensor fun j => d (e j)).tensRight E).cut W) =
      ((Direct.tensor d).tensRight F).cut (fun b =>
        ((Slot.inject (fun i => Y i (b i)) e).tens p).cut (W fun j => b (e j))) := by
  let r := (Direct.tensor fun j => d (e j)).tensRight E
  apply le_antisymm
  · rw [le_cut]
    intro b
    exact Slot.inject_map_le e p (fun i => (d i).proj (b i))
      (r.map_proj_cut W (fun j => b (e j))).le
  · rw [cut_le]
    intro b
    exact Slot.inject_map_le e p (fun i => (d i).inj (b i))
      (r.map_inj_le W (fun j => b (e j)))

end Direct
end OAI.NumberTheory.ShaFiniteness.Stage

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10.Snapshot

variable [FormulaLaws] {Ω : Sample} {e : Engine} [e.Coherent]
  {s : XStage .unit Ω} {A : e.P.External}
  {q : Ω.Quad} (v : Snapshot e s A q)
  [Slot.Core e.C]

open Slot

variable (I J : Idx) (d : J ↪ I) (a : I → q.idx) (k : Ind) {E F : e.P.External}
  (p : E.Slot F) (t : Formula e (s.pow J).cfg (ampPow A J ⊗ₓ E))

theorem fin_fragment_inject :
    (v.fragment I a F ((t.tr (s.cfg.inj J I d)).grow
      ((External.Slot.inject (fun _ => A) d).tens p))).fin k =
      ((inject (fun i => (v.part (a i)).fin k) d).tens (p.fin k)).cut
        ((v.fragment J (fun j => a (d j)) E t).fin k) := by
  have hp : ((t.tr (s.cfg.inj J I d)).paint (v.merge I a).view.hom).fin k =
      ((inject (fun i => (v.siteSec (a i)).fin k) d).tens (.id _)).cut
        ((t.paint (v.merge J fun j => a (d j)).view.hom).fin k) :=
    Formula.fin_paint_tr_inj (fun i => v.model (a i)) d t k
  rw [fragment_paint, fragment_paint, External.Slot.cut_fin, External.Slot.cut_fin,
    Formula.fin_paint_grow, External.Slot.tens_fin, External.Slot.inject_fin, hp]
  have hm := v.fin_mount_inject I a F k d E (p.fin k)
  dsimp only [siteSec, extproj] at hm ⊢
  rw [← comp_cut (tens ..), ← tens_comp, id_comp, comp_id, ← comp_cut, ← comp_cut, hm]

theorem render_inject {Y : e.C.Obj} (h : v.Split k Y) :
    v.render I F k h ((t.tr (s.cfg.inj J I d)).grow ((External.Slot.inject (fun _ => A) d).tens p)) =
      ((inject (fun _ => Y) d).tens (p.fin k)).cut (v.render J E k h t) := by
  refine Eq.trans ?_ (Direct.cut_inject (fun _ : I => h) d (p.fin k)
    (fun b => (v.fragment J b E t).fin k)).symm
  apply congrArg (v.wordDirect I F k h).cut
  funext a
  exact v.fin_fragment_inject I J d a k p t

end OAI.NumberTheory.BSD.C10.Snapshot
