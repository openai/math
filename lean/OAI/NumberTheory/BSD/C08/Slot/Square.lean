module

public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.Arrow.More
import OAI.NumberTheory.BSD.Cat.InterchangeMore
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Naturality of tensor slots

For `p : Slot X Y`, `p' : Slot X' Y'`, the naturality condition `p.Square p' f g`
on morphisms `f : X ⟶ₒ X'`, `g : Y ⟶ₒ Y'` says that `f ⊗ₕ g` intertwines the
swaps of the slots. In particular, it holds if `g` is a tensor product of `f`
with a map on a spectator slot, but it can also be deduced structurally
by checking naturality separately for the components of a tensor source.

Caveat: `Square` holds automatically if `f` is zero, so some conclusions are
stated only for nonzero `f`.
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj

variable {C : Stage} [C.Tensor]
variable {X X' Y Y' Z Z' T T' : C.Obj}
variable {p : Slot X Y} {p' : Slot X' Y'} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}

theorem square_iff : p.Square p' f g ↔ Sq p.swap p'.swap (f ⊗ₕ g) (f ⊗ₕ g) :=
  ⟨fun h => ⟨Eq.symm h⟩, fun h => h.w.symm⟩

theorem Square.sq (h : p.Square p' f g) : Sq p.swap p'.swap (f ⊗ₕ g) (f ⊗ₕ g) :=
  square_iff.mp h

theorem Square.vcomp {p'' : Slot Z Z'} {f' : X' ⟶ₒ Z} {g' : Y' ⟶ₒ Z'}
    (h : p.Square p' f g) (h' : p'.Square p'' f' g') :
    p.Square p'' (f' ∘ₒ f) (g' ∘ₒ g) := by
  rw [square_iff, Hom.tens_comp]
  exact h.sq.horiz h'.sq

theorem square_refl (p : Slot X Y) : p.Square p X.id Y.id := by
  rw [square_iff, id_tens_id]
  exact Sq.hid ..

theorem square_of {e : X ⊗ₒ T ≅ₒ Y} {e' : X' ⊗ₒ T' ≅ₒ Y'} {t : T ⟶ₒ T'}
    (h : Sq e.hom e'.hom (f ⊗ₕ t) g) :
    (of e).Square (of e') f g :=
  square_iff.mpr <|
    ((Sq.vid f).tens h.vinv).vert <|
    (assoc_sq f f t).vinv.vert <|
    ((braid_sq f f).tens (.vid t)).vert <|
    (assoc_sq f f t).vert <|
    (Sq.vid f).tens h

theorem square_left (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (left X Y).Square (left X' Y') f (f ⊗ₕ g) :=
  square_of (.vid (f ⊗ₕ g))

theorem square_right (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (right X Y).Square (right X' Y') g (f ⊗ₕ g) :=
  square_of (braid_sq g f)

theorem square_iso {e : X ≅ₒ Y} {e' : X' ≅ₒ Y'} (h : Sq e.hom e'.hom f g) :
    (iso e).Square (iso e') f g :=
  square_of ((unitRight_sq f).vert h)

theorem square_id (f : X ⟶ₒ X') : (id X).Square (id X') f f :=
  square_iso (.vid f)

theorem Square.tens {q : Slot Z T} {q' : Slot Z' T'} {u : Z ⟶ₒ Z'} {v : T ⟶ₒ T'}
    (hp : p.Square p' f g) (hq : q.Square q' u v) :
    (p.tens q).Square (p'.tens q') (f ⊗ₕ u) (g ⊗ₕ v) := by
  rw [square_iff, swap_tens, swap_tens]
  have h := interchange_sq f u g v
  exact h.vert ((hp.sq.tens hq.sq).vert h.vinv)

theorem square_unit (p : Slot C.unit Y) (q : Slot C.unit Y')
    (f : C.unit ⟶ₒ C.unit) (g : Y ⟶ₒ Y') :
    p.Square q f g := by
  rw [square_iff, swap_unit, swap_unit]
  exact Sq.vid ..

private theorem shuffle_sq (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (u : Z ⟶ₒ Z') :
    Sq (shuffle X Y Z).hom (shuffle X' Y' Z').hom
      (g ⊗ₕ f ⊗ₕ u) (f ⊗ₕ g ⊗ₕ u) :=
  (assoc_sq g f u).vinv.vert <| ((braid_sq g f).tens (.vid u)).vert (assoc_sq f g u)

open HeckeWeil.AR

private theorem end_aux (h : p.Square p' f g) {a : X ⟶ₒ X} {b : X' ⟶ₒ X'}
    (hab : Sq a b f f) :
    f ⊗ₕ (p'.end b ∘ₒ g) = f ⊗ₕ (g ∘ₒ p.end a) := by
  have hh : Sq (X.id ⊗ₕ p.end a) (X'.id ⊗ₕ p'.end b) (f ⊗ₕ g) (f ⊗ₕ g) := by
    refine Sq.of_top ?_ h.sq p.swap_bijective.2
    rw [← (p.swap_end_sq a).w, ← (p'.swap_end_sq b).w]
    exact (hab.tens (.vid g)).vert h.sq
  simpa only [Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id] using hh.w

variable [C.TensorVol] [C.Strict]

theorem Square.map_cut (h : p.Square p' f g) (hf : f ≠ 0)
    {U : X.Cut} {V : X'.Cut} (hle : f.map U ≤ V) :
    g.map (p.cut U) ≤ p'.cut V := by
  have h' := p'.swap.map_mono (Hom.map_tens_le_tens hle (le_top (a := g.map ⊤)))
  rw [h.sq.w_map, map_swap_cut, map_swap_cut, Hom.map_tens, Hom.map_top,
    ← Cut.bot_cross, ← gap_eq_zero, Cut.gap_tens_cross] at h'
  have hr : gap f.range ⊥ ≠ 0 := fun h0 =>
    hf (Hom.ext fun x => gap_eq_zero.mp h0 (f.range_mem x))
  exact gap_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hr)

theorem Square.end_sq (h : p.Square p' f g) (hf : f ≠ 0)
    {a : X ⟶ₒ X} {b : X' ⟶ₒ X'} (hab : Sq a b f f) :
    Sq (p.end a) (p'.end b) g g :=
  ⟨Hom.tens_right_inj hf (end_aux h hab)⟩

theorem square_of_lr {p : Slot (X ⊗ₒ Y) Z} {p' : Slot (X' ⊗ₒ Y') Z'} {u : Z ⟶ₒ Z'}
    (hl : (p.comp (left X Y)).Square (p'.comp (left X' Y')) f u)
    (hr : (p.comp (right X Y)).Square (p'.comp (right X' Y')) g u) :
    p.Square p' (f ⊗ₕ g) u := by
  rw [square_iff, swap_lr p, swap_lr p']
  have a := assoc_sq f g u
  have b := shuffle_sq f g u
  exact a.vert <| b.vinv.vert <| ((Sq.vid g).tens hl.sq).vert <| b.vert <|
    ((Sq.vid f).tens hr.sq).vert a.vinv

theorem Square.hcomp {q : Slot Y Z} {q' : Slot Y' Z'} {u : Z ⟶ₒ Z'}
    (hp : p.Square p' f g) (hq : q.Square q' g u) (hg : g ≠ 0) :
    (q.comp p).Square (q'.comp p') f u := by
  have h : Sq (Y.id ⊗ₕ (q.comp p).swap) (Y'.id ⊗ₕ (q'.comp p').swap)
      (g ⊗ₕ f ⊗ₕ u) (g ⊗ₕ f ⊗ₕ u) := by
    rw [swap_comp, swap_comp]
    have a := assoc_sq f g u
    have b := shuffle_sq f g u
    have t := (Sq.vid f).tens hq.sq
    exact b.vert ((t.vert (a.vinv.vert ((hp.sq.tens (.vid u)).vert (a.vert t)))).vert b.vinv)
  unfold Square
  apply Hom.tens_right_inj hg
  simpa only [Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id] using h.w.symm

theorem Square.pre_iso (hp : p.Square p' f g)
    {e : Z ≅ₒ X} {e' : Z' ≅ₒ X'} {u : Z ⟶ₒ Z'}
    (h : Sq e.hom e'.hom u f) :
    (p.comp (iso e)).Square (p'.comp (iso e')) u g := by
  by_cases hf : f = 0
  · subst f
    have : u = 0 := Hom.ext fun x => e'.injective (by
      simpa only [Hom.zero_apply, map_zero, Iso.hom_apply] using h.w_apply x)
    simp [Square, this]
  exact (square_iso h).hcomp hp hf

theorem Square.post_iso (hp : p.Square p' f g)
    {e : Y ≅ₒ Z} {e' : Y' ≅ₒ Z'} {u : Z ⟶ₒ Z'}
    (h : Sq e.hom e'.hom g u) :
    ((iso e).comp p).Square ((iso e').comp p') f u := by
  by_cases hg : g = 0
  · subst g
    have : u = 0 := Hom.ext fun x => e'.symm.injective (by
      simpa only [Hom.zero_apply, map_zero, Iso.hom_apply] using h.vinv.w_apply x)
    simp [Square, this]
  exact hp.hcomp (square_iso h) hg

section Nary
open BSD.Cat
variable {n : ℕ} {ι : Type*} [Finite ι]

set_option backward.isDefEq.respectTransparency false in
private theorem square_fold {X X' : Fin n → C.Obj} {p : Slot (Obj.fold X) Y}
    {p' : Slot (Obj.fold X') Y'} {f : ∀ i, X i ⟶ₒ X' i}
    (h : ∀ i, (p.comp (singleFold X i)).Square (p'.comp (singleFold X' i)) (f i) g) :
    p.Square p' (Hom.fold f) g := by
  induction n with
  | zero => exact square_unit ..
  | succ n ih =>
    refine square_of_lr (h 0) (ih ?_)
    intro i
    rw [comp_assoc, comp_assoc]
    have hi := h i.succ
    simp only [singleFold, Fin.cases_succ] at hi
    exact hi

private theorem square_pack {X X' : Fin n → C.Obj} {p : Slot (Obj.pack X) Y}
    {p' : Slot (Obj.pack X') Y'} {f : ∀ i, X i ⟶ₒ X' i}
    (h : ∀ i, (p.comp (singlePack X i)).Square (p'.comp (singlePack X' i)) (f i) g) :
    p.Square p' (Hom.pack f) g := by
  have h' : (p.comp (iso (packFoldIso X))).Square (p'.comp (iso (packFoldIso X'))) (Hom.fold f) g :=
    square_fold (fun i => by simpa [singlePack] using h i)
  simpa using h'.pre_iso (packFoldIso_sq f).vinv

/-- Squares for individual wires suffice for a square at tensor source. -/
theorem square_of_single {X X' : ι → C.Obj} {p : Slot (Obj.tensor X) Y}
    {p' : Slot (Obj.tensor X') Y'} {f : ∀ i, X i ⟶ₒ X' i}
    (h : ∀ i, (p.comp (single X i)).Square (p'.comp (single X' i)) (f i) g) :
    p.Square p' (Hom.tensor f) g :=
  square_pack fun i => by simpa only [single_enum] using h (enumFin ι i)

private theorem square_singleFold {X X' : Fin n → C.Obj} (f : ∀ i, X i ⟶ₒ X' i) (i) :
    (singleFold X i).Square (singleFold X' i) (f i) (Hom.fold f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact square_left ..
    | succ i =>
      simp only [singleFold]
      let t := Hom.fold fun i => f i.succ
      change Square _ _ _ (f 0 ⊗ₕ t)
      by_cases h : t = 0
      · simp [h, Square]
      · exact (ih (fun i => f i.succ) i).hcomp (square_right _ _) h

private theorem square_singlePack {X X' : Fin n → C.Obj} (f : ∀ i, X i ⟶ₒ X' i) (i) :
    (singlePack X i).Square (singlePack X' i) (f i) (Hom.pack f) :=
  (square_singleFold f i).post_iso (packFoldIso_sq f)

theorem square_single {X X' : ι → C.Obj} (f : ∀ i, X i ⟶ₒ X' i) (i) :
    (single X i).Square (single X' i) (f i) (Hom.tensor f) := by
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  rw [single_enum, single_enum]
  exact square_singlePack (fun i => f (enumFin ι i)) i

omit [C.TensorVol] [C.Strict] in
private theorem square_fold_slots {X X' Y Y' : Fin n → C.Obj}
    {p : ∀ i, Slot (X i) (Y i)} {q : ∀ i, Slot (X' i) (Y' i)}
    {f : ∀ i, X i ⟶ₒ X' i} {g : ∀ i, Y i ⟶ₒ Y' i}
    (h : ∀ i, Square (p i) (q i) (f i) (g i)) :
    Square (fold p) (fold q) (Hom.fold f) (Hom.fold g) := by
  induction n with
  | zero => exact square_id _
  | succ n ih => exact (h 0).tens (ih fun i => h i.succ)

private theorem square_pack_slots {X X' Y Y' : Fin n → C.Obj}
    {p : ∀ i, Slot (X i) (Y i)} {q : ∀ i, Slot (X' i) (Y' i)}
    {f : ∀ i, X i ⟶ₒ X' i} {g : ∀ i, Y i ⟶ₒ Y' i}
    (h : ∀ i, Square (p i) (q i) (f i) (g i)) :
    Square (pack p) (pack q) (Hom.pack f) (Hom.pack g) :=
  ((square_fold_slots h).pre_iso (packFoldIso_sq f).vinv).post_iso (packFoldIso_sq g)

theorem square_tensor {X X' Y Y' : ι → C.Obj}
    {p : ∀ i, Slot (X i) (Y i)} {q : ∀ i, Slot (X' i) (Y' i)}
    {f : ∀ i, X i ⟶ₒ X' i} {g : ∀ i, Y i ⟶ₒ Y' i}
    (h : ∀ i, Square (p i) (q i) (f i) (g i)) :
    Square (tensor p) (tensor q) (Hom.tensor f) (Hom.tensor g) :=
  square_pack_slots fun i => h (enumFin ι i)

end Nary

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
