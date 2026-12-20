module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.Bind
import OAI.NumberTheory.BSD.Cat.Gen.TensorBasic
import OAI.NumberTheory.BSD.Cat.Xfer

/-!
# Relation variables in a cell

A signal for a spectator d is a relation in semantic Syn language
on d⊗x, d⊗y. It's a recipe for relations on x,y in each cell on d,
by taking part in the corresponding intervals. We don't impose
bounds by the endpoints.

A split condition says that at a split x ≃ p⊗z, y ≃ q⊗z, our signal
is extended from a signal at p,q; thus has commutant invariance away
from z (i.e. for the commutant of the *other* axes, containing the actions
on z that commute with them).

Split conditions are preserved by pulling signals back along conditioning
(the coherence calculation uses the pentagon), and so are the evaluated
relations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer

open ShaFiniteness ShaFiniteness.AddSeed ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR

variable {S : AddSeed} [S.Tensor] {d d' x y p q z : S.Obj}
variable {C : Stage} {M L : S.Model C} {A : Cell d} (w : A.Window M L)

abbrev Signal (d x y : S.Obj) := RelSyn (d ⊗ₚ x) (d ⊗ₚ y)

/-- Evaluate a signal on a conditioned model. -/
def Cell.Window.read (R : Signal d x y) : (L.obj x ×ₒ L.obj y).Cut :=
  ((w.q x).prod (w.q y)).part (R.eval M)

namespace Signal

/-- Extend by a cylinder, reassociating. -/
def extend (R : Signal d p q) (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ q ⊗ₚ z) :
    Signal d x y :=
  RelSyn.move (reassoc d e).symm (reassoc d f).symm (R.cyl z)


/-- Extended at this split. -/
def Split (R : Signal d x y) (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ q ⊗ₚ z) : Prop :=
  ∃ T : Signal d p q,
    RelSyn.move (reassoc d e) (reassoc d f) R = T.cyl z

theorem split_extend (R : Signal d p q) (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ q ⊗ₚ z) :
    (R.extend e f).Split e f :=
  ⟨R, RelSyn.move_move_symm _ _ _⟩

theorem split_bot (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ q ⊗ₚ z) :
    (⊥ : Signal d x y).Split e f :=
  ⟨⊥, map_bot _⟩

section
variable {R T : Signal d x y} {e : x ≅ₚ p ⊗ₚ z} {f : y ≅ₚ q ⊗ₚ z}

theorem Split.inf (h : R.Split e f) (k : T.Split e f) : Split (R ⊓ T) e f := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨V,hv⟩ := k
  refine ⟨U ⊓ V, ?_⟩
  rw [map_inf, hu, hv]
  rfl

theorem Split.sup (h : R.Split e f) (k : T.Split e f) : Split (R ⊔ T) e f := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨V,hv⟩ := k
  refine ⟨U ⊔ V, ?_⟩
  rw [map_sup, hu, hv]
  rfl

variable [S.Sized]

private theorem reassoc_cyl (U : Syn d) (e : x ≅ₚ p ⊗ₚ z) :
    Syn.move (reassoc d e) (U.cyl x) = (U.cyl p).cyl z := by
  rw [reassoc, Syn.move_trans, U.cyl_iso, ← U.cyl_assoc, Syn.move_symm_move]

private theorem split_prod (U : Syn d) :
    Split ((U.cyl x).prod (U.cyl y)) e f := by
  refine ⟨(U.cyl p).prod (U.cyl q), ?_⟩
  rw [RelSyn.move_prod, reassoc_cyl, reassoc_cyl, RelSyn.cyl_prod]

theorem Split.invariant (h : R.Split e f) :
    SplitInvariant e f (((w.q x).prod (w.q y)).pull (w.read R)) := by
  obtain ⟨T,hT⟩ := (split_prod A.lo).sup ((split_prod A.hi).inf h)
  rw [Cell.Window.read, Subquot.pull_part, Subquot.prod_pull_top, Subquot.prod_pull_bot,
      w.bot, w.bot, w.top, w.top]
  exact RelSyn.splitInvariant M e f hT

end

omit [S.Tensor] in
private theorem ext_inv {e f : x ≅ₚ y} (h : e.inv = f.inv) : e = f :=
  congrArg AddSeed.Iso.symm (show e.symm = f.symm from AddSeed.Iso.ext h)

private theorem reassoc_inv (e : x ≅ₚ p ⊗ₚ z) :
    (reassoc d e).inv = S.id d ⊗ₘₚ e.inv ∘ₚ (S.associator d p z).hom := rfl

/-- Move along an isomorphism of spectators. -/
def move (R : Signal d x y) (g : d ≅ₚ d') : Signal d' x y :=
  RelSyn.move (g.tens (.refl _)) (g.tens (.refl _)) R

private theorem reassoc_move (g : d ≅ₚ d') (e : x ≅ₚ p ⊗ₚ z) :
    (g.tens (.refl x)).trans (reassoc d' e) =
      (reassoc d e).trans ((g.tens (.refl p)).tens (.refl z)) := by
  apply ext_inv
  simp only [AddSeed.Iso.trans_inv, AddSeed.Iso.tens_inv, AddSeed.Iso.refl_inv,
    reassoc_inv, S.assoc]
  rw [S.assoc_nat]
  simp only [← S.assoc, S.tens_comp_tens, S.id_tens_id, S.id_comp, S.comp_id]

theorem Split.move {R : Signal d x y} {e : x ≅ₚ p ⊗ₚ z} {f : y ≅ₚ q ⊗ₚ z}
    (h : R.Split e f) (g : d ≅ₚ d') : (R.move g).Split e f := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U.move g, ?_⟩
  unfold Signal.move
  rw [← RelSyn.move_trans, reassoc_move, reassoc_move, RelSyn.move_trans, hU, RelSyn.cyl_move]

private theorem pentagon (d d' p z : S.Obj) :
    S.id d ⊗ₘₚ (S.associator d' p z).hom ∘ₚ (S.associator d (d' ⊗ₚ p) z).hom ∘ₚ
      (S.associator d d' p).hom ⊗ₘₚ S.id z =
    (S.associator d d' (p ⊗ₚ z)).hom ∘ₚ (S.associator (d ⊗ₚ d') p z).hom :=
  AddSeed.Tensor.pentagon d d' p z

private theorem reassoc_pull (d d' : S.Obj) (e : x ≅ₚ p ⊗ₚ z) :
    (S.associator d d' x).symm.trans (reassoc (d ⊗ₚ d') e) =
    ((AddSeed.Iso.refl d).tens (reassoc d' e)).trans
      ((S.associator d (d' ⊗ₚ p) z).symm.trans
        ((S.associator d d' p).symm.tens (.refl z))) := by
  apply ext_inv
  simp only [AddSeed.Iso.trans_inv, AddSeed.Iso.tens_inv, AddSeed.Iso.refl_inv,
    reassoc_inv, AddSeed.Iso.symm_inv]
  have h := S.assoc_nat (S.id d) (S.id d') e.inv
  rw [S.id_tens_id] at h
  rw [← S.assoc, h, S.assoc, ← pentagon, ← S.assoc, S.tens_comp_tens, S.id_comp]

variable [S.Sized]

/-- Pull back through conditioning. -/
def pull (R : Signal d' x y) (A : Cell d) : Signal (d ⊗ₚ d') x y :=
  RelSyn.move (S.associator d d' x).symm (S.associator d d' y).symm (A.bindRel R)

theorem Split.pull {R : Signal d' x y} {e : x ≅ₚ p ⊗ₚ z} {f : y ≅ₚ q ⊗ₚ z}
    (h : R.Split e f) (A : Cell d) : (R.pull A).Split e f := by
  obtain ⟨U,hU⟩ := h
  refine ⟨U.pull A, ?_⟩
  unfold Signal.pull
  rw [← RelSyn.move_trans, reassoc_pull, reassoc_pull, RelSyn.move_trans, RelSyn.move_trans,
    ← Cell.bindRel_move, hU, RelSyn.cyl_move, Cell.cyl_bindRel]

end Signal

namespace Cell.Window

private theorem iso_part {X Y : C.Obj} (e : X ≅ₒ Y) (U : X.Cut) :
    (Subquot.iso e).part U = e.cut U := by
  simpa using (Subquot.iso e).part_pull (e.cut U)

/-- Moving along a spectator isomorphism doesn't change the reading. -/
theorem read_move (R : Signal d x y) (g : d ≅ₚ d') :
    (w.move g).read (R.move g) = w.read R := by
  rw [read, read, move_q, move_q, Subquot.trans_prod, Subquot.iso_prod,
    ← Obj.Iso.prod_symm, Subquot.trans_part, Signal.move, RelSyn.eval_move,
    iso_part, Obj.Iso.symm_cut_cut]


variable [S.Sized]

/-- Pullback preserves reading with the composite window. -/
theorem read_pull {N : S.Model C} {B : Cell d'} (v : B.Window L N) (R : Signal d' x y) :
    (w.trans v).read (R.pull A) = v.read R := by
  rw [read, read, trans_q, trans_q, Subquot.trans_prod, Subquot.iso_prod, Subquot.trans_part,
    Signal.pull, RelSyn.eval_move, Model.mapIso_symm, Model.mapIso_symm, iso_part,
    ← Obj.Iso.prod_symm, Obj.Iso.cut_symm_cut,
    w.eval_bindRel, Subquot.trans_prod, Subquot.trans_part, Subquot.part_pull]

omit [S.Sized] in
private theorem reassoc_cancel (e : x ≅ₚ p ⊗ₚ z) :
    (reassoc d e).symm.trans ((AddSeed.Iso.refl d).tens e) = S.associator d p z := by
  apply AddSeed.Iso.ext
  rw [reassoc, AddSeed.Iso.trans_hom, AddSeed.Iso.symm_hom, AddSeed.Iso.trans_inv,
    AddSeed.Iso.hom_inv_comp, AddSeed.Iso.symm_inv]

theorem read_extend (R : Signal d p q) (e : x ≅ₚ p ⊗ₚ z) (f : y ≅ₚ q ⊗ₚ z) :
    ((L.mapIso e).prod (L.mapIso f)).cut (w.read (R.extend e f)) =
      (w.shift z).read R := by
  rw [read, read, ((w.sqIso e).prod (w.sqIso f)).cut_part,
    shift_q, shift_q, Subquot.trans_prod, Subquot.iso_prod, Subquot.trans_part, iso_part,
    Signal.extend, RelSyn.eval_move, ← Obj.Iso.trans_cut, Obj.Iso.prod_trans,
    ← M.mapIso_trans, ← M.mapIso_trans, reassoc_cancel, reassoc_cancel]
  rfl


omit [S.Sized] in
theorem read_surjective (h : M.SynFull) :
    Function.Surjective (w.read (x := x) (y := y)) := by
  intro R
  obtain ⟨T,hT⟩ := h.rel (((w.q x).prod (w.q y)).pull R)
  exact ⟨T, by rw [read, hT, Subquot.part_pull]⟩

omit [S.Sized] in
theorem iso_read {L' : S.Model C} (w' : A.Window M L') (e : L.NatIso L')
    (h : ∀ z, (w.q z).SqIso (w'.q z) (.refl _) (e.app z))
    (R : Signal d x y) :
    ((e.app x).prod (e.app y)).cut (w.read R) = w'.read R := by
  rw [read, ((h x).prod (h y)).cut_part, Obj.Iso.prod_refl, Obj.Iso.cut_refl]; rfl

variable {ι : Type 1} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
  {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N)

@[xfer]
theorem rel_read (R : Signal d x y) :
    (((A.linkGrade l).atObj x).prod ((A.linkGrade l).atObj y)).relCut
      (fun i => (A.window (M i)).read R)
      ((A.window N).read R) := by
  unfold read
  xfer

end Cell.Window

end OAI.NumberTheory.BSD.Transfer
