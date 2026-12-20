module

public import OAI.NumberTheory.BSD.C06.Transfer.Semantic.PP
public import OAI.NumberTheory.BSD.C06.Transfer.Model
import OAI.NumberTheory.BSD.Cat.CutProd
import OAI.NumberTheory.BSD.Cat.Ultra.Single

/-!
# Cylinders on semantic cuts

`Syn.cyl` for a tensor seed: take the cylinder by a spectator x,
i.e. evaluate on `rear M x` = M(- ⊗ x). Gives a boundary
in `front M d` = M(d ⊗ -). No tensor structure on C required.

Also the relation version and compatibility with commutants
(`honest`, `splitInvariant`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.BSD.Transfer OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.ModelLink

open AddSeed

variable {S : AddSeed} [S.Tensor] {ι : Type*} {C : ι → Stage} {D : Stage}
  {P : Transport C D} {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N)

@[xfer] def rear (x : S.Obj) : P.ModelLink (fun i => rear (M i) x) (rear N x) :=
  l.pre (S.tensRight x)

@[xfer] def front (x : S.Obj) : P.ModelLink (fun i => front (M i) x) (front N x) :=
  l.pre (S.tensLeft x)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.ModelLink

namespace OAI.NumberTheory.BSD.Transfer

open AddSeed

variable {S : AddSeed} [S.Tensor] {C : Stage} (M : S.Model C) {x y z : S.Obj}

/-! ## Transformations between front/rear models -/

def rearMap (f : x ⟶ₚ y) : (rear M x).NatTrans (rear M y) where
  app d := M.map (S.id d ⊗ₘₚ f)
  naturality g := by
    rw [rear_map, rear_map, ← M.map_comp, ← M.map_comp, ← S.tens_comp, ← S.tens_comp]
    simp

def rearIso (e : x ≅ₚ y) : (rear M x).NatIso (rear M y) where
  app d := M.mapIso ((AddSeed.Iso.refl d).tens e)
  naturality := (rearMap M e.hom).naturality

def frontMap (f : x ⟶ₚ y) : (front M x).NatTrans (front M y) where
  app d := M.map (f ⊗ₘₚ S.id d)
  naturality g := by
    rw [front_map, front_map, ← M.map_comp, ← M.map_comp, ← S.tens_comp, ← S.tens_comp]
    simp

def frontIso (e : x ≅ₚ y) : (front M x).NatIso (front M y) where
  app d := M.mapIso (e.tens (.refl d))
  naturality := (frontMap M e.hom).naturality

def rearBraid (x : S.Obj) : (rear M x).NatIso (front M x) where
  app d := M.mapIso (S.braid d x)
  naturality f := by
    simp only [rear_map, front_map, Model.mapIso_hom]
    rw [← M.map_comp, ← M.map_comp, S.braid_nat]

def rearUnit : (rear M S.unit).NatIso M where
  app d := M.mapIso (S.unitRight d)
  naturality f := by
    simp only [rear_map, Model.mapIso_hom]
    rw [← M.map_comp, ← M.map_comp, S.unitRight_nat]

def rearAssoc (x y : S.Obj) : (rear (rear M y) x).NatIso (rear M (x ⊗ₚ y)) where
  app d := M.mapIso (S.associator d x y)
  naturality f := by
    simp only [rear_map, Model.mapIso_hom]
    rw [← M.map_comp, ← M.map_comp, S.assoc_nat, S.id_tens_id]

def frontAssoc (x y : S.Obj) : (front M (x ⊗ₚ y)).NatIso (front (front M x) y) where
  app d := M.mapIso (S.associator x y d)
  naturality f := by
    simp only [front_map, Model.mapIso_hom]
    rw [← M.map_comp, ← M.map_comp, ← S.assoc_nat, S.id_tens_id]

def frontRear (x y : S.Obj) : (front (rear M y) x).NatIso (rear (front M x) y) where
  app d := M.mapIso (S.associator x d y)
  naturality f := by
    simp only [rear_map, front_map, Model.mapIso_hom]
    rw [← M.map_comp, ← M.map_comp, S.assoc_nat]

end OAI.NumberTheory.BSD.Transfer

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

open Stage.Obj

variable {S : AddSeed} [S.Tensor] {d d' x y : S.Obj} {C : Stage} (M : S.Model C)

namespace Syn

def cyl (A : Syn d) (x : S.Obj) : Syn (d ⊗ₚ x) where
  eval M := A.eval (rear M x)
  rel l := A.rel (l.rear x)

theorem eval_cyl (A : Syn d) (x : S.Obj) : (A.cyl x).eval M = A.eval (rear M x) := rfl

theorem cyl_mono {A B : Syn d} (h : A ≤ B) (x : S.Obj) : A.cyl x ≤ B.cyl x := by
  intro C M
  exact h _

variable (A B : Syn d)

@[simp] theorem cyl_bot (x : S.Obj) : (⊥ : Syn d).cyl x = ⊥ := rfl
@[simp] theorem cyl_top (x : S.Obj) : (⊤ : Syn d).cyl x = ⊤ := rfl
@[simp] theorem cyl_inf (x : S.Obj) : (A ⊓ B).cyl x = A.cyl x ⊓ B.cyl x := rfl
@[simp] theorem cyl_sup (x : S.Obj) : (A ⊔ B).cyl x = A.cyl x ⊔ B.cyl x := rfl

theorem cyl_map (f : d ⟶ₚ d') (x : S.Obj) :
    (A.map f).cyl x = (A.cyl x).map (f ⊗ₘₚ S.id x) := rfl

theorem cyl_comap (f : d' ⟶ₚ d) (x : S.Obj) :
    (A.comap f).cyl x = (A.cyl x).comap (f ⊗ₘₚ S.id x) := rfl

theorem cyl_move (e : d ≅ₚ d') (x : S.Obj) :
    (move e A).cyl x = move (e.tens (.refl x)) (A.cyl x) := rfl

variable [S.Sized]

theorem cyl_respects (f : x ⟶ₚ y) :
    (A.cyl x).map (S.id d ⊗ₘₚ f) ≤ A.cyl y := by
  intro C M
  exact A.natural (rearMap M f)

theorem cyl_iso (e : x ≅ₚ y) :
    move ((Iso.refl d).tens e) (A.cyl x) = A.cyl y :=
  ext fun M => A.naturalIso (rearIso M e)

theorem cyl_unit : move (S.unitRight d) (A.cyl S.unit) = A :=
  ext fun M => A.naturalIso (rearUnit M)

theorem cyl_assoc (x y : S.Obj) :
    move (S.associator d x y) ((A.cyl x).cyl y) = A.cyl (x ⊗ₚ y) :=
  ext fun M => A.naturalIso (rearAssoc M x y)

/-- The collection of cylinders gives a boundary in the model after
including the spectator on the left. -/
@[implicit_reducible] def boundary : Boundary (front M d) where
  cut x := (A.cyl x).eval M
  respects f := A.cyl_respects f M

theorem boundary_cut (x : S.Obj) :
    (A.boundary M).cut x = (A.cyl x).eval M := rfl

theorem honest {D : Stage} (F : Stage.AddFun C D) [F.Exact] (x : S.Obj)
    (t : let L := (rear M x).post F; L.NatTrans L) :
    (t.app d).map (F.cut ((A.cyl x).eval M)) ≤ F.cut ((A.cyl x).eval M) := by
  simpa only [eval_post, eval_cyl] using A.natural t

end Syn

namespace RelSyn

variable {e e' : S.Obj}

def cyl (R : RelSyn d e) (x : S.Obj) : RelSyn (d ⊗ₚ x) (e ⊗ₚ x) where
  eval M := R.eval (rear M x)
  rel l := R.rel (l.rear x)

theorem eval_cyl (R : RelSyn d e) (x : S.Obj) : (R.cyl x).eval M = R.eval (rear M x) := rfl

theorem cyl_mono {R T : RelSyn d e} (h : R ≤ T) (x : S.Obj) : R.cyl x ≤ T.cyl x := by
  intro C M
  exact h _

variable (R : RelSyn d e)

theorem cyl_move (a : d ≅ₚ d') (b : e ≅ₚ e') (x : S.Obj) :
    (move a b R).cyl x = move (a.tens (.refl x)) (b.tens (.refl x)) (R.cyl x) := rfl

theorem cyl_prod (A : Syn d) (B : Syn e) (x : S.Obj) :
    (A.prod B).cyl x = (A.cyl x).prod (B.cyl x) := rfl

omit [S.Tensor] in
theorem move_prod (A : Syn d) (B : Syn e) (a : d ≅ₚ d') (b : e ≅ₚ e') :
    move a b (A.prod B) = (Syn.move a A).prod (Syn.move b B) :=
  ext fun M => Cut.prodMap_map_prod (M.map a.hom) (M.map b.hom) (A.eval M) (B.eval M)

omit [S.Tensor] in
theorem prod_mono {A A' : Syn d} {B B' : Syn e} (h : A ≤ A') (k : B ≤ B') :
    A.prod B ≤ A'.prod B' := by
  intro C M
  exact Cut.prod_le_prod.mpr ⟨h M,k M⟩

omit [S.Tensor] in
theorem eval_post {D : Stage} (F : Stage.AddFun C D) [F.Exact] :
    R.eval (M.post F) = ((F.root _).prod (F.root _)).cut (R.eval M) := by
  let l : F.transport.ModelLink (fun _ => M) (M.post F) :=
    { atObj := fun X => F.transport.root trivial
      rel_map := fun f => F.transport.root_rel_map _ _ _ }
  have h : ((F.root (M.obj d)).prod (F.root (M.obj e))).transport =
      (l.atObj d).prod (l.atObj e) := by
    apply Transport.Link.eq_prod
    · exact (F.root _).rel_fst (F.root _)
    · exact (F.root _).rel_snd (F.root _)
  rw [← (R.relSmall l).eq, ← h]
  rfl

variable [S.Sized]

theorem cyl_assoc (x y : S.Obj) :
    move (S.associator d x y) (S.associator e x y) ((R.cyl x).cyl y) =
      R.cyl (x ⊗ₚ y) :=
  ext fun M => R.naturalIso (rearAssoc M x y)

theorem splitInvariant {p q z : S.Obj} (ex : x ≅ₚ p ⊗ₚ z) (ey : y ≅ₚ q ⊗ₚ z)
    {R : RelSyn (d ⊗ₚ x) (d ⊗ₚ y)} {T : RelSyn (d ⊗ₚ p) (d ⊗ₚ q)}
    (hR : move (reassoc d ex) (reassoc d ey) R = T.cyl z) :
    SplitInvariant ex ey (R.eval M) := by
  intro D F _ t g h _ _ hg hh
  dsimp only
  let N := M.post F
  let e := N.mapIso (reassoc d ex)
  let f := N.mapIso (reassoc d ey)
  have w : (e.prod f).hom ∘ₒ g.prodMap h =
      (t.app (d ⊗ₚ p)).prodMap (t.app (d ⊗ₚ q)) ∘ₒ (e.prod f).hom :=
    congrArg₂ Hom.prodMap hg hh
  have r : (e.prod f).hom.map (R.eval N) = T.eval ((rear M z).post F) :=
    congrArg (·.eval N) hR
  rw [← eval_post]
  apply (e.prod f).cut.le_iff_le.mp
  rw [Obj.Iso.cut_eq_map, Obj.Iso.cut_eq_map, ← Hom.comp_map, w, Hom.comp_map, r]
  exact T.natural t

end RelSyn
end OAI.NumberTheory.ShaFiniteness.AddSeed
