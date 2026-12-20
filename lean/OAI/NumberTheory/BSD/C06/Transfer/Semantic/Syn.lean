module

public import OAI.NumberTheory.BSD.Cat.Mat.Biproduct
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut
public import OAI.NumberTheory.BSD.Cat.Gen.Core
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.XferAttr
import OAI.NumberTheory.BSD.Cat.Xfer
import OAI.NumberTheory.BSD.Cat.Ultra.Compose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport

open AddSeed

variable {S : AddSeed} {ι : Type*} {C : ι → Stage} {D : Stage}

@[ext]
structure ModelLink (P : Transport C D) (M : ∀ i, S.Model (C i)) (N : S.Model D) where
  atObj (X : S.Obj) : P.Link (fun i => (M i).obj X) (N.obj X)
  rel_map {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (atObj X).relHom (atObj Y) (fun i => (M i).map f) (N.map f)

attribute [xfer] ModelLink.atObj ModelLink.rel_map


variable {P : Transport C D} {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N)

namespace ModelLink

@[xfer]
def pre {T : AddSeed} (F : T.AddFun S) :
    P.ModelLink (fun i => (M i).pre F) (N.pre F) where
  atObj X := l.atObj (F.obj X)
  rel_map f := l.rel_map (F.map f)

@[xfer]
theorem rel_mapIso {X Y : S.Obj} (e : X ≅ₚ Y) :
    (l.atObj X).relIso (l.atObj Y) (fun i => (M i).mapIso e) (N.mapIso e) :=
  l.rel_map e.hom

@[xfer]
theorem rel_prodIso (X Y : S.Obj) :
    (l.atObj _).relIso ((l.atObj X).prod (l.atObj Y))
      (fun i => (M i).prodIso X Y) (N.prodIso X Y) := by
  simp only [Link.relIso, Model.prodIso_hom]
  xfer

end ModelLink


variable (P M) (h : ∀ X, P.adm (fun i => (M i).obj X))

@[implicit_reducible]
def model : S.Model D where
  obj X := P.obj (h X)
  map f := P.map _ _ fun i => (M i).map f
  map_id X := by simp only [Model.map_id]; exact P.map_id _
  map_comp g f := by simp only [Model.map_comp]; exact P.map_comp _ _ _ _ _
  map_add f g := by
    simpa only [Pi.add_def, Model.map_add] using
      P.map_add _ _ (fun i => (M i).map f) (fun i => (M i).map g)

def modelRoot : P.ModelLink M (P.model M h) where
  atObj X := P.root (h X)
  rel_map _ := P.root_rel_map _ _ _

end OAI.NumberTheory.ShaFiniteness.Stage.Transport

namespace OAI.NumberTheory.ShaFiniteness.AddSeed

open Stage Stage.Obj

/-- Syn: an operation producing a cut on the value at X of any model,
compatible with exact transport. Printed as `Syn (S := S) X` or
`Syn X`. -/
structure Syn {S : AddSeed} (X : S.Obj) where
  eval {D : Stage} (M : S.Model D) : (M.obj X).Cut
  rel {ι : Type 1} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
    {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N) :
    (l.atObj X).relCut (fun i => eval (M i)) (eval N)

/-- Syn for binary relations. -/
structure RelSyn {S : AddSeed} (X Y : S.Obj) where
  eval {D : Stage} (M : S.Model D) : (M.obj X ×ₒ M.obj Y).Cut
  rel {ι : Type 1} {C : ι → Stage} {D : Stage} {P : Transport C D} [P.Exact]
    {M : ∀ i, S.Model (C i)} {N : S.Model D} (l : P.ModelLink M N) :
    ((l.atObj X).prod (l.atObj Y)).relCut (fun i => eval (M i)) (eval N)

attribute [xfer] Syn.rel RelSyn.rel

variable {S : AddSeed} {X Y Z W : S.Obj} {D : Stage} (M : S.Model D)

namespace Syn

@[ext (iff := false)]
theorem ext {A B : Syn X} (h : ∀ {D : Stage} (M : S.Model D), A.eval M = B.eval M) : A = B := by
  cases A; cases B
  congr
  funext D M
  exact h M

instance : Lattice (Syn X) where
  le A B := ∀ ⦃D : Stage⦄ (M : S.Model D), A.eval M ≤ B.eval M
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ M := (h M).trans (k M)
  le_antisymm _ _ h k := ext fun M => (h M).antisymm (k M)
  sup A B := { eval M := A.eval M ⊔ B.eval M, rel _ := by xfer }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h k _ M := sup_le (h M) (k M)
  inf A B := { eval M := A.eval M ⊓ B.eval M, rel _ := by xfer }
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h k _ M := le_inf (h M) (k M)

instance : BoundedOrder (Syn X) where
  bot := { eval _ := ⊥, rel _ := by xfer }
  top := { eval _ := ⊤, rel _ := by xfer }
  bot_le _ _ _ := bot_le
  le_top _ _ _ := le_top


@[simp] theorem eval_bot : (⊥ : Syn X).eval M = ⊥ := rfl
@[simp] theorem eval_top : (⊤ : Syn X).eval M = ⊤ := rfl
@[simp] theorem eval_inf (A B : Syn X) : (A ⊓ B).eval M = A.eval M ⊓ B.eval M := rfl
@[simp] theorem eval_sup (A B : Syn X) : (A ⊔ B).eval M = A.eval M ⊔ B.eval M := rfl

theorem le_def {A B : Syn X} : A ≤ B ↔ ∀ ⦃D : Stage⦄ (M : S.Model D), A.eval M ≤ B.eval M := .rfl

theorem monotone_eval : Monotone (fun A : Syn X => A.eval M) := fun _ _ h => h M


def map (A : Syn X) (f : X ⟶ₚ Y) : Syn Y where
  eval M := (M.map f).map (A.eval M)
  rel _ := by xfer

def comap (A : Syn Y) (f : X ⟶ₚ Y) : Syn X where
  eval M := (M.map f).comap (A.eval M)
  rel _ := by xfer

@[simp] theorem eval_map (A : Syn X) (f : X ⟶ₚ Y) :
    (A.map f).eval M = (M.map f).map (A.eval M) := rfl

@[simp] theorem eval_comap (A : Syn Y) (f : X ⟶ₚ Y) :
    (A.comap f).eval M = (M.map f).comap (A.eval M) := rfl


theorem map_mono (f : X ⟶ₚ Y) : Monotone (fun A => map A f) := by
  intro A B h _ M
  exact (M.map f).map_mono (h M)

def prod (A : Syn X) (B : Syn Y) : RelSyn X Y where
  eval M := (A.eval M).prod (B.eval M)
  rel _ := by xfer

@[simp] theorem eval_prod (A : Syn X) (B : Syn Y) :
    (A.prod B).eval M = (A.eval M).prod (B.eval M) := rfl

end Syn

namespace Model

@[simp] theorem mapIso_refl (X : S.Obj) : M.mapIso (.refl X) = .refl _ := by
  ext; simp

@[simp] theorem mapIso_symm (e : X ≅ₚ Y) : M.mapIso e.symm = (M.mapIso e).symm := by
  ext; simp

@[simp] theorem mapIso_trans (e : X ≅ₚ Y) (d : Y ≅ₚ Z) :
    M.mapIso (e.trans d) = (M.mapIso e).trans (M.mapIso d) := by
  ext; simp

end Model

namespace Syn

def move (e : X ≅ₚ Y) : Syn X ≃o Syn Y where
  toFun A := A.map e.hom
  invFun A := A.map e.inv
  left_inv A := ext fun M => by
    rw [eval_map, eval_map, ← Hom.comp_map, ← Model.map_comp, e.inv_hom, Model.map_id, Hom.id_map]
  right_inv A := ext fun M => by
    rw [eval_map, eval_map, ← Hom.comp_map, ← Model.map_comp, e.hom_inv, Model.map_id, Hom.id_map]
  map_rel_iff' := ⟨fun h _ M => (M.mapIso e).cut.le_iff_le.mp (h M), fun h => map_mono _ h⟩

@[simp] theorem eval_move (e : X ≅ₚ Y) (A : Syn X) :
    (move e A).eval M = (M.mapIso e).cut (A.eval M) := rfl

@[simp] theorem move_symm (e : X ≅ₚ Y) : (move e).symm = move e.symm := rfl

@[simp] theorem move_symm_move (e : X ≅ₚ Y) (A : Syn X) : move e.symm (move e A) = A :=
  (move e).symm_apply_apply A

@[simp] theorem move_move_symm (e : X ≅ₚ Y) (A : Syn Y) : move e (move e.symm A) = A :=
  (move e).apply_symm_apply A

@[simp] theorem move_trans (e : X ≅ₚ Y) (d : Y ≅ₚ Z) (A : Syn X) :
    move (e.trans d) A = move d (move e A) :=
  ext fun M => by simp

@[simp] theorem move_refl (A : Syn X) : move (.refl X) A = A :=
  ext fun M => by simp

end Syn

namespace RelSyn

@[ext (iff := false)]
theorem ext {A B : RelSyn X Y} (h : ∀ {D : Stage} (M : S.Model D), A.eval M = B.eval M) : A = B := by
  cases A; cases B
  congr
  funext D M
  exact h M

instance : Lattice (RelSyn X Y) where
  le A B := ∀ ⦃D : Stage⦄ (M : S.Model D), A.eval M ≤ B.eval M
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ M := (h M).trans (k M)
  le_antisymm _ _ h k := ext fun M => (h M).antisymm (k M)
  sup A B := { eval M := A.eval M ⊔ B.eval M, rel _ := by xfer }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h k _ M := sup_le (h M) (k M)
  inf A B := { eval M := A.eval M ⊓ B.eval M, rel _ := by xfer }
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ h k _ M := le_inf (h M) (k M)

instance : BoundedOrder (RelSyn X Y) where
  bot := { eval _ := ⊥, rel _ := by xfer }
  top := { eval _ := ⊤, rel _ := by xfer }
  bot_le _ _ _ := bot_le
  le_top _ _ _ := le_top

@[simp] theorem eval_bot : (⊥ : RelSyn X Y).eval M = ⊥ := rfl
@[simp] theorem eval_top : (⊤ : RelSyn X Y).eval M = ⊤ := rfl
@[simp] theorem eval_inf (A B : RelSyn X Y) : (A ⊓ B).eval M = A.eval M ⊓ B.eval M := rfl
@[simp] theorem eval_sup (A B : RelSyn X Y) : (A ⊔ B).eval M = A.eval M ⊔ B.eval M := rfl

theorem le_def {A B : RelSyn X Y} : A ≤ B ↔ ∀ ⦃D : Stage⦄ (M : S.Model D), A.eval M ≤ B.eval M := .rfl

theorem monotone_eval : Monotone (fun A : RelSyn X Y => A.eval M) := fun _ _ h => h M

def mapIso (e : X ≅ₚ Z) (d : Y ≅ₚ W) (R : RelSyn X Y) : RelSyn Z W where
  eval M := ((M.mapIso e).prod (M.mapIso d)).cut (R.eval M)
  rel _ := by simp only [Obj.Iso.cut_eq_map, Obj.Iso.prod_hom]; xfer

theorem eval_mapIso (e : X ≅ₚ Z) (d : Y ≅ₚ W) (R : RelSyn X Y) :
    (mapIso e d R).eval M = ((M.mapIso e).prod (M.mapIso d)).cut (R.eval M) := rfl

def move (e : X ≅ₚ Z) (d : Y ≅ₚ W) : RelSyn X Y ≃o RelSyn Z W where
  toFun := mapIso e d
  invFun := mapIso e.symm d.symm
  left_inv _ := ext fun M => by simp [eval_mapIso, ← Obj.Iso.prod_symm]
  right_inv _ := ext fun M => by simp [eval_mapIso, ← Obj.Iso.prod_symm]
  map_rel_iff' := ⟨
    fun h _ M => ((M.mapIso e).prod (M.mapIso d)).cut.le_iff_le.mp (h M),
    fun h _ M => ((M.mapIso e).prod (M.mapIso d)).cut.monotone (h M)⟩

@[simp] theorem eval_move (e : X ≅ₚ Z) (d : Y ≅ₚ W) (R : RelSyn X Y) :
    (move e d R).eval M = ((M.mapIso e).prod (M.mapIso d)).cut (R.eval M) := rfl

@[simp] theorem move_symm (e : X ≅ₚ Z) (d : Y ≅ₚ W) :
    (move e d).symm = move e.symm d.symm := rfl

@[simp] theorem move_symm_move (e : X ≅ₚ Z) (d : Y ≅ₚ W) (R : RelSyn X Y) :
    move e.symm d.symm (move e d R) = R :=
  (move e d).symm_apply_apply R

@[simp] theorem move_move_symm (e : X ≅ₚ Z) (d : Y ≅ₚ W) (R : RelSyn Z W) :
    move e d (move e.symm d.symm R) = R :=
  (move e d).apply_symm_apply R

@[simp] theorem move_trans {Z' W' : S.Obj} (e : X ≅ₚ Z) (d : Y ≅ₚ W)
    (e' : Z ≅ₚ Z') (d' : W ≅ₚ W') (R : RelSyn X Y) :
    move (e.trans e') (d.trans d') R = move e' d' (move e d R) :=
  ext fun M => by simp [← Obj.Iso.prod_trans]

@[simp] theorem move_refl (R : RelSyn X Y) : move (.refl X) (.refl Y) R = R :=
  ext fun M => by simp

def toSyn (R : RelSyn X Y) : Syn (S.prod X Y) where
  eval M := (M.prodIso X Y).symm.cut (R.eval M)
  rel _ := by simp only [Obj.Iso.cut_eq_map]; xfer

def ofSyn (A : Syn (S.prod X Y)) : RelSyn X Y where
  eval M := (M.prodIso X Y).cut (A.eval M)
  rel _ := by simp only [Obj.Iso.cut_eq_map]; xfer

@[simp] theorem eval_toSyn (R : RelSyn X Y) :
    R.toSyn.eval M = (M.prodIso X Y).symm.cut (R.eval M) := rfl

@[simp] theorem eval_ofSyn (A : Syn (S.prod X Y)) :
    (ofSyn A).eval M = (M.prodIso X Y).cut (A.eval M) := rfl

@[simp] theorem ofSyn_toSyn (R : RelSyn X Y) : ofSyn R.toSyn = R :=
  ext fun M => by simp

@[simp] theorem toSyn_ofSyn (A : Syn (S.prod X Y)) : (ofSyn A).toSyn = A :=
  Syn.ext fun M => by simp

end RelSyn

/-! ## Small transports

The universe bound in `Syn` accommodates rank ultraproducts indexed
by the wiring coordinates, essentially of size Type 1. Here we reindex
to accommodate Type 0 transports (finite sums, ordinary exact functors). -/

section

variable {ι : Type} {C : ι → Stage} {P : Transport C D} [P.Exact]
  {M : ∀ i, S.Model (C i)} {N : S.Model D}

@[xfer]
theorem Syn.relSmall (A : Syn X) (l : P.ModelLink M N) :
    (l.atObj X).relCut (fun i => A.eval (M i)) (A.eval N) := by
  let C' (i : ULift.{1} ι) := C i.down
  let P' : Transport C' D := P.pre ULift.up (fun _ => .id _)
  let l' : P'.ModelLink (fun i => M i.down) N :=
    { atObj := fun X => ⟨(l.atObj X).adm, (l.atObj X).iso⟩
      rel_map := fun f => l.rel_map f }
  exact A.rel l'

@[xfer]
theorem RelSyn.relSmall (R : RelSyn X Y) (l : P.ModelLink M N) :
    ((l.atObj X).prod (l.atObj Y)).relCut (fun i => R.eval (M i)) (R.eval N) := by
  rw [← R.ofSyn_toSyn]
  simp only [eval_ofSyn, Obj.Iso.cut_eq_map]
  xfer

end

theorem Syn.relExtension (A : Syn X) {C : Stage} {M : S.Model C} {N : S.Model D}
    (E : M.Extension N) [E.F.Exact] :
    (E.link X).relCut (A.eval M) (A.eval N) :=
  let l : E.F.transport.ModelLink (fun _ => M) N :=
    { atObj := fun X => (E.link X).transport
      rel_map := fun f => E.rel f }
  A.relSmall l

theorem Syn.eval_post (A : Syn X) {C : Stage} (M : S.Model C) (F : Stage.AddFun C D) [F.Exact] :
    A.eval (M.post F) = F.cut (A.eval M) := by
  let l : F.transport.ModelLink (fun _ => M) (M.post F) :=
    { atObj := fun X => F.transport.root trivial
      rel_map := fun f => F.transport.root_rel_map _ _ _ }
  exact (A.relSmall l).unique (F.transport.root_rel_cut _ _)

end OAI.NumberTheory.ShaFiniteness.AddSeed
