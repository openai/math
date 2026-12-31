module

public import OAI.NumberTheory.Langlands.ALab.Plan.Wire
public import OAI.NumberTheory.Langlands.LabelUltra
public import Mathlib.Algebra.Group.ULift
import OAI.NumberTheory.Langlands.UltraBasic

/-!
# Sampling dual wires in ultraproducts

A `Cable` presents all wires required to pass from micro to macro
in a fixed context (such as a word label in P7). Products are
strict at both ends. For transferring arbitrary morphisms via
graphs, we need a shared additive signature; this is the category
of batches with additive wire maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section
variable {K : LabelKit} {A B : ALab K}

namespace ALab.Plan.Wire

theorem exact_add {P : Plan K} (a : P.Wire A) (b : P.Wire B) (f g : Hom A B) :
    a.exact b (f + g) = a.exact b f + a.exact b g :=
  (a.dual b).map_add (.exact P.N f) (.exact P.N g)

end ALab.Plan.Wire
end

variable {I : Type} {F : LabelFamily I}

namespace Replica

open ALab
variable (R S T : Replica F)

theorem exists_limitHom (f : ∀ i, Hom (R.seq i) (S.seq i)) :
    ∃ φ : Hom R.obj S.obj, ∀ x, φ (R.cls x) = S.cls (fun i => f i (x i)) := by
  let g := Lab.Map.ultra R.obj.lab S.obj.lab (fun i => (f i).toMap)
  let g' : R.carrier → S.carrier := g
  have h (x) : g' (R.cls x) = S.cls (fun i => f i (x i)) :=
    Lab.Map.ultra_cls R.obj.lab S.obj.lab _ x
  have hadd : ∀ a b, g' (a + b) = g' a + g' b := by
    intro a b
    obtain ⟨x, rfl⟩ := R.surjective_cls a
    obtain ⟨y, rfl⟩ := R.surjective_cls b
    rw [← cls_add, h, h, h, ← cls_add]
    exact congrArg S.cls (funext fun i => map_add (f i) _ _)
  exact ⟨⟨AddMonoidHom.mk' g' hadd, g.isMap⟩, h⟩

def limitHom (f : ∀ i, Hom (R.seq i) (S.seq i)) : Hom R.obj S.obj :=
  (R.exists_limitHom S f).choose

theorem limitHom_cls (f : ∀ i, Hom (R.seq i) (S.seq i)) (x) :
    R.limitHom S f (R.cls x) = S.cls (fun i => f i (x i)) :=
  (R.exists_limitHom S f).choose_spec x

theorem limitHom_eq (f : ∀ i, Hom (R.seq i) (S.seq i)) (φ : Hom R.obj S.obj)
    (h : ∀ x, φ (R.cls x) = S.cls (fun i => f i (x i))) :
    R.limitHom S f = φ := by
  refine Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := R.surjective_cls x
  rw [limitHom_cls, h]

theorem limitHom_id : R.limitHom R (fun _ => .id _) = .id _ :=
  R.limitHom_eq R _ _ fun _ => rfl

theorem limitHom_add (f g : ∀ i, Hom (R.seq i) (S.seq i)) :
    R.limitHom S (fun i => f i + g i) = R.limitHom S f + R.limitHom S g := by
  refine R.limitHom_eq S _ _ fun x => ?_
  rw [Hom.add_apply, limitHom_cls, limitHom_cls, ← S.cls_add]
  rfl

theorem limitHom_comp (f : ∀ i, Hom (R.seq i) (S.seq i))
    (g : ∀ i, Hom (S.seq i) (T.seq i)) :
    R.limitHom T (fun i => (g i).comp (f i)) = (S.limitHom T g).comp (R.limitHom S f) := by
  refine R.limitHom_eq T _ _ fun x => ?_
  rw [Hom.comp_apply, limitHom_cls, limitHom_cls]
  rfl

-- For dual projections, we only need inclusions.

theorem limitHom_inl :
    R.limitHom (R.prod S) (fun i => Hom.inl (R.seq i) (S.seq i)) = Hom.inl R.obj S.obj :=
  R.limitHom_eq _ _ _ fun _ => Prod.ext rfl S.cls_zero.symm

theorem limitHom_inr :
    S.limitHom (R.prod S) (fun i => Hom.inr (R.seq i) (S.seq i)) = Hom.inr R.obj S.obj :=
  S.limitHom_eq _ _ _ fun _ => Prod.ext R.cls_zero.symm rfl

end Replica

namespace ALab

variable (F) (P : ∀ i, Plan (F.K i)) (Q : Plan F.kit)

/-- Cable of wires, with the labels forming a replica. -/
structure Cable where
  rep : Replica F
  src : ∀ i, (P i).Wire (rep.seq i)
  tgt : Q.Wire rep.obj

namespace Cable

@[instance_reducible] def unit : Cable F P Q where
  rep := .unit F
  src i := (P i).wire 0
  tgt := Q.wire 0

variable {F P Q} (X Y : Cable F P Q)

@[instance_reducible] def prod : Cable F P Q where
  rep := X.rep.prod Y.rep
  src i := (X.src i).prod (Y.src i)
  tgt := X.tgt.prod Y.tgt

/-! ## Common additive signature

This is only needed internally for predicate transfer. -/

variable (F P Q) in
@[instance_reducible] def cat : Ac.{1} where
  Carrier := Cable F P Q
  Hom X Y := ULift.{1} (∀ i, Hom (Y.rep.seq i) (X.rep.seq i))
  id _ := ⟨fun _ => .id _⟩
  seq f g := ⟨fun i => (f.down i).comp (g.down i)⟩
  id_seq _ := rfl
  seq_id _ := rfl
  seq_assoc _ _ _ := rfl
  add_seq _ _ _ := rfl
  seq_add f _ _ := ULift.ext _ _ (funext fun i => Hom.ext fun _ => map_add (f.down i) _ _)
  zero := unit F P Q
  id_zero := ULift.ext _ _ (funext fun _ => Hom.ext fun _ => rfl)
  plus := prod
  fst {X Y} := ⟨fun i => Hom.inl (X.rep.seq i) (Y.rep.seq i)⟩
  snd {X Y} := ⟨fun i => Hom.inr (X.rep.seq i) (Y.rep.seq i)⟩
  inl {X Y} := ⟨fun i => Hom.fst (X.rep.seq i) (Y.rep.seq i)⟩
  inr {X Y} := ⟨fun i => Hom.snd (X.rep.seq i) (Y.rep.seq i)⟩
  inl_fst _ _ := rfl
  inl_snd _ _ := rfl
  inr_fst _ _ := rfl
  inr_snd _ _ := rfl
  total _ _ := ULift.ext _ _ (funext fun _ => Hom.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2))

@[instance_reducible] def obj : cat F P Q := X
@[instance_reducible] def val (x : cat F P Q) : Cable F P Q := x

def down {x y : cat F P Q} (f : Mor x y) (i) :
    Hom ((val y).rep.seq i) ((val x).rep.seq i) := f.1 i

variable (F P Q) in
@[instance_reducible] def first (i : I) : AF (cat F P Q) (P i).rows where
  obj x := ((val x).src i).row
  map {x y} f := ((val y).src i).exact ((val x).src i) (down f i)
  map_aid _ := Plan.Wire.exact_id _
  map_seq _ _ := Plan.Wire.exact_comp _ _ _ _ _
  map_add _ _ := Plan.Wire.exact_add _ _ _ _

variable (F P Q) in
@[instance_reducible] def last : AF (cat F P Q) Q.rows where
  obj x := (val x).tgt.row
  map {x y} f := (val y).tgt.exact (val x).tgt
    ((val y).rep.limitHom (val x).rep (down f))
  map_aid x := (congrArg ((val x).tgt.exact (val x).tgt) (val x).rep.limitHom_id).trans
    (val x).tgt.exact_id
  map_seq {x y z} f g := (congrArg ((val z).tgt.exact (val x).tgt)
    ((val z).rep.limitHom_comp (val y).rep (val x).rep (down g) (down f))).trans
      ((val z).tgt.exact_comp (val y).tgt (val x).tgt _ _)
  map_add {x y} f g := (congrArg ((val y).tgt.exact (val x).tgt)
    ((val y).rep.limitHom_add (val x).rep (down f) (down g))).trans
      ((val y).tgt.exact_add (val x).tgt _ _)

theorem first_map_fst (x y : cat F P Q) (i : I) :
    (first F P Q i).map (bip.fst (X := x) (Y := y)) =
      bip.fst (X := first F P Q i x) (Y := first F P Q i y) :=
  ((val x).src i).exact_inl ((val y).src i)

theorem first_map_snd (x y : cat F P Q) (i : I) :
    (first F P Q i).map (bip.snd (X := x) (Y := y)) =
      bip.snd (X := first F P Q i x) (Y := first F P Q i y) :=
  ((val x).src i).exact_inr ((val y).src i)

theorem last_map_fst (x y : cat F P Q) :
    (last F P Q).map (bip.fst (X := x) (Y := y)) =
      bip.fst (X := last F P Q x) (Y := last F P Q y) :=
  (congrArg ((val x).tgt.exact ((val x).tgt.prod (val y).tgt))
    ((val x).rep.limitHom_inl (val y).rep)).trans ((val x).tgt.exact_inl (val y).tgt)

theorem last_map_snd (x y : cat F P Q) :
    (last F P Q).map (bip.snd (X := x) (Y := y)) =
      bip.snd (X := last F P Q x) (Y := last F P Q y) :=
  (congrArg ((val y).tgt.exact ((val x).tgt.prod (val y).tgt))
    ((val x).rep.limitHom_inr (val y).rep)).trans ((val x).tgt.exact_inr (val y).tgt)

end Cable
end ALab
end OAI.NumberTheory.Langlands
