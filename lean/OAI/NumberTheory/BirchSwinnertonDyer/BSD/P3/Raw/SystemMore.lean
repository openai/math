module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.System

/-!
Additional functoriality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {n m k : Node}
variable {C : Type*} [Category* C] [Abelian C]
  {live : Set ℝ}
  {P P' : Venue live C n} {Q : Venue live C m} {R : Venue live C k}

lemma Venue.Flow.ext {p q : P.Flow Q} (h : ∀ a M, p.push a M = q.push a M) : p = q := by
  cases p
  cases q
  congr
  exact funext fun a => funext (h a)

namespace Transport

variable (X : Transport n)

abbrev flow (p : P.Flow P') : X.system P ⟶ X.system P' :=
  (Hom.id X).systemMap p

lemma projector_push (p : P.Flow P') (a) :
    X.projector P a ≫ p.push a X.A = p.push a X.A ≫ X.projector P' a :=
  p.act_push a (X.label a.val.root_mem a.val.root_mem)

@[reassoc]
lemma π_flow (p : P.Flow P') (a) :
    (X.split P a).π ≫ (X.flow p).app a = p.push a X.A ≫ (X.split P' a).π := by
  refine ((Hom.id X).π_app p a).trans ?_
  change (_ ≫ X.projector P' a) ≫ (X.split P' a).π = _
  rw [Category.assoc, IdemSplit.e_π]

@[reassoc]
lemma flow_ι (p : P.Flow P') (a) :
    (X.flow p).app a ≫ (X.split P' a).ι = (X.split P a).ι ≫ p.push a X.A := by
  rw [← cancel_epi (X.split P a).π, π_flow_assoc, IdemSplit.π_ι, IdemSplit.π_ι_assoc,
    X.projector_push]

lemma flow_comm (p : P.Flow P') (a) :
    (X.split P a).retract.Comm (X.split P' a).retract
      ((X.flow p).app a) (p.push a X.A) :=
  ⟨(X.flow_ι p a).symm, (X.π_flow p a).symm⟩

lemma flow_refl : X.flow (.refl P) = 𝟙 (X.system P) := by
  ext; apply Hom.id_app

lemma flow_trans {P'' : Venue live C n} (p : P.Flow P') (q : P'.Flow P'') :
    X.flow (p.trans q) = X.flow p ≫ X.flow q := by
  ext a
  rw [← cancel_epi (X.split P a).π, NatTrans.comp_app, π_flow_assoc, π_flow, π_flow,
    Venue.Flow.trans_push, Category.assoc]

namespace Hom

variable {X} {Y : Transport m} {Z : Transport k}

lemma trans_systemMap (f : Hom X Y) (g : Hom Y Z) (p : P.Flow Q) (q : Q.Flow R) :
    (f.trans g).systemMap (p.trans q) =
      f.systemMap p ≫ (narrow p.le).map (g.systemMap q) := by
  ext; apply trans_app

lemma systemMap_ext (f g : Hom X Y) (p : P.Flow Q)
    (h : ∀ (F : Finset ℝ) (i), i ∈ F → ∀ x, f.coeff F i x = g.coeff F i x) :
    f.systemMap p = g.systemMap p := by
  ext a; exact f.app_ext p g a fun x _ => h _ _ a.val.root_mem x

lemma flow_systemMap (f : Hom X Y) (p : P.Flow P') (q : P'.Flow Q) :
    X.flow p ≫ f.systemMap q = f.systemMap (p.trans q) :=
  ((id X).trans_systemMap f p q).symm.trans (systemMap_ext _ _ _ fun _ _ hi x => f.left hi x)

lemma systemMap_flow (f : Hom X Y) {Q' : Venue live C m}
    (p : P.Flow Q) (q : Q.Flow Q') :
    f.systemMap p ≫ (narrow p.le).map (Y.flow q) = f.systemMap (p.trans q) :=
  (f.trans_systemMap (id Y) p q).symm.trans (systemMap_ext _ _ _ fun _ _ hi x => f.right hi x)

end Hom
end Transport

lemma Route.systemMap_trans {X : Station n} {Y : Station m} {Z : Station k}
    (r : Route X Y) (s : Route Y Z) (p : P.Flow Q) (q : Q.Flow R) :
    (r.trans s).transport.systemMap (p.trans q) =
      r.transport.systemMap p ≫ (narrow p.le).map (s.transport.systemMap q) := by
  ext; apply Route.trans_app

namespace Seat

variable {H Q : Type} [Group H] [TopologicalSpace H] [Group Q] [TopologicalSpace Q]
  {ι : H →ₜ* Q} {T : Type} [Group T] [TopologicalSpace T]
  (s : Seat n ι) (r : Dial ι T)

/-- `Seat.systems` but along a specified self-flow, known to be identity. -/
abbrev systemsAlong (p : P.Flow P) (e : p = .refl P) :
    FRep T ⥤ n.Site live ⥤ C where
  obj M := (s.station r M).transport.system P
  map f := (s.coeff r f).transport.systemMap p
  map_id M := by rw [e]; exact (s.systems r P).map_id M
  map_comp f g := by rw [e]; exact (s.systems r P).map_comp f g

lemma systemsAlong_eq (p : P.Flow P) (e : p = .refl P) :
    s.systemsAlong r p e = s.systems r P := by cases e; rfl

lemma additive_systemsAlong (p : P.Flow P) (e : p = .refl P) :
    (s.systemsAlong r p e).Additive := by rw [systemsAlong_eq]; infer_instance

lemma isSES_systemsAlong (p : P.Flow P) (e : p = .refl P)
    {L M N : FRep T} (f : L ⟶ M) (g : M ⟶ N)
    (h : ∀ a, IsSES ((P.V a).map ((FRep.forgetAb T).map f))
      ((P.V a).map ((FRep.forgetAb T).map g))) :
    IsSES ((s.systemsAlong r p e).map f) ((s.systemsAlong r p e).map g) := by
  rw [systemsAlong_eq]
  exact .of_app fun a => (s.coeff_comm r P a f).isSES (s.coeff_comm r P a g) (h a)

end Seat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
