module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Batching prices

Assemble prices on components to a price on the sum. This uses
both batch adjunctions through the three stores `O`, `S` and `T`.
First the abstract argument, then the special case of the booth.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open P2 P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

set_option backward.isDefEq.respectTransparency false

/-- The total corresponding to an aisle of pullbacks. -/
structure Tidebag {W V : Store} (p : Aisle W V) where
  t : Aisle V W
  O : BatchAdj (Obj.change p.O) (Obj.change t.O)
  S : BatchAdj (Obj.change p.S) (Obj.change t.S)
  T : BatchAdj (Obj.change p.T) (Obj.change t.T)
  RO : O.Hom T (Obj.change W.rinse) (Obj.change V.rinse)
  RS : S.Hom T (Obj.change W.relax) (Obj.change V.relax)
  pO (x) : p.sqO.app x = RO.pull x
  pS (x) : p.sqS.app x = RS.pull x
  tO (x) : t.sqO.app x = RO.total x
  tS (x) : t.sqS.app x = RS.total x

namespace Tidebag

variable {W V : Store} {p : Aisle W V} (a : Tidebag p)
  {X : Obj V.O} {Y : Obj W.O}
  {x : Ward V X} {y : Ward W Y}

lemma hike_pull (y : Ward W Y) :
    (y.hike p).iso.hom =
      (a.RS.pull y.rep).hom ≫ (Obj.change p.T).map y.iso.hom ≫ (a.RO.pull Y).inv := by
  change (p.carry _).hom = _
  rw [p.carry_eq, a.pO, a.pS]
  rfl

lemma hike_total (x : Ward V X) :
    (x.hike a.t).iso.hom =
      (a.RS.total x.rep).hom ≫ (Obj.change a.t.T).map x.iso.hom ≫ (a.RO.total X).inv := by
  change (a.t.carry _).hom = _
  rw [a.t.carry_eq, a.tO, a.tS]
  rfl

lemma match_desc_iff (f : X ⟶ (Obj.change p.O).obj Y)
    (g : x.rep ⟶ (Obj.change p.S).obj y.rep) :
    (x.hike a.t).Match y (a.O.desc f) (a.S.desc g) ↔ x.Match (y.hike p) f g := by
  rw [Ward.match_iff, Ward.match_iff, a.hike_pull, a.hike_total]
  rw [a.RS.map_desc, a.RO.map_desc]
  conv_rhs => rw [← cancel_mono (a.RO.pull Y).hom]
  simp [BatchAdj.desc_comp, BatchAdj.total_desc]
  exact (a.T.left.homEquiv _ _).symm.injective.eq_iff

lemma match_lift_iff (f : (Obj.change p.O).obj Y ⟶ X)
    (g : (Obj.change p.S).obj y.rep ⟶ x.rep) :
    y.Match (x.hike a.t) (a.O.lift f) (a.S.lift g) ↔ (y.hike p).Match x f g := by
  rw [Ward.match_iff, Ward.match_iff, a.hike_pull, a.hike_total]
  rw [a.RS.map_lift, a.RO.map_lift]
  conv_rhs => rw [← cancel_epi (a.RS.pull y.rep).inv]
  conv_lhs => rw [← cancel_mono (a.RO.total X).hom]
  simp [BatchAdj.lift_total, BatchAdj.comp_lift]
  exact (a.T.right.homEquiv _ _).injective.eq_iff

lemma paid_desc (f : X ⟶ (Obj.change p.O).obj Y) (h : x.Paid (y.hike p) f) :
    (x.hike a.t).Paid y (a.O.desc f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, (a.match_desc_iff f g).mpr hg⟩

lemma paid_lift (f : (Obj.change p.O).obj Y ⟶ X) (h : (y.hike p).Paid x f) :
    y.Paid (x.hike a.t) (a.O.lift f) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨_, (a.match_lift_iff f g).mpr hg⟩

lemma seam_hom {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [Preadditive D] [Preadditive E]
    {F G : D ⥤ E} [F.Additive] [G.Additive] (h : F = G) (M : F ≅ G) (k : M = eqToIso h) :
    Aisle.seam h = Obj.changeIso M := by
  cases h
  cases k.symm
  exact Iso.ext (Eq.symm Obj.changeNat_id)

@[instance_reducible] def ofAdj
    {TO : V.O ⥤ W.O} {TS : V.S ⥤ W.S} {TT : V.T ⥤ W.T}
    [TO.Additive] [TS.Additive] [TT.Additive]
    (O : BatchAdj (Obj.change p.O) (Obj.change TO))
    (S : BatchAdj (Obj.change p.S) (Obj.change TS))
    (T : BatchAdj (Obj.change p.T) (Obj.change TT))
    (RO : O.Hom T (Obj.change W.rinse) (Obj.change V.rinse))
    (RS : S.Hom T (Obj.change W.relax) (Obj.change V.relax))
    (hO : ∀ x, p.sqO.app x = RO.pull x)
    (hS : ∀ x, p.sqS.app x = RS.pull x) : Tidebag p where
  t := {
    O := TO
    S := TS
    T := TT
    sqO := RO.totalIso
    sqS := RS.totalIso
    carry_eq _ := rfl }
  O := O
  S := S
  T := T
  RO := RO
  RS := RS
  pO := hO
  pS := hS
  tO _ := rfl
  tS _ := rfl

@[instance_reducible] def strict {W V : Store}
    (PO : W.O ⥤ V.O) (PS : W.S ⥤ V.S) (PT : W.T ⥤ V.T)
    [PO.Additive] [PS.Additive] [PT.Additive]
    (o : PO ⋙ V.rinse = W.rinse ⋙ PT) (s : PS ⋙ V.relax = W.relax ⋙ PT)
    {TO : V.O ⥤ W.O} {TS : V.S ⥤ W.S} {TT : V.T ⥤ W.T}
    [oAdd : TO.Additive] [TS.Additive] [tAdd : TT.Additive]
    (O' : BatchAdj PO TO) (S' : BatchAdj PS TS) (T' : BatchAdj PT TT)
    (mo : O'.Hom T' W.rinse V.rinse) (ms : S'.Hom T' W.relax V.relax)
    (ho : mo.pullIso = eqToIso o) (hs : ms.pullIso = eqToIso s) :
    Tidebag (Aisle.strict PO PS PT o s) :=
  ofAdj O'.change S'.change T'.change mo.change ms.change
    (fun x => congrArg (Iso.app · x) (seam_hom o _ ho))
    (fun x => congrArg (Iso.app · x) (seam_hom s _ hs))

end Tidebag

/-! ## The booth -/

variable {α : Type} {R : Realization} [R.World] {b : Budget α}
variable {δ : α → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
variable {I : Type} {B : α → AxBlock ℝ I} {cash : Bool}

local notation "fst" => Sigma.fst (β := δ)
local notation "B'" => B ∘ fst
local notation "L" => booth R b B cash
local notation "U" => booth R (b.comp fst) (B') cash

section
variable (R b B cash) (h : b.Batch δ)

include h in
lemma batch_loose : b.loose.Batch δ :=
  h.reindex id b.linLe_loose.le

@[instance_reducible] def tidebag (h : b.Batch δ) :
    Tidebag (haul R b B fst cash) :=
  Tidebag.strict _ _ _ _ _ (VP.adj (batch_loose b h)) (VP.adj h) (VP.adj (batch_loose b h))
    ((drain R cash).vpAdj (fun _ _ h => vein_patch R h) _)
    (VP.pullAdj h id b.linLe_loose.le (fun _ => le_rfl))
    rfl rfl
    (oAdd := inferInstanceAs (VP.total («L» := R.plot) (S := fun i => R.live (B i).s)
      (batch_loose b h)).Additive)
    (tAdd := inferInstanceAs (VP.total («L» := fund R cash) (S := fun i => patch R (B i).s)
      (batch_loose b h)).Additive)

end

namespace Ward

variable {X X' : Obj (House R (b.loose.comp (Sigma.fst (β := δ))) (fun j => B j.1))}
    {Y : Obj (House R b.loose B)}
    {x : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1) cash) X}
    {x' : Ward (booth R (b.comp (Sigma.fst (β := δ))) (fun j => B j.1) cash) X'}
    {y : Ward (booth R b B cash) Y}
    (h : b.Batch δ)

local notation "a" => tidebag R b B cash h
local notation "t₀" => Obj.change (VP.total (batch_loose b h))

@[instance_reducible] def sack (x : Ward U X) : Ward L ((t₀).obj X) :=
  x.hike (a).t

lemma Paid.desc {f : X ⟶ (Obj.change (VP.fan δ)).obj Y}
    (hf : x.Paid (y.pull fst) f) :
    (x.sack h).Paid y ((VP.adj (batch_loose b h)).change.desc f) :=
  (a).paid_desc f hf

lemma Paid.lift {f : (Obj.change (VP.fan δ)).obj Y ⟶ X}
    (hf : (y.pull fst).Paid x f) :
    y.Paid (x.sack h) ((VP.adj (batch_loose b h)).change.lift f) :=
  (a).paid_lift f hf

lemma Paid.sack {f : X ⟶ X'} (hf : x.Paid x' f) :
    (x.sack h).Paid (x'.sack h) ((t₀).map f) :=
  hf.hike (a).t

lemma PSM.sack {f : X ⟶ X'} (hf : x.PSM x' f) :
    (x.sack h).PSM (x'.sack h) ((t₀).map f) :=
  hf.hike (a).t

end Ward

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
