module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Magnify
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Focus

/-!
# Transfer through the actual era sightline
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

namespace Earning
open Probe

variable {F : Face} {σ : Type} [Fintype σ] {d : σ → ℕ} {L : Layout S}

theorem deliver {b : Aperture a.bow F d} {A : Dock a.bow F L} (z : b.Inked A 1)
    (v : a.bow.Cell F L) (t : Line ℚ d) (h : b.Sees v.y t)
    {B : LotBatch a} (l : a.br.Short (value B))
    (f : Tape a.bow.M (b.box v.y v.X t) B)
    (j : (b.snapshot A 1 t).obj (A.cell v.y v.X) ⟶ (b.journal L).obj v t)
    (e : b.ink A 1 v.y v.X t ≫ j = (b.card v t).mark) :
    (b.pupil A 1 v t).Seen (Brine.report (value B))
      (j ≫ a.br.mint.up.map (mealMap a.U (a.raw.lamp a.recd) f)) f.fire := by
  obtain ⟨p, hp, eq⟩ := z.opens.under v t h
  have mid : (b.faceSpot A 1 v t).Seen (Brine.report (b.raw v t)) j
      (fun i => (b.key v t i).hom) :=
    ⟨p, hp, eq.trans ((Category.comp_id _).trans e.symm)⟩
  have send := (z.pupil_under v t h).seq mid
  erw [Category.id_comp] at send
  apply (send.seq (Brine.seen_report (z.opens.short v.X h) l f.fire)).congr
  exact .of_forall fun i => by rw [IsoA.inv_hom, Mor.aid_seq]

variable [RoofLaw]
variable {s : Lab.Stencil σ F} {c : Cup a.port a.recd F s d} {g : c.Good L}

variable {l : Cup.Good.Bearing a.port a.recd F L .direct}
  (z : g.Focus l) (t : Line ℚ d)

local notation "D" => a.dock F L
local notation "now" => c.aperture.snapshot (D) 1 t
local notation "then'" => Stand.see (a.years L) a.U F a.recd a.br.mint (g.tick t)

@[instance_reducible] def first :
    now ≅ Light.trace (g.lamp .direct a.br.mint) t :=
  NatIso.ofComponents
    (fun X => isoV (isoV z.iso X) (corner d t.level))
    (by
      intro X Y f
      have h := atV_nat z.iso.hom f
      have e := congrArg (atV · (corner d t.level)) h
      rw [atV_comp, atV_comp] at e
      exact e)

abbrev past : now ≅ then' :=
  first z t ≪≫ g.peg .direct a.br.mint t

variable (v : a.bow.Cell F L)

set_option quotPrecheck false in
local notation "daylight" =>
  (Stand.bill (a.years L) a.U F a.recd).roll.live (a.bow.name F L v) (g.tick t)
local notation "spot" => c.aperture.pupil (D) 1 v t
local notation "take" => Stand.take
  (F := F) (x := a.years L) (U := a.U) (m := a.recd) («D» := a.br.mint) l
  (a.bow.name F L v) (g.tick t)

omit [Serre.Available] [Db.Law] [RoofLaw] in
private lemma chain {C : Type*} [Category* C] {A B X Y Z : C}
    {f : A ⟶ B} {g : B ⟶ X} {h : A ⟶ Z}
    (u : X ≅ Y) (v : Y ≅ Z)
    (e : f ≫ g = h ≫ (u ≪≫ v).inv) :
    f ≫ (g ≫ u.hom) ≫ v.hom = h := by
  rw [Category.assoc, ← Category.assoc f, e, Category.assoc]
  change _ ≫ _ ≫ (u ≪≫ v).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

theorem post (h : daylight) :
    c.aperture.ink (D) 1 v.y v.X t ≫
      (past z t).hom.app ((D).cell v.y v.X) ≫
      (take h).hom = (c.aperture.card v t).mark := by
  have e : c.aperture.Sees v.y t := (g.live _ _).mp h
  let i := g.point l v t e
  have eq : c.aperture.ink (D) 1 v.y v.X t ≫
      (first z t).hom.app ((D).cell v.y v.X) = (c.aperture.card v t).mark ≫ i.inv :=
    z.observes v t e
  exact chain (g := (first z t).hom.app ((D).cell v.y v.X))
    ((g.peg .direct a.br.mint t).app ((D).cell v.y v.X)) (take h) eq

omit [Serre.Available] [Db.Law] [RoofLaw] [GeneralizedBooleanAlgebra M] in
private lemma coin {C E : Type} [Category C] [Category E] {J K : C ⥤ E}
    {q : Row M C} {Y : C} {A : E} {m : Row M E}
    (p : J ≅ K) (i : q.src ⟶ Y) (j : K.obj Y ⟶ A) (k : A ⟶ m.src)
    (r : q.map K ≅ m) (e : r.hom.src = K.map i ≫ j ≫ k) :
    ∃ i' : q.map J ≅ m, i'.hom.src = J.map i ≫ (p.hom.app Y ≫ j) ≫ k := by
  refine ⟨q.moveIso p ≪≫ r, ?_⟩
  change p.hom.app _ ≫ r.hom.src = _
  rw [e, Category.assoc _ j k, NatTrans.naturality_assoc]

include z in
theorem receive
    {ρ : Jacquard a M} {Ω : M} {ℓ : Qty}
    {q : Row M (D).«D».Obj}
    (i : q.src ⟶ (D).cell v.y v.X)
    {B : LotBatch a}
    (f : Tape a.bow.M (c.aperture.box v.y v.X t) B)
    (ink : c.aperture.Inked D 1)
    (ok : a.br.mint.Good 1)
    (earning : Stand.Earns (a.years L) a.U a.recd F ρ Ω q
      (a.bow.name F L v) i (g.tick t) ℓ B f) :
    c.aperture.Sees v.y t ∧ Rose ρ Ω ℓ (q.map now) spot ((now).map i) f := by
  obtain ⟨h, r⟩ := earning
  have e : c.aperture.Sees v.y t := (g.live _ _).mp h
  refine ⟨e, ink.pupil_clear v t e, fun k => ?_⟩
  obtain ⟨r', eq⟩ := r _ ok l
  exact ⟨_, deliver ink v t e k f _ (post z t v h), coin (past z t) i (take h).hom _ r' eq⟩

end Earning

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
