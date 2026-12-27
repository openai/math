module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Drama.Support
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Usher
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Belfry.Ground
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MarketDay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.EvalPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Travel


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

open Belfry

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
    {I : Type} [Fintype I] [LinearOrder I]

def matinee (R : Realization) (p : Nat.Primes) : Concert (RefinedPole p) where
  r := ordinary _ R.ref
  pos := by
    rw [RefinesPole.mass_ordinary, R.width_ref]
    exact R.b_pos
  p := .finite (ratPlace p)
  finite := by nofun

namespace Drama
variable (A : Drama R z c p n) (B : Block z I)

theorem play_tuned : Tuned (A.X B) := Tuned.measured (A.eco B).price (A.eco B).sheaf

def playTest (t : (matinee R p).Test I) : End (W R c n) :=
  ⟨(A.ticket B).hom ≫ (matinee R p).play (A.play_tuned B) t ≫ (A.ticket B).inv⟩

def tests : Set (End (W R c n)) := Set.range (A.playTest B)

section
variable {C : Type*} [Category* C] {U V U' V' : C}

/-- Changing coordinates on a quiver edge. -/
private lemma along
    {u : End U} {v : End V} {u' : End U'} {v' : End V'}
    {f : U ⟶ V} {f' : U' ⟶ V'} {a : U ≅ U'} {b : V ≅ V'}
    (ha : u ≫ a.hom = a.hom ≫ u') (hb : v ≫ b.hom = b.hom ≫ v')
    (sq : f ≫ b.hom = a.hom ≫ f') :
    f ≫ v = u ≫ f ↔ f' ≫ v' = u' ≫ f' := by
  rw [← cancel_mono b.hom, Category.assoc, hb, ← Category.assoc f, sq, Category.assoc,
    Category.assoc u, sq, ← Category.assoc u, ha, Category.assoc, cancel_epi]

private lemma along_conj (a : U ≅ U') (u : End U) :
    u ≫ a.hom = a.hom ≫ a.conj u :=
  (a.hom_inv_id_assoc _).symm

private lemma along_pull (a : U ≅ U') (u : End U') :
    a.symm.conj u ≫ a.hom = a.hom ≫ u := by
  change (a.hom ≫ u ≫ a.inv) ≫ _ = _
  simp

end

private lemma test_ticket (t) :
    (A.playTest B t).hom ≫ (A.ticket B).hom =
      (A.ticket B).hom ≫ (matinee R p).play (A.play_tuned B) t :=
  along_pull (A.ticket B) ((matinee R p).play (A.play_tuned B) t)

theorem shows_iff (θ : End (W R c n)) :
    A.Shows B θ ↔ ∀ t ∈ A.tests B, Commute θ t := by
  let v := matinee R p
  let w := (A.ticket B).conj θ.hom
  have q := along_conj (A.ticket B) θ.hom
  calc
    _ ↔ ∃ f : End (A.X B), v.restrict f = w := exists_congr fun f => by
      rw [q, cancel_epi]
      exact eq_comm
    _ ↔ ∀ t, Commute w (v.play (A.play_tuned B) t) := (v.criterion ..).symm
    _ ↔ ∀ t, Commute θ (A.playTest B t) := forall_congr' fun t =>
      (ObjectProperty.hom_ext_iff.trans (along q q (test_ticket A B t))).symm
    _ ↔ _ := Set.forall_mem_range.symm

private theorem tuned_raw : Tuned (A.mat B) :=
  Tuned.raw (A.cashier B)
    (R.priced_apply _ A.program (matinee R p).pos B)
    (A.program.isPMat B)
    R.apply_reflects

section

variable {P : Type*} [Category.{0} P] [Preadditive P]

omit [R.World] in
/-- On represented nodes, applying even an arbitrary additive functor to
measurement has the same effect as a single evaluation at a test on the envelope. -/
private lemma reduce_to_eval
    (K : Obj P ⥤ R.sat.RAb) [K.Additive]
    (h : ∀ V : P, elen (K.obj ((reps P).obj V)) ≠ ⊤)
    (F : Cinema R ⥤ AddCommGrpCat.{0}) [F.Additive] :
    ∃ (r : TestAb P) (e : ∀ X, (reps P).essImage X → ∀ (Y : Cinema R),
      (K.obj X ≅ Y.obj) → ((Obj.eval r).obj X ≅ F.obj Y)),
      ∀ {X X'} {Y Y' : Cinema R} {a a'} (f : X ⟶ X') (g : Y ⟶ Y') hX hX',
        K.map f ≫ a'.hom = a.hom ≫ g.hom →
          (Obj.eval r).map f ≫ (e X' hX' Y' a').hom =
            (e X hX Y a).hom ≫ F.map g := by
  let k : P ⥤ Cinema R := ObjectProperty.lift _ (reps P ⋙ K) h
  have : k.Additive := by infer_instance
  let r : TestAb P := ⟨k ⋙ F, show (k ⋙ F).Additive from inferInstance⟩

  choose V t using fun X (hX : (reps P).essImage X) => hX
  let s X hX := (t X hX).some
  let b X hX (Y : Cinema R) (a : K.obj X ≅ Y.obj) : k.obj (V X hX) ≅ Y :=
    ObjectProperty.isoMk _ (K.mapIso (s X hX) ≪≫ a)
  refine ⟨r, fun X hX Y a =>
    (Obj.eval r).mapIso (s X hX).symm ≪≫ F.mapIso (b X hX Y a), ?_⟩
  intro X X' Y Y' a a' f g hX hX' sq
  let f₀ := (reps P).preimage ((s X hX).hom ≫ f ≫ (s X' hX').inv)
  have eb : k.map f₀ ≫ (b X' hX' Y' a').hom = (b X hX Y a).hom ≫ g := by
    apply ObjectProperty.hom_ext
    change K.map ((reps P).map f₀) ≫ K.map (s X' hX').hom ≫ _ =
      (K.map (s X hX).hom ≫ _) ≫ _
    simp [f₀, sq]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi ((Obj.eval r).map (s X hX).hom)]
  simp only [← Functor.map_comp_assoc]
  have eq : (reps P).map f₀ = _ := (reps P).map_preimage _
  rw [Iso.hom_inv_id, (Obj.eval r).map_id, Category.id_comp, ← eq]
  change F.map (k.map f₀) ≫ _ = _
  rw [← F.map_comp, eb, F.map_comp]

end

open Absolute in
theorem booth_repr (s : State p I) : (reps _).essImage (A.booth B s) := by
  classical
  refine ((A.program.isPMat B).qslot (A.booth_regular B s)).repr ?_
  obtain ⟨r, hr⟩ := s.tw_good.wide.exists
  have g : Gates Twist.rectangleHom s.box.members s.box.pins :=
    Gates.of_fn _ (fun i => stamp (s.box.d i))
  exact (A.program.frame B).gates_concentrated (A.program.isSheaf B) g
    (Finset.nodup_toList _)
    (a := (s.tw + breeze s.box.active r).width)
    (by simpa [Twist.Wide, Twist.WideWith, Twist.BigOn] using hr)
    (fun i h => by simp [show i ∉ s.box.active from mt s.box.mem_members.mpr h])

/- Compare in seat coordinates all the way up to a given operator.
The induced operator in seats is defined via the pushSlots (Travel). -/
open QSlot
variable (r : TestAb (RawOver ((R.refining z c p).palettePlus n B.s)))

private lemma seat_res
    (η : End ((Sh.push (Obj.eval r)).obj (A.mat B)))
    {s t} (h : s ≤ t) :
    (Obj.eval r).map (Folio.restrict (A.mat B) (State.folio_mono h)) ≫
        (seatΓ (onSlot η.coeHom t.box.pins)).app t.tw =
      (seatΓ (onSlot η.coeHom s.box.pins)).app s.tw ≫
        (Obj.eval r).map (Folio.restrict _ (State.folio_mono h)) := by
  let g := Folio.sends ((Sh.push (Obj.eval r)).obj (A.mat B)) (State.folio_mono h)
  exact (along (seatΓ_under ..) (seatΓ_under ..) (Txn.pushSlot_folio ..)).mpr
    (g.res_nat g η.coeHom)

private lemma exact_test
    (θ : End ((Obj.eval r).obj ((matinee R p).W (A.mat B))))
    (h : ∀ t, Commute θ ((Obj.eval r).map ((matinee R p).play (A.tuned_raw B) t))) :
    ∃ η : End ((Sh.push (Obj.eval r)).obj (A.mat B)),
      (seatΓ η.coeHom).app (matinee R p).base = θ := by
  let v := matinee R p
  let i := (Sh.Γpush (Obj.eval r) (A.mat B)).app v.base
  have hθ := along_conj i θ
  have t := (A.tuned_raw B).push (Obj.eval r)
  obtain ⟨η, eq⟩ := (v.criterion t (i.conj θ)).mp (fun t' =>
    (along hθ hθ (v.play_push ..)).mp (h t'))
  refine ⟨η, ?_⟩
  change i.hom ≫ v.restrict η ≫ i.inv = θ
  rw [← Category.assoc, eq, ← hθ, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Drama

open Drama

variable (M : Refinement R z p p)

set_option backward.isDefEq.respectTransparency false in
theorem ring_dia (n : ℕ) (B : Block z I) [Nontrivial I]
    (F : Cinema R ⥤ AddCommGrpCat.{0}) [F.Additive]
    (θ : End (F.obj (W R p n)))
    (h : ∀ t ∈ (M.drama n).tests B, Commute θ (F.map t)) :
    ∃ η : End ((M.drama n).film B ⋙ F),
      θ ≫ F.map ((M.drama n).pass B).hom = F.map ((M.drama n).pass B).hom ≫ η.app _ ∧
      ∀ (i : I) (b) (s : State p I)
        (lu : QSlot.Live ((M.drama n).mat B) [expPin p i 1] s.box.pins),
        Commute (show End _ from η.app s)
          (F.map ((M.drama n).ush B s (TowerEnd.gamma _ lu _ ((M.phaseActions n B).act i b)))) := by
  let A := M.drama n
  let v := matinee R p
  let C := A.cashier B
  let X := A.mat B
  have rep : (reps _).essImage (v.W X) :=
    let k := asIso (A.program.unitPt B).val.hom; ⟨_, ⟨k⟩⟩
  obtain ⟨r, e, nat⟩ := reduce_to_eval C
    (fun V => R.weigh_ok_apply_rep _ _ ((reps _).obj_mem_essImage V)) F
  let pass : C.obj (v.W X) ≅ (W R p n).obj :=
    (Sh.Γpush C X).app v.base ≪≫ (A.ticket B).symm
  have pass_ticket : pass.hom ≫ (A.ticket B).hom = (Sh.Γpush C X).hom.app v.base :=
    (A.ticket B).eq_comp_inv.mp rfl
  let w := e _ rep _ pass
  obtain ⟨η, eq⟩ := exact_test A B r (w.symm.conj θ) (by
    intro t
    have sq :
        C.map (v.play (A.tuned_raw B) t) ≫ pass.hom =
          pass.hom ≫ (A.playTest B t).hom := by
      rw [← cancel_mono (A.ticket B).hom, Category.assoc, Category.assoc, test_ticket,
        ← Category.assoc pass.hom, pass_ticket]
      exact v.play_push ..
    exact (along (along_pull w θ) (along_pull w θ)
      (nat _ (A.playTest B t) _ _ sq)).mpr (h _ ⟨t, rfl⟩))
  let pnt := (seatΓ η.coeHom).app v.base
  have pnt_w : pnt ≫ w.hom = w.hom ≫ θ := (eq =≫ w.hom).trans (along_pull w θ)
  let μ (s : State p I) : End ((Obj.eval r).obj (A.booth B s)) :=
    (seatΓ (onSlot η.coeHom s.box.pins)).app s.tw
  let atS s := e _ (A.booth_repr B s) _ (A.seat B s)
  have pat s := along_conj (atS s) (μ s)
  let ν : End (A.film B ⋙ F) := {
    app s := (atS s).conj (μ s)
    naturality s t f :=
      (along (pat s) (pat t) (nat _ (A.arr B f.le) _ _ (A.seat_naturality B f.le))).mp
        (seat_res A B r η f.le)
  }
  refine ⟨ν, ?_, fun i b s l => ?_⟩
  · symm
    refine (along pnt_w (pat _) (nat _ _ _ _ ?_)).mp (seatΓ_onSlot_π ..)
    change _ = _ ≫ (A.ticket B).hom ≫ A.drop B (State.base R p I)
    rw [← Category.assoc, pass_ticket]
    exact A.seat_drop ..
  · exact (along (pat s) (pat s) (nat _ _ _ _ (A.ush_hom B s _).symm)).mp
      ((hears η i b).seatΓ_comm ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement
