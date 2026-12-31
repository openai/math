module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Pod
import OAI.NumberTheory.Langlands.AFExact

/-! # Pod row in tester representatives -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Cache

variable {ι : Type} (U : Studio ι) {L : Lab ι} {c : Seal.Mode}
variable {M : Type}

open scoped Ac

theorem mint_cancel {H : Heart} {Y : Mint H} {r} (y : Y.Good r)
    {A B : H.C} {v : A ⟶ B} (hv : Mor.Monic v)
    {X : Y.metal.C.Obj} {D : H.C} (i : X ≅ Y.up.obj D)
    {f g : X ⟶ Y.up.obj A}
    (h : f ≫ Y.up.map v = g ≫ Y.up.map v) : f = g := by
  rw [← cancel_epi i.inv]
  exact ((y.exact.map_monic hv).cancel
    (f := show Mor (Y.lift D) _ from i.inv ≫ f)
    (f' := show Mor (Y.lift D) _ from i.inv ≫ g)).mp (by
      change (i.inv ≫ f) ≫ Y.up.map v = (i.inv ≫ g) ≫ Y.up.map v
      rw [Category.assoc,h,Category.assoc])

/-- Evaluation functor packetwise on tester reps. -/
abbrev watch (Y : Mint U.heart) (p : U.test.Packet) :=
  U.test.observe Y.metal.C ⋙ (CategoryTheory.evaluation ..).obj p

namespace Pod

variable {U} {v : U.seed.Obj} (P : Pod U M v)
variable {X : ((U.stage L).sec c).C.Obj} (a : X ⟶ ((U.stage L).gen c).obj v)
  {Y : Mint U.heart} (d : U.Sightline L c Y)

def Through (T : (U.test.Rep Y.metal.C).Obj)
    (b : M → ((U.look Y L c).h.obj X ⟶ T)) (p : U.test.Packet)
    (h : U.roll.live v p) : Prop :=
  ∃ i : (Row.mk _ _ b).map (watch U Y p) ≅ (P.row p).map Y.up,
    i.hom.src ≫ Y.up.map (P.pin p) = (U.seen L c Y p).map a ≫ (d.iso v p h).hom

variable {P d a}

private theorem source_nat {r} (y : Y.Good r) {p q : U.test.Packet}
    (f : p ⟶ q) {h : U.roll.live v p} {k : U.roll.live v q}
    {i : (U.seen L c Y p).obj X ≅ Y.up.obj (P.row p).src}
    {j : (U.seen L c Y q).obj X ≅ Y.up.obj (P.row q).src}
    (l : i.hom ≫ Y.up.map (P.pin p) = (U.seen L c Y p).map a ≫ (d.iso v p h).hom)
    (r : j.hom ≫ Y.up.map (P.pin q) = (U.seen L c Y q).map a ≫ (d.iso v q k).hom)
    {g : (P.row p).src ⟶ (P.row q).src}
    (hg : g ≫ P.pin q = P.pin p ≫ U.roll.map v f)
    (uniq : Mor.Monic (P.pin q)) :
    ((U.sight L c Y).obj X).map f ≫ j.hom = i.hom ≫ Y.up.map g := by
  let K := U.sight L c Y
  let s := ((U.stage L).gen c).obj v
  have nat :
      (K.obj X).map f ≫ (K.map a).app q = (K.map a).app p ≫ (K.obj s).map f :=
    (K.map a).naturality _
  have roll : (K.obj s).map f ≫ (d.iso v q k).hom =
      (d.iso v p h).hom ≫ Y.up.map (U.roll.map v f) :=
    (d.vertex v).naturality _ _ _
  apply mint_cancel y uniq i
  change ((K.obj X).map f ≫ j.hom) ≫ _ = _
  change _ = (K.map a).app p ≫ _ at l
  change _ = (K.map a).app q ≫ _ at r
  erw [Category.assoc, r, ← Category.assoc, nat, Category.assoc, roll,
    ← Category.assoc, ← l, Category.assoc, Category.assoc,
    ← Y.up.map_comp, ← Y.up.map_comp, hg]

private theorem stitch
    {H C : Type*} [Category* H] [Category* C] (F : H ⥤ C)
    {X Y X' Y' : C} {A B A' B' : H}
    {i : X ≅ F.obj A} {i' : X' ≅ F.obj A'} {j : Y ≅ F.obj B} {j' : Y' ≅ F.obj B'}
    {s : X ⟶ X'} {t : Y ⟶ Y'} {a : A ⟶ A'} {b : B ⟶ B'}
    {v : A ⟶ B} {v' : A' ⟶ B'}
    (l : s ≫ i'.hom = i.hom ≫ F.map a)
    (r : t ≫ j'.hom = j.hom ≫ F.map b)
    (w : v ≫ b = a ≫ v') :
    s ≫ (i'.hom ≫ F.map v' ≫ j'.inv) = (i.hom ≫ F.map v ≫ j.inv) ≫ t := by
  rw [← Category.assoc, l, ← cancel_mono j'.hom]
  simp only [Category.assoc, r, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rw [← F.map_comp, ← F.map_comp, w]

theorem Ready.through [GeneralizedBooleanAlgebra M] [RoofLaw] [CoinLaw]
    {Ω : M} (h : P.Ready Ω) (r : U.test.Resolves) (d : U.Sightline L c Y)
    (ha : P.Based a) {s} (y : Y.Good s) :
    ∃ T b, ∀ p k, P.ok p → P.Through a d T b p k := by
  obtain ⟨tr,tp,sq⟩ := h.printed
  obtain ⟨T,hT⟩ := tp.toInk.read.realize r y tp.valid h.tail
  let S := (U.look Y L c).h.obj X
  let O := (U.test.portrait Y.metal).view
  let J (p) (k : P.ok p) : (O.obj T).obj p ≅ Y.up.obj (P.row p).tgt :=
    (eqToIso hT).app ⟨p,k⟩
  let pin (p) (k : P.ok p) : P.Pins d a p (h.live k) := ha y d p _ k
  let I (p) (k : P.ok p) : (O.obj S).obj p ≅ Y.up.obj (P.row p).src :=
    (pin p k).choose
  let cash (m : M) (p) (k : P.ok p) :=
    (I p k).hom ≫ Y.up.map ((P.row p).cash m) ≫ (J p k).inv
  have ready (A : U.heart.C) : Y.metal.ok (Y.up.obj A) := (Y.lift A).2
  have ex (m) : ∃ b : S ⟶ T, ∀ p k, (O.map b).app p = cash m p k := by
    apply (Test.clean r).full P.ok h.tail
      (fun p k => (ready _).iso (I p k)) (fun p k => (ready _).iso (J p k)) (cash m)
    intro p q f k k'
    obtain ⟨g,hg,hb⟩ := sq f k k'
    apply stitch _ _ _ (hb m)
    · exact source_nat (P := P) (a := a) (d := d) y f
        (pin p k).choose_spec (pin q k').choose_spec hg (h.mono k')
    · exact (eqToIso hT).hom.naturality (X := ⟨p,k⟩) (Y := ⟨q,k'⟩) f
  choose b hb using ex
  refine ⟨T,b,?_⟩
  intro p l k
  refine ⟨Row.isoMk (I p k) (J p k) ?_, (pin p k).choose_spec⟩
  intro m
  change (O.map (b m)).app p ≫ (J p k).hom = (I p k).hom ≫ Y.up.map ((P.row p).cash m)
  rw [hb m p k]
  dsimp only [cash]
  simp

end Pod
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
