module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Etch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Slide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Patina.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.License
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Easel

/-!
# Change of coefficients in compressed columns

A Patina gives the compressed recurrence trine for each
admitted coefficient. On designated coefficient sequences at a
common cutoff this has the hypotheses needed for `read_mark`:
comparison naturality and termwise exactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

open Category Shore P3.Paired Rect SharedCat

lemma taut {B : Basin} {S : Finset Nat.Primes} {Y : Primary} {s : Soundings}
    (h : B.Bout Y s S) : Taut S (B.pair Y).blocks (s.pin S) where
  toStable := h.stable
  on i _ hp := s.pin_off hp i
  pivot i v d hd := by
    rw [levels, Soundings.pin_finite, Soundings.depth_mem _ v.property, neg_neg] at hd
    exact (h.brisk .p i v d hd).mono le_rfl (by linarith [h.high v i])

variable (B : Basin) {C : Type*} [Category.{1} C] [Abelian C]
  (E : Air B.R ⥤ C) [E.Additive]
  {p : Site} {X Y Z : Primary}

local notation "J" => Air.lee E
local notation "J₀" => glaze (Air.lee E)

open Wide (Splitting Splits)

lemma splitDia {G : Type*} [Category G] [Preadditive G]
    (X Y Z : Slots G) (f : ∀ i, X.lane i ⟶ Y.lane i) (g : ∀ i, Y.lane i ⟶ Z.lane i)
    (h : ∀ i, Splits (f i) (g i)) (n) :
    Splits (X.dia Y f n) (Y.dia Z g n) := by
  let a i := (h i).some
  refine ⟨⟨Y.dia X (fun i => (a i).r) n, Z.dia Y (fun i => (a i).s) n, ?_, ?_, ?_, ?_⟩⟩
  · rw [Slots.dia_dia, funext (fun i => (a i).zero), Slots.dia_zero]
  · rw [Slots.dia_dia, funext (fun i => (a i).i_r), Slots.dia_id]
  · rw [Slots.dia_dia, funext (fun i => (a i).s_p), Slots.dia_id]
  · rw [Slots.dia_dia, Slots.dia_dia, ← Slots.dia_add,
      funext (fun i => (a i).total), Slots.dia_id]

variable (x : p.Admits X) (y : p.Admits Y) (z : p.Admits Z)
  {f : X ⟶ Y} {g : Y ⟶ Z}

abbrev cargo := B.enter p.guard x.good

abbrev changeCargo (f : X ⟶ Y) : cargo B x ⟶ cargo B y :=
  B.enterCoeff p.guard x.good y.good f

lemma licensedCargo (q : Profile) (f : X ⟶ Y) :
    Valid (changeCargo B x y f) q q :=
  fun n v => (((B.fits_hubCoeff D₀ f n).pays_zero 0 (q n)).spends v)

section

variable (h : Coeff.Designated f.hom g.hom)
include h

lemma splitPipe (i) :
    Splits ((pipeChange J (changeCargo B x y f)).f i)
      ((pipeChange J (changeCargo B y z g)).f i) :=
  splitDia (pipeSlots J (cargo B x)) (pipeSlots J (cargo B y)) (pipeSlots J (cargo B z))
    (fun n => (spring J p.S).map ((changeCargo B x y f).f n))
    (fun n => (spring J p.S).map ((changeCargo B y z g).f n))
    (fun n => ⟨((B.licensed h).waters J p.S n).some.map Pro.const⟩) i

lemma splitBrass (i) :
    Splits ((brassChange J (changeCargo B x y f)).f i)
      ((brassChange J (changeCargo B y z g)).f i) :=
  splitDia (brassSlots J (cargo B x)) (brassSlots J (cargo B y)) (brassSlots J (cargo B z))
    (fun n => (brass J p.S).map ((changeCargo B x y f).f n))
    (fun n => (brass J p.S).map ((changeCargo B y z g).f n))
    (fun n => ⟨((B.licensed h).mirror J p.S n).some.map Pro.const⟩) i

lemma splitToken {q : Profile} (d : Profile.Tidy q) (m : q.On p.S) (i) :
    Splits (exchange J (licensedCargo B x y q f) i) (exchange J (licensedCargo B y z q g) i) :=
  splitDia (token J (cargo B x) q) (token J (cargo B y) q) (token J (cargo B z) q)
    (fun n => fitHead J (licensedCargo B x y q f n))
    (fun n => fitHead J (licensedCargo B y z q g n))
    (fun n => ⟨((B.licensed h).tops J (S := p.S) ⟨q,d,m⟩ n).some.map Pro.const⟩) i

end

/-- Conditions for the comparison at a given cutoff. -/
structure Permit (p : Site) (X : Primary) (s : Soundings) : Prop where
  admit : p.Admits X
  bout : B.Bout X s p.S

variable {B E} (w : B.Patina E p B.song)
  {s : Soundings} (a : Permit B p X s) (b : Permit B p Y s)
  (c : Permit B p Z s)

lemma Permit.taut : Taut p.S (bare (cargo B a.admit)).blocks (s.pin p.S) :=
  Scribe.taut a.bout

/-- Compressed trine. -/
abbrev column := condensed a.taut (w.screen a.admit).toStave

/-- Compression. -/
abbrev carve : Cut (B.bundle E a.admit) (column w a) :=
  cut a.taut (w.screen a.admit)

abbrev bill : Card (column w a) (a.bout.vert.image J₀) :=
  card a.taut (w.screen a.admit).toStave

/-- Coefficient change in the compressed trine. -/
abbrev flux (f : X ⟶ Y) (l : B.Aligned X Y) : (column w a).Hom (column w b) where
  X := pipeChange J (changeCargo B a.admit b.admit f)
  B := brassChange J (changeCargo B a.admit b.admit f)
  N := coinChange J (licensedCargo B a.admit b.admit _ f) a.taut b.taut
  R := w.map a.admit b.admit f
  wi := brass_change J (changeCargo B a.admit b.admit f)
  wj := coin_change J (licensedCargo B a.admit b.admit _ f) a.taut b.taut
  wk := w.k_map _ _ _ l

private lemma paste {G : Type*} [Category G] {A B C D E F : G}
    {f : A ⟶ B} {g : B ⟶ C} {h : D ⟶ E} {i : E ⟶ F}
    {x : A ⟶ D} {y : B ⟶ E} {z : C ⟶ F}
    (a : f ≫ y = x ≫ h) (b : g ≫ z = y ≫ i) :
    (f ≫ g) ≫ z = x ≫ h ≫ i := by
  rw [assoc, b, ← assoc, a, assoc]

lemma squareFlux (f : X ⟶ Y) (l : B.Aligned X Y) :
    Square (carve w a) (carve w b) (B.bundleMap E a.admit b.admit f) (flux w a b f l) where
  X := B.qPipe_mist E a.admit b.admit f
  B := B.project_coeff p.guard a.admit.good b.admit.good (brass J p.S) f
    (brass_epic _ _ _ _) (brass_epic _ _ _ _)
    (brassSum J (cargo B a.admit)) (brassSum J (cargo B b.admit))
  N := paste
    (B.project_coeff p.guard a.admit.good b.admit.good (nickel J p.S) f
      (nickel_epic _ _ _ _) (nickel_epic _ _ _ _)
      (nickelSum J (cargo B a.admit)) (nickelSum J (cargo B b.admit)))
    (coin_shave J (licensedCargo B a.admit b.admit _ f) a.taut b.taut)
  R := w.push_map _ _ f
  homotopy := w.square_map _ _ f l

/-- Trines split exact termwise. -/
structure Split {G : Type*} [Category G] [Abelian G]
    {U V W : Trine (CochainComplex G ℤ)} (f : U.Hom V) (g : V.Hom W) : Prop where
  X i : Splits (f.X.f i) (g.X.f i)
  B i : Splits (f.B.f i) (g.B.f i)
  N i : Splits (f.N.f i) (g.N.f i)
  R i : Splits (f.R.f i) (g.R.f i)

lemma Split.ses {G : Type*} [Category G] [Abelian G]
    {U V W : Trine (CochainComplex G ℤ)} {f : U.Hom V} {g : V.Hom W}
    (h : Split f g) : Trine.SES f g where
  X := .of_f (fun i => (h.X i).ses.isSES)
  B := .of_f (fun i => (h.B i).ses.isSES)
  N := .of_f (fun i => (h.N i).ses.isSES)
  R := .of_f (fun i => (h.R i).ses.isSES)

lemma splitFlux (h : Coeff.Designated f.hom g.hom) :
    Split (flux w a b f (B.aligned_desig h).1) (flux w b c g (B.aligned_desig h).2) where
  X := splitPipe B E a.admit b.admit c.admit h
  B := splitBrass B E a.admit b.admit c.admit h
  N := splitToken B E a.admit b.admit c.admit h a.taut.tidy a.taut.on
  R := w.map_splits h a.admit b.admit c.admit

section

variable {r : Soundings} (d : Permit B p X r)
  (k : Coarsen p.S (s.pin p.S) (r.pin p.S))

lemma same {G : Type*} [Category G] {X Y : G} (f : X ⟶ Y) :
    f ≫ 𝟙 _ = 𝟙 _ ≫ f :=
  (comp_id f).trans (id_comp f).symm

lemma pasted {G : Type*} [Category G] {A B C D : G}
    (f : A ⟶ B) {g : B ⟶ C} {j : C ⟶ D} {h : B ⟶ D} (e : g ≫ j = h) :
    (f ≫ g) ≫ j = 𝟙 _ ≫ f ≫ h := by
  rw [assoc, e, id_comp]

/-- Truncate less to more. -/
abbrev fall : (column w a).Hom (column w d) where
  X := 𝟙 _
  B := 𝟙 _
  N := coinChange J (coarsenValid _ k) a.taut d.taut
  R := 𝟙 _
  wi := same (column w a).i
  wj := pasted (nHx J (cargo B a.admit)) (coin_drop J a.taut k d.taut)
  wk := same (column w a).k

lemma squareFall :
    Square (carve w a) (carve w d) (ident _) (fall w a d k) where
  X := same (carve w a).X
  B := same (carve w a).B
  N := pasted (qNickel B J p.guard a.admit.good) (coin_drop J a.taut k d.taut)
  R := same (carve w a).R
  homotopy i j := same ((carve w a).h.hom i j)

end

lemma Card.pad {G : Type*} [Category G] [Abelian G] {R : Stack G} {r : Reactor R}
    {U : Trine (CochainComplex G ℤ)} {V : Vertical r} (k : Card U V) :
    U.R.d 0 1 = 0 := by
  change U.R.d 0 (0+1) = 0
  apply k.ext
  intro t
  rw [comp_zero, ← k.slide 0 (le_max_left t R.base), assoc, k.differential 0 (le_max_right ..),
    Reactor.jump, r.pad, comp_zero, zero_comp, comp_zero]

lemma Permit.low : IsZero ((a.bout.vert.image J₀).B 0) :=
  (J₀).map_isZero ((banks (B.lane X)).term_zero 0
    (zero_banks (B.lane_zero X _ (by decide))) (zero_banks (B.lane_zero X _ le_rfl)))

/-!
## Applying compressed descent
-/

def printMap : (B.bundle E a.admit).cone ⟶ ink a.bout.vert J₀ :=
  etch a.taut (w.screen a.admit)

lemma qi_printMap (i : ℤ) (hi : 0 < i) : QuasiIsoAt (printMap w a) i :=
  qi_etch a.taut (w.screen a.admit) i hi

variable {A : Fog B.R}

section
variable (B E)
local notation "T" => B.bundle E y

/-- Conditions on a meromorphic lift with given Betti discrepancy. -/
structure Tint (s : Soundings) (ℓ : (T).Leaf ((J₀).obj A))
    (t : (J₀).obj A ⟶ (T).X.X 1) (m : A ⟶ (banks (B.lane Y)).term 1) : Prop where
  betti : (t ≫ (T).i.f 1 - ℓ.lB) ≫ (qBrass B J p.guard y.good).f 1 = (J₀).map m
  finite :
    ((t ≫ (T).j.f 1 - ℓ.γ) ≫ (qNickel B J p.guard y.good).f 1) ≫
      chisel J (cargo B y) (s.pin p.S) 1 = 0
  res : t ≫ (T).k.f 1 = 0

end

local notation "T" => B.bundle E b.admit

variable {ℓ : (B.bundle E b.admit).Leaf ((glaze (Air.lee E)).obj A)}
  {t : (glaze (Air.lee E)).obj A ⟶ (B.bundle E b.admit).X.X 1}
  {m : A ⟶ (banks (B.lane Y)).term 1}

private lemma padId {G : Type*} [Category G] {A B C : G}
    {x : A ⟶ B} {y : B ⟶ C} {z : A ⟶ C} (e : x ≫ y = z) :
    x ≫ y ≫ 𝟙 _ = z := by rw [comp_id, e]

private lemma tilt {G : Type*} [Category G] {A B C D : G}
    {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D} {w : A ⟶ D}
    (e : (x ≫ y) ≫ z = w) : x ≫ y ≫ z = w := (assoc ..).symm.trans e

include w in
lemma Tint.compact (h : Tint B E b.admit s (A := A) ℓ t m)
    (inj : ∀ Z, Function.Injective ((J₀).map (X := A) (Y := Z))) :
    (m ≫ b.bout.vert.dB 1) ≫ (b.bout.vert.seg 2).fst ≫
        b.bout.vert.inc b.bout.vert.start 2 =
      m ≫ b.bout.vert.dB 1 :=
  (bill w b).receipt (K := A) (Q := b.bout.vert) (c := carve w b) ℓ t m (padId h.betti)
    (tilt h.finite)
    ((carve w b).residue_zero (bill w b).pad _ h.res)
    inj

variable {r : Soundings} (d : Permit B p X r) (k : Coarsen p.S (s.pin p.S) (r.pin p.S))

private lemma untilt {G : Type*} [Category G] {A B C D : G}
    {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D} {w : A ⟶ D}
    (e : w = x ≫ y ≫ z) : w = (x ≫ y) ≫ z := e.trans (assoc ..).symm

include c in
lemma Tint.lack (v : Coeff.Designated f.hom g.hom) (l : B.Aligned X Y)
    (h : Tint B E b.admit r (A := A) ℓ t m)
    (n : (J₀).obj A ⟶ (column w a).N.X 1)
    (e : n ≫ (flux w a b f l).N.f 1 = (t ≫ (T).j.f 1 - ℓ.γ) ≫ (carve w b).N.f 1) :
    n ≫ (fall w a d k).N.f 1 = 0 :=
  drop_vanish J k
    (licensedCargo B a.admit b.admit _ f)
    (licensedCargo B a.admit b.admit _ f) 1
    (splitToken B E a.admit b.admit c.admit v d.taut.tidy d.taut.on 1).ses.mono
    ((t ≫ (T).j.f 1 - ℓ.γ) ≫ (qNickel B J p.guard b.admit.good).f 1)
    h.finite n (untilt e)

private lemma twice {G : Type*} [Category G] {A B : G} (x : A ⟶ B) :
    (x ≫ 𝟙 _) ≫ 𝟙 _ = x := by rw [comp_id, comp_id]

include a k in
lemma Tint.writes {g : Y ⟶ Primary.unit} (c : Permit B p .unit s)
    (v : Coeff.Designated f.hom g.hom)
    (i : (J₀).obj A ⟶ (B.bundle E a.admit).cone.homology 1)
    (neg : i ≫ homologyMap (B.bundleMap E a.admit b.admit f).map 1 = ℓ.cl)
    (above : ℓ.Above (B.bundleMap E b.admit c.admit g)
      (t ≫ (B.bundleMap E b.admit c.admit g).X.f 1))
    (h : Tint B E b.admit r (A := A) ℓ t m)
    (m₀ : A ⟶ (banks (B.lane X)).term 1)
    (bet : (J₀).map m₀ ≫ (brassChange J (changeCargo B a.admit b.admit f)).f 1 =
      (J₀).map m) :
    Writes (P := d.bout.vert) J₀ (m₀ ≫ d.bout.vert.qB 1)
      (i ≫ homologyMap (printMap w d) 1) :=
  (bill w d).writes (c := carve w d) (K := A) i
    ((J₀).map m₀ ≫ (fall w a d k).B.f 1)
    (read_mark
      (splitFlux w a b c v).ses
      (w.isIso_map v a.admit b.admit)
      (bill w c) (c.low (E := E))
      (squareFlux w a b f (B.aligned_desig v).1)
      (squareFlux w b c g (B.aligned_desig v).2)
      (squareFall w a d k)
      ℓ i neg t above
      ((J₀).map m₀)
      (h.betti.trans bet.symm)
      ((carve w b).residue_zero (bill w b).pad _ h.res)
      (Tint.lack w a b c d k v (B.aligned_desig v).1 h))
    m₀ (twice ((J₀).map m₀))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe
