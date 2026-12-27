module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Projection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scribe.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Heads
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Headers.Sounding

/-!
# Etching a column

Given the residue stave and a compact depth, bind it to paired Betti
and finite-head complexes. Compare the resulting cone to the
vertical reduction, using the principal parts sequence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex
open P3.Paired Shore SharedCat
open Category

variable {R : P2.Realization} {C : Type*} [Category.{1} C] [Abelian C]
  {S : Finset Nat.Primes} (J : Fog R ⥤ C)
  (x : Pair (Restrict R S) ℤ) [J.Additive]

abbrev brass (S : Finset Nat.Primes) : Restrict R S ⥤ PIP C :=
  Restrict.mirror J S ⋙ Pro.const

abbrev nickel (S : Finset Nat.Primes) : Restrict R S ⥤ PIP C :=
  Restrict.bank J S ⋙ Pro.const

abbrev toBrass (S : Finset Nat.Primes) : spring J S ⟶ brass J S :=
  Functor.whiskerRight (Restrict.toBetti J S) _

abbrev toNickel (S : Finset Nat.Primes) : spring J S ⟶ nickel J S :=
  Functor.whiskerRight (Restrict.toBank J S) _

abbrev brassSlots := (banks (bare x).R).image (glaze J)

abbrev brassSum : Sums (x.map (brass J S)).R := (brassSlots J x).sum
abbrev nickelSum : Sums (x.map (nickel J S)).R := std _

abbrev brassCx := (x.map (brass J S)).complex' (brassSum J x)
abbrev nickelCx := (x.map (nickel J S)).complex' (nickelSum J x)

abbrev bHx : pipe J x ⟶ brassCx J x :=
  Pair.complexMap' _ _ ((Pair.mapNatTrans ℤ (toBrass J S)).app x)
abbrev nHx : pipe J x ⟶ nickelCx J x :=
  Pair.complexMap' _ _ ((Pair.mapNatTrans ℤ (toNickel J S)).app x)

lemma d_brass (i) :
    (brassCx J x).d i (i+1) = (glaze J).map (dB (bare x).blocks i) := by
  rw [dB, Blocks.map_d]
  exact Pair.complex'_d _ _ i

lemma mono_bHx (i) : Mono ((bHx J x).f i) :=
  HeadRow.mono_dia (pipeSlots J x) (brassSlots J x)
    (fun n => Pro.const.map (((bare x).R n).merBetti J S))
    (fun n => inferInstanceAs (Mono (Pro.const.map (((bare x).R n).merBetti J S)))) i

lemma betti_bHx (t : ℝ) {p : Profile} (hp : p.On S) (i) :
    slotPush J x t hp i ≫ (bHx J x).f i = (glaze J).map (inc (bare x).R t p i) := by
  change slotPush .. ≫ (pipeSlots J x).dia (brassSlots J x)
    (fun n => Pro.const.map (((bare x).R n).merBetti J S)) i = _
  rw [slotPush, Slots.dia_dia, inc, Slots.map_dia]
  refine congrArg (fun f => Slots.dia _ _ f i) (funext fun n => ?_)
  exact (Pro.const.map_comp _ _).symm.trans (congrArg Pro.const.map (Shore.ι_merBetti ..))

/-- Compact profile and positive-depth pivot advance. -/
structure Taut (S : Finset Nat.Primes) {X : ℤ → Shore R} (x : Blocks X) (p : Profile)
    : Prop extends Stable x p where
  on : p.On S
  pivot (i) (v : S) (s : ℝ) (h : levels S (p i) v ≤ s) :
    (x.p i - 𝟙 _).Allows v s (s+1)

variable {p : Profile} (hp : Taut S (bare x).blocks p)

include hp in
lemma wear : Wear (Restrict.ranges J S) x (fun i => levels S (p i)) := by
  constructor
  · intro t i v
    change ((x.blocks.get t i).under.reel J v).Allows _ _
    have h : (x.blocks.get t i).under = (bare x).blocks.get t i := by cases t <;> rfl
    rw [h]
    exact (hp.spends t i v).reel J
  · intro i v s h
    exact (hp.pivot i v s h).reel J

abbrev coin := (wear J x hp).crown Pro.const
abbrev coinSlots : Slots (PIP C) := ⟨(coin J x hp).R, std _⟩
abbrev coinCx := (coin J x hp).complex' (coinSlots J x hp).sum
abbrev shave : nickelCx J x ⟶ coinCx J x hp :=
  Pair.complexMap' _ _ ((wear J x hp).π Pro.const)

lemma qi_shave : QuasiIso (shave J x hp) :=
  (wear J x hp).quasiIso Pro.const _ _

lemma head_row (X : Shore R) {a : Caps} (ha : Support S a)
    (h : IsSES (X.fixedTo J ha) (X.skim J S a)) (t : ℝ) :
    HeadRow t (fun s => Pro.const.map (X.ι J s ha)) (Pro.const.map (X.skim J S a)) := by
  refine .of_ses (h.map Pro.const)
    (fun s => Pro.const.map (X.fixedι J s a)) (fun _ _ => ?_) ?_
  · rw [← Pro.const.map_comp, X.fixedι_to]
  · intro _ h k
    apply X.fixed_ext_pip J t
    intro s hs; rw [k s hs, comp_zero]

lemma head_coin {d : ∀ i, ((bare x).R i).QPilot}
    (h : Fair intParam d) (t : ℝ) (i) :
    HeadRow t (fun s => slotPush J x s hp.on i)
      ((nHx J x ≫ shave J x hp).f i) := by
  rw [nHx, shave, Pair.complexMap'_comp]
  apply HeadRow.dia (pipeSlots J x) (coinSlots J x hp)
    (fun s => (waves (bare x).R s p).image (glaze J))
    (fun s n => Pro.const.map (((bare x).R n).ι J s (hp.on n)))
    (fun n => Pro.const.map ((Restrict.toBank J S).app _) ≫ Pro.const.map (clip _ _ _))
  intro n
  erw [← Pro.const.map_comp]
  let A : Headers.Voyage R := ⟨_,_,h⟩
  exact head_row J _ (hp.on _) (A.row J ⟨p,hp.tidy,hp.on⟩ n).ses.isSES t

variable {J x} {r : Radii} {L : Loom r (bare x).R} {M : Motif L (bare x).blocks}
variable (z : Stave J x M)

abbrev condensed : Trine (CochainComplex (PIP C) ℤ) where
  X := pipe J x
  B := brassCx J x
  N := coinCx J x hp
  R := z.Z
  i := bHx J x
  j := nHx J x ≫ shave J x hp
  k := z.k

@[instance_reducible]
def card : Card (condensed hp z) ((M.vert hp.toStable).image (glaze J)) where
  b _ := Iso.refl _
  comm i := (comp_id _).trans ((d_brass J x i).trans (id_comp _).symm)
  mono i := mono_bHx J x i
  x i s := slotPush J x s hp.on i
  head i := head_coin J x hp (L.fair M.weather) _ i
  u i s := z.u s i
  betti i {_} _ := by
    rw [Iso.refl_hom, comp_id]
    exact betti_bHx J x _ hp.on i
  stage i {_} hs := z.stage (r.a_ell.trans hs) hp.on i
  slide i {_ _} h := by rw [← Stack.map_slide]; exact z.slide h i
  differential i {_} hs := by rw [← Reactor.map_jump]; exact z.differential hs i
  ext := z.ext
  universal i _ f h := by
    apply z.universal
    intro _ _ hst
    rw [Stack.map_slide]
    exact h _ _ hst

end BSD.P4.Rec.Scribe

/-!
## Etching a column

Bundle compression map and the degree one formula on individual parts.
-/

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Shore SharedCat Rope Category

variable (B : Basin) {Y : Primary}
  {C : Type*} [Category.{1} C] [Abelian C]

section

variable {S : Set Nat.Primes} (x : Guarded S) (y : Entry S Y)
  {E F : Restrict B.R S ⥤ PIP C} [E.Additive] [F.Additive]

lemma natural (τ : E ⟶ F)
    (h : (B.wrap x y E).Epic) (k : (B.wrap x y F).Epic)
    (s : Sums ((B.enter x y).map E).R) (t : Sums ((B.enter x y).map F).R) :
    B.reel.map (B.foamMap x y τ) ≫ B.project x y _ _ k t =
      B.project x y _ _ h s ≫ Pair.complexMap' s t ((Pair.mapNatTrans ℤ τ).app _) := by
  rw [← B.wrap_map_reel]
  exact (B.project_natural ..).symm

abbrev front (E : Restrict B.R S ⥤ PIP C) [E.Additive] :=
  (B.wrap x y E).select 1 ≫ (B.wrap x y E).probe 0 1 first

end

variable {S : Finset Nat.Primes} (J : Fog B.R ⥤ C) [J.Additive]
  (x : Guarded S) (y : Entry S Y)

lemma brass_epic : (B.wrap x y (brass J S)).Epic := by
  apply B.wrap_epic
  intro _ _ f h
  have := Restrict.mirror_crest J f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.mirror J S).map f)))

lemma nickel_epic : (B.wrap x y (nickel J S)).Epic := by
  apply B.wrap_epic
  intro _ _ f h
  have := Restrict.bank_crest J f h
  exact inferInstanceAs (Epi (Pro.const.map ((Restrict.bank J S).map f)))

abbrev qBrass :=
  B.project x y _ _ (brass_epic B J x y) (brassSum J (B.enter x y))

abbrev qNickel :=
  B.project x y _ _ (nickel_epic B J x y) (nickelSum J (B.enter x y))

lemma qBrass_one :
    (qBrass B J x y).f 1 =
      front B x y (brass J S) ≫ (brass J S).map (B.give_in D₀ Y first).restrict ≫
        (brassSum J (B.enter x y) 1).inr := by
  rw [qBrass, B.project_one, front, assoc]

lemma qNickel_one :
    (qNickel B J x y).f 1 =
      front B x y (nickel J S) ≫ (nickel J S).map (B.give_in D₀ Y first).restrict ≫
        (nickelSum J (B.enter x y) 1).inr := by
  rw [qNickel, B.project_one, front, assoc]

variable {Rc : CochainComplex (PIP C) ℤ} (k : (B.wrap x y (spring J S)).complex ⟶ Rc)

abbrev source : Trine (CochainComplex (PIP C) ℤ) where
  X := (B.wrap x y (spring J S)).complex
  B := (B.wrap x y (brass J S)).complex
  N := (B.wrap x y (nickel J S)).complex
  R := Rc
  i := B.reel.map (B.foamMap x y (toBrass J S))
  j := B.reel.map (B.foamMap x y (toNickel J S))
  k := k

variable {B J x y k} {p : Profile} {r : Radii} {L : Loom r (B.lane Y)}
  {M : Motif L (B.pair Y).blocks} (hp : Taut S (B.pair Y).blocks p)
  (z : Screen J (B.enter x y) M (B.qPipe J x y) k)

@[instance_reducible]
def cut : Cut (source B J x y k) (condensed hp z.toStave) where
  X := B.qPipe J x y
  B := qBrass B J x y
  N := qNickel B J x y ≫ shave J (B.enter x y) hp
  R := z.push
  betti := natural B x y (toBrass J S) (B.pipe_epic J x y) (brass_epic B J x y) _ _
  localize := by
    have h := natural B x y (toNickel J S) (B.pipe_epic J x y) (nickel_epic B J x y)
      (pipeSlots J _).sum (nickelSum J _)
    exact (reassoc_of% h) _
  h := z.square
  trim := z.trim
  qiX i _ := (B.qi_pipe J x y).quasiIsoAt i
  qiB i _ := inferInstanceAs (QuasiIsoAt (B.project x y _ _ (brass_epic B J x y) _) i)
  qiN i _ := by
    have h : QuasiIso (qNickel B J x y) := by unfold qNickel; infer_instance
    have := qi_shave J (B.enter x y) hp
    infer_instance
  qiR := z.quasi

/-- Bundle to recurrence. -/
def etch : (source B J x y k).cone ⟶ ink (M.vert hp.toStable) (glaze J) :=
  (card hp z.toStave).press (cut hp z)

lemma qi_etch (i : ℤ) (hi : 0 < i) : QuasiIsoAt (etch hp z) i :=
  (card hp z.toStave).quasiIsoAt_press _ i hi

end BSD.P4.Rec.Scribe

/-!
## Moving the finite cutoff

Although differentials on heads require stability, projection and
coefficient maps on terms don't. Work before imposing tautness.
-/

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Shore SharedCat Rope Category

variable {R : P2.Realization} {C : Type*} [Category.{1} C] [Abelian C]
  {S : Finset Nat.Primes} (J : Fog R ⥤ C) [J.Additive]

abbrev splint (X : Restrict R S) (a : S → ℝ) :
    (nickel J S).obj X ⟶ Pro.const.obj (top (Restrict.ranges J S) X a) :=
  Pro.const.map (clip (Restrict.ranges J S) X a)

abbrev Holds {X Y : Restrict R S} (f : X ⟶ Y) (a b : S → ℝ) :=
  ∀ v : S, f.under.Allows v (a v) (b v)

section
variable {X Y : Restrict R S} {f : X ⟶ Y} {a b : S → ℝ}

abbrev fitHead (h : Holds f a b) :=
  Pro.const.map (topMap (Restrict.ranges J S) f (fun v => (h v).reel J))

@[reassoc]
lemma map_splint (h : Holds f a b) :
    (nickel J S).map f ≫ splint J Y b = splint J X a ≫ fitHead J h := by
  have e := congrArg Pro.const.map (map_clip (Restrict.ranges J S) f (fun v => (h v).reel J))
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

end

variable (x : Pair (Restrict R S) ℤ) (p : Profile)

abbrev nickelSlots : Slots (PIP C) := ⟨_,nickelSum J x⟩
abbrev token : Slots (PIP C) :=
  ⟨fun i => Pro.const.obj (top (Restrict.ranges J S) (x.R i) (levels S (p i))), std _⟩

/-- Projection to heads. -/
abbrev chisel (i) : (nickelSlots J x).term i ⟶ (token J x p).term i :=
  Slots.dia _ _ (fun n => splint J (x.R n) (levels S (p n))) i

lemma epiDia {G : Type*} [Category G] [Preadditive G]
    (X Y : Slots G) (f : ∀ i, X.lane i ⟶ Y.lane i)
    (_epi : ∀ i, Epi (f i)) (i) : Epi (X.dia Y f i) := by
  constructor
  intro A g h e
  apply (Y.sum i).hom_ext'
  · rw [← cancel_epi (f _), ← Slots.inl_dia_assoc X, ← Slots.inl_dia_assoc X, e]
  · rw [← cancel_epi (f _), ← Slots.inr_dia_assoc X, ← Slots.inr_dia_assoc X, e]

lemma epi_chisel (i) : Epi (chisel J x p i) := by
  apply epiDia
  intro n
  exact ((sound_ses (Restrict.ranges J S) (x.R n) (levels S (p n))).map Pro.const).epi

variable {x p} {q : Profile} {y : Pair (Restrict R S) ℤ}

abbrev pipeChange (f : x ⟶ y) : pipe J x ⟶ pipe J y :=
  Pair.complexMap' _ _ (Pair.mapHom (spring J S) f)
abbrev brassChange (f : x ⟶ y) : brassCx J x ⟶ brassCx J y :=
  Pair.complexMap' _ _ (Pair.mapHom (brass J S) f)
abbrev nickelChange (f : x ⟶ y) : nickelCx J x ⟶ nickelCx J y :=
  Pair.complexMap' _ _ (Pair.mapHom (nickel J S) f)

lemma brass_change (f : x ⟶ y) :
    bHx J x ≫ brassChange J f = pipeChange J f ≫ bHx J y := by
  rw [bHx,bHx, brassChange, pipeChange, Pair.complexMap'_comp, Pair.complexMap'_comp]
  exact congrArg (Pair.complexMap' _ _) ((Pair.mapNatTrans ℤ (toBrass J S)).naturality f).symm

@[reassoc]
lemma nickel_change (f : x ⟶ y) :
    nHx J x ≫ nickelChange J f = pipeChange J f ≫ nHx J y := by
  rw [nHx,nHx, nickelChange, pipeChange, Pair.complexMap'_comp, Pair.complexMap'_comp]
  exact congrArg (Pair.complexMap' _ _) ((Pair.mapNatTrans ℤ (toNickel J S)).naturality f).symm

abbrev Valid (f : x ⟶ y) (p q : Profile) :=
  ∀ n, Holds (f.f n) (levels S (p n)) (levels S (q n))

variable {f : x ⟶ y} (u : Valid f p q)

/-- Termwise change of heads. -/
abbrev exchange (i) : (token J x p).term i ⟶ (token J y q).term i :=
  Slots.dia _ _ (fun n => fitHead J (u n)) i

@[reassoc]
lemma chisel_exchange (i) :
    chisel J x p i ≫ exchange J u i =
      (nickelChange J f).f i ≫ chisel J y q i := by
  change _ = (nickelSlots J x).dia (nickelSlots J y) (fun n => (nickel J S).map (f.f n)) i ≫ _
  rw [exchange, chisel, chisel, Slots.dia_dia, Slots.dia_dia]
  exact congrArg (fun z => Slots.dia _ _ z i) (funext fun n => (map_splint J (u n)).symm)

/-- Can truncate further. -/
abbrev Coarsen (S : Finset Nat.Primes) (p q : Profile) :=
  ∀ i, levels S (q i) ≤ levels S (p i)

section

variable (x) (k : Coarsen S p q)

include k in
lemma coarsenValid : Valid (𝟙 x) p q :=
  fun i v => Shore.Hom.Allows.id (k i v)

abbrev dropHead := exchange J (coarsenValid x k)

/-- Truncation commutes with projection. -/
@[reassoc]
lemma chisel_drop (i) :
    chisel J x p i ≫ dropHead J x k i = chisel J x q i := by
  have id : nickelChange J (𝟙 x) = 𝟙 _ := by
    have e : Pair.mapHom (nickel J S) (𝟙 x) = 𝟙 _ := (Pair.mapFunctor ℤ (nickel J S)).map_id x
    rw [nickelChange, e, Pair.complexMap'_id]
  rw [dropHead, chisel_exchange, id, id_f, id_comp]

/-- Truncation commutes with coefficients. -/
@[reassoc]
lemma drop_exchange (v : Valid f p p) (w : Valid f q q) (i) :
    dropHead J x k i ≫ exchange J w i =
      exchange J v i ≫ dropHead J y k i := by
  have := epi_chisel J x p i
  rw [← cancel_epi (chisel J x p i), chisel_drop_assoc, chisel_exchange,
    chisel_exchange_assoc, chisel_drop]

end

@[instance_reducible]
def ofProjection {G : Type*} [Category G] [Preadditive G]
    {X Y U V : CochainComplex G ℤ} (a : X ⟶ Y) (b : X ⟶ U) (c : Y ⟶ V)
    (d : ∀ i, U.X i ⟶ V.X i) (e : ∀ i, b.f i ≫ d i = a.f i ≫ c.f i)
    (_epi : ∀ i, Epi (b.f i)) :
    U ⟶ V where
  f := d
  comm' i j _ := by
    rw [← cancel_epi (b.f i), reassoc_of% e, c.comm, a.comm_assoc,
      b.comm_assoc, e]

variable (hp : Taut S (bare x).blocks p) (hq : Taut S (bare y).blocks q)

/-- Change of heads. -/
abbrev coinChange : coinCx J x hp ⟶ coinCx J y hq :=
  ofProjection (nickelChange J f) (shave J x hp) (shave J y hq)
    (exchange J u) (chisel_exchange J u) (epi_chisel J x p)

@[reassoc]
lemma coin_shave :
    shave J x hp ≫ coinChange J u hp hq =
      nickelChange J f ≫ shave J y hq := by
  ext i : 1
  exact chisel_exchange J u i

lemma coin_change :
    (nHx J x ≫ shave J x hp) ≫ coinChange J u hp hq =
      pipeChange J f ≫ (nHx J y ≫ shave J y hq) := by
  rw [assoc, coin_shave, nickel_change_assoc]

variable (k : Coarsen S p q) (hq : Taut S (bare x).blocks q)

lemma coin_drop :
    shave J x hp ≫ coinChange J (coarsenValid x k) hp hq =
      shave J x hq := by
  ext i : 1
  exact chisel_drop J x k i

/-- A head discrepancy descending with change of coefficients goes
to zero under truncation, provided it came from a discrepancy upstairs
that vanishes at the coarser cutoff. -/
lemma drop_vanish (v : Valid f p p) (w : Valid f q q) (i)
    (_mono : Mono (exchange J w i))
    {A : PIP C} (d : A ⟶ (nickelSlots J y).term i) (z : d ≫ chisel J y q i = 0)
    (n : A ⟶ (token J x p).term i)
    (e : n ≫ exchange J v i = d ≫ chisel J y p i) :
    n ≫ dropHead J x k i = 0 := by
  rw [← cancel_mono (exchange J w i), assoc, drop_exchange _ _ _ v, reassoc_of% e,
    chisel_drop, z, zero_comp]

end BSD.P4.Rec.Scribe

/-!
## Recovering head columns from singleton readings
-/

namespace BSD.P4.Rec.Scribe
open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex
open P3.Paired Shore SharedCat Rope Category

variable (B : Basin) {C : Type*} [Category.{1} C] [Abelian C]
  (J : Fog B.R ⥤ C) [J.Additive]
  {S : Finset Nat.Primes} {Y : Primary} (x : Guarded S) (y : Entry S Y)
  {f : (B.fringe x y).obj (B.cape 0) ⟶ (B.lane Y 1).restrict S}
  (gate : B.capeStep x y ≫ (B.give_in D₀ Y first).restrict = f)

include gate

lemma lane_gate (F : Restrict B.R (↑S) ⥤ PIP C) [F.Additive] :
    front B x y F ≫ F.map (B.give_in D₀ Y first).restrict =
      B.lip (B.foam x y F) 0 ≫ F.map f := by
  rw [front, B.wrap_lip, assoc]
  exact congrArg (_ ≫ ·) ((F.map_comp _ _).symm.trans (congrArg F.map gate))

lemma stamp {A : Fog B.R}
    (a : A ⟶ (fog B.R).obj ((B.fringe x y).obj (B.cape 0)).B)
    (b : (glaze J).obj A ⟶ (B.wrap x y (brass J S)).complex.X 1)
    (h : b ≫ B.lip (B.foam x y (brass J S)) 0 = (glaze J).map a) :
    b ≫ (qBrass B J x y).f 1 =
      (glaze J).map ((a ≫ (fog B.R).map f.under.betti) ≫ ((banks (B.lane Y)).sum 1).inr) := by
  rw [qBrass_one, ← assoc (front ..), lane_gate B x y gate, assoc (B.lip ..), ← assoc b, h]
  rw [Functor.map_comp, Functor.map_comp, assoc]
  rfl

omit gate in
private lemma flake_aux {G : Type*} [Category G] [Preadditive G] {A B C D E F H : G}
    (b : A ⟶ B) (l : B ⟶ C) (f : C ⟶ D) (r : C ⟶ E) (s : D ⟶ F) (g : E ⟶ F)
    (i : F ⟶ H) (m : f ≫ s = r ≫ g) (h : b ≫ l ≫ r = 0) :
    b ≫ l ≫ f ≫ s ≫ i = 0 := by
  rw [reassoc_of% m, reassoc_of% h, zero_comp]

lemma flake {A : PIP C} (p : Profile) (v : Holds f (levels S (p 1)) (levels S (p 1)))
    (b : A ⟶ (B.wrap x y (nickel J S)).complex.X 1)
    (h : b ≫ B.lip (B.foam x y (nickel J S)) 0 ≫ splint J _ (levels S (p 1)) = 0) :
    (b ≫ (qNickel B J x y).f 1) ≫ chisel J (B.enter x y) p 1 = 0 := by
  have k :
      (nickelSum J (B.enter x y) 1).inr ≫ chisel J (B.enter x y) p 1 =
        splint J _ (levels S (p 1)) ≫ ((token J (B.enter x y) p).sum 1).inr :=
    Slots.inr_dia (nickelSlots J (B.enter x y)) (token J (B.enter x y) p)
      (fun n => splint J ((B.enter x y).R n) (levels S (p n))) 1
  rw [qNickel_one, ← assoc (front ..), lane_gate B x y gate, assoc b, assoc, k, assoc]
  exact flake_aux b (B.lip (B.foam x y (nickel J S)) 0) ((nickel J S).map f) _ _ _
    ((token J (B.enter x y) p).sum 1).inr (map_splint J v) h

end BSD.P4.Rec.Scribe

end OAI.NumberTheory.BirchSwinnertonDyer
