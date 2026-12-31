module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Muster
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnChef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Vega
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnBylaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Proof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.BandSlowFlip

/-!
# Pilot experiments

F D7–10. We check charges through reserve cohorts (stars, here)
and through sessions with debt. And we prepare single transactions
for further tree physics, including on the pilot Moon samples.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Apothecary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open ZoomCalc Place Aurora
open scoped Classical
variable [Request] [Design] [Forecast] [Zoom] {b : Book}
open Finset

/-!
# Stars at pilot and at wage

A proper nonempty piece doesn't have zero E: to detect a particular leg one can
contrast its head with the head of a missing leg.

For the resonance geography we work at a seat, so the various players have
a common cell and job. A complete piece at E zero, or a proper piece
(with at least two players) at Single, has leg data blazoned together
on a single chit.

Further, there are selection rules for charges under either
pilot or wage conditions. We take advantage of the different
assays in Fuse. At the pilot it's also striking how exact some
of the zeros are.

`Field` in this file packages a star experiment; `Pantry` is
a supply package which we'll also use in other experiments.
Main results:
* `Pantry.inn` (Muffin at wage, Cookie at pilot);
* `Pantry.moon`, `Field.vega` for coherent samples.
-/

section

/-! ## Contrasts -/

section
variable {a : Atlas b} {j : Jar b} {m : Menu} {d : Date b.page}

def contrast (d : Date m) (p : Pixel m) (i n : Part) : Code m K →ₗ[K] K where
  toFun l := l.1 ((moon d p).hit i) (d, .head) - l.1 ((moon d p).hit n) (d, .head)
  map_add' _ _ := add_sub_add_comm ..
  map_smul' _ _ := by rw [smul_sub]; rfl

structure Mark (d : Date b.page) (i : Part) (k : Stem a) : Prop where
  ray : ∃ p, k.r = (moon d p).hit i
  head : k.x (d, .head) ≠ 0

lemma mark {F : Batch a} (h : F.Night d) {i k} (ne : F i k ≠ 0) : Mark d i k where
  ray := (h ne).1
  head := by rcases (h ne).2 with e|e <;> simp [e]

namespace Mark
variable {g : Part} {k : Stem a} (u : Mark d g k)
include u

lemma part : k.r.part = g := by obtain ⟨_, e⟩ := u.ray; rw [e]; rfl

lemma date : k.r.node.date = d := by obtain ⟨_, e⟩ := u.ray; rw [e]; rfl

lemma node : k.r.node = .root k.job := by
  obtain ⟨_, e⟩ := u.ray
  rw [Stem.job, e]
  rfl

lemma kind : k.r.node.kind = .star := by obtain ⟨_, e⟩ := u.ray; rw [e]; rfl

variable [Wire]

lemma contrast_apply (p : Pixel b.page) (i n) :
    contrast d p i n k.code =
      k.page ((moon d p).hit i) (d, .head) - k.page ((moon d p).hit n) (d, .head) := by
  let f := moon d p
  have later (r : Ray b.page) (_ : r.node.job = f.node.job)
      (late : f.node.date < r.node.date) : k.page r = 0 := by
    rw [Stem.page, Ray.put_apply, ite_eq_right]
    rintro rfl
    exact (lt_irrefl d) (by rwa [u.date] at late)
  have read (i) : k.code.1 (f.hit i) (d, .head) =
      k.page (f.hit i) (d, .head) - tap k.page f (d, .head) := by
    change rect k.page _ _ = _
    rw [Wire.law.rect_root f (.inr rfl) later, Pi.sub_apply, Ray.cap_at, ite_eq_left ⟨le_rfl, trivial⟩]
  exact (congrArg₂ (·-·) (read i) (read n)).trans (sub_sub_sub_cancel_right ..)

omit [Wire] in
lemma miss {p : Pixel b.page} {i} (ne : g ≠ i) : k.page ((moon d p).hit i) = 0 := by
  rw [Stem.page, Ray.put_apply, ite_eq_right]
  exact fun e => ne (u.part.symm.trans (congrArg Ray.part e.symm))

lemma blank (p : Pixel b.page) {i n} (ni : g ≠ i) (nn : g ≠ n) :
    contrast d p i n k.code = 0 := by rw [u.contrast_apply, u.miss ni, u.miss nn, sub_self]

lemma spot {p : Pixel b.page} {n} (ne : g ≠ n) (hit : k.r = (moon d p).hit g) :
    contrast d p g n k.code ≠ 0 := by
  rw [u.contrast_apply, u.miss ne, Pi.zero_apply, sub_zero, Stem.page, Ray.put_apply, ite_eq_left hit.symm,
    Ray.cap_at, ite_eq_left ⟨u.date.ge, trivial⟩]
  exact u.head

end Mark

section
variable [Wire] {k : Part → Stem a} {I : Finset Part}
variable (h : ∀ i ∈ I, Mark d i (k i))
include h

lemma test (proper : I ≠ univ) {i} (hi : i ∈ I) :
    ∃ L : Code b.page K →ₗ[K] K, L (∑ i ∈ I, (k i).word).1 ≠ 0 ∧
      ∀ g ∈ I, g ≠ i → L (k g).code = 0 := by
  obtain ⟨n, hn⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr proper)
  obtain ⟨p, hp⟩ := (h i hi).ray
  have blank (g) (hg : g ∈ I) (ne : g ≠ i) : contrast d p i n (k g).code = 0 :=
    (h g hg).blank p ne (ne_of_mem_of_not_mem hg hn)
  refine ⟨contrast d p i n, ?_, blank⟩
  rw [Prod.fst_sum, map_sum, sum_eq_single_of_mem i hi]
  · exact (h i hi).spot (ne_of_mem_of_not_mem hi hn) hp
  exact blank

lemma not_zero (ne : I.Nonempty) (proper : I ≠ univ) :
    (∑ i ∈ I, (k i).word).1 ≠ 0 := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨L, read, -⟩ := test h proper hi
  exact fun z => read (by rw [z, map_zero])

end

/-! ## Resonance geography -/

omit [Zoom] in
lemma ask_eq {q : Ask m} {d : Date m} {p : Pixel m}
    (e : q.node = (moon d p).node) : q = moon d p := by
  rcases q with ⟨n, u⟩
  change n = _ at e
  subst n
  cases u
  rfl

lemma matched {I : Finset Part} {k : Part → Stem a} (ne : I.Nonempty)
    (h : ∀ i ∈ I, Mark d i (k i)) {q : Ask b.page} {x}
    (dated : q.node.Dated x) (c : a.Cell)
    (he : ∀ i ∈ I, k i = leg c q x i) : InTune I (moon d) k := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨p, hp⟩ := (h i hi).ray
  rw [he i hi] at hp
  have eq : q.node = (moon d p).node := congrArg Ray.node hp
  cases ask_eq eq
  exact ⟨p, c, x, dated, he⟩

namespace Seat
variable [Wire] {I : Finset Part} {k : Part → Stem j.a}
variable (h : ∀ i ∈ I, Mark d i (k i))
variable (chair : j.Seating) {s : Show j} (sound : s.Sound)
variable {w : SeatPoint} (sp : ∀ i ∈ I, s.Speaks w (k i))
include h chair sound sp

omit h [Wire] in
lemma common {g} (hg : g ∈ I) (i) (hi : i ∈ I) :
    (k i).c = (k g).c ∧ (k i).job = (k g).job :=
  chair.unique sound sound (sp i hi).active (sp g hg).active

lemma full (all : I = univ) (zero : (∑ i ∈ I, (k i).word).1 = 0) :
    InTune I (moon d) k := by
  subst I
  rw [Prod.fst_sum] at zero
  obtain ⟨-, q, x, -, dated, legs, -⟩ :=
    Wire.law.mixed (s := Set.univ) (by intro _ _ _ _ _; exact Set.mem_univ _) _ _
      (fun i => j.a.lane (k i).c (k i).job)
      (fun i => (h i (mem_univ _)).part) (fun _ => trivial)
      (fun i => (sp i (mem_univ _)).visible)
      (fun i => by rw [(h i (mem_univ _)).date]; exact (h i (mem_univ _)).head)
      ((congrArg _ zero).trans (map_zero _))
  refine matched univ_nonempty h dated (k dims.mark).c (fun i hi => ?_)
  obtain ⟨hr, hx⟩ := legs i
  rw [hr] at hx
  exact Prod.ext (common chair sound sp (mem_univ _) i hi).1 (Prod.ext hr hx)

lemma classify (many : 2 ≤ I.card)
    (clock : (∑ i ∈ I, (k i).word).1 = 0 ∨
      (I ≠ univ ∧ (∑ i ∈ I, (k i).word).1.Single)) :
    InTune I (moon d) k ∧ Fintype.card Part ≤ I.card + 1 := by
  have ne : I.Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) many)
  rcases clock with zero|⟨proper, single⟩
  · have all : I = univ := by_contra fun h' => not_zero h ne h' zero
    exact ⟨full h chair sound sp all zero, by rw [all, card_univ]; exact Nat.le_succ _⟩
  have proper' : Iᶜ.Nonempty :=
    let ⟨i, hi⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr proper)
    ⟨i, mem_compl.mpr hi⟩
  obtain ⟨g, hg⟩ := id ne
  have home := common chair sound sp hg
  have read : (∑ i ∈ I, (k i).word).1.1 = rect (∑ i ∈ I, (k i).page) := by
    rw [Prod.fst_sum, Prod.fst_sum, map_sum]
    rfl
  obtain ⟨-, classify, -⟩ :=
    Wire.law.piece (k g).r.node I (fun i => (k i).r) (fun i => (k i).x) ne proper'
      (fun i hi => by rw [(h i hi).node, (h g hg).node, (home i hi).2])
      (fun i hi => (h i hi).part)
      (fun i hi => (sp i hi).visible)
      (fun i hi => by rw [(h g hg).date]; exact (h i hi).head)
      read
  rcases classify single with one|⟨q, x, i, hc, hn, hd, -, legs, -⟩
  · omega
  rw [← hn] at hd
  refine ⟨matched ne h hd (k g).c ?_, ?_⟩
  · intro j hj
    obtain ⟨hr, hx⟩ := legs j hj
    rw [hr] at hx
    exact Prod.ext (home j hj).1 (Prod.ext hr hx)
  · rw [← card_add_card_compl I, hc, card_singleton]

end Seat

/-- Selecting a leg preserves the launch test: unlike a cut
placement, a star placement doesn't move under the tested shear. -/
lemma sample_at {F : Batch j.a} (h : F.Night d) (i) (k : Stem j.a)
    (hs : Aurora.Sample j (F i)) : Aurora.Sample j (Pi.single k (F i k)) := by
  intro l u q slot young int vis
  by_cases hw : F i k ≠ 0 ∧ ∃ n, l.shift q n = k
  · obtain ⟨ne, n, rfl⟩ := hw
    have z : q.dir l.job = 0 := by
      obtain ⟨_, ray⟩ := (mark h ne).ray
      change l.r = _ at ray
      rw [Stem.job, ray]
      rfl
    apply (hs l u q slot young int vis).congr
    intro t _
    have zb (t) : q.bump t l.job = 0 := by
      funext γ
      simp [Shear.bump, z]
    have eq : l.shift q t = l.shift q n := by
      unfold Stem.shift; rw [zb, zb]
    dsimp only
    rw [eq, Pi.single_eq_same]
  apply (Slow.const 0).congr
  intro t _
  have z : (Pi.single k (F i k) : Kick j.a) (l.shift q t) = 0 := by
    by_cases eq : l.shift q t = k
    · rw [eq, Pi.single_eq_same]
      exact of_not_not fun ne => hw ⟨ne, t, eq⟩
    exact Pi.single_eq_of_ne eq _
  simp [z]

omit [Zoom] in
lemma cap_room (I : Finset Part) (m : Menu) : I.card ≤ m.v 245 := by
  apply (card_le_univ I).trans
  rw [show Fintype.card Part = Rung.order from ZMod.card _]
  exact_mod_cast (show (Rung.order : ℝ) ≤ m.v 245 by eprice [])

lemma pinch {e : Age} {F : Batch j.a} (g : F.Good j e) (h : F.Night d) (k) :
    (F.chooseAt k).Good j e :=
  fun i => ⟨Muster.pin_call (g i).call _, fun blank => sample_at h i _ ((g i).sample blank)⟩

/-! ## Applying the assay -/

open Fuse

section
variable {I : Finset Part} {k : Part → Stem a}

lemma spotted : Spotted (fun i => lot (k i)) I :=
  fun _ _ e => by cases e

/-- If lots on marked legs form an accord, they belong to a single chip. -/
lemma chip (ne : I.Nonempty) (marks : ∀ i ∈ I, Mark d i (k i))
    {c h z} (aok : Accord (fun i => lot (k i)) I c h z) :
    InTune I (moon d) k ∧ ∀ i ∈ I, a.birth c h.node = a.rho (k i).c := by
  have eq (i) (hi : i ∈ I) : k i = leg c h z i := by
    have hit : (k i).r = h.hit (k i).r.part := aok.hit i hi
    rw [(marks i hi).part] at hit
    obtain ⟨cell, payload⟩ := Prod.mk.inj (Option.some.inj (aok.spot i hi))
    change (k i).x = (k i).r.cap z at payload
    rw [hit] at payload
    exact stem_eq cell hit payload
  refine ⟨matched ne marks aok.dated c eq, fun i hi => ?_⟩
  have root := (marks i hi).node
  rw [eq i hi] at root ⊢
  change h.node = _ at root
  rw [Atlas.birth, root]
  rfl

end

lemma word_int [Wire] {s : Show j} (ven : j.a.Venue) {g : Kick j.a}
    (h : s.Contract g) {k} (ne : g k ≠ 0) : CartInt k.word := by
  have hp : CartInt k.page := (Wire.law.int_slate _).mpr <| by
    intro r i
    rw [Stem.page, Ray.put_apply]
    split
    · rw [Ray.cap_at]
      split
      · exact (h.call.setUp.fit ne).budget.int i
      · exact IntK.zero
    · exact IntK.zero
  exact cartInt_prod.mpr ⟨Wire.law.int_wire (ven.int _ _) hp, Wire.law.int_copy hp⟩

section
variable [Size] [Socket] {o : Office b} {e : Age} {k : Part → Stem o.a}
variable {v : Part → Packet b.page}

/-- Pilot test. -/
lemma flash_fee [Wire] (s : Fuse.Scene o) (ev : e.Valid b) (marks : ∀ i, Mark d i (k i))
    (fund : ∀ i, Issued o e (lot (k i)) 0 (v i))
    {p} (walk : Walk b p) {w} (wp : w.2.2 = b.ann.pocketChart p)
    (flash : Flash o e 0 v univ w 0) :
    InTune univ (moon d) k ∧ ∀ i, High (2*b.d) (o.a.depth (o.a.rho (k i).c) - p 2) := by
  have base : Base o e 0 False :=
    ⟨PureTone.zero, fun _ ne => (ne (by rw [seats_zero]; rfl)).elim⟩
  obtain ⟨c, h, z, ok, pit⟩ :=
    (flash.full (g := fun i => lot (k i)) s ev base (fun i _ => fund i)
      card_part.le (Or.inl channel_zero) False.elim).2.2 spotted
  obtain ⟨match_, born⟩ := chip univ_nonempty (fun i _ => marks i) ok
  refine ⟨match_, fun i => ?_⟩
  have hp := s.pit_depth ev pit
  have lt : b.d < 2*b.d := by eprice [s.tariff.f]
  rw [wp, s.geometry.aperture.level (walk.2.high lt), born i (mem_univ i)] at hp
  rw [← neg_sub]; exact hp.neg

end

end

/-! ## Supplies -/

open Fuse

variable [Size] [Socket] {o : Office b} {d : Date b.page}

/-- Supplies for working both star shifts and payment orders. -/
structure Pantry (o : Office b) : Prop where
  scene : Fuse.Scene o
  licence : Licence o
  stock : Fuse.Stock o
  bridge {j : ℕ} : 0 < j → j ≤ Rung.steps b.page → Bridge o j
  kettle {s : Show o.toJar} : s.Valid → s.program.stage ≠ .idle → Kettle o s
  dye {s : Show o.toJar} : s.Valid → Dye o s
  truck : Truck o
  raft {e : Age} : e.Valid b → e.stage ≠ .idle → e.j ≤ Rung.steps b.page → Raft o e
  nugget {s : Show o.toJar} : s.Valid →
    ∀ {σ : Type} [Finite σ] {p : Sample b.page σ} {w : σ → Label b.page},
      p.t ≠ .full →
      (∀ i, (o.house s .warm).Wave (p.seed i)) →
      (∀ i, ∃ r, Price r (p.seed i)) →
      (∀ i, CartInt (w i)) →
      (∀ i, Color LinearMap.id (w i) (p.seed i)) →
      Ore.Nugget o s p w

namespace Pantry
variable (h : Pantry o)
include h

lemma pos : 0 < b.f := h.scene.tariff.f

lemma seating : o.Seating := h.scene.geometry.seating

lemma timed {e : Age} (ev : e.Valid b) : (e.showing o.toJar).Valid :=
  ev.showing h.pos _

lemma thermal {s : Show o.toJar} (v : s.Valid) {t} (ne : t ≠ .full) :
    Thermal o s .warm t :=
  h.licence.thermal v trivial ne

end Pantry

/-- Heater locality (for y and density with mac-none retention)
transmits a speaking requirement from input to output. -/
lemma audible (P : Pantry o) {e : Age} (ev : e.Valid b) {σ : Type} [Finite σ]
    {v : σ → Packet b.page} {I : Finset σ} (w : Afloat o e v I) {z l} (cl : CartInt l)
    (ne : Packet.seats (flotilla o v I).y z l ≠ 0 ∨ Packet.seats (flotilla o v I).F z l ≠ 0)
    {i} (hi : i ∈ I) {k}
    (h : ∀ ⦃d l⦄, CartInt l → (v i).seats d l ≠ 0 → (e.showing o.toJar).Speaks d k) :
    (e.showing o.toJar).Speaks z k := by
  obtain ⟨X, ⟨_, c, n⟩, close⟩ :=
    ((w.support cl ne i hi).and_eventually (eventually_high_nhdsZ (100*b.d))).exists
  apply P.scene.speaks_close ev (h c n)
  rw [← neg_sub]; apply High.neg
  rw [high_prod_iff, high_prod_iff]
  simpa [High.zero] using close

/-! ## Stars -/

/-- A star placement ready for the Inn. -/
structure Field (o : Office b) (e : Age) (d : Date b.page) (F : Batch o.a) : Prop where
  pantry : Pantry o
  valid : e.Valid b
  stage : e.stage ≠ .idle
  le : e.j ≤ d.val
  good : F.Good o.toJar e
  night : F.Night d

namespace Field
variable {e : Age} {F : Batch o.a}
variable (h : Field o e d F)
include h

lemma last : e.j ≤ Rung.steps b.page :=
  h.le.trans (Nat.le_of_lt_succ d.isLt)

lemma raft : Raft o e := h.pantry.raft h.valid h.stage h.last

lemma time : (e.showing o.toJar).Valid := h.pantry.timed h.valid

lemma kettle : Kettle o (e.showing o.toJar) := h.pantry.kettle h.time h.stage

lemma chooseAt (k) : (F.chooseAt k).Good o.toJar e :=
  pinch h.good h.night k

lemma foot {i k} (ne : F i k ≠ 0) : Mark d i k := mark h.night ne

lemma fresh {i k} (ne : F i k ≠ 0) : e.j ≤ k.r.node.date.val := (h.foot ne).date.symm ▸ h.le

lemma prompt [GenericTheory] [IntegrationTheory] {i k} (ne : F i k ≠ 0) :
    Prompt o e k (F i k) where
  fresh := h.fresh ne
  visible := ((h.good i).call.setUp.fit ne).visible
  head := by rw [(h.foot ne).date]; exact (h.foot ne).head
  price := let ⟨q, p⟩ := contractCost (h.good i); ⟨q, p k⟩
  contract := h.chooseAt (fun _ => k) i

end Field

/-! ### Wage -/

section
variable {F : Batch o.a} {j : ℕ} {u : Packet b.page}

lemma photo_ne {I : Finset Part} (ne : I.Nonempty)
    {v} (eq : ∀ i ∈ I, v i = F.HP o u j i)
    {r z l} (nz : dueQuote o u j I r z l F ≠ 0) :
    due o r (photo o u v I) ≠ 0 := by
  rw [photo, ite_eq_left ne, jet, mold_on _ _ _ eq]
  exact fun zero => nz (by rw [dueQuote, jet, zero, seats_zero]; rfl)

variable [GenericTheory] [IntegrationTheory]

lemma Field.muffin (h : Field o (.wage j true) d F) (pos : 0 < j)
    (cap : Captain o (.wage j true) u) :
    Muffin o j d F u := by
  have tier : Tier b (.wage j true) := ⟨h.valid, pos, h.last⟩
  have spend {i k} (ne : F i k ≠ 0) :=
    h.pantry.stock.spend tier cap (h.prompt ne)
  have assess {k : Part → Stem o.a} (a : ∀ i, F i (k i) ≠ 0) :
      Assessment o (.wage j true) u ((F.chooseAt k).HP o u j) univ (fun i => lot (k i)) :=
    h.pantry.stock.assess _ _ tier cap (fun i => spend (a i)) card_part.le
  refine ⟨⟨h.chooseAt, ?_⟩, ?_, spend, ?_, ?_⟩
  · intro k a p walk w nz
    obtain ⟨_, _, _, ok, high⟩ :=
      ((assess a).bill (w := w) walk (by rw [billow, ite_eq_left univ_nonempty]; exact nz)).2.2 spotted
    obtain ⟨match_, born⟩ := chip univ_nonempty (fun i _ => h.foot (a i)) ok
    refine ⟨match_, fun i => ?_⟩
    rw [← born i (mem_univ i), ← neg_sub]
    exact high.neg
  · intro i
    have bridge := h.pantry.bridge pos h.last
    have seed := bridge.seed (h.good i) (fun _ => h.fresh)
    exact (bridge.release cap.floor cap.kin seed).fresh
  · intro k r a z l nz
    -- Pad the assessment by any leg.
    let I := univ.erase r
    have card : I.card + 1 = dims.order :=
      (card_erase_add_one (mem_univ r)).trans card_part
    have ne : I.Nonempty := card_pos.mp (by have := dims.big; omega)
    let H := (F.chooseAt k).HP o u j
    obtain ⟨p, hp⟩ := id ne
    let f i := if i ∈ I then i else p
    have fix (i) (hi : i ∈ I) : f i = i := ite_eq_left hi
    have inside (i) : f i ∈ I := by unfold f; split <;> assumption
    have assess' : Assessment o (.wage j true) u (fun i => H (f i)) I (fun i => lot (k (f i))) :=
      h.pantry.stock.assess _ _ tier cap (fun i => spend (a _ (inside i))) (by omega)
    obtain ⟨_, _, _, ok⟩ := (assess'.fresh (photo_ne ne
      (fun i hi => congrArg H (fix i hi)) nz)).2.2 card spotted
    obtain ⟨q, c, x, dated, hits⟩ :=
      (chip ne (k := fun i => k (f i)) (fun i hi => by rw [fix i hi]; exact h.foot (a i hi)) ok).1
    exact ⟨q, c, x, dated, fun i hi => (congrArg k (fix i hi).symm).trans (hits i hi)⟩
  · intro k a z l nz
    obtain ⟨_, _, _, ok⟩ :=
      ((assess a).host (photo_ne univ_nonempty (fun _ _ => rfl) nz)).2 spotted
    exact (chip univ_nonempty (fun i _ => h.foot (a i)) ok).1

end

/-! ### Pilot -/

omit [Socket] in
lemma moving_zero : b.Moving 0 := by
  intro _ _ _ _ _ _ _ _ _
  simp

namespace Field
variable {e : Age} {F : Batch o.a}
variable (h : Field o e d F) (k : Part → Stem o.a)

abbrev sample (o : Office b) (e : Age) (F : Batch o.a) (k) := (F.chooseAt k).moonPack o e.j
local notation "p" => sample o e F k
local notation "s" => e.showing o.toJar

structure Leaf (o : Office b) (e : Age) (F : Batch o.a) (k : Part → Stem o.a) (i : Part) : Prop where
  skiff : Skiff o e ((sample o e F k).seed i)
  speaks : Routed (fun d l => (e.showing o.toJar).Speaks d (k i) ∧ l = (k i).word)
    ((sample o e F k).seed i)
  issued : F i (k i) ≠ 0 → Issued o e (lot (k i)) 0 ((sample o e F k).seed i)
  release : F i (k i) ≠ 0 →
    Ore.Release o (e.showing o.toJar) (sample o e F k) (.mac (some e.j)) i
      (o.seed ((F.chooseAt k) i))

include h

lemma thermal : Thermal o s .warm (.mac none) :=
  h.pantry.thermal h.time (by nofun)

lemma fire : FireLaw o s (foam o e.j 0) := h.kettle.foam h.thermal.zero _

lemma fuel (i) : MetB (o.hearth e) ((p).seed i) := h.fire.fuel (h.chooseAt k i)

lemma moves (i) : b.Moving ((p).seed i) :=
  h.kettle.foam_moves h.thermal.zero moving_zero (h.chooseAt k i) _

lemma silent {i} (z : F i (k i) = 0) : (p).seed i = 0 := by
  change foam o e.j 0 (Pi.single (k i) (F i (k i))) = 0
  rw [z, Pi.single_zero, h.fire.zero]

variable [GenericTheory] [IntegrationTheory]

lemma leaf (i) : Leaf o e F k i := by
  by_cases z : F i (k i) = 0
  · refine ⟨⟨h.fire.wave (h.chooseAt k i), (h.fuel k i).bd, ?_⟩, ?_, fun g => (g z).elim,
      fun g => (g z).elim⟩ <;>
      rw [h.silent k z] <;> exact Routed.zero
  have kind := (h.foot z).kind
  obtain ⟨a, b, c, d⟩ := h.raft.pulse (h.prompt z) (fun _ => kind) (by rw [kind]; nofun)
  exact ⟨b, c, fun _ => a, fun _ => ⟨d (p).seed i rfl⟩⟩

lemma color (i) : Color LinearMap.id (k i).word ((p).seed i) :=
  fun _ _ c n => ((h.leaf k i).speaks c n).2

lemma afloat {I : Finset Part} (ne : I.Nonempty) : Afloat o e (p).seed I :=
  h.raft.afloat (fun i => (h.leaf k i).skiff) ne

lemma dyed (I) :
    Dyed o LinearMap.id (∑ i ∈ I, (k i).word) ((p).grit o.rig I)
      (ticketRet o (.mac none) 0 (p).seed I) :=
  (h.pantry.dye h.time).color (τ := .warm) trivial (by nofun)
    h.thermal.zero.met .zero
    (fun i => (h.fuel k i).met) (fun i => (h.fuel k i).bd)
    (fun _ _ _ n => (n (by rw [seats_zero]; rfl)).elim)
    (h.color k) I

lemma hit {I : Finset Part} (ne : I.Nonempty) {z l} (c : CartInt l)
    (n : Packet.seats ((p).grit o.rig I).y z l ≠ 0 ∨
      Packet.seats ((p).grit o.rig I).F z l ≠ 0) :
    l = ∑ i ∈ I, (k i).word ∧ ∀ i ∈ I, (s).Speaks z (k i) :=
  ⟨n.elim ((h.dyed k I).y c) ((h.dyed k I).F c),
    fun i hi => audible h.pantry h.valid (h.afloat k ne) c n hi
      (fun _ _ cl nz => ((h.leaf k i).speaks cl nz).1)⟩

variable [Wire]

omit [GenericTheory] [IntegrationTheory] in
lemma word_ne {I : Finset Part} (a : ∀ i ∈ I, F i (k i) ≠ 0)
    (ne : I.Nonempty) (proper : I ≠ univ) :
    ∑ i ∈ I, (k i).word ≠ 0 :=
  fun z => not_zero (fun i hi => h.foot (a i hi)) ne proper (congrArg Prod.fst z)

lemma ice {I : Finset Part} (ne : I.Nonempty) (proper : I ≠ univ)
    (a z) (hz : z ∈ o.oracle.Ω) :
    ((p).grit o.rig I).J a z = 0 := by
  by_cases act : ∀ i ∈ I, F i (k i) ≠ 0
  · exact (h.dyed k I).J (h.word_ne k act ne proper) a hz
  · push Not at act
    obtain ⟨i, hi, dead⟩ := act
    exact (h.thermal.J a hz).eq_zero h.thermal.zero (h.fuel k) hi (h.silent k dead)

lemma cookie : Cookie o e d F where
  chooseAt := h.chooseAt
  fee := by
    intro g a _ walk _ n
    obtain ⟨_, wp, flash⟩ := (h.afloat g univ_nonempty).fee (h.moves g) walk n
    exact flash_fee h.pantry.scene h.valid (fun i => h.foot (a i))
      (fun i => (h.leaf g i).issued (a i)) walk wp flash
  proper g := h.ice g
  dews := by
    intro I g many a _ _ c clock n
    obtain ⟨rfl, sp⟩ := h.hit g (card_pos.mp (by omega)) c n
    exact ⟨rfl, Seat.classify (fun i hi => h.foot (a i hi)) h.pantry.seating h.time.sound
      sp many clock⟩

end Field

lemma Pantry.inn [GenericTheory] [IntegrationTheory] [Wire] (P : Pantry o) : Inn o where
  pilot v stage le good night := Field.cookie ⟨P, v, stage, le, good, night⟩
  wage {j d _ _} pos le good night cap :=
    Field.muffin ⟨P, Age.wage_valid pos (le.trans (Nat.le_of_lt_succ d.isLt)) _, by nofun,
      le, good, night⟩ pos cap

/-! ## Coherent meetings -/

open Ore

lemma silent_full {e : Age} {σ : Type} [Finite σ]
    {v : σ → Packet b.page} {I : Finset σ} (a : Afloat o e v I)
    {w : σ → Label b.page} (many : 2 ≤ I.card)
    (pure : Ore.Pure w I (flotilla o v I).y) (zero : ∑ i ∈ I, w i = 0) :
    (flotilla o v I).y = 0 :=
  a.mute many (fun _ _ c n => (pure.label c n).trans zero)

lemma meeting (P : Pantry o) {m : Moon o} (r : m.Right) : Field o m.e m.d m.F :=
  ⟨P, r.valid, r.stage, r.le, r.good, r.night⟩

lemma Pantry.moon [GenericTheory] [IntegrationTheory] [Wire]
    (P : Pantry o) {m : Moon o} (r : m.Right) (zero : m.label univ = 0) :
    m.Oar := by
  have h := meeting P r
  have nug : Nugget o m.showtime m.sample (fun i => (m.key i).word) :=
    P.nugget h.time (by nofun)
      (fun i => (h.leaf m.key i).skiff.wave)
      (fun i => (h.leaf m.key i).skiff.bd)
      (fun i => word_int P.scene.venue (r.good i) (r.active i))
      (h.color m.key)
  refine ⟨nug, silent_full (h.afloat m.key univ_nonempty) ?_ (nug.met univ_nonempty) zero,
    h.chooseAt m.key, fun i => (h.leaf m.key i).release (r.active i),
    (chip_bound P.pos h.time.sound r.good (I := univ) (by simp)
      r.dated (c := m.c) (fun i _ => r.active i)).2⟩
  rw [card_part]
  have := dims.big
  omega

/-! ### Reading Hamiltonian profiles -/

lemma beam_label [FourierTheory] {w f} (harm : Harmonic o w f) (cw : CartInt w)
    {d : SeatPoint} {q l} (hz : (d.2.2, q) ∈ o.oracle.Ω)
    (cl : CartInt l) (ne : Vega.beam f q d l ≠ 0) :
    l = w := by
  let v := f d.1 (pack (0, d.2.1), d.2.2, q)
  change fourierCoeffZ
    (fun z => f d.1 (pack (z, d.2.1), d.2.2, q)) l ≠ 0 at ne
  have eq : (fun z => f d.1 (pack (z, d.2.1), d.2.2, q)) = fun z => waveZ w z • v :=
    funext (harm d.1 d.2.1 hz)
  by_contra e
  exact ne (by rw [eq, fourierCoeffZ_waveZ_smul v cw cl, ite_eq_right e])

section
variable {e : Age}

/-- When a test fires, demand that a particular key speaks here. -/
def screen {j : Jar b} (s : Show j) (k : Stem j.a) (L : Code b.page K →ₗ[K] K)
    (d : SeatPoint) (l : Label b.page) : Prop :=
  L l.1 ≠ 0 → s.Speaks d k

lemma mesh (P : Pantry o) (ev : e.Valid b) (k L) :
    Mesh (e.showing o.toJar) (.mac none) (screen (e.showing o.toJar) k L) where
  zero _ n := (n (map_zero _)).elim
  add {d l m} _ _ _ _ h h' n := by
    by_cases z : L l.1 = 0
    · exact h' (by rwa [Prod.fst_add, map_add, z, zero_add] at n)
    exact h z
  fixed := by
    refine ⟨100*b.d+1, fun x y hp a θ => ?_⟩
    have high : High (100*b.d) ((a, θ, y) - (a, θ, x)) := by
      rw [high_prod_iff, high_prod_iff]
      simpa [High.zero] using hp.high (lt_add_one _)
    funext l
    exact propext ⟨fun h n => P.scene.speaks_close ev (h n) high,
      fun h n => P.scene.speaks_close ev (h n) (by rw [← neg_sub]; exact high.neg)⟩
  band _ _ _ _ _ := by simp [screen]
  ride r := False.elim r.release

namespace Field
variable [Wire] [GenericTheory] [IntegrationTheory] [FourierTheory]
variable {F : Batch o.a} (h : Field o e d F) (k : Part → Stem o.a)
variable (a : ∀ i, F i (k i) ≠ 0)
include h a

lemma speck {I} (proper : I ≠ univ) {f}
    (harm : Harmonic o (∑ i ∈ I, (k i).word) f)
    (carry : ∀ ⦃ok⦄, Carried o ok ((sample o e F k).grit o.rig I) → Rigging o ok f) :
    Vega.Speck o e k I f := by
  intro d q l hz c n
  have int : CartInt (∑ i ∈ I, (k i).word) :=
    sum_induction _ _ (fun _ _ => CartInt.add) CartInt.zero
      (fun i _ => word_int h.pantry.scene.venue (h.good i) (a i))
  obtain rfl := beam_label harm int hz c n
  refine ⟨rfl, fun i hi => ?_⟩
  obtain ⟨L, read, blank⟩ := test (fun g _ => h.foot (a g)) proper hi
  have carried : Carried o (screen (e.showing o.toJar) (k i) L)
      ((sample o e F k).grit o.rig I) := by
    refine h.pantry.truck.mesh h.time (by nofun) (mesh h.pantry h.valid _ _)
      h.thermal.zero (h.fuel k) Routed.zero ?_
    intro g hg z l c ne fired
    obtain ⟨sp, rfl⟩ := (h.leaf k g).speaks c ne
    by_cases eq : g = i
    · rwa [← eq]
    exact (fired (blank g hg eq)).elim
  have sp := carry carried hz c n read
  exact ⟨sp.active, sp.hit⟩

lemma vega [ButterflyTheory] (cap : b.page.v 245 ≤ o.rig.cap) :
    Vega o e (sample o e F k) k where
  graded I := (h.thermal.mold h.thermal.zero (h.fuel k) I).graded
  gleam I := h.thermal.lit.gleam (h.thermal.paid h.thermal.zero)
    (fun i => h.thermal.wild (h.fuel k i)) (by rw [Packet.spill, Packet.split_zero]; rfl)
    ((cap_room I _).trans cap)
  vanishes ne proper ℓ _ _ hz := (h.dyed k _).V ℓ (h.word_ne k (fun i _ => a i) ne proper) _ hz
  optics _ proper :=
    ⟨h.speck k a proper ((h.dyed k _).H rfl) (fun _ c => c.beam),
      fun ℓ => h.speck k a proper ((h.dyed k _).G ℓ rfl) (fun _ c => c.ray ℓ)⟩
  metric ne _ _ _ c n i hi :=
    let sp := (h.hit k ne c (.inl n)).2 i hi
    ⟨sp.active, sp.hit⟩

end Field

end

lemma pantry [Charter] [Archery] [KettleTheory] {i z o} (h : Office.Honest i z o) :
    Pantry o where
  scene := KettleTheory.scene h
  licence := h.licence
  stock := KettleTheory.stock h
  bridge := KettleTheory.bridge h
  kettle := KettleTheory.kettle h
  dye := KettleTheory.ebb h
  truck := KettleTheory.truck h
  raft := KettleTheory.raft h
  nugget := KettleTheory.nugget h

end

/-!
# Charging a receipt

We pass between raw pitches (additive under the responses
at the pilot) and ledger-relative pitches used when taking payments.
Deducing the packing statement for pilot charges from reach
and a raw pitch equation, we contribute `Span` through `Bylaw`.

We also verify pilot-sample rules in `Ore.Wager.Oar`.
-/

variable [E.Size] [Socket]
open Ore Fuse Trade

section

variable (o : Office b)

def Pitch (d : SeatPoint) (l : Label b.page) (ζ ω : K) : Prop :=
  channel l.1 ∈ Kin.ret ∧ coin o d.2.2 l.1 + ζ * b.mz = ω

variable {o} {d : SeatPoint} {ζ ω : K} {e : Age} {k : Stem o.a}

omit [Socket] in
lemma Pitch.zero (eq : ζ * b.mz = ω) : Pitch o d 0 ζ ω :=
  ⟨.inl channel_zero, by change coin o _ 0 + _ = _; rw [coin_zero, zero_add, eq]⟩

omit [Socket] in
lemma Pitch.speaks (s : Fuse.Scene o) (v : e.Valid b) (hk : (e.showing o.toJar).Speaks d k)
    (eq : o.a.coin k.c k.r k.x + ζ * b.mz = ω) : Pitch o d k.word ζ ω :=
  ⟨s.retained v hk, (congrArg (· + _) (s.coin_eq v hk)).trans eq⟩

lemma tuned_iff {f : Packet b.page}
    (h : ∀ ⦃d l⦄, CartInt l → f.seats d l ≠ 0 → Pitch o d l ζ ω) :
    PureTone o f ζ ↔ Sings f ω := by
  constructor
  · intro hp d l hl t
    by_cases q : Pitch o d l ζ ω
    · rw [hp hl q.1, q.2]
    have z := of_not_not fun hz => q (h hl hz)
    have z' : f.seats (north d t) l = 0 := of_not_not fun hz => q (h (d := north d t) hl hz)
    rw [z, z', smul_zero]
  · intro hn l hl _ d t
    rw [hn _ hl]
    by_cases z : f.seats d l = 0
    · rw [z, smul_zero, smul_zero]
    rw [(h hl z).2]

end

variable {o : Office b} {p : Pod o.toJar}

lemma pack_due (r : p.Right) (L : Latch o p.age) (hn : p.ζ ≠ 0)
    {f : Packet b.page} {l ω}
    (t : ∀ d, p.Reaches d → Pitch o d l p.ζ ω)
    (hf : Cabin o p.age f) (pitch : Sings f ω)
    (supp : ∀ ⦃d l'⦄, CartInt l' → f.seats d l' ≠ 0 → l' = l ∧ p.Reaches d) (k) :
    Packs o p l (due o k f) := by
  have tone : PureTone o f p.ζ := by
    refine (tuned_iff ?_).mpr pitch
    intro d l hl z
    obtain ⟨rfl, hd⟩ := supp hl z
    exact t d hd
  rw [due, L.off_pay_of_pure hf r.int hn tone]
  have hp := L.pay_law.closed hf
  refine ⟨(L.keep_law k).closed hp, ?_, L.pure_keep hp (L.pure_pay hf r.int tone) k, ?_⟩
  · rw [L.tt_keep hp, L.tt_pay hf]
  · intro d l hl nz
    apply supp hl
    intro z
    exact nz (by rw [L.out_keep hp _ _ hl, L.out_pay hf _ hl, z, fig_zero, ite_self])

/-! ## Wages -/

variable {n : Node b.page} (w : Wager o n)

structure Stand : Prop where
  pantry : Pantry o
  clasp : Clasp o
  awning : Awning o
  adm : Admitted o.toJar n w.s

namespace Stand
variable {w} (h : Stand w)
include h

lemma tier : Tier b w.day :=
  have last : n.date.val ≤ Rung.steps b.page := Nat.le_of_lt_succ n.date.isLt
  ⟨Age.wage_valid h.adm.pos last _, h.adm.pos, last⟩

lemma license : License o n w.s := h.pantry.stock.license h.adm

lemma right : w.pod.Right := h.license.right

lemma raft : Raft o w.day := h.pantry.raft h.tier.valid (by nofun) h.tier.last

lemma now : w.showtime.Valid := h.pantry.timed h.tier.valid

lemma bridge : Bridge o n.date.val := h.pantry.bridge h.tier.pos h.tier.last

lemma cap : Captain o w.day 0 := h.bridge.cap h.bridge.zero

lemma reach (e : Edge n.kind) {d} (all : ∀ p, w.showtime.Speaks d (w.spoke (dims.hit e p))) :
    w.pod.Reaches d :=
  have pit : Pit o w.day d w.s.cell n := h.pantry.scene.pit_of_hits (n.ask e)
    (fun i => speaks_present (all i))
  (h.clasp.pin h.right).active_iff.mpr ⟨pit.active, pit.wing.2.2⟩

lemma nonzero : w.pod.ζ ≠ 0 := h.adm.eligible.fits.pos.ne'

lemma cart (i) : CartInt (w.stamp i) :=
  (h.clasp.file h.right (h.license.positive w.t i)).cart

lemma uncut : n.kind ≠ .cut := by
  have k : n.kind = .loom ∨ n.kind = .pair := h.right.kind
  rcases k with k | k <;> rw [k] <;> nofun

end Stand

structure Petal (f : Packet b.page) (l : Label b.page) (ω : K) : Prop where
  skiff : Skiff o w.day f
  cabin : Cabin o w.day f
  cart : CartInt l
  color : Color LinearMap.id l f
  sings : Sings f ω

section
variable {σ : Type} (v : σ → Packet b.page) (l : σ → Label b.page) (ω : σ → K)

/-- An experiment at pilot. Besides the individual ingredients (petals), we have a
collective support guarantee: one entire edge must sing out (i.e. speak) if we're
hearing all the petals. Thus we can force reach. -/
structure Flower : Prop where
  stand : Stand w
  petal (i) : Petal w (v i) (l i) (ω i)
  edge : ∃ e, ∀ p, ∃ i, Routed (fun d _ => w.showtime.Speaks d (w.spoke (dims.hit e p))) (v i)

variable [Finite σ]

abbrev cuts : Sample b.page σ := ⟨.mac none, v⟩

namespace Flower
variable {w v l ω} (h : Flower w v l ω)
include h
variable {I : Finset σ}

lemma afloat (ne : I.Nonempty) : Afloat o w.day v I :=
  h.stand.raft.afloat (fun i => (h.petal i).skiff) ne

lemma nugget : Nugget o w.showtime (cuts v) l :=
  h.stand.pantry.nugget h.stand.now (by nofun)
    (fun i => (h.petal i).skiff.wave)
    (fun i => (h.petal i).skiff.bd)
    (fun i => (h.petal i).cart)
    (fun i => (h.petal i).color)

lemma song (ne : I.Nonempty) :
    let y := flotilla o v I
    let ζ := ∑ i ∈ I, ω i
    Sings y.y ζ ∧ Sings y.F ζ :=
  (h.afloat ne).chord rfl (fun i => (h.petal i).cabin) (fun i => (h.petal i).sings)

lemma cabins (ne : I.Nonempty) :
    Cabin o w.day (flotilla o v I).y ∧ Cabin o w.day (flotilla o v I).F :=
  (h.afloat ne).cabin rfl (fun i => (h.petal i).cabin)

omit [Finite σ] in
lemma int (I : Finset σ) : CartInt (∑ i ∈ I, l i) :=
  sum_induction _ _ (fun _ _ => CartInt.add) CartInt.zero (fun i _ => (h.petal i).cart)

lemma gemmed : Gemmed o w.day (cuts v) l ω where
  toNugget := h.nugget
  cabY ne := ⟨(h.cabins ne).1, fun _ => (h.song ne).1 _ (h.int _)⟩
  cabF ne := ⟨(h.cabins ne).2, fun _ => (h.song ne).2 _ (h.int _)⟩
  full I many :=
    have ne := card_pos.mp (lt_of_lt_of_le (by decide) many)
    silent_full (h.afloat ne) many (h.nugget.met ne)

lemma packs (ne : I.Nonempty) (all : ∀ i, i ∈ I) {L} (total : ∑ i ∈ I, l i = L)
    (pitch : ∀ d, w.pod.Reaches d → Pitch o d L w.pod.ζ (∑ i ∈ I, ω i)) :
    Packs o w.pod L (due o (.host n.date.val) (flotilla o v I).F) := by
  refine pack_due h.stand.right (h.stand.clasp.latch h.stand.tier.valid rfl)
    h.stand.nonzero pitch (h.cabins ne).2 (h.song ne).2 ?_ _
  intro d k c nz
  obtain ⟨e, he⟩ := h.edge
  refine ⟨((h.nugget.den ne).label c nz).trans total, h.stand.reach e fun p => ?_⟩
  obtain ⟨i, r⟩ := he p
  exact audible h.stand.pantry h.stand.tier.valid (h.afloat ne) c (.inr nz) (all i) r

end Flower
end

/-! ## Positive leaf -/

abbrev up := Trade.play o 0 n w.s w.t

structure Lifted (i : Leg n.kind) (f : Spark) : Prop where
  petal : Petal w (up w i f) (w.stamp i) (w.hz i)
  speaks : Routed (fun d _ => w.showtime.Speaks d (w.spoke i)) (up w i f)
  release {σ : Type} [Finite σ] (v : σ → Packet b.page) (p) :
    v p = up w i f → Release o w.showtime (cuts v) (.mac (some n.date.val)) p (o.seed (w.tap i f))

variable {w}

lemma Stand.lifted (h : Stand w) (i) {f} (hf : Tender b n.date.val f) : Lifted w i f := by
  have pr := h.license.prompt w.t i hf
  obtain ⟨issue, skiff, r, rel⟩ := h.raft.pulse pr (by nofun) h.uncut
  have spent := h.pantry.stock.spend h.tier h.cap pr
  refine ⟨⟨skiff, spent.chalet.cabin, h.cart i, fun _ _ c z => (r c z).2,
    (tuned_iff ?_).mp issue.tone⟩, fun _ _ c z => (r c z).1, fun v p eq => ⟨rel v p eq⟩⟩
  intro d l c z
  obtain ⟨sp, rfl⟩ := r c z
  exact Pitch.speaks h.pantry.scene h.tier.valid sp (by rw [zero_mul, add_zero]; rfl)

lemma Stand.polygon (h : Stand w) (e) {F} (hf : ∀ i, Tender b n.date.val (F i)) :
    Flower w (wSeeds o 0 n w.s w.t e F) (w.stamp ∘ dims.hit e) (w.hz ∘ dims.hit e) :=
  ⟨h, fun i => (h.lifted _ (hf i)).petal, e, fun p => ⟨p, (h.lifted _ (hf p)).speaks⟩⟩

/-! ## Reverse leaf -/

namespace Stand
variable (h : Stand w)
include h

lemma drawn (i) {d} (hd : w.pod.Ready d) :
    Drawn o n w.s w.t i (lay o n w.s w.t i d) :=
  h.pantry.stock.lay _ _ h.adm hd

lemma debt (i) {d} (hd : w.pod.Ready d) :
    Petal w (lay o n w.s w.t i d) (-w.stamp i) (w.s.cash * b.mz - w.hz i) := by
  have q := h.drawn i hd
  have eq : (owed o n w.s w.t i).word = -w.stamp i := (w.spoke i).word_flip
  refine ⟨h.raft.fresh rfl q.chalet, q.chalet.cabin, (h.cart i).neg,
    fun _ _ c z => (q.packs.supp c z).1.trans eq, (tuned_iff ?_).mp q.packs.tone⟩
  intro d' l c z
  obtain ⟨rfl, reach⟩ := q.packs.supp c z
  have sp := h.awning.speaks h.right (h.license.title w.t i) reach
  refine Pitch.speaks h.pantry.scene h.tier.valid sp ?_
  rw [sub_eq_neg_add]
  exact congrArg (· + _) (neg_dotProduct (w.spoke i).x _)

lemma duet (i) {d f} (hd : w.pod.Ready d) (hf : Tender b n.date.val f) :
    Flower w (kSeeds o 0 n w.s w.t i d f)
      (fun p => bif p then -w.stamp i else w.stamp i)
      (fun p => bif p then w.s.cash * b.mz - w.hz i else w.hz i) := by
  refine ⟨h, ?_, Classical.arbitrary _, fun p => ⟨true, ?_⟩⟩
  · rintro (_ | _)
    · exact (h.lifted i hf).petal
    exact h.debt i hd
  intro _ _ c z
  have r := ((h.drawn i hd).packs.supp c z).2
  exact h.awning.speaks h.right (h.license.positive _ _) r

/-! ## Families -/

section
variable {J R : Type} [Reps J R]

lemma lifts_tap (i) {f : J → Spark} (lf : Lifts (Function.uncurry f)) :
    LiftsKick (fun j => w.tap i (f j)) := by
  have int : CartInt (w.spoke i).x := cartInt_pi.mpr fun t => cartInt_k.mpr
    ((h.license.positive w.t i).budget.int t)
  unfold LiftsKick Wager.tap
  refine ((Muster.lifts_eqStem LiftsOn.id.snd.fst (.const (w.spoke i))
    (fun _ hx => cartInt_pi.mpr fun t => cartInt_k.mpr (by exact hx t))
    (fun _ _ => int)).if_then_else
    ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post lf) (.const 0)).congr ?_
  intro z _
  simp only [Pi.single_apply]
  split <;> rfl

variable [Tabular J]

lemma bunch_up (i) {f : J → Spark} (hf : ∀ j, Tender b n.date.val (f j))
    (lf : Lifts (Function.uncurry f)) :
    Bunch (o.hearth w.day) (fun j => up w i (f j)) :=
  let k := h.pantry.kettle h.now (by nofun)
  (k.foam h.cap.kindling _).bunch (h.lifts_tap i lf)
    (fun j => (h.license.prompt w.t i (hf j)).contract)

lemma bunch_debt (i) {d : J → IOU} (hd : ∀ j, w.pod.Ready (d j))
    (ld : Lifts (Function.uncurry d)) :
    Bunch (o.hearth w.day) (fun j => lay o n w.s w.t i (d j)) := by
  have coil : Coil o n (fun _ : J => w.pod) :=
    ⟨.const _, .const _, fun _ => rfl, fun _ => h.right⟩
  have l := (h.clasp.looped coil).rollTT_lift (fun _ => h.license.title w.t i) (.const _) hd ld
  have fresh j := (h.drawn i (hd j)).chalet
  exact ⟨fun j => (fresh j).met, l, h.pantry.licence.bdTab h.tier.valid
    (fun j => (fresh j).cabin) l⟩

lemma lifts {σ : Type} [Finite σ] (v : J → σ → Packet b.page)
    (hv : ∀ i, Bunch (o.hearth w.day) (fun j => v j i)) (I) :
    LiftsPacket (fun j => (flotilla o (v j) I).y) ∧
    LiftsPacket (fun j => (flotilla o (v j) I).F) :=
  have T := h.pantry.thermal h.now (t := .mac none) (by nofun)
  have z : LiftsPacket (fun _ : J => (0 : Packet b.page)) := LiftsOn.const 0
  ⟨T.y.lifts (fun _ => T.zero) z hv I, T.F.lifts (fun _ => T.zero) z hv I⟩

lemma tiller : w.Tiller (J := J) where
  pair i {d f} hd _ ld hf _ lf I _ := by
    refine h.lifts (fun j => kSeeds o 0 n w.s w.t i (d j) (f j)) ?_ I
    rintro (_ | _)
    · exact h.bunch_up i hf lf
    exact h.bunch_debt i hd ld
  edge e {f} hf _ lf I _ :=
    h.lifts (fun j => wSeeds o 0 n w.s w.t e (f j)) (fun i =>
      h.bunch_up _ (fun j => hf j i) (lf i)) I

end

/-- Reciprocal pairs, waves along whole edges, and families. -/
lemma wage : w.Oar where
  pair i {d f} hd hf :=
    ⟨(h.duet i hd hf).gemmed, (h.lifted i hf).release (kSeeds o 0 n w.s w.t i d f) false rfl⟩
  edge e {f} hf :=
    ⟨(h.polygon e hf).gemmed, fun i =>
      (h.lifted (dims.hit e i) (hf i)).release (wSeeds o 0 n w.s w.t e f) i rfl⟩
  tiller := h.tiller

/-! ## Billing -/

lemma parcel [Wire] : Parcel o n w.s w.t where
  loom kind hf e := by
    have nf : ¬dims.Feature e := fun ft => by cases kind.symm.trans (dims.feature_kind ft)
    obtain ⟨l, hz⟩ := wage_plain h.pantry.scene.banked h.adm w.t e nf
    exact (h.polygon e hf).packs univ_nonempty (fun i => mem_univ i) l
      (fun _ _ => Pitch.zero hz.symm)
  owed _ hf hd i := by
    refine (h.duet i hd hf).packs univ_nonempty (fun i => mem_univ i) ?_
      (fun _ _ => Pitch.zero ?_)
    · rw [Fintype.sum_bool]; exact neg_add_cancel _
    · rw [Fintype.sum_bool]; exact (sub_add_cancel _ _).symm
  feature {F e r arm} _ par ft hf := by
    obtain ⟨l, hz⟩ := wage_feature h.pantry.scene.banked h.adm w.t e ft par
    refine (h.polygon e hf).packs univ_nonempty (fun i => mem_univ i) l ?_
    intro d reach
    exact Pitch.speaks h.pantry.scene h.tier.valid
      (h.awning.speaks h.right (h.license.title_parent par) reach) ((add_comm ..).trans hz.symm)

end Stand

/-! ## Through honest offices -/

variable [Charter] [KettleTheory] [Archery] [ClaspTheory]

lemma stand {i z o} (hot : Office.Honest i z o) {n} {w : Wager o n}
    (adm : Admitted o.toJar n w.s) : Stand w :=
  ⟨pantry hot, hot.clasp, hot.awning, adm⟩

omit [Zoom] in
theorem bylaw [GenericTheory] [IntegrationTheory] [Wire] : Bylaw where
  inn hot := (pantry hot).inn
  span hot := ⟨(pantry hot).bridge, fun adm t =>
    (stand hot (w := ⟨_, t, 0⟩) adm).parcel⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Apothecary.bylaw

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Apothecary
