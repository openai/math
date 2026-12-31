module

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Desk.Serial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Vial
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Desk.Carousel
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Assembling pollen
## Printing and native estimates after peeling a coat
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications Supply PIT
variable {b : Bench} {X Y T E : b.N} {p : Socket b}

lemma trim_after {v : Coin b X} {q : Mor T (X ⊗ₒ E)}
    (h : TurnedVia v q) (f : Mor X Y) :
    TurnedVia (v ≫ₐ b.F.map f) (q ≫ₐ (f ▷ₐ E)) := by
  obtain ⟨a,g,b',i,o,rfl,hi,ho⟩ := h
  refine ⟨a,g,b',i,o,?_,hi,ho⟩
  have : Insert.through (q ≫ₐ (f ▷ₐ E)) g.val = Insert.through q g.val ≫ₐ (f ▷ₐ _) := by
    simp only [Insert.through, wr_seq, Mor.seq_assoc, tAssoc_nat₁]
  rw [this]
  change (i ≫ₐ _ ≫ₐ redeem _ _) ≫ₐ _ = i ≫ₐ _ ≫ₐ redeem _ _
  rw [Mor.seq_assoc, Mor.seq_assoc, redeem_natural, AF.map_seq, Mor.seq_assoc]

private lemma colength {C : Ac} [Abel C] [Measured C] {V : C} (S : Sb V) :
    len C S.quot = gap ⊤ S := by
  rw [gap, top_inf_eq, Sb.rk_top, Sb.rk_eq, ← (len C).sb_add_quot S, add_sub_cancel_left]

lemma Cover.loss {q : Mor T (X ⊗ₒ E)} {J δ}
    (h : Cover p J q δ) (he : b.rank E = 1) (f : Mor X Y)
    (hf : (p.eye.eval.map f).push J = ⊤) :
    len _ (p.eye.eval.map (q ≫ₐ (f ▷ₐ E))).range.quot ≤ δ := by
  have top : (p.eye.eval.map (f ▷ₐ E)).push (cyl p E J) = ⊤ := by
    have : cyl p E ((p.eye.eval.map f).push J) = _ :=
      p.fit.port.ten.cyl_map E f J
    exact this.symm.trans ((congrArg _ hf).trans (p.fit.port.ten.cyl_top E))
  rw [AF.map_seq, Mor.range_seq, colength, ← top]
  refine ((p.eye.eval.map (f ▷ₐ E)).gap_push ..).trans ?_
  rw [gap, inf_eq_right.mpr h.range, Sb.rk_eq, cyl, p.fit.port.sz]
  change _ * p.fit.port.rank E - _ ≤ _
  rw [p.fit.rank, he, mul_one]
  exact h.size

variable {r : Graded b.N Grade} {h : Heart} (e : b.Eye h)
  (c : Coat r) {g : Grade}

abbrev shadow (g : Grade) := c.π.app g ≫ₐ c.ρ g

lemma shadow_full (g : Grade) :
    (e.eval.map (shadow c g)).push (ceiling e c g) = ⊤ := by
  apply top_unique
  intro y hy
  refine ⟨e.eval.map (c.i.app g ≫ₐ c.σ g) y, ⟨y,hy,?_⟩,?_⟩
  · rw [← Mor.seq_apply, ← AF.map_seq, Mor.seq_assoc, c.σπ, Mor.seq_aid]
  · rw [shadow, ← Mor.seq_apply, ← AF.map_seq, Mor.seq_assoc, ← Mor.seq_assoc (c.σ _),
      c.σπ, Mor.aid_seq, c.iρ, AF.map_aid, Mor.aid_apply]

def draw (v : Coin b (c.B.v g)) := v ≫ₐ b.F.map (shadow c g)

def varnish (g : Grade) :=
  aid _ + (shadow c g ≫ₐ c.i.app g - c.π.app g) ≫ₐ c.σ g

lemma varnish_finish (g : Grade) :
    varnish c g ≫ₐ c.π.app g = shadow c g ≫ₐ c.i.app g := by
  rw [varnish, Mor.add_seq, Mor.aid_seq, Mor.seq_assoc, c.σπ, Mor.seq_aid, add_sub_cancel]

lemma varnish_fix {x} (hx : x ∈ ceiling e c g) :
    e.eval.map (varnish c g) x = x := by
  obtain ⟨y,-,hy⟩ := hx
  simp only [varnish, shadow, AF.map_add, AF.map_seq, AF.map_aid, AF.map_sub, Mor.add_apply,
    Mor.aid_apply, Mor.seq_apply, Mor.sub_apply]
  rw [← hy, ← Mor.seq_apply (e.eval.map (c.i.app g)), ← AF.map_seq, c.iρ,
    AF.map_aid, Mor.aid_apply, sub_self, Mor.map_zero, add_zero]

lemma varnish_image (g : Grade) :
    (e.eval.map (varnish c g)).range = ceiling e c g := by
  refine le_antisymm ?_ (fun x h => ⟨x,varnish_fix e c h⟩)
  rintro _ ⟨x,rfl⟩
  refine ⟨e.eval.map (shadow c g) x,trivial,?_⟩
  simp only [← Mor.seq_apply, ← AF.map_seq, varnish_finish]

def plaster (v : Coin b (c.B.v g)) :=
  v ≫ₐ b.F.map (varnish c g)

lemma plaster_image {v : Coin b (c.B.v g)}
    (hv : (e.map v).range ≤ ceiling e c g) :
    e.map (plaster c v) = e.map v := by
  rw [plaster, e.map_seq, e.map_passive]
  exact Mor.ext fun x => (Mor.seq_apply ..).trans (varnish_fix e c (hv ⟨x,rfl⟩))

abbrev prim (v : Coin b (r.v g)) : Car r b.A g (tUnit _) (tUnit _) :=
  .mk (v ≫ₐ b.F.map (tLUnit _).inv)

lemma prim_reduce (v : Coin b (r.v g)) :
    (prim v).arr ≫ₐ b.F.map (tLUnit _).hom = v := by
  rw [prim, Car.arr_mk, Mor.seq_assoc, ← AF.map_seq, (tLUnit _).inv_hom, AF.map_aid, Mor.seq_aid]

lemma rep_draw (v : Coin b (c.B.v g)) :
    c.Rep (prim (draw c v)) (prim (plaster c v)) := by
  have : draw c v ≫ₐ b.F.map (c.i.app g) = plaster c v ≫ₐ b.F.map (c.π.app g) := by
    simp only [draw, plaster, Mor.seq_assoc, ← AF.map_seq, varnish_finish]
  apply Car.ext
  simp only [Car.arr_push, prim, Car.arr_mk, Mor.seq_assoc, ← AF.map_seq, ← tLUnit_inv_nat]
  simp only [AF.map_seq, ← Mor.seq_assoc]
  exact congrArg (· ≫ₐ _) this

lemma prim_ok {v : Coin b (c.B.v g)} {d : Coat.Medium b.A}
    (hd : d.Deep e) (hv : d.ok v) (hc : (e.map v).range ≤ ceiling e c g) :
    d.ok (prim (plaster c v)).arr :=
  d.seq (hd (plaster_image e c hc).symm hv) (d.lunit_inv _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-!
## Annual descents, passing width, and triggers
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

open scoped Ac
open LatticeModifications Place Supply PIT Timbral Yard

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}

namespace Desk

variable {d : Desk m} {w : Height} {z : d.End} {X Y Z E : d.N}

lemma deep (d : Desk m) (w : Height) : (d.medium w).Deep (d.D.eye w) :=
  letI := (d.t.root d.band d.cabin).minusQ
  (d.t.dye d.v d.band d.cabin).deep w

lemma sp_eq {f g : d.Act X Y} (hf : (d.medium w).ok f)
    (eq : (d.D.eye w).map f = (d.D.eye w).map g) (z : d.End) :
    sp w z f = sp w z g := by
  have e : high w f = high w g := eq
  have h := (Arc.of_ok hf z).ray
  rw [Ray, e] at h
  exact h.unique (Arc.of_ok (deep d w eq hf) z).ray

variable {r : Graded d.D.B.N Grade}
  {c : Coat r} {k : Grade} {v : Coin d.D.B (c.B.v k)}

abbrev cap (c : Coat r) (w : Height) (k : Grade) : d.Cut w (c.B.v k) :=
  ceiling (d.D.eye w) c k

structure Pose (c : Coat r) (w : Height) (v : Coin d.D.B (c.B.v k))
    (fee : d.End → ℝ) : Prop where
  ok : (d.medium w).ok v
  fits : ((d.D.eye w).map v).range ≤ cap c w k
  both : LoadedBoth (cap c w k) v fee

variable {fee : d.End → ℝ}

lemma Pose.print (h : Pose c w v fee) :
    (d.medium w).ok (prim (plaster c v)).arr :=
  prim_ok _ _ (deep d w) h.ok h.fits

lemma Pose.charge (h : Pose c w v fee) (z : d.End) :
    d.Charge w z (cap c w k)
      ((prim (plaster c v)).arr ≫ₐ d.D.B.F.map (tLUnit _).hom) (fee z) := by
  rw [prim_reduce]
  have eq : (d.film w z).sp v = (d.film w z).sp (plaster c v) :=
    sp_eq h.ok (plaster_image _ _ h.fits).symm z
  unfold Charge
  erw [← eq]
  exact h.both.charge z

def Stiff {b : Bench} {h : Heart} (e : b.Eye h) {R : b.N} (u : Coin b R) (δ : ℝ) :=
  ∃ (T E : b.N) (q : Mor T (R ⊗ₒ E)),
    TurnedVia u q ∧ len _ (e.eval.map q).range.quot ≤ δ

lemma Pose.stiff (h : Pose c w v fee) (z : d.End) :
    Stiff (d.D.eye w) (draw c v) (fee z) := by
  obtain ⟨_,_,_,via,covered⟩ := h.both.native z
  exact ⟨_,_,_,trim_after via _,covered.loss via.1 _ (shadow_full ..)⟩

variable {u : Height}

lemma narrow_cap (le : u ≤ w) (c : Coat r) (k : Grade) :
    narrow le (cap c w k) = cap c u k := by
  simp only [cap, ← varnish_image]
  exact narrow_score le (X := c.B.v k) (d.D.B.F.map (varnish c k))

theorem Tickets.pose (s : Tickets d) (h : Material d.t)
    {Γ : d.Cut w Y} {box} (hb : d.west.S.Bank box)
    (hs : (d.D.ctrl w).Supports box Γ) (le : u ≤ w)
    (j : Mor (d.left Y) (c.B.v k)) (hj : ∃ f, enter f = j)
    (hin : ((d.D.eye w).eval.map j).push Γ ≤ cap c w k) :
    let t := struck Γ box
    Shot Γ box t ∧ Pose c u (t ≫ₐ live j) (levy le Γ j (cap c u k)) := by
  intro t
  have hjok : (d.medium w).ok (live j) := by
    obtain ⟨_,rfl⟩ := hj
    exact ok_enter w _
  have low := narrow_mono le hin
  rw [narrow_cap] at low
  obtain ⟨shot,spark⟩ := s.issue h hb hs
  refine ⟨shot,ok_down le ((d.medium w).seq shot.ok hjok),?_,
    spark.offer le j hj (ceiling_free ..) low⟩
  change score u (after (X := tUnit _) t j) ≤ _
  erw [← narrow_score le, score_after]
  exact (narrow_mono le (((d.D.eye w).eval.map j).push_mono shot.range)).trans low

def rent (le : u ≤ w) (c : Coat r) (k : Grade) (z : d.End) : ℝ :=
  gap (d.washed u z (cap c u k)) (narrowEp le (d.washed w z (cap c w k)))

lemma sp_aid (X : d.N) (w : Height) (z : d.End) :
    sp w z (live (aid (d.left X))) = aid _ := by
  erw [live, AF.map_aid]
  exact (d.film w z).id X

set_option backward.isDefEq.respectTransparency.types false in
theorem Tickets.start (s : Tickets d) (h : Material d.t)
    {box} (hb : d.west.S.Bank box) (le : u ≤ w) (c : Coat r) (k : Grade) :
    let t := struck (cap c w k) box
    Shot (cap c w k) box t ∧ Pose c u t (rent le c k) := by
  obtain ⟨shot,ok⟩ :=
    s.pose h (Γ := cap c w k) hb
      (Storage.Supports.mono (ceiling_free ..) bot_le) le (c := c) (k := k) (aid _)
      ⟨aid _,d.west.R.stored.into.map_aid _⟩ (by rw [AF.map_aid, Mor.aid_push])
  refine ⟨shot,?_⟩
  have fee : levy le (cap c w k) (aid _) (cap c u k) = rent le c k := by
    funext z
    rw [levy, sp_aid, Mor.aid_push]
    rfl
  rwa [fee, live, AF.map_aid, Mor.seq_aid] at ok

lemma Shot.print {box} (h : Shot (cap c w k) box v) :
    (d.medium w).ok (prim (plaster c v)).arr :=
  prim_ok _ _ (deep d w) h.ok h.range

lemma Shot.uses {box} (h : Shot (cap c w k) box v) :
    d.D.B.s.Supports box (prim (draw c v)).arr :=
  (h.support.seq (d.D.B.s.supports_passive _ _)).seq (d.D.B.s.supports_passive _ _)

end Desk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

/-!
## Era assembly of pollen
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {D ι : Type}
variable (a : Arena x t s U f D ι)

section
omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit]

private lemma invoice {b : Bench} (p : Lamp b) (X : p.C) :
    p.ν X ≤ p.factor * len _ X :=
  mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left ((len _).sb_nonneg (p.deep X))).trans
      ((len _).sb_add_quot _).le) p.pos.le

private lemma rigid {M : Machine I} {s : Station I} {p : Lamps M}
    {mark : I → Marker} {Y : I → Tokens} {g : Coins M Y}
    (hb : Aboard s p) (hf : unitFloor s p)
    (δ : I → ℝ) (sm : Tendsto (fun i => (p i).factor * δ i / s.unit mark i) s.U.f (𝓝 0))
    (ok : ∀ᶠ i in s.U.f, Desk.Stiff (p i).eye (g i) (δ i)) :
    Patient s p mark g := by
  obtain ⟨c,pos,e⟩ := hf
  intro η he
  filter_upwards [ok, e, sm.eventually (ge_mem_nhds (mul_pos pos he))]
    with i h k v
  obtain ⟨_,_,_,via,le⟩ := h
  refine ⟨_,_,_,via,?_⟩
  have good := (hb.furnished i).toGood
  apply le_of_mul_le_mul_left _ good.unit_pos
  rw [← good.ν_deficit]
  refine (invoice ..).trans ((mul_le_mul_of_nonneg_left le (p i).pos.le).trans ?_)
  have u := (s.s i).unit_pos (mark i)
  refine ((div_le_iff₀ u).mp v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right k (mul_nonneg he.le u.le)

end

abbrev cloak (i : I) : Coat (a.engine.R i) := (a.rd.jD i).coat

abbrev Wax (i : I) (k : Grade) := Coin (a.engine.bench i) ((a.cloak i).B.v k)

abbrev Waxes (Y : I → Tokens) := ∀ i, a.Wax i (deg (Y i))

abbrev Fees := ∀ i, (a.dial i).End → ℝ

def Thrifty (mark : I → Marker) (fee : a.Fees) :=
  ∀ e spin, Tendsto
    (fun i => a.j.factor i * fee i (x.turns e spin i) / a.old.st.unit mark i) U.f (𝓝 0)

def imprint {Y} (w : a.Waxes Y) : Pulse a.engine Y :=
  fun i _ => draw (a.cloak i) (w i)

def Posed {Y} (w : a.Waxes Y) (fee : a.Fees) :=
  ∀ᶠ i in U.f, Desk.Pose (d := a.dial i) (a.cloak i) (a.j.level i) (w i) (fee i)

structure Mandrel : Prop where
  material : Material t
  aboard : Aboard a.old.st a.office.lamp
  floor : unitFloor a.old.st a.office.lamp

variable {a}

lemma Mandrel.tickets (h : a.Mandrel) (i : I) :
    Desk.Tickets (a.dial i) :=
  Desk.tickets h.material

lemma Mandrel.pollen (h : a.Mandrel) {mark} {Y} {w : a.Waxes Y} {fee : a.Fees}
    (hw : a.Posed w fee) (sm : a.Thrifty mark fee) :
    a.pollen mark Y (a.imprint w) := by
  constructor
  · refine ⟨fun i => prim (plaster (a.cloak i) (w i)),?_,?_⟩
    · exact hw.mono fun i hi => ⟨hi.print, rep_draw ..⟩
    · exact fun e spin => ⟨_,sm e spin, hw.mono fun _ hi => hi.charge _⟩
  · let spin : x.Orbit := fun _ _ => 1
    exact rigid h.aboard h.floor _ (sm true spin) (hw.mono fun _ hi => hi.stiff _)

def SpoolShot (G : I → ℝ) (r : Region a.engine)
    {i : I} {k : Grade} (v : a.Wax i k) :=
  Desk.Shot
    (Desk.cap (d := a.dial i) (a.cloak i) (Cloud.normalize (G i)) k) (r i) v

variable {G : I → ℝ} {r : Region a.engine} {Y : I → Tokens}

lemma spool_ok {w : a.Waxes Y}
    (hw : ∀ᶠ i in U.f, SpoolShot G r (w i)) :
    (a.rd.guard a.v G).OK U (Pulse.shot (a.imprint w)) := by
  filter_upwards [hw] with i hi
  have k : ((a.rd.paper a.v G).ink i).Legal (prim (draw (a.cloak i) (w i))) :=
    ⟨_,rep_draw (a.cloak i) (w i),(Desk.Shot.print hi :)⟩
  exact fun _ _ _ => k.regrade (sub_zero _).symm

lemma spool_uses {w : a.Waxes Y}
    (hw : ∀ᶠ i in U.f, SpoolShot G r (w i)) :
    (Pulse.shot (a.imprint w)).Uses U r := by
  filter_upwards [hw] with i hi
  exact fun _ _ _ => Coat.supports_regrade (sub_zero _).symm (Desk.Shot.uses hi :)

def tock (le : ∀ i, a.j.level i ≤ Cloud.normalize (G i)) (i : I) (k : Grade) :=
  Desk.rent (d := a.dial i) (le i) (a.cloak i) k

theorem Mandrel.wind (h : a.Mandrel)
    (le : ∀ i, a.j.level i ≤ Cloud.normalize (G i))
    (hr : BankZone U r) (mark)
    (sm : a.Thrifty mark (fun i => tock le i (deg (Y i)))) :
    let w : a.Waxes Y := fun i => (Desk.struck
      (Desk.cap (d := a.dial i) (a.cloak i) (Cloud.normalize (G i)) (deg (Y i))) (r i) :)
    let u := a.imprint w
    a.pollen mark Y u ∧ (a.rd.guard a.v G).OK U (Pulse.shot u) ∧
      (Pulse.shot u).Uses U r := by
  intro w
  have good := fun i (b : (a.dial i).west.S.Bank (r i)) =>
    Desk.Tickets.start (d := a.dial i) (h.tickets i) h.material b (le i) (a.cloak i) (deg (Y i))
  have ok : ∀ᶠ i in U.f, SpoolShot G r (w i) :=
    hr.mono fun i hi => (good i hi).1
  exact ⟨h.pollen (hr.mono fun i hi => (good i hi).2) sm, spool_ok ok, spool_uses ok⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
