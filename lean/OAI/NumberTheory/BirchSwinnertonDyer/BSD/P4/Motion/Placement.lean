module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Panel.Cutoff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Loom.Move.Matches
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Linear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ScaleVP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex


/-! ## High books

Instantiation of the tight/loose sandwich, using pulse squares and
all-prime gain stamps. We work on formal-object tickets first and
transfer to (arbitrarily chosen) representatives only to plug into
the Workshop. This gives canonical seals in the reflected scene.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Global
open P2 hiding Cell
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d] (p : Panel C d)
    (L : Loom C) {x y x' y' : Address d}

private lemma iso_scalar {A : Type*} [Category* A] [Preadditive A] [Linear ℚ A]
    (n : ℕ) (h : 0 < n) (X : A) : IsIso (n • 𝟙 X) := by
  have hn : (n : ℚ) ≠ 0 := (Nat.cast_pos.mpr h).ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  refine ⟨(n : ℚ)⁻¹ • 𝟙 X, ?_, ?_⟩ <;>
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] <;> simp [hn]

open scoped ObjLinear in
lemma Panel.rational : p.Rational := iso_scalar

namespace Panel

abbrev Tall (C : Context) (x : Address d) := x.Room C.model.cost
abbrev t (x : Address d) : TT d := LegTwist.plain x.D
abbrev print := Obj.change p.dest

/-- A plain address operation with charge paid, same slot. -/
structure StampOp (x y : Address d) (ps : List (Cut (Local d)) := []) where
  fee : Local d
  raw : p.QOp x.w y.w ps fee
  paid : here x + fee ≤ here y

abbrev leaf (x : Address d) (ps : List (Cut (Local d))) :=
  p.print.obj ((p.song x.w ps).obj (here x))

abbrev drop (x : Address d) (ps) : p.ticket x ⟶ p.leaf x ps :=
  p.print.map (p.play x.w ps (here x))

namespace StampOp

variable {p} {ps qs : List (Cut (Local d))} (f : p.StampOp x y ps)

abbrev Pair (g : p.StampOp x' y' qs) := p.Badge f.raw g.raw

abbrev u := f.raw.Γ.app _ _ f.paid

abbrev arrow : p.leaf x ps ⟶ p.leaf y ps := p.print.map f.u

abbrev comp (g : p.StampOp y x' ps) : p.StampOp x x' ps :=
  ⟨_, f.raw.comp g.raw,
    by rw [← add_assoc]; exact (by gcongr; exact f.paid : _ ≤ here y + g.fee).trans g.paid⟩

lemma arrow_comp (g : p.StampOp y x' ps) :
    (f.comp g).arrow = f.arrow ≫ g.arrow := by
  erw [arrow, u, Sat.Γ_comp f.raw g.raw, Sat.comp_app _ _ f.paid g.paid, p.print.map_comp]

end StampOp

abbrev axis : d → ℝ := fun i => realAxis (p.B.k i)
abbrev grows := Flow p.axis C.R.b 1

variable {p}
variable (h : p.grows x y)

namespace grows
include h

omit [Fintype d] [LinearOrder d] in
lemma le : x.D ≤ y.D := (flow_one_iff.mp h).2
omit [Fintype d] [LinearOrder d] in
lemma t_le : t x ≤ t y := ⟨h.le, le_rfl⟩
omit [Fintype d] [LinearOrder d] in
lemma paid : here x + 0 ≤ here y := by rw [add_zero]; exact (seat d).monotone h.t_le

abbrev lift : p.StampOp x y := ⟨_, p.surge h.cut, h.paid⟩
abbrev gain : p.Gain h.lift.raw := p.surgeGain h.cut
abbrev arrow : p.ticket x ⟶ p.ticket y := h.lift.arrow

lemma mono : Mono h.arrow := p.surge_mono h.cut h.t_le rfl _

end grows

open scoped Classical

variable (p)

lemma shelved (x : Address d) :
    ∃ X, Nonempty (Tall C x → p.Shadows x X) := by
  by_cases h : Tall C x
  · obtain ⟨X, ⟨r⟩⟩ := RepBy.exists_repBy (p.ticket_rep h)
    exact ⟨X, ⟨fun _ => r⟩⟩
  exact ⟨MatP.unit _, ⟨fun w => (h w).elim⟩⟩

def shelf (x : Address d) := (p.shelved x).choose

def shadow (hx : Tall C x) : p.Shadows x (p.shelf x) :=
  (p.shelved x).choose_spec.some hx

def grow (x y : Address d) : p.shelf x ⟶ p.shelf y :=
  if w : Tall C x ∧ Tall C y ∧ p.grows x y then
    (p.shadow w.1).send (p.shadow w.2.1) w.2.2.arrow
  else 0

lemma rel_grow (hx : Tall C x) (hy : Tall C y) (h : p.grows x y) :
    (p.shadow hx).Rel (p.shadow hy) h.arrow (p.grow x y) := by
  rw [grow, dite_eq_left (And.intro hx ⟨hy, h⟩)]
  exact RepBy.rel_send ..

end Panel

open Panel

namespace Loom
namespace Move

variable {L p} (j : L.Move p)

abbrev op := Obj.change j.V

abbrev flows := Flow p.axis C.R.b (L.M.band j.t)

lemma flows_hits (h : j.flows x y) : j.hits (here x) (here y) :=
  ⟨rfl, rfl, h.pos⟩

abbrev sail (h : j.flows x y) :
    j.op.obj (p.ticket x) ⟶ j.op.obj (p.ticket y) :=
  by
    let f := j.pulse h.cut (qs := []) (Corners.nil (j.flows_hits h))
    exact f

abbrev film (hx : Tall C x) := (p.shadow hx).change j.V

open scoped Classical in
def thrust (x y : Address d) :
    j.V.obj (p.shelf x) ⟶ j.V.obj (p.shelf y) :=
  if w : Tall C x ∧ Tall C y ∧ j.flows x y then
    (j.film w.1).send (j.film w.2.1) (j.sail w.2.2)
  else 0

lemma rel_thrust (hx : Tall C x) (hy : Tall C y) (h : j.flows x y) :
    (j.film hx).Rel (j.film hy) (j.sail h) (j.thrust x y) := by
  rw [thrust, dite_eq_left (And.intro hx ⟨hy, h⟩)]
  exact RepBy.rel_send ..

lemma sail_pair (h : j.flows x y) (h' : j.flows x' y')
    {f : p.StampOp x x'} {g : p.StampOp y y'}
    (e : f.Pair g) :
    j.sail h ≫ j.op.map g.arrow = j.op.map f.arrow ≫ j.sail h' :=
  (j.pulse_badge h.cut h'.cut p.rational
    (Corners.nil (j.flows_hits h)) (Corners.nil (j.flows_hits h')) e f.paid g.paid).symm

lemma relate {P : Type*} [Category* P] [Preadditive P] {X Y : Obj P} {x y : P}
    {r : RepBy X x} {s : RepBy Y y} {f g : X ⟶ Y} {u v : x ⟶ y}
    (a : r.Rel s f u) (b : r.Rel s g v) (e : f = g) : u = v :=
  a.unique (e.symm ▸ b)

lemma cross_chart (h : j.flows x y) (h' : j.flows x' y')
    (hx : Tall C x) (hy : Tall C y) (hx' : Tall C x') (hy' : Tall C y')
    {f : p.StampOp x x'} {g : p.StampOp y y'}
    (e : f.Pair g)
    {u : p.shelf x ⟶ p.shelf x'} {v : p.shelf y ⟶ p.shelf y'}
    (hu : (p.shadow hx).Rel (p.shadow hx') f.arrow u)
    (hv : (p.shadow hy).Rel (p.shadow hy') g.arrow v) :
    j.thrust x y ≫ j.V.map v = j.V.map u ≫ j.thrust x' y' := by
  have a := (j.rel_thrust hx hy h).comp (hv.change j.V)
  have b := (hu.change j.V).comp (j.rel_thrust hx' hy' h')
  exact relate a b (j.sail_pair h h' e)

end Move

lemma energy {x : Address d} (hx : Tall C x) :
    L.r ((L.raw p).evalP.obj (p.shelf x)) = L.fuel.val x := by
  have he := L.fuel.measure p hx (p.shadow hx)
  exact he

@[instance_reducible] def shop : Workshop (L.deck p) where
  b := C.R.b
  hb := C.R.b_pos
  k := C.model.cost
  S := p.shelf
  grow := p.grow
  jet := Move.thrust
  mono hx hy h := by
    have := (p.rel_grow hx hy h).mono.mp (grows.mono h)
    infer_instance
  mesh j x x' y y' hx hx' hy hy' f g h h' := by
    change p.grows _ _ at f g
    exact Move.cross_chart j h h' hx hy hx' hy' (f.gain.badge g.gain h.cut.ι)
      (p.rel_grow hx hx' f) (p.rel_grow hy hy' g)
  ρ := L.fuel.val
  length hx q := (energy p L (hx.place ..)).trans (L.fuel.scale _ q)
  limit _ hp := (L.fuel.press hp).mono_left nhdsWithin_le_nhds

end Loom

section
variable {I : Type} {R : Type*} [Category* R] [Preadditive R]
  {T : Bimod (I → R)} {X Y : Samples I R}

abbrev Suit (T : Bimod (I → R)) := Seal (T.forget ⋙ reflect _ _)

variable (s : Suit T X) (t : Suit T Y)

abbrev Suit.pack (M : T.Mobile) (w : ∀ i, RepBy (X i) (M.obj i)) :
    Suit T X := ⟨M, Pi.isoMk (fun i => (w i).iso.symm)⟩

abbrev Suit.rep (i : I) : RepBy (X i) (s.over.obj i) :=
  ⟨(Pi.eval _ i).mapIso s.iso.symm⟩

abbrev Suit.send (f : X ⟶ Y) : s.over.obj ⟶ t.over.obj :=
  fun i => (s.rep i).send (t.rep i) (f i)

lemma Suit.ok (f : X ⟶ Y) :
    s.OK t f ↔ T.Equivar (s.send t f) s.over.act t.over.act := by
  constructor
  · rintro ⟨g, hg⟩
    have h (i : I) := congr_fun hg i
    have e : g.1 = s.send t f := by
      funext i
      apply (reps R).map_injective
      exact (cancel_mono (t.rep i).iso.inv).mp ((h i).trans
        ((s.rep i).rel_send (t.rep i) (f i)).inv.symm)
    rw [← e]; exact g.2
  · intro h
    exact ⟨⟨_, h⟩, funext fun i => ((s.rep i).rel_send (t.rep i) (f i)).inv⟩
end

namespace Loom

open scoped Entries

abbrev showSuit := (L.deck p).T.forget ⋙ reflect (P3.Global.Cell d) p.M

omit [LinearOrder d] in
lemma mirror : Mirror (showSuit p L) := (Bimod.scene _).reflect

end Loom

abbrev pageAt (C : Context) (x : Address d) (q : P3.Global.Cell d) := x.place C.R.b q

namespace Panel
abbrev Forms (d : Type) := P3.Global.Cell d → List (Cut (Local d))

abbrev wall (x : Address d) (P : Forms d) : Samples (P3.Global.Cell d) p.M :=
  fun q => p.leaf (pageAt C x q) (P q)

abbrev bed (x : Address d) := p.wall x (fun _ => [])

abbrev wallDrop (x : Address d) (P : Forms d) : p.bed x ⟶ p.wall x P :=
  fun _ => p.drop _ _

structure Reel (x y : Address d) (P : Forms d) where
  op (q) : p.StampOp (pageAt C x q) (pageAt C y q) (P q)
  pair (q q') : (op q).Pair (op q')

variable {p} {P : Forms d}

abbrev Reel.arrow (f : p.Reel x y P) : p.wall x P ⟶ p.wall y P :=
  fun q => (f.op q).arrow

end Panel

namespace Loom

open scoped Entries

variable [Nonempty d]

@[instance_reducible]
def label (hx : Tall C x) : Suit (L.deck p).T (p.bed x) :=
  Suit.pack ((L.shop p).book x) (fun _ => p.shadow (hx.place ..))

variable {p}

lemma plain_ok (hx : Tall C x) (hy : Tall C y) (f : p.Reel x y (fun _ => [])) :
    (L.label p hx).OK (L.label p hy) f.arrow := by
  apply ((L.label p hx).ok (L.label p hy) f.arrow).mpr
  let g := (L.label p hx).send (L.label p hy) f.arrow
  apply (L.shop p).sandwich hx hy g
  have hg (q) : (p.shadow (hx.place ..)).Rel (p.shadow (hy.place ..))
      (f.op q).arrow (g q) := RepBy.rel_send ..
  intro j x₀ y₁ hx₀ hy₁ h₀ h₁ hxj hyj
  change p.grows x₀ (pageAt C x j.src.q) at h₀
  change p.grows (pageAt C y j.tgt) y₁ at h₁
  have e : (h₀.lift.comp (f.op j.src.q)).Pair ((f.op j.tgt).comp h₁.lift) :=
    Panel.Badge.wrap (f.pair ..) h₀.gain h₁.gain
  refine Move.cross_chart j hxj hyj hx₀ (hx.place ..) (hy.place ..) hy₁ e ?_ ?_
  · rw [StampOp.arrow_comp]
    exact (p.rel_grow hx₀ _ h₀).comp (hg _)
  · rw [StampOp.arrow_comp]
    exact (hg _).comp (p.rel_grow _ hy₁ h₁)

end Loom

omit [Fintype d] [LinearOrder d] in
abbrev center (C : Context) (d : Type) : Address d :=
  ⟨1, hub C.R.b⟩

omit [Fintype d] [LinearOrder d] in
lemma tall_center : Tall C (center C d) := by
  refine Address.Room.rect rfl ?_
  intro i
  simpa [center, hub] using C.R.b_pos

namespace Panel

variable (q : P3.Global.Cell d)

omit [Fintype d] [LinearOrder d] in
lemma center_le : t (pageAt C (center C d) q) ≤ t (center C d) := by
  refine ⟨?_, le_rfl⟩
  change plant _ _ (hub _) ≤ _
  rw [plant_hub]
  exact podium_le C.R.b_pos.le _

abbrev includeOp : p.StampOp (pageAt C (center C d) q) (center C d) :=
  ⟨0, p.self 1, by rw [add_zero]; exact (seat d).monotone (center_le q)⟩

abbrev core : p.Shadows (center C d) (MatP.unit p.R) :=
  ⟨Loom.Move.chit p⟩

lemma includeOp_arrow :
    (p.includeOp q).arrow = (p.showSec 1).map (homOfLE (center_le q)) := by
  rw [StampOp.arrow, StampOp.u]
  erw [p.self_app]
  rfl

abbrev insertMap : p.shelf (pageAt C (center C d) q) ⟶ MatP.unit p.R :=
  (p.shadow (tall_center.place ..)).send p.core (p.includeOp q).arrow

lemma rel_insert :
    (p.shadow (tall_center.place ..)).Rel p.core (p.includeOp q).arrow (p.insertMap q) :=
  RepBy.rel_send ..

lemma split_insert : IsSplitMono (p.insertMap q) := by
  apply (p.rel_insert q).mono.mp
  rw [includeOp_arrow]
  exact p.show_mono 1 _ rfl

abbrev still (x : Address d) : p.StampOp x x :=
  ⟨_, p.self x.w, (add_zero _).le⟩

lemma still_arrow (x : Address d) : (p.still x).arrow = 𝟙 _ := by
  rw [StampOp.arrow, StampOp.u]
  erw [p.self_app, (Γ _).map_id, p.print.map_id]

end Panel

namespace Loom
namespace Move
variable {p L} (j : L.Move p)

lemma flows_center : j.flows (center C d) (center C d) :=
  ⟨.one, (Active.match_base j.t.test p.W ()).match_twist⟩

lemma rel_tug :
    (p.core.change j.V).Rel (p.core.change j.V) (j.sail j.flows_center) j.tug :=
  j.pulse_unit

lemma edge (hx : Tall C x)
    (h : p.grows x (pageAt C (center C d) j.src.q))
    (t : j.flows x (pageAt C (center C d) j.tgt)) :
    j.thrust x (pageAt C (center C d) j.tgt) ≫ j.V.map (p.insertMap j.tgt) =
      j.V.map (p.grow x _ ≫ p.insertMap j.src.q) ≫ j.tug := by
  have a := j.rel_thrust hx (tall_center.place ..) t
  have b := (p.rel_grow hx (tall_center.place ..) h).comp (p.rel_insert _)
  apply relate (a.comp ((p.rel_insert _).change j.V))
    ((b.change j.V).comp j.rel_tug)
  have e : (h.lift.comp (p.includeOp j.src.q)).Pair
      ((p.still _).comp (p.includeOp j.tgt)) :=
    Badge.wrap ((p.selfGain 1).badge (p.selfGain 1) rfl) h.gain (p.selfGain 1)
  have r := j.sail_pair t j.flows_center e
  rw [StampOp.arrow_comp, still_arrow, Category.id_comp, StampOp.arrow_comp] at r
  exact r

end Move

variable [Nonempty d]

abbrev sign : (L.label p tall_center).over ⟶ (L.deck p).anchor :=
  ⟨p.insertMap, (L.shop p).to_anchor tall_center p.insertMap (fun j _ => Move.edge j)⟩

end Loom

end BSD.P4.Motion

end

/-! ## Lifting tight-roof single slots

Given paid operations on a homothetic slot on every cell, pair-certified at
each pair of cells, interpolate on the tightened domains: choose the smaller
cell of the right scale and use the operation there on translated twists.
Commutativity down to both original source and target is precisely the
squeeze square and the matched pulse square, respectively.
-/

@[expose] public noncomputable section

namespace BSD.P4.Motion

open _root_.CategoryTheory CategoryTheory Limits P3.Global
open P2 hiding Cell
open SharedCat hiding Cell

variable {C : Context} {d : Type} [Fintype d] [LinearOrder d]
  {x y x' y' : Address d} {P Q : Cut (Plain d)}

namespace Panel

variable (p : Panel C d)

abbrev clean (P : Cut (Plain d)) : Cut (Local d) :=
  (seat d).cut (LegTwist.plainCut P)

abbrev spot (P : Cut (Plain d)) := [clean P]

omit [Fintype d] [LinearOrder d] in
lemma lower (x : Address d) (P : Cut (Plain d)) :
    here (x.lower P.val) = here x - (clean P).val := by
  unfold here
  change seat d (LegTwist.plain (_ - _)) = _
  rw [map_sub, (seat d).sub]; rfl

omit [Fintype d] [LinearOrder d] in
lemma clean_mono (h : P ≤ Q) : clean P ≤ clean Q :=
  (seat d).monotone (show LegTwist.plain P.val ≤ LegTwist.plain Q.val from ⟨h, le_rfl⟩)

lemma reg (x : Wrd d) (P : Cut (Plain d)) : QSlot.Reg (p.rX x) (clean P) :=
  p.regular x _ rfl

lemma solid (x : Wrd d) (P : Cut (Plain d)) : p.Solid x (spot P) := by
  refine ⟨p.valid x, QSlot.regular_singleton.mpr ?_, fun s => QSlot.regular_singleton.mpr
    (s.sense.reg x _)⟩
  let g := Glass.clear C.R
  let q : Cut (Twist d p.W.P p.W.S) := ⟨(clean P).val.twist, (clean P).2.1⟩
  exact (p.W.frameG g (p.valid x)).reg_plain (p.W.isPMatG g (p.valid x)).toIsSheaf q

abbrev Top (C : Context) (x : Address d) (P : Cut (Plain d)) :=
  x.Top C.model.cost P.val

variable {p}

lemma drop_epi (p : Panel C d) (h : Top C x P) :
    Epi (p.drop x (spot P)) := by
  have hl : Concentrated (p.rX x.w) (here x - (clean P).val) := by
    rw [← lower]; exact p.conc h.lo _
  exact ((p.reg x.w P).ses_sections hl |>.map p.print).epi

lemma leaf_rep (p : Panel C d) (h : Top C x P) :
    (reps _).essImage (p.leaf x (spot P)) := by
  refine Obj.repr_change _ (p.repped (QSlot.regular_singleton.mpr (p.reg x.w P))
    ((p.reg x.w P).concentrated (p.conc h.room _) ?_))
  rw [← lower]
  exact p.conc h.lo _

namespace StampOp

abbrev pitch (f : p.StampOp x y (spot P)) := p.drop x (spot P) ≫ f.arrow

lemma lift (f : p.StampOp x y (spot P)) (hy : Top C y P) :
    ∃ k, f.pitch = k ≫ p.drop y (spot P) := by
  have := p.drop_epi hy
  have := Obj.splitEpi (p.leaf_rep hy) (p.drop y (spot P))
  refine ⟨f.pitch ≫ section_ (p.drop y (spot P)), ?_⟩
  rw [Category.assoc, IsSplitEpi.id, Category.comp_id]

section
variable {R : Type*} [Category* R] {X Y X' Y' A B A' B' : R}
  {a : X ⟶ A} {a' : X' ⟶ A'} {b : Y ⟶ B} {b' : Y' ⟶ B'}
  {f : A ⟶ B} {g : A' ⟶ B'} {k : X ⟶ Y} {r : A ⟶ A'} {s : B ⟶ B'}
  {u : X ⟶ X'} {v : Y ⟶ Y'}

lemma run (ha : CommSq a u r a') (hb : CommSq b v s b')
    (hh : CommSq f r s g) (hk : a ≫ f = k ≫ b) :
    u ≫ a' ≫ g = k ≫ v ≫ b' := by
  rw [← (ha.horiz_comp hh).w, hk, Category.assoc, hb.w]

variable {S : Type*} [Category* S] (G : R ⥤ S)

lemma pass {r : G.obj A ⟶ G.obj A'} {s : G.obj B ⟶ G.obj B'}
    {u : G.obj X ⟶ G.obj X'} {v : G.obj Y ⟶ G.obj Y'}
    (ha : CommSq (G.map a) u r (G.map a')) (hb : CommSq (G.map b) v s (G.map b'))
    (hh : CommSq (G.map f) r s (G.map g)) (hk : a ≫ f = k ≫ b) :
    u ≫ G.map (a' ≫ g) = G.map k ≫ v ≫ G.map b' := by
  rw [G.map_comp]
  exact run ha hb hh (by rw [← G.map_comp, hk, G.map_comp])

end

variable {f : p.StampOp x y (spot P)} {g : p.StampOp x' y' (spot Q)}
  (e : f.Pair g) {k : p.ticket x ⟶ p.ticket y} (hk : f.pitch = k ≫ p.drop y (spot P))
include e hk

lemma coarse (pq : P ≤ Q) (u : p.grows x x') (v : p.grows y y')
    (u' : p.grows (x.lower P.val) (x'.lower Q.val))
    (v' : p.grows (y.lower P.val) (y'.lower Q.val)) :
    u.arrow ≫ g.pitch = k ≫ v.arrow ≫ p.drop y' (spot Q) := by
  have hl {x x' : Address d} (h : p.grows (x.lower P.val) (x'.lower Q.val)) :
      here x - (clean P).val ≤ here x' - (clean Q).val := by
    rw [← lower, ← lower]
    exact (seat d).monotone h.t_le
  obtain ⟨r, s, hr, hs, hm⟩ := Badge.square p.rational (clean_mono pq) e
    u.gain v.gain (p.solid ..) (p.solid ..) u.paid v.paid (hl u') (hl v') f.paid g.paid
  exact run ((CommSq.mk hr).map p.print) ((CommSq.mk hs).map p.print)
    ((CommSq.mk hm).map p.print) hk

variable {L : Loom C} (j : L.Move p)

lemma wind (u : j.flows x x') (v : j.flows y y')
    (u' : j.flows (x.lower P.val) (x'.lower Q.val))
    (v' : j.flows (y.lower P.val) (y'.lower Q.val)) :
    j.sail u ≫ j.op.map g.pitch = j.op.map k ≫ j.sail v ≫ j.op.map (p.drop y' (spot Q)) := by
  have make {x x' : Address d} (h : j.flows x x') (h' : j.flows (x.lower P.val) (x'.lower Q.val)) :
      j.hitsList (spot P) (spot Q) (here x) (here x') := by
    refine ⟨j.flows_hits h, ?_⟩
    intro a ha
    obtain rfl : a = clean P := List.mem_singleton.mp ha
    refine ⟨clean Q, List.mem_singleton.mpr rfl, ?_⟩
    rw [← lower, ← lower]
    exact j.flows_hits h'
  have a := CommSq.mk (j.pulse_play u.cut (make u u'))
  have b := CommSq.mk (j.pulse_play v.cut (make v v'))
  have c := CommSq.mk (j.pulse_badge u.cut v.cut p.rational
    (make u u') (make v v') e f.paid g.paid)
  exact pass j.op (a := p.drop ..) (a' := p.drop ..) (b := p.drop ..) (b' := p.drop ..)
    (f := f.arrow) (g := g.arrow) a b c hk

variable (hx : Tall C x) (hy : Tall C y)
  (hx' : Tall C x') (hy' : Tall C y')
  {k' : p.shelf x ⟶ p.shelf y}
  (hk' : (p.shadow hx).Rel (p.shadow hy) k k')
  {Z : p.M} {r : RepBy (p.leaf y' (spot Q)) Z}
  {π : p.shelf y' ⟶ Z} (hπ : (p.shadow hy').Rel r (p.drop y' (spot Q)) π)
  {n : p.shelf x' ⟶ Z} (hn : (p.shadow hx').Rel r g.pitch n)
include hk' hπ hn

lemma coarse_map (pq : P ≤ Q)
    (u : SlotFlow p.axis C.R.b 1 x P.val x' Q.val)
    (v : SlotFlow p.axis C.R.b 1 y P.val y' Q.val) :
    p.grow x x' ≫ n = k' ≫ p.grow y y' ≫ π :=
  Loom.Move.relate ((p.rel_grow hx hx' u.1).comp hn)
    (hk'.comp ((p.rel_grow hy hy' v.1).comp hπ))
    (coarse e hk pq u.1 v.1 u.2 v.2)

lemma wind_map (u : SlotFlow p.axis C.R.b (L.M.band j.t) x P.val x' Q.val)
    (v : SlotFlow p.axis C.R.b (L.M.band j.t) y P.val y' Q.val) :
    j.thrust x x' ≫ j.V.map n = j.V.map k' ≫ j.thrust y y' ≫ j.V.map π :=
  Loom.Move.relate ((j.rel_thrust hx hx' u.1).comp (hn.change j.V))
    ((hk'.change j.V).comp ((j.rel_thrust hy hy' v.1).comp (hπ.change j.V)))
    (wind e hk j u.1 v.1 u.2 v.2)

end StampOp

lemma reposition (f : p.StampOp x y (spot P))
    (a : x'.w = x.w) (b : y'.w = y.w) (d : y'.D - x'.D = y.D - x.D) :
    ∃ f' : p.StampOp x' y' (spot P), ∀ (u v : Address _) (qs) (g : p.StampOp u v qs),
      f.Pair g → f'.Pair g := by
  have h : here y' - here x' = here y - here x := by
    erw [← map_sub (seat _).lin, ← map_sub (seat _).lin]
    exact congrArg (seat _).lin (by rw [← map_sub, ← map_sub, d])
  rcases x' with ⟨xw, xt⟩
  rcases y' with ⟨yw, yt⟩
  change xw = _ at a
  change yw = _ at b
  subst xw yw
  refine ⟨⟨_, f.raw, ?_⟩, fun _ _ _ _ h => h⟩
  rw [← le_sub_iff_add_le', h]
  exact le_sub_iff_add_le'.mpr f.paid

abbrev bit (P : Cut (Plain d)) (q : Cell d) : Cut (Plain d) :=
  ⟨q.side • P.val, smul_nonneg q.side_pos.le P.2⟩

abbrev tooth (P : Cut (Plain d)) : Forms d := fun q => spot (bit P q)

abbrev Reel.pitch (f : p.Reel x y (tooth P)) := p.wallDrop _ _ ≫ f.arrow

end Panel
namespace Loom

open Panel Entries

variable [Nonempty d] {p : Panel C d} (L : Loom C)

lemma pitch_ok (hx : x.Clear C.model.cost P.val) (hy : y.Clear C.model.cost P.val)
    (f : p.Reel x y (tooth P))
    {s : Suit (L.deck p).T (p.wall y (tooth P))}
    (hs : (L.label p hy.room).OK s (p.wallDrop y (tooth P))) :
    (L.label p hx.room).OK s f.pitch := by
  apply ((L.label p hx.room).ok s _).mpr
  have hs' := ((L.label p hy.room).ok s _).mp hs
  let π := (L.label p hy.room).send s (p.wallDrop y (tooth P))
  let n := (L.label p hx.room).send s f.pitch
  have hπ (v) : (p.shadow (hy.room.place ..)).Rel (s.rep v)
      (p.drop (pageAt C y v) (tooth P v)) (π v) := RepBy.rel_send ..
  have hn (v) : (p.shadow (hx.room.place ..)).Rel (s.rep v) (f.op v).pitch (n v) :=
    RepBy.rel_send ..
  refine (L.shop p).single hx hy (π := π) (f := n) hs' ?_
  intro u x₀ y₀ ex ey e hx₀ hy₀
  obtain ⟨g, hg⟩ := reposition (f.op u) ex ey e
  have badge (v) : g.Pair (f.op v) := hg _ _ _ _ (f.pair ..)
  obtain ⟨k, hk⟩ := g.lift hy₀
  have sk := (p.shadow hx₀.room).rel_send (p.shadow hy₀.room) k

  exact ⟨_, fun v h => StampOp.coarse_map (badge v) hk _ _ _ _ sk (hπ v) (hn v)
      (smul_le_smul_of_nonneg_right h P.2),
    fun j => StampOp.wind_map (badge j.tgt) hk j _ _ _ _ sk (hπ _) (hn _)⟩

lemma tooth_ok (hx : x.Clear C.model.cost P.val) (hy : y.Clear C.model.cost P.val)
    (f : p.Reel x y (tooth P))
    {r : Suit (L.deck p).T (p.wall x (tooth P))}
    {s : Suit (L.deck p).T (p.wall y (tooth P))}
    (hr : (L.label p hx.room).OK r (p.wallDrop x (tooth P)))
    (hs : (L.label p hy.room).OK s (p.wallDrop y (tooth P))) :
    r.OK s f.arrow := by
  exact hr.epi (L.mirror p) (fun q => p.drop_epi (hx.toTop.place _ q))
    (L.pitch_ok hx hy f hs)

end Loom
namespace Panel

variable (p : Panel C d) (w : Wrd d) {D E : Plain d}

abbrev tPlot (C : Context) (D : Plain d) (q : Cell d) : TT d :=
  LegTwist.plain (plant C.R.b q D)
abbrev wPlot (w : Wrd d) (q : Cell d) := w.shift (Real.log q.side)

omit [Fintype d] [LinearOrder d] in
lemma plot_le (C : Context) (h : D ≤ E) (q : Cell d) :
    tPlot C D q ≤ tPlot C E q :=
  ⟨plant_mono _ _ h, le_rfl⟩

abbrev widthMap (h : D ≤ E) : p.bed ⟨w, D⟩ ⟶ p.bed ⟨w, E⟩ :=
  fun q => (p.showSec (wPlot w q)).map (homOfLE (plot_le C h q))

lemma width_mono (h : D ≤ E) (q) : Mono (p.widthMap w h q) :=
  p.show_mono _ (homOfLE (plot_le C h q)) rfl

abbrev widthReel (h : D ≤ E) : p.Reel ⟨w, D⟩ ⟨w, E⟩ (fun _ => []) where
  op q :=
    ⟨_, p.self (wPlot w q), by rw [add_zero]; exact (seat d).monotone (plot_le C h q)⟩
  pair q v := (p.selfGain (wPlot w q)).badge (p.selfGain (wPlot w v)) rfl

lemma widthMap_arrow (h : D ≤ E) : (p.widthReel w h).arrow = p.widthMap w h := by
  funext q
  exact congrArg (p.print.map) (p.self_app _ _ _ ((p.widthReel w h).op q).paid)

lemma ses_aux (D E : Local d) (eq : D = E - (clean P).val)
    (f : D ⟶ E) (h : Concentrated (p.rX w) D) :
    IsSES ((Γ (p.rX w)).map f) (p.play w (spot P) E) := by
  subst D; exact (p.reg w P).ses_sections h

abbrev wallLow (x : Address d) (P : Cut (Plain d)) : p.bed (x.lower P.val) ⟶ p.bed x :=
  p.widthMap x.w (sub_le_self x.D P.2)

lemma tooth_seq (h : Top C x P) (q) :
    IsSES (p.wallLow x P q) (p.wallDrop x (tooth P) q) := by
  have e : here (pageAt C (x.lower P.val) q) =
      here (pageAt C x q) - (clean (bit P q)).val := by
    rw [← lower, pageAt, Address.lower_place]
  exact (p.ses_aux _ _ _ e (homOfLE ((seat d).monotone
    (plot_le C (sub_le_self _ P.2) q))) (p.conc (h.lo.place _ q) _)).map p.print

end Panel

namespace Loom

open Panel Entries

variable [Nonempty d] {p : Panel C d} (L : Loom C)

lemma width_ok {w : Wrd d} {D E : Plain d}
    (hx : Tall C (Address.mk w D)) (hy : Tall C (Address.mk w E)) (h : D ≤ E) :
    (L.label p hx).OK (L.label p hy) (p.widthMap w h) := by
  rw [← widthMap_arrow]
  exact L.plain_ok hx hy _

lemma low_ok (h : Top C x P) :
    (L.label p h.lo).OK (L.label p h.room) (p.wallLow x P) :=
  L.width_ok _ _ _

lemma receptacle (p : Panel C d) (h : Top C x P) :
    ∃ s : Suit (L.deck p).T (p.wall x (tooth P)),
      (L.label p h.room).OK s (p.wallDrop x (tooth P)) :=
  (L.low_ok h).exists_cokernel (L.mirror p) (fun q => p.leaf_rep (h.place _ q))
    (fun q => (p.tooth_seq h q).epi)
    (fun q => (p.tooth_seq h q).toExactPair)

end Loom

end BSD.P4.Motion

end
end OAI.NumberTheory.BirchSwinnertonDyer
