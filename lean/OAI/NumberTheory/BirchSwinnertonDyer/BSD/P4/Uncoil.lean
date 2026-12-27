module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Beacon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Central
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Motion.Pen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tide.Warp

/-!
# Reducing external-product comparison to seed coupons

Work in a gala (focused away from the spectators). The beacon gives track
data for the family of inks. At high vertices and at base this track is
identified, via the literal hatch/entrance maps, with coupon restrictors.

Suppose another track is given by external product, its identification at
nominal is given by the tensor unitor, and we have external-product maps
on the high and base coupons lifting that unitor in the spectator category.
This suffices, by the centralizer test.
-/

/-!
## Spectator transitions of mobile slots

A seal over the spectator pen carries maps along spectator comparisons.
Identify these maps literally on dressed coupons.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Motion

open SharedCat Log P2
open scoped Entries

namespace Audience

variable {J : Type} [Preorder J] {C : Type*} [Category* C] [Preadditive C]
  [HasFiniteBiproducts C] {split : J → J → J → Prop}
  {X Y : Samples J C} (x : Seal (seat C split) X) (y : Seal (seat C split) Y)

abbrev lens (j : J) : (reps C).obj (x.over.obj.obj j) ≅ X j := (Pi.eval _ j).mapIso x.iso

def force : Acts X :=
  fun {a b} h => (lens x a).inv ≫ (reps C).map (x.over.obj.act _ _ (homOfLE h)) ≫ (lens x b).hom

lemma force_eq {f : Acts X} (h : Shows x f) {a b} (e : a ≤ b) :
    force x e = f e := by
  erw [force, h e, (lens x a).inv_hom_id_assoc]

lemma natural {f : X ⟶ Y} (hf : x.OK y f) {a b} (h : a ≤ b) :
    force x h ≫ f b = f a ≫ force y h := by
  obtain ⟨⟨⟨g, hg⟩⟩, e⟩ := hf
  have sq (i) : (reps C).map (g i) ≫ (lens y i).hom = (lens x i).hom ≫ f i := congr_fun e i
  have comm : x.over.obj.act a b (homOfLE h) ≫ g b =
      g a ≫ y.over.obj.act a b (homOfLE h) := congr_fun (congr_fun (congr_fun hg a) b) _
  rw [force, force, ← cancel_epi (lens x a).hom, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, ← sq, ← Functor.map_comp_assoc, comm, Functor.map_comp_assoc,
    ← Category.assoc (lens x a).hom, ← sq, Category.assoc, Iso.hom_inv_id_assoc]

end Audience

open Audience Filter

namespace Stage

variable {C : Context} {d I : Type} [Fintype d] [LinearOrder d] (s : Stage C d I)
  {i j : Pages I}

lemma force_good {t D} (h : s.lineup.Good t D) (ab : i ≤ j) :
    force (s.press.seal h) ab = s.turn t D ab := by
  obtain ⟨v, go, high, hv⟩ := ((s.press.goes h).and ((h.eventually_high h.top).and
    (eventually_ge_atTop 0))).exists
  refine (h.recovers D hv).2.1 j _ _ ?_
  intro c
  erw [natural _ _ (go hv c (high c)) ab, force_eq _ (s.plays (high c))]
  let H := Γ (s.lineup.slot i t) ⋙ s.lineup.rdr
  change H.map _ ≫ H.map _ = H.map _ ≫ H.map _
  rw [← H.map_comp, ← H.map_comp]
  rfl

end Stage

namespace Audience

variable {I : Type} {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

abbrev coating (A : Stage.Pages I → C) := Seal (seat C Page.Split) (fun j => (reps C).obj (A j))

variable {A B : Stage.Pages I → C} (x : coating A) (y : coating B) {i j : Stage.Pages I}

def impulse (e : i ≤ j) : A i ⟶ A j :=
  (reps C).preimage (force x e)

lemma impulse_natural (f : ∀ k, A k ⟶ B k) (hf : x.OK y fun k => (reps C).map (f k)) (e : i ≤ j) :
    impulse x e ≫ f j = f i ≫ impulse y e := by
  apply (reps C).map_injective
  simp only [impulse, Functor.map_comp, Functor.map_preimage]
  exact natural x y hf e

def tip (i) := (reps C).preimageIso (lens x i)

lemma tip_comm (e : i ≤ j) :
    (tip x i).hom ≫ impulse x e =
      x.over.obj.act _ _ (homOfLE e) ≫ (tip x j).hom := by
  apply (reps C).map_injective
  simp [impulse, tip, force]

def bound : Binder A where
  go e := impulse x e
  sum {k i j} h hi hj := by
    have : IsIso (biprod.desc (x.over.obj.act _ _ (homOfLE hi)) (x.over.obj.act _ _ (homOfLE hj))) :=
      x.over.2 h hi hj
    have : IsIso ((biprod.mapIso (tip x i) (tip x j)).hom ≫
        biprod.desc (impulse x hi) (impulse x hj)) := by
      rw [show _ ≫ _ = biprod.desc (x.over.obj.act _ _ (homOfLE hi))
        (x.over.obj.act _ _ (homOfLE hj)) ≫ (tip x k).hom from ?_]
      · infer_instance
      apply biprod.hom_ext' <;> simp [tip_comm]
    exact IsIso.of_isIso_comp_left (biprod.mapIso (tip x i) (tip x j)).hom _

end Audience

/-! Strict matrix switches. -/

variable {R : Type*} [Ring R] (S : Subring R)

abbrev toM := RawOver.restrict S ⋙ Raw.toMatP _
abbrev toO := MatP.toRaw S ⋙ RawOver.unrestrict S
abbrev forgetM := toO S ⋙ RawOver.forget S

variable {S} {X Y : Raw R}

abbrev framed (h : X.over S) :=
  (toM S).obj (RawOver.lift _ h)

abbrev frame (hx : X.over S) (hy : Y.over S) (f : X ⟶ Y) (hf : f.over S) :
    framed hx ⟶ framed hy :=
  (toM S).map (RawOver.liftHom _ hf)

namespace Coupon

variable {C : Context} {d I : Type} [Fintype d] [LinearOrder d]
  (s : Stage C d I) {i j : Stage.Pages I}
  {X : Stage.Pages I → Dress C} (x : Coupon s.plot X)

lemma cmp_box (h : i ≤ j) : (x.box i).Refines (x.box j) :=
  .of_subset rfl (s.lift_le h x.D) (fun _ => id)

include x in
lemma cmp (h : i ≤ j) : (X i).cell.Refines (X j).cell := by
  rw [← x.addr i, ← x.addr j]
  exact (x.cmp_box s h).addr _

abbrev mat (i : Stage.Pages I) : s.M := framed (x.over i)

abbrev coat : coating (x.mat s) := (x.touch s.pen).wax

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

def binder : Binder (x.mat s) := bound (x.coat s)

abbrev changeDress (Y Z : Dress C) := (Glass.rat C.R).push.map (Y.res Z)

lemma binder_maps (h : i ≤ j) :
    (forgetM s.R).map ((x.binder s).go h) = changeDress (X i) (X j) := by
  have k := (x.capQ i).lifts_resG (x.capQ j) (x.cmp_box s h)
  have e := WX.Box.SendsG.hom_eq_map (t := s.plot.trayAt x.t i)
    (a := s.lineup.posn i x.D) (b := s.lineup.posn j x.D)
    ((x.cmp_box s h).sendsG (Glass.rat C.R))
  erw [e] at k
  let f := frame (x.over i) (x.over j) (changeDress (X i) (X j)) (k.over ())
  suffices impulse (x.coat s) h = f from congrArg (forgetM s.R).map this
  have m : s.turn x.t x.D h ≫ x.present.hom j = x.present.hom i ≫ (reps _).map f := by
    have q := k.rel.change s.dest
    -- hom component is precisely the slot comparison
    exact q
  apply (reps _).map_injective
  rw [impulse, Functor.map_preimage]
  have q := natural _ (x.coat s) ((s.press.seal x.good).via_hom x.present) h
  erw [s.force_good, m] at q
  let t := (Pi.eval _ i).mapIso x.present
  exact (cancel_epi t.hom).mp q.symm

end Coupon

end BSD.P4.Motion
end

/-! ## Ink comparison -/

@[expose] public noncomputable section

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Tide.Gala

open SharedCat Motion Canvas Rect Log
open Audience

variable {B : Basin} {A : B.toContext.AxisRegion} {d I : Type} [Fintype d] [LinearOrder d]
    (g : Gala B A.axes d I) {p : Site} {M : Type} (w : Swatch p M)

local notation "J" => Stage.Pages I
local notation "N" => nominal B I
local notation "U" => MatP A.ring

attribute [local instance] HasBinaryBiproducts.of_hasBinaryProducts

abbrev ink (j : J) : Inks p.cfg M U := (printAt (w.palette B) g.e j).ink

abbrev cover (i : Ink p.cfg M) : coating (fun j => (g.ink w j).obj i) :=
  (fire w B g.e g.stage.pen).outline.vertex i

def track : Track (g.ink w) where
  coat i := bound (g.cover w i)
  comm {_ _} f _ _ h := impulse_natural _ _ _ ((fire w B g.e g.stage.pen).outline.allowed f) h

omit [LinearOrder d] in
lemma ext (a b : g.ink w N ⟶ g.ink w N)
    (base : a.app .base = b.app .base)
    (hh : ∀ t s c u, g.e.Has s → (Exhibit.bill B p).High s c u →
      a.app (.hue t (.high s c u)) = b.app (.hue t (.high s c u))) :
    a = b := by
  let E := Pi.eval (fun _ : J => P2.Obj U) N
  have h := (Beacon.ready w g.e).post E
  refine ink_ext (P2.reps U) (fun t => (h.stable t).toFrameLaw) _ _ base ?_
  intro t s c u hu
  rcases Beacon.high_or (W := w) (e := g.e) t s c u with hs|hs
  · exact hh _ _ _ _ hs.1 hu
  · apply (P2.reps U).map_injective
    exact (E.map_isZero hs).eq_of_src _ _

/-! Change to a smaller region at nominal. -/

structure Rest where
  part : B.toContext.AxisRegion
  sub : part.axes ⊆ A.axes
  focus : g.e.focus ⊆ part.axes

namespace Rest

variable {g} (r : g.Rest)

omit [Fintype d] [LinearOrder d] in
lemma ring_le : r.part.ring ≤ A.ring :=
  B.toContext.inBlockQ_mono (B.toContext.halo_mono r.sub)

omit [LinearOrder d] in
lemma fits : Fits (g.e.D N) r.part g.e.focus := by
  refine ⟨?_, r.focus⟩
  rw [g.nom_eq]
  simp

abbrev panel := (w.palette B).panel (g.e.std N) r.fits

abbrev fit := (w.palette B).over (g.e.std N) r.fits
abbrev wing := (r.fit w).within
abbrev cast := RawOver.enlarge r.ring_le ⋙ toM _

private lemma gates {T : Type*} [Ring T] {R S : Subring T} {Q : Type} [Quiver.{0} Q]
    {X : View Q (Log.Raw T)} {P : Q → Prop} (a : X.OverOn P R) (b : X.OverOn P S)
    {i} (h : P i) :
    ((RawOver.forget S).mapIso (b.enter h)).hom.over R ∧
    ((RawOver.forget S).mapIso (b.enter h)).inv.over R :=
  ⟨(a.enter h).hom.raw_over, (a.enter h).inv.raw_over⟩

omit [LinearOrder d] in
lemma gate {i} (h : Beacon.on g.e (p := p) (M := M) i) :
    (Beacon.gate w g.e h N).hom.over r.part.ring ∧
    (Beacon.gate w g.e h N).inv.over r.part.ring :=
  gates (r.fit w) (Beacon.fits' w g.e N) h

end Rest

variable {g} {w}

/-! ### The external kit

Specified directly on matrix arguments. At nominal the tensoring
functor (on `RawOver`, to simplify the support bookkeeping) is
identified with scalar extension.
-/

structure Kit (r : g.Rest) (S : Subring B.R.AQ) where
  lamp : J → MatP S
  b : Binder lamp
  τ : MatP S ⥤ MatP r.part.ring ⥤ U
  [add : τ.Additive]
  unit : toM r.part.ring ⋙ τ.obj (lamp N) ≅ r.cast

attribute [instance] Kit.add

variable {r : g.Rest} {S : Subring B.R.AQ} (k : Kit r S)

namespace Kit

/-- This nominal unitor lifts through the spectator category at the given touch. -/
def Answer {X : Sheets B.toContext J} (x : Touch g.stage.pen X) : Prop :=
  ∀ h : (X N).over r.part.ring,
  ∃ f : ∀ j, (k.τ.obj (k.lamp j)).obj (framed h) ⟶ framed (x.over j),
    (∀ {i j} (e : i ≤ j),
      (k.τ.map (k.b.go e)).app _ ≫ f j =
      f i ≫ impulse (A := fun l => framed (x.over l)) x.wax e) ∧
    f N = k.unit.hom.app (RawOver.lift _ h)

lemma answer_move {X Y : Sheets B.toContext J} {x : Touch g.stage.pen X}
    {y : Touch g.stage.pen Y} (u : ∀ j, X j ≅ Y j)
    (ok : x.OK y (fun j => (u j).hom))
    (sm : (u N).hom.over r.part.ring ∧ (u N).inv.over r.part.ring)
    (a : k.Answer x) :
    k.Answer y := by
  intro h
  have h' : (X N).over r.part.ring := by
    have z := sm.1.comp sm.2
    rw [Iso.hom_inv_id] at z
    exact z
  obtain ⟨f, hf, he⟩ := a h'
  let d : RawOver.lift _ h' ≅ RawOver.lift _ h := RawOver.liftIso _ sm.1 sm.2
  let v := (toM _).map d.inv
  let b (j) := frame (x.over j) (y.over j) _ (ok.over j)
  refine ⟨fun j => (k.τ.obj (k.lamp j)).map v ≫ f j ≫ b j, ?_, ?_⟩
  · intro i j e
    have z := impulse_natural _ _ b ok.wax e
    dsimp only
    erw [← NatTrans.naturality_assoc, ← Category.assoc _ (f j), hf]
    simp only [Category.assoc]
    erw [z]
  · have z := k.unit.hom.naturality d.hom
    change (toM _ ⋙ k.τ.obj _).map d.inv ≫ f N ≫ r.cast.map d.hom = _
    erw [he, ← z, ← Functor.map_comp_assoc _ d.inv, d.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]

abbrev target (j) := ((r.panel w).ink).post (k.τ.obj (k.lamp j))

abbrev follow := attach (r.panel w).ink k.b k.τ

def matchNom : k.target (w := w) N ≅ g.ink w N where
  hom := (r.wing w).whisker k.unit.hom
  inv := (r.wing w).whisker k.unit.inv
  hom_inv_id := View.ext' fun _ => k.unit.hom_inv_id_app _
  inv_hom_id := View.ext' fun _ => k.unit.inv_hom_id_app _

abbrev swab (g : Gala B A.axes d I) (w : Swatch p M) (i : Ink p.cfg M) : Sheets B.toContext J :=
  fun j => ((Beacon.full w g.e j).clip (Beacon.on g.e)).obj i

abbrev dab (g : Gala B A.axes d I) (w : Swatch p M) (i : Ink p.cfg M) :
    Touch g.stage.pen (swab g w i) :=
  ⟨fun j => (Beacon.fits' w g.e j).clip_obj i, g.cover w i⟩

lemma agrees {i} (h : k.Answer (dab g w i)) :
    k.follow.Agrees (g.track w) k.matchNom i :=
  h ((r.fit w).clip_obj i)

lemma raised {X Y : Sheets B.toContext J} (x : Touch g.stage.pen X)
    (y : Touch g.stage.pen Y)
    (s : Cast.Slot (fun j => RawOver.lift _ (y.over j)) X)
    (e : y.wax = Cast.raise s x)
    (sm : (s.u N).hom.over r.part.ring ∧ (s.u N).inv.over r.part.ring)
    (a : k.Answer x) :
    k.Answer y := by
  cases y
  dsimp only at e
  rw [e]
  exact k.answer_move s.u (x.via_hom s.admits) sm a

lemma paper
    (a : k.Answer (g.e.paperTouch g.stage.pen)) :
    k.follow.Agrees (g.track w) k.matchNom .base := by
  have h : Beacon.on g.e (p := p) (M := M) .base := by
    change (↑(∅ : Finset ℝ) : Set ℝ) ⊆ _
    simp
  exact k.agrees (k.raised _ _ (Beacon.use w g.e h) rfl (r.gate w h) a)

lemma lit (t : Color M) {s c u} (hs : g.e.Has s)
    (hu : (Exhibit.bill B p).High s c u)
    (a : k.Answer (g.e.light g.stage.pen (w.admits t) hs hu)) :
    k.follow.Agrees (g.track w) k.matchNom (.hue t (.high s c u)) := by
  refine k.agrees (k.raised _ _ (Beacon.bright w g.e t hs hu)
    ((fire w B g.e g.stage.pen).lit t hs hu) ?_ a)
  have h : (g.e.D N).apronQ s.val.face ≤ r.part.ring :=
    B.toContext.inBlockQ_mono ((Set.union_subset (hs.trans r.focus) r.fits.live).trans
      (B.toContext.subset_halo _))
  have gate := r.gate w (i := .hue t (.high s c u)) hs
  exact ⟨(Proj.Hom.overMono h ((g.e.D N).hatch_over (w.admits t)
      (g.e.here hs) (g.e.high N hs hu))).comp gate.1,
    gate.2.comp (Proj.Hom.overMono h ((g.e.D N).hatch_inv_over (w.admits t)
      (g.e.here hs) (g.e.high N hs hu)))⟩

theorem result [Fintype I]
    (hp : k.Answer (g.e.paperTouch g.stage.pen))
    (hh : ∀ (t : Color M) {s c u} (hs : g.e.Has s)
      (hu : (Exhibit.bill B p).High s c u),
      k.Answer (g.e.light g.stage.pen (w.admits t) hs hu)) (j : J) :
    Nonempty (k.target (w := w) j ≅ g.ink w j) :=
  k.follow.compare (g.track w) k.matchNom (fun a b h =>
    g.ext w a b (h _ (k.paper hp)) (fun t _ _ _ hs hu =>
      h _ (k.lit t hs hu (hh t hs hu)))) j

end Kit
end BSD.P4.Tide.Gala

end
end OAI.NumberTheory.BirchSwinnertonDyer
