module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Film
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Tripod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Tripod.Luminosity

/-!
# From wings to strands
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement.Glasses

/-! ## The summit family and its wings -/

section

open P2 Ramp

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type}

/-- Tall box data (just the axes, segments, and choice of root). -/
structure Hinge (R : Realization) (p : Nat.Primes) (I : Type) where
  w : I → Wet R p
  i : I
  box : I → Seg

namespace Hinge

variable (H : Hinge R p I)

def rim (u : I) := Rim.roll (H.w u) (H.box u)

/-- Central family: vary only the root pole. -/
structure Here (s : State p I) : Prop where
  live : s.AllLive
  depth : (s.rim H.i).depth = (H.rim H.i).depth
  rest {u} : u ≠ H.i → s.rim u = H.rim u
  seam : s.seam = 0

/-- Side family: additionally vary the leaf axis and seam from leaf to root. -/
structure Wing (j : I) (s : State p I) : Prop where
  root : s.Live H.i
  depth : (s.rim H.i).depth = (H.rim H.i).depth
  rest {u} : u ≠ H.i → u ≠ j → s.rim u = H.rim u
  seam : s.seam = SeamTuple.pair j H.i (s.seam j H.i)

theorem Here.wing {H} {s : State p I} (h : Here (R := R) H s) (j) : H.Wing j s :=
  ⟨h.live _, h.depth, fun g _ => h.rest g, by simp [h.seam]⟩

theorem here_canvas : H.Here (State.canvas H.w H.box) :=
  ⟨State.canvas_live _ _, rfl, fun _ => rfl, rfl⟩

def index (s : State p I) := (s.rim H.i).pole

theorem index_mono : Monotone H.index := fun _ _ h => (h.rim _).pole

def root (d : RefinedPole p) : Rim p :=
  ⟨d, True, (H.rim H.i).depth, (H.rim H.i).nonneg, by simp⟩

variable [LinearOrder I] (d : RefinedPole p)

def middle := State.rect (Function.update H.rim H.i (H.root d))

theorem here : H.Here (H.middle d) := by
  constructor
  · intro u
    simp only [middle, State.live_rect, Function.update_apply]
    split <;> trivial
  · simp [middle, root]
  · intro u g; simp [middle, g]
  · rfl

theorem index_middle : H.index (H.middle d) = d := by simp [middle, index, root]

theorem middle_mono : Monotone H.middle := fun _ _ h => State.rect_mono fun u => by
  simp only [Function.update_apply]
  split
  · exact ⟨h, id, fun _ => sub_le_sub_right h _⟩
  · exact le_rfl

variable {H} in
theorem Here.return_eq {s} (h : H.Here s) : H.middle (H.index s) = s := by
  refine State.ext (funext fun u => ?_) h.seam.symm
  simp only [middle, State.rim_rect, Function.update_apply]
  split
  · subst u
    exact Rim.ext rfl (eq_true (h.live _)).symm h.depth.symm
  · exact (h.rest ‹_›).symm

variable [R.World] [Fintype I] (A : Drama R z c p n) (B : Block z I)

/-- Central family. -/
def summit : RefinedPole p ⥤ Cinema R where
  obj d := A.obj B (H.middle d)
  map f := A.arr B (H.middle_mono f.le)
  map_id _ := A.arr_refl ..
  map_comp _ _ := (A.arr_comp ..).symm

/-- A natural operation on one wing. -/
structure Effect (j : I) where
  app {s} (w : H.Wing j s) : End (A.obj B s)
  nat {s t} (w : H.Wing j s) (v : H.Wing j t) (h : s ≤ t) :
    A.arr B h ≫ app v = app w ≫ A.arr B h

def Anchored (j : I) (P : End (H.summit A B)) : Prop :=
  ∀ (e : H.Effect A B j) d,
    P.app d ≫ e.app ((H.here d).wing j) = e.app ((H.here d).wing j) ≫ P.app d

end Hinge

end

/-! ## Coordinates to the sides -/

section

open P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {H : Hinge R p I}

open Absolute (Stop stamp)

def tint (s : State p I) (j i : I) : Glint p := ((s.rim j).pole, s.seam j i)

theorem width_tint {s : State p I} {j : I} (h : ¬s.Live j) (i) :
    0 ≤ width (tint s j i) := by
  simpa [width, tint, s.good j h] using (s.rim j).good h

def depth (r : Rim p) : Stop p := ⟨r.depth, r.nonneg⟩

open scoped Classical in
/-- Location on the strand. -/
def side (j i : I) (s : State p I) : Strand p :=
  if h : s.Live j then .live ⟨tint s j i, stamp (depth (s.rim j))⟩
  else .loose ⟨_, width_tint h i⟩

theorem side_mono (j i : I) : Monotone (side (p := p) j i) := by
  intro s t h
  have g : tint s j i ≤ tint t j i := ⟨(h.rim j).pole, h.seam j i⟩
  unfold side
  split
  · next hs => rw [dite_eq_left (hs.mono h)]; exact ⟨g, (h.rim j).lower hs, g.2⟩
  split <;> exact g

theorem glint_side (j i : I) (s : State p I) : (side j i s).glint = tint s j i := by
  unfold side; split <;> rfl

theorem mark_side (j i : I) (s : State p I) (x) :
    (side j i s).mark = some x ↔ s.Live j ∧ stamp (depth (s.rim j)) = x := by
  unfold side
  split <;> simp [Strand.mark, *]

def Hinge.target (H : Hinge R p I) (j : I) : Live p :=
  ⟨((H.rim j).pole, 0), stamp (depth (H.rim j))⟩

theorem Hinge.Here.side_eq {s} (h : H.Here s) {j} (ij : H.i ≠ j) :
    side j H.i s = .live (H.target j) := by
  simp [side, h.live j, tint, h.seam, h.rest ij.symm, target]

/-- Three labels. -/
structure Sides (H : Hinge R p I) where
  j : I
  k : I
  ij : H.i ≠ j
  ik : H.i ≠ k
  jk : j ≠ k
  all (u : I) : u = H.i ∨ u = j ∨ u = k

namespace Sides
variable (w : Sides H)

def flip : Sides H :=
  ⟨w.k, w.j, w.ik, w.ij, w.jk.symm, fun u => (w.all u).imp_right Or.symm⟩

def tripod : Tripod I p :=
  ⟨H.i, w.j, w.k, w.ij, w.ik, w.jk, w.all, depth (H.rim H.i)⟩

abbrev there := Strand.live (H.target w.k)
abbrev slot := side (p := p) w.j H.i

variable {s : State p I}

theorem tw_wing (h : H.Wing w.j s) :
    s.tw = w.tripod.tw (H.index s) (w.slot s).glint w.there.glint := by
  rw [glint_side]
  simp [Strand.glint, Hinge.target, Tripod.tw, Tripod.wt, tint, tripod, Hinge.index]
  refine Twist.ext (funext ?_) (by simpa using h.seam)
  intro u
  rcases w.all u with rfl|rfl|rfl
  · simp [w.ij, w.ik]
  · simp [w.ij.symm, w.jk]
  · simp [w.ik.symm, w.jk.symm, h.rest w.ik.symm w.jk.symm]

variable [Fintype I] [LinearOrder I]

theorem pins_wing (h : H.Wing w.j s) (c) :
    c ∈ s.box.pins ↔ c ∈ w.tripod.stack (w.slot s).mark w.there.mark := by
  simp only [Tripod.mem_stack, slot, mark_side, show w.there.mark = some (H.target w.k).pin from rfl,
    Option.some.injEq, exists_eq_left', and_assoc, exists_and_left]
  rw [Absolute.Row.mem_pins]
  have r : s.box.d H.i = w.tripod.depth := Subtype.ext h.depth
  have k := h.rest w.ik.symm w.jk.symm
  have ck : s.Live w.k := by rw [State.Live, k]; trivial
  have d : s.box.d w.k = depth (H.rim w.k) :=
    congrArg depth k
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases w.all u with rfl|rfl|rfl
    · rw [r]; exact .inl rfl
    · exact .inr (.inl ⟨hu, rfl⟩)
    · rw [d]; exact .inr (.inr rfl)
  · rintro (rfl|⟨hj, rfl⟩|rfl)
    · exact ⟨_, h.root, by rw [r]; rfl⟩
    · exact ⟨_, hj, rfl⟩
    · exact ⟨_, ck, by rw [d]; rfl⟩

theorem wing (h : H.Wing w.j s) :
    let t := w.tripod.scene (H.index s) (w.slot s) w.there
    s.folio ≤ t ∧ t ≤ s.folio := by
  exact ⟨Folio.le_of_part (w.tw_wing h).le (fun c hc => ⟨_, (w.pins_wing h c).mp hc, le_rfl⟩),
    Folio.le_of_part (w.tw_wing h).ge (fun c hc => ⟨_, (w.pins_wing h c).mpr hc, le_rfl⟩)⟩

end Sides

end

/-! ## Span the two centers -/

section

open P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I : Type} {H : Hinge R p I}

variable [Fintype I] [LinearOrder I] {w : Sides H}

/-- For a symmetric construction it helps to allow an explicit choice
of scene presentation and target representatives. -/
structure Backdrop (w : Sides H) where
  east : Live p
  west : Live p
  east_eq : east = H.target w.j
  west_eq : west = H.target w.k
  slate : RefinedPole p → Strand p → Strand p → Folio (Absolute.T I p)
  eqn (d x y) : slate d x y = w.tripod.scene d x y

namespace Backdrop
variable (L : Backdrop w)

def flip : Backdrop w.flip where
  east := L.west
  west := L.east
  east_eq := L.west_eq
  west_eq := L.east_eq
  slate d x y := L.slate d y x
  eqn d x y := (L.eqn d y x).trans (w.tripod.flip_scene d x y).symm

omit [Fintype I] in
theorem mono {d d' x x' y y'} (h : d ≤ d') (i : x ≤ x') (j : y ≤ y') :
    L.slate d x y ≤ L.slate d' x' y' := by
  rw [eqn, eqn]
  exact w.tripod.mono h i j

def Across (s : State p I) (d : RefinedPole p) (x : Strand p) : Prop :=
  s.folio ≤ L.slate d x (.live L.west) ∧ L.slate d x (.live L.west) ≤ s.folio

theorem across {s} (h : H.Wing w.j s) : L.Across s (H.index s) (w.slot s) := by
  rw [Across, eqn, L.west_eq]
  exact w.wing h

omit [Fintype I] in
theorem slot (d) : w.slot (H.middle d) = (.live L.east) :=
  L.east_eq.symm ▸ (H.here d).side_eq w.ij

theorem core (d) : L.Across (H.middle d) d (.live L.east) := by
  simpa only [L.slot, H.index_middle] using L.across ((H.here d).wing _)

variable [R.World] (A : Drama R z c p n) (B : Block z I)

def stage :=
  Tripod.render (A.X B) L.east L.west L.slate L.mono

variable {s t : State p I} {d d' : RefinedPole p} {x x' : Strand p}

def span (g : L.Across s d x) :
    (A.obj B s).obj ≅ (L.stage A B).obj d x (.live L.west) where
  hom := Folio.restrict (A.X B) g.1
  inv := Folio.restrict (A.X B) g.2
  hom_inv_id := (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_self _)
  inv_hom_id := (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_self _)

@[reassoc]
theorem span_nat (g : L.Across s d x) (g' : L.Across t d' x')
    (f : s ≤ t) (h : d ≤ d') (i : x ≤ x') :
    (A.arr B f).hom ≫ (L.span A B g').hom =
    (L.span A B g).hom ≫ (L.stage A B).arr h i le_rfl :=
  (Folio.Sends.res_comp _ _).trans (Folio.Sends.res_comp _ _).symm

def aisle (d) : ((H.summit A B).obj d).obj ≅ (L.stage A B).center.obj d :=
  L.span A B (L.core d)

open Category

lemma across_conj {C : Type*} [Category* C] {X Y X' Y' : C} (i : X ≅ Y) (j : X' ≅ Y')
    {f : X ⟶ X'} {g : Y ⟶ Y'} (sq : f ≫ j.hom = i.hom ≫ g)
    (x : End X) (x' : End X') :
    f ≫ x' = x ≫ f ↔ g ≫ j.conj x' = i.conj x ≫ g := by
  rw [← cancel_epi i.hom, ← assoc, ← sq, Iso.conj_apply, Iso.conj_apply]
  simp only [assoc, Iso.hom_inv_id_assoc, ← sq]
  rw [← assoc, ← assoc, cancel_mono]

def send (P : End (H.summit A B)) : End (L.stage A B).center where
  app d := (L.aisle A B d).conj (P.app d).hom
  naturality d d' f :=
    (across_conj (L.aisle A B d) (L.aisle A B d')
      (L.span_nat A B _ _ (H.middle_mono f.le) f.le le_rfl) _ _).mp
    (congrArg (fun g => g.hom) (P.naturality f))

theorem reflects {P Q : End (H.summit A B)}
    (h : Commute (L.send A B P) (L.send A B Q)) : Commute P Q := by
  refine NatTrans.ext (funext fun d => ObjectProperty.hom_ext _ ?_)
  change (Q.app d).hom ≫ (P.app d).hom = (P.app d).hom ≫ (Q.app d).hom
  apply (L.aisle A B d).conj.injective
  rw [Iso.conj_comp, Iso.conj_comp]
  exact NatTrans.congr_app h.eq d

variable {L A B} {θ : End (L.stage A B).center}
variable (m : (L.stage A B).Image θ)

def caught (g : L.Across s d x) : End (A.obj B s) :=
  ⟨(L.span A B g).conj.symm (m.app d x)⟩

lemma conj_caught (g : L.Across s d x) :
    (L.span A B g).conj (caught m g).hom = m.app d x :=
  MulEquiv.apply_symm_apply ..

lemma caught_nat (g : L.Across s d x) (g' : L.Across t d' x')
    (f : s ≤ t) (h : d ≤ d') (i : x ≤ x') :
    A.arr B f ≫ caught m g' = caught m g ≫ A.arr B f := by
  refine ObjectProperty.hom_ext _ ((across_conj _ _ (L.span_nat A B g g' f h i) _ _).mpr ?_)
  rw [conj_caught, conj_caught]
  exact m.nat h i

def glean : H.Effect A B w.j where
  app h := caught m (L.across h)
  nat _ _ f := caught_nat m _ _ f (H.index_mono f) (side_mono _ _ f)

lemma glean_aisle (d) :
    (L.aisle A B d).conj ((glean m).app ((H.here d).wing w.j)).hom = θ.app d := by
  change (L.aisle A B d).conj (caught m (L.across ((H.here d).wing _))).hom = _
  have same {d' x} (g : L.Across (H.middle d) d' x) (e : d' = d) (k : x = (.live L.east)) :
      caught m g = caught m (L.core d) := by subst d'; subst x; rfl
  rw [same _ (H.index_middle d) (L.slot d)]
  exact (conj_caught ..).trans (m.goal d)

variable (L) in
theorem leans {P : End (H.summit A B)} (h : H.Anchored A B w.j P) :
    (L.stage A B).Leans (L.send A B P) := by
  rintro t ⟨u⟩
  refine NatTrans.ext (funext fun d => ?_)
  change t.app d ≫ (L.aisle A B d).conj (P.app d).hom =
    (L.aisle A B d).conj (P.app d).hom ≫ t.app d
  rw [← glean_aisle u d, ← Iso.conj_comp, ← Iso.conj_comp]
  exact congrArg (fun g => (L.aisle A B d).conj g.hom) (h (glean u) d).symm

theorem anchor_commute (a : (L.stage A B).Luminous) (b : (L.stage A B).flip.Luminous)
    {P Q : End (H.summit A B)} (h : H.Anchored A B w.j P) (k : H.Anchored A B w.k Q) :
    Commute P Q :=
  L.reflects A B ((L.stage A B).commute a b (L.leans h) (L.flip.leans k))

end Backdrop

variable [R.World] {A : Drama R z c p n} {B : Block z I}

variable (w) in
/-- Commutation of wing-anchored operators at the summit. -/
theorem Sides.commute (a : 0 < (H.target w.j).size.val) (b : 0 < (H.target w.k).size.val)
    {P Q : End (H.summit A B)} (h : H.Anchored A B w.j P) (k : H.Anchored A B w.k Q) :
    Commute P Q := by
  let L : Backdrop w := ⟨_, _, rfl, rfl, fun d => w.tripod.scene d, fun _ _ _ => rfl⟩
  refine Backdrop.anchor_commute (L := L)
    (w.tripod.luminous _ _ (A.eco B) a) ?_ h k
  change (w.tripod.arena (A.X B) (H.target w.j) (H.target w.k)).flip.Luminous
  rw [← w.tripod.flip_arena]
  exact Tripod.luminous _ _ _ (A.eco B) b

end

end BSD.P3.Timepiece.Escapement.Glasses

end OAI.NumberTheory.BirchSwinnertonDyer
