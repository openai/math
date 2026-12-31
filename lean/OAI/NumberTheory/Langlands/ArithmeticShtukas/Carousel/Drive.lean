module

public import OAI.NumberTheory.Langlands.CarouselMotion
public import OAI.NumberTheory.Langlands.DG.ScriptsLift

/-!
# Drive: lifting along a script presentation

Use with a price-display map from a multi-pullback to one of its
legs. Given a raw action `A` (say by `cpx r`) on the pullback and
an upgrade (say to an action by the kernel) after projecting,
`Route.drive` extends `A` over a script presentation. Then
`Route.compare`, with `Runner.send`, compares on *each* projection,
so if one has prescriptions on multiple pins they are all met.
`Runner.pull` precomposes in the other argument. Isos and compatibility
specified as words; so free to reassociate composites.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel

open _root_.CategoryTheory DG DG.Brand

open seq
open DGCat.Obj (comp_assoc vert_post)

variable {R K X Y Z : DGCat.{0}} {S : Diag seq R → Prop} {j : Enh R K}

/-- Needed behavior of the script class S and the raw j. -/
structure Route (S : Diag seq R → Prop) (j : Enh R K) : Prop where
  admits : Admits S j
  up (T : DGCat.{0}) [Stable T] : ScriptUP S j T

variable [Stable Y] [Stable Z] {P : Price Y.triCat} {Q : Price Z.triCat}

/-- A realizing action with finite profiles. -/
structure Runner (S : Diag seq R → Prop) (j : Enh R K)
    (P : Price Y.triCat) (A : Act K X Y) : Prop where
  realizes : PointwiseRealizes S j A
  finite (x W) : S W → P.FiniteProfile (((vert Y x).enh.comp A).comp (j.comp W))

private lemma brand_compare {C D : Type} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (x y : C) (h : ∀ e : F.obj x ≅ F.obj y,
      ∃ i : x ≅ y, F.map i.hom = e.hom)
    {w : Brand D} (f : w.Fits (F.obj x) (F.obj y)) :
    ∃ u : Brand C, u.Fits x y ∧ Brand.map F u = w := by
  obtain ⟨e,rfl⟩ := f
  obtain ⟨i,t⟩ := h e
  exact ⟨sig i, fits i, by rw [←sig_map]; exact congrArg sig (Iso.ext t)⟩

theorem Route.compare_any (r : Route S j) {A B : Enh K Y}
    (a : Realizes S j A) (b : Realizes S j B)
    {u : Brand (Enh R Y)} (h : u.Fits (A.comp j) (B.comp j)) :
    ∃ w : Brand (Enh K Y), w.Fits A B ∧ Brand.pre j w = u :=
  brand_compare (j.pre Y).h A B ((r.up _).lift_iso a b) h

theorem Route.compare (r : Route S j) {A B : Act K X Y}
    (a : PointwiseRealizes S j A) (b : PointwiseRealizes S j B)
    {u : Brand (Act R X Y)} (h : u.Fits (A.comp j) (B.comp j)) :
    ∃ w : Brand (Act K X Y), w.Fits A B ∧ Brand.pre j w = u := by
  exact r.compare_any (Y := X ⇉ Y) (A := A) (B := B) (u := u) (realizes_pointwise a) (realizes_pointwise b) h

omit [Stable Y] in
lemma vert_pull {W : DGCat.{0}} (A : Act K X Y) (f : Enh W X) (x) :
    (vert Y x).enh.comp (pull f A) = (vert Y (f.ob x)).enh.comp A := by
  rw [pull, ←comp_assoc, ←Strict.comp_enh, pre_eq_pull, Shape.Hom.vert_pull]
  rfl

lemma Runner.pull {W : DGCat.{0}} {A : Act K X Y} (a : Runner S j P A) (f : Enh W X) :
    Runner S j P (Carousel.pull f A) where
  realizes x := by rw [vert_pull]; exact a.realizes _
  finite x w h := by rw [vert_pull]; exact a.finite _ _ h

omit [Stable Y] [Stable Z] in
lemma vert_send (A : Act K X Y) (f : Enh Y Z) (x) :
    (vert Z x).enh.comp (send f A) = f.comp ((vert Y x).enh.comp A) := by
  rw [send, ←comp_assoc, Strict.enh_comp, vert_post, comp_assoc]

lemma Runner.send {A : Act K X Y} (a : Runner S j P A)
    {f : Enh Y Z} (d : P.Display Q f.h) (p : P.DirectComplete) (q : Q.DirectComplete) :
    Runner S j Q (Carousel.send f A) where
  realizes x := by
    rw [vert_send]
    refine (a.realizes x).post₂ f (.refl _) (fun W h => display_goodColim d p q ?_)
    rw [comp_assoc, d.finiteProfile_comp]
    exact a.finite x W h
  finite x W h := by
    rw [vert_send, comp_assoc,d.finiteProfile_comp]
    exact a.finite x W h

theorem Route.drive [Stable K] (r : Route S j) {A : Act R X Y} {L : Act K X Z}
    (a : Runner S j Q L) {f : Enh Y Z} (d : P.Display Q f.h)
    (p : P.DirectComplete) (q : Q.DirectComplete)
    (e : Nonempty (send f A ≅ L.comp j)) :
    ∃ B : Act K X Y, Runner S j P B ∧ Nonempty (B.comp j ≅ A) := by
  obtain ⟨B,u,v,-,b⟩ := ScriptUP.post_lift r.admits (r.up _) (r.up _)
    d p q e.some a.realizes a.finite
  refine ⟨B,⟨b, fun x W h => ?_⟩,⟨u⟩⟩
  rw [←d.finiteProfile_comp, ←comp_assoc, ←vert_send]
  exact (a.finite x W h).iso (preIso _ (postIso _ v.symm))

/-! ### Over an evaluation
`Lap` specifies an extension and its comparison at raw coefficients.
Given a square on raw actions (e.g. one of the isomorphisms in
`Cadence.Carries.right`, or the isomorphism returned by
`SeatLaw.again`), `Lap.ascend` lifts it. Source lap can be
constructed by `Lap.lift`. -/

variable {W D E : DGCat.{0}}

/-- Extension `B` of the evaluation of `A`. -/
structure Lap (S : Diag seq R → Prop) (j : Enh R K) (P : Price Y.triCat)
    (t : Enh D Y) (A : Act R X D) (B : Act K X Y) (w : Brand (Act R X Y)) : Prop where
  runner : Runner S j P B
  matchAt : w.Fits (B.comp j) (send t A)

namespace Lap

variable {t : Enh D Y} {s : Enh E Z}
  {A : Act R X D} {B : Act K X Y} {w : Brand (Act R X Y)}
  {F : Act R W E} {G : Act K W Z} {v : Brand (Act R W Z)}
  {x : Enh X W} {f : Enh D E} {g : Enh Y Z}

/-- The word to lift in `ascend`, starting at the raw evaluation. -/
def road (x : Enh X W) (s : Enh E Z) (A : Act R X D) (v : Brand (Act R W Z))
    (u : Brand (Enh D Z)) (a : Brand (Act R X E)) : Brand (Act R X Z) :=
  switchOut A u * sent s a * (pulled x v)⁻¹

omit [Stable Y] in
lemma road_fits (l : Lap S j Q s F G v)
    {u : Brand (Enh D Z)} (e : u.Fits (g.comp t) (s.comp f))
    {a} (h : Fits a (send f A) (pull x F)) :
    (road x s A v u a).Fits (send g (send t A)) ((pull x G).comp j) := by
  have i := e.switchOut A
  have j' := h.sent s
  rw [←send_send, ←send_send] at i
  rw [send_pull] at j'
  rw [←pull_comp]
  exact (i.trans j').trans (l.matchAt.pulled x).symm

theorem ascend (c : Lap S j P t A B w) (l : Lap S j Q s F G v) (r : Route S j)
    (d : P.Display Q g.h) (p : P.DirectComplete) (q : Q.DirectComplete)
    {u : Brand (Enh D Z)} (e : u.Fits (g.comp t) (s.comp f))
    {a} (h : Fits a (send f A) (pull x F)) :
    ∃ b : Brand (Act K X Z), b.Fits (send g B) (pull x G) ∧
      pre j b = sent g w * road x s A v u a := by
  apply r.compare (c.runner.send d p q).realizes (l.runner.pull x).realizes
  rw [←send_comp]
  exact (c.matchAt.sent g).trans (l.road_fits e h)

theorem lift [Stable K] (l : Lap S j Q s F G v) (r : Route S j)
    (d : P.Display Q g.h) (p : P.DirectComplete) (q : Q.DirectComplete)
    {u : Brand (Enh D Z)} (e : u.Fits (g.comp t) (s.comp f))
    {a} (h : Fits a (send f A) (pull x F)) :
    ∃ B w, Lap S j P t A B w := by
  obtain ⟨B,b,⟨t⟩⟩ := r.drive (l.runner.pull x) d p q ⟨(l.road_fits e h).iso⟩
  exact ⟨B,sig t,b,fits t⟩

omit [Stable Y] [Stable Z] in
lemma road_vertex (x : Enh X W) (s : Enh E Z) (A : Act R X D) (v : Brand (Act R W Z))
    (u : Brand (Enh D Z)) (a : Brand (Act R X E)) (i) :
    vertex i (road x s A v u a) =
      pre (A.ob i) u * post s (vertex i a) * (pre x (vertex i v))⁻¹ := by
  simp only [road, map_mul, map_inv, vertex_switchOut, vertex_sent, vertex_pulled]

end Lap

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel
