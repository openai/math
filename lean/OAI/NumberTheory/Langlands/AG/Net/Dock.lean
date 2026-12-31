module

public import OAI.NumberTheory.Langlands.AG.Net.Pier
public import OAI.NumberTheory.Langlands.AG.KD
import OAI.NumberTheory.Langlands.AG.Net.K.Thread

/-!
# Pad continuity: relation reflection

At each stage, pads describe whole diagrams, their isomorphisms, and their
triangles. In a tower we lift a single pad along piers. Here we show that if
two (resp. three) diagrams become isomorphic (resp. a triangle) over the
limit, they are eventually isomorphic (resp. a triangle).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Fluid Filter Net.K

namespace Net.K

variable {k : Type} [CommRing k] {X Y : Fluid k}

def pull (f : Fluid.Cover.Diag X Y) (D : KD Y) : KD X where
  obj {_} {x} _ := D.val (f.val x)
  arr g _ _ := D.map (f.map g)
  base g _ _ := by rw [D.base_map, f.base_map]
  comp g h _ _ _ := by rw [f.map_comp, D.map_comp]

lemma Whole.pull {D : KD Y} (d : Whole D) (f : Fluid.Cover.Diag X Y) : Whole (pull f D) where
  perf _ := d.perf _
  cart _ := d.cart (f.map _)

section
variable [Free X] {D E P : KD X} {o : Pad X}

lemma pad_like (s : o.Covers) (d : Whole D) (e : Whole E)
    (u : D.Nat E) (v : Cart (u.eval o.x)) : Like D E := by
  refine ⟨u, fun _ x _ => iso_local d e (x := x) ((s.seed x).mono ?_)⟩
  intro _ φ h
  obtain ⟨_, f, rfl, -⟩ := Fluid.move x φ
  obtain ⟨g⟩ := h f rfl
  exact ⟨_, f, rfl, iso_advance d e v g⟩

lemma pad_round (s : o.Covers) (d : Whole D) (e : Whole E) (p : Whole P)
    (u : D.Nat E) (v : E.Nat P) (w : P.Nat (up D)) (t : TestTri u v w o.x) :
    Round D E P := by
  refine ⟨u, v, w, fun x => tri_here d e p ((s.seed x).mono ?_)⟩
  intro _ φ h
  obtain ⟨_, f, rfl, -⟩ := Fluid.move x φ
  obtain ⟨g⟩ := h f rfl
  exact ⟨_, f, rfl, tri_advance d e p t g⟩

end
end Net.K

open scoped InvSystem

namespace Net

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
  {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
  {T : G.Tower π} {i : ι}
  {h : T.IsAffineLimit}

set_option backward.isDefEq.respectTransparency.types false in
structure Dock (h : T.IsAffineLimit) (i : ι) where
  o : Pad (T.stage i).token
  covers : o.Covers
  p : Pier h o.x
  q : Pier h o.y
  r : Pier h o.z

namespace Pier

variable {A B : CommAlgCat.{0} k} {x : S.obj i A} {y : S.obj i B}
  (p : Pier h x) (q : Pier h y) {D E : KD (T.stage i).token}

/-- Coils obtained from a whole diagram by evaluation. -/
def coil (d : Whole D) : Coil p.c (D.val p.atLimit) where
  perfect := d.perf _
  obj j := D.val (p.atStage j)
  leg j := D.map (p.endArrow j)
  map a := D.map (p.arrow a)
  base_leg j := D.base_map _
  base_map a := D.base_map _
  ok _ := True
  ev := Eventually.of_forall fun _ => trivial
  mono _ _ := trivial
  perf _ := d.perf _
  leg_cart _ := d.cart _
  map_cart _ _ := d.cart _
  comm _ _ := by rw [← D.map_comp, p.arrow_end]
  trans _ _ _ := by rw [← D.map_comp, p.arrow_trans]

def thread (d : Whole D) (f : (T.stage i).token.hom x y) :
    Thread (p.coil d) (q.coil d) (p.hom q f) where
  top := D.map (p.atTop q f)
  app j := D.map (p.atRise q f j)
  bt := D.base_map _
  base _ := D.base_map _
  ev := Eventually.of_forall fun j =>
    ⟨(D.map_comp ..).symm.trans ((congrArg D.map (p.arrow_top q f j)).trans (D.map_comp ..)),
      fun _ a => (D.map_comp ..).symm.trans
        ((congrArg D.map (p.arrow_map q f a)).trans (D.map_comp ..))⟩

lemma square [IsDirectedOrder ι] (d : Whole D) (e : Whole E)
    (u : Thread (p.coil d) (p.coil e) p.c.self)
    (v : Thread (q.coil d) (q.coil e) q.c.self)
    (α : (pull (T.proj i).token D).Nat (pull (T.proj i).token E))
    (hu : u.top = α.eval p.pointTop) (hv : v.top = α.eval q.pointTop)
    (f : (T.stage i).token.hom x y) :
    ∀ᶠ j in Filter.atTop, (pull (T.map j.property).token D).map (p.rise q f j) ≫ₐ v.app j =
      u.app j ≫ₐ (pull (T.map j.property).token E).map (p.rise q f j) := by
  refine ((p.thread q d f).trans v).detect (u.trans (p.thread q e f)) (fun _ => rfl) ?_
  change (p.thread q d f).top ≫ₐ v.top = u.top ≫ₐ _
  rw [hu, hv]
  exact α.naturality (p.top q f)

end Pier

namespace Dock
variable (s : Dock h i)

def pad (j : Set.Ici i) : Pad (T.stage j).token :=
  s.o.lift (s.p.lift j) (s.q.lift j) (s.r.lift j)

def padTop : Pad G.token :=
  s.o.lift s.p.liftTop s.q.liftTop s.r.liftTop

lemma pad_covers (j : Set.Ici i) : (s.pad j).Covers :=
  s.o.covers_lift _ _ _ s.covers

lemma padTop_covers : s.padTop.Covers :=
  s.o.covers_lift _ _ _ s.covers

variable [IsDirectedOrder ι]

lemma get (h : T.IsAffineLimit) {o : Pad (T.stage i).token} (hc : o.Covers) :
    Nonempty (Dock h i) := by
  obtain ⟨p⟩ := Pier.get h o.x
  obtain ⟨q⟩ := Pier.get h o.y
  obtain ⟨r⟩ := Pier.get h o.z
  exact ⟨⟨o, hc, p, q, r⟩⟩

lemma future (s : Dock h i) {j} (a : i ≤ j) : Nonempty (Dock h j) :=
  get h (s.pad_covers ⟨j, a⟩)

variable {D E F : KD (T.stage i).token}

lemma reflect_hom (d : Whole D) (e : Whole E)
    (α : (pull (T.proj i).token D).Nat (pull (T.proj i).token E)) :
    ∃ u : Thread (s.p.coil d) (s.p.coil e) s.p.c.self,
      u.top = α.eval s.p.pointTop ∧
      ∀ᶠ j in atTop, ∃ β : (pull (T.map j.property).token D).Nat
        (pull (T.map j.property).token E), β.eval (s.pad j).x = u.app j := by
  obtain ⟨u, hu⟩ := (s.p.coil d).lift (s.p.coil e) s.p.c.self
    (x := α.eval s.p.pointTop) (α.base_eval _)
  obtain ⟨v, hv⟩ := (s.q.coil d).lift (s.q.coil e) s.q.c.self
    (x := α.eval s.q.pointTop) (α.base_eval _)
  refine ⟨u, hu, ?_⟩
  have sq := s.p.square s.q d e u v α hu hv
  filter_upwards [sq s.o.l, sq s.o.r] with j l r
  exact Pad.hom (s.pad_covers j) (d.pull _).good (d.pull _).strong (e.pull _).along
    (u.app j) (v.app j) (u.base j) (v.base j) l r

include s

lemma reflect_like (d : Whole D) (e : Whole E)
    (l : Like (pull (T.proj i).token D) (pull (T.proj i).token E)) :
    ∀ᶠ j : Set.Ici i in atTop, Like (pull (T.map j.property).token D)
      (pull (T.map j.property).token E) := by
  obtain ⟨α, c⟩ := l
  obtain ⟨u, h, a⟩ := s.reflect_hom d e α
  filter_upwards [a, u.vertical (by rw [h]; exact c.cart _)] with j e₁ v
  obtain ⟨β, r⟩ := e₁
  exact pad_like (s.pad_covers j) (d.pull _) (e.pull _) β (by rw [r]; exact v)

lemma reflect_round (d : Whole D) (e : Whole E) (f : Whole F)
    (l : Round (pull (T.proj i).token D) (pull (T.proj i).token E)
      (pull (T.proj i).token F)) :
    ∀ᶠ j : Set.Ici i in atTop, Round (pull (T.map j.property).token D)
      (pull (T.map j.property).token E) (pull (T.map j.property).token F) := by
  obtain ⟨a, b, c, t⟩ := l
  obtain ⟨x, hx, xj⟩ := s.reflect_hom d e a
  obtain ⟨y, hy, yj⟩ := s.reflect_hom e f b
  obtain ⟨z, hz, zj⟩ := s.reflect_hom f d.up c
  have top := t s.p.pointTop
  have top' : Tri x.top y.top z.top := by rw [hx, hy, hz]; exact top
  filter_upwards [xj, yj, zj, x.tri y z top'] with j h₁ h₂ h₃ tj
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  obtain ⟨w, hw⟩ := h₃
  refine pad_round (s.pad_covers j) (d.pull _) (e.pull _) (f.pull _) u v w ?_
  unfold TestTri
  erw [hu, hv, hw]
  exact tj

end Dock
end Net
end OAI.NumberTheory.Langlands.AG
