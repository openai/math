module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ferry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Ribbon
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Ticket

/-!
# Readability from seed tickets

From a seed ticket we can read a reel. First work with fixed paints,
i.e. the ones directly pulled from the ticket on an `α`-plot. On
these we have a `Can` witness (on readings), not necessarily
ordinary liftability; passes even through product with a full
mural, and becomes a lift on applying any echo.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Short
open P2 Log

variable {α β I J K : Type} {b : Budget α} {R : Realization} [R.World]
    (Φ : Drapery.{u,v,w,h} R) {N : Net b}
    {A : Net.Walls α I} {B : Net.Walls α J} {D : Net.Walls α K}

namespace Paint

variable {X Y : Seen R b.bump A}

def Peeks (p : Paint X) (q : Paint Y) (f : X ⟶ Y) : Prop :=
  ∃ g, Φ.Can p.rig q.rig g ∧ p.read ≫ g = f ≫ q.read

variable {Φ} {p : Paint X} {q : Paint Y} {f : X ⟶ Y}

lemma Peeks.freeze (h : p.Peeks Φ q f) (i : N.Pt) :
    (i.freeze p).Peeks Φ (i.freeze q) (i.still.map f) :=
  let ⟨_,t,e⟩ := h
  ⟨_, Φ.can_pull i.r t, congrArg i.still.map e⟩

variable {Z : Seen R b.bump B} {r : Paint Z}

lemma Peeks.left (fork : ∀ i, Forked (B i).s (A i).s (D i).s)
    (hr : r.rig.Represented) (h : p.Peeks Φ q f) :
    (r.times fork p).Peeks Φ (r.times fork q) ((Seen.tensor fork).map (𝟙 _) f) :=
  let ⟨_,t,e⟩ := h
  ⟨_, Φ.can_left fork hr t, by
    simp only [times, ← SharedCat.BiAdd.map_comp, e, Category.comp_id, Category.id_comp]⟩

lemma Peeks.right (fork : ∀ i, Forked (A i).s (B i).s (D i).s)
    (h : p.Peeks Φ q f) (hr : r.rig.Represented) :
    (p.times fork r).Peeks Φ (q.times fork r) ((Seen.tensor fork).map f (𝟙 _)) :=
  let ⟨_,t,e⟩ := h
  ⟨_, Φ.can_right fork t hr, by
    simp only [times, ← SharedCat.BiAdd.map_comp, e, Category.comp_id, Category.id_comp]⟩

end Paint

namespace Net

variable {s : Audience N}

def Fuzzy {X Y : N.Gallery R A} (f g : X ⟶ Y) : Prop :=
  ∀ i : N.Pt, Φ.Close (b:=i.full) (i.there.map f) (i.there.map g)

def Mural.Peeks {X Y : N.Gallery R A}
    (p : Mural s X) (q : Mural s Y) (f : X ⟶ Y) : Prop :=
  ∀ i a, (p.paint i a).Peeks Φ (q.paint i a) (i.there.map f)

variable {Φ}
section
variable {X Y : N.Gallery R A} {Z : N.Gallery R B}
    {p : Mural s X} {q : Mural s Y}
    {r : Mural s Z} {f g : X ⟶ Y}

lemma Fuzzy.left (fork : Fork B A D) (Z : N.Gallery R B) (h : Fuzzy Φ f g) :
    Fuzzy Φ ((tensor fork).map (𝟙 Z) f) ((tensor fork).map (𝟙 Z) g) :=
  fun i => Horizon.Close.rfl.tensor (fork.here i) (h i)

lemma Fuzzy.right (fork : Fork A B D) (Z : N.Gallery R B) (h : Fuzzy Φ f g) :
    Fuzzy Φ ((tensor fork).map f (𝟙 Z)) ((tensor fork).map g (𝟙 Z)) :=
  fun i => (h i).tensor (fork.here i) Horizon.Close.rfl

lemma Fuzzy.send (t : Tier N Φ D A) (h : Fuzzy Φ f g) :
    t.send.map f = t.send.map g :=
  Graph.Rep.hom_ext fun i => (t.echo i).close (h i)

namespace Mural.Peeks

lemma left (fork : Fork B A D) (hr : r.Full) (h : p.Peeks Φ q f) :
    (r.times fork p).Peeks Φ (r.times fork q) ((tensor fork).map (𝟙 Z) f) :=
  fun i a => without_expected_type (h i a).left (fork.here i) (hr i a)

lemma right (fork : Fork A B D) (h : p.Peeks Φ q f) (hr : r.Full) :
    (p.times fork r).Peeks Φ (q.times fork r) ((tensor fork).map f (𝟙 Z)) :=
  fun i a => without_expected_type (h i a).right (fork.here i) (hr i a)

lemma lens (t : Tier N Φ D A) (h : p.Peeks Φ q f) :
    (p.lens t).Reads (q.lens t) (t.send.map f) :=
  Mural.reads t fun i a =>
    let ⟨_,k,e⟩ := h i a
    ⟨_,(t.echo i).can k,e⟩

end Mural.Peeks
end

namespace Fabric

variable [Finite I] [LinearOrder I] {w : N.Fabric I} {x y : OTb b.bump I}
    {ps qs : N.Ps I}
    {p : Paint (w.base R A x ps)} {q : Paint (w.base R A y qs)}
    {f f' : w.base R A x ps ⟶ w.base R A y qs}
    {g g' : w.fixed R A x ps ⟶ w.fixed R A y qs}

lemma Track.fuzzy (h : w.Track f g) (h' : w.Track f' g') (l : Φ.Close f f') :
    Fuzzy Φ g g' := by
  intro i
  rw [h.look, h'.look]
  exact l.pull _ _

lemma Track.peeks (h : w.Track f g) (l : p.Peeks Φ q f) :
    (w.freeze (s:=s) p).Peeks Φ (w.freeze q) g := by
  intro i a
  rw [h.look]
  exact l.freeze i

end Fabric

namespace Ferry

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {Y : Walls α Unit} (p : N.Ferry) (a : Germ.Boot C b.bump Y p.word)
    {x : OTb b.bump Unit} {r L H : Duration b.bump}
    (z : Germ.SeedTicket Φ a p.baton x r L H)

def snip (p : N.Ferry) (x : OTb b.bump Unit) (l : r ≤ L) :
    p.Pin R Y x L ⟶ p.Pin R Y x r :=
  p.fabric.ride (.snip (iarch_mono _ l))

lemma recover_ready : p.fabric.Coaxial (x:=x) (ps:=[iarch () L])
    (y:=x) (qs:=[]) (R:=R) (A:=Y) z.reel :=
  p.coaxial _ z.comm

def recover : p.Pin R Y x L ⟶ p.Wire R Y x :=
  (p.recover_ready a z).go

lemma track_recover : p.fabric.Track z.reel (p.recover a z) :=
  (p.recover_ready a z).track

lemma recover_ret : Fuzzy Φ (p.read R Y x L ≫ p.recover a z) (𝟙 _) :=
  ((p.track_read R Y x L).comp (p.track_recover a z)).fuzzy p.fabric.track_id z.ret

lemma recover_short : Fuzzy Φ (p.recover a z ≫ p.read R Y x r) (p.snip x z.sm) := by
  have b : p.fabric.Track (Germ.snip R Y p.word x z.sm) (p.snip x z.sm) :=
    p.fabric.track_ride (.snip (iarch_mono _ z.sm))
      (ShelfSpot.step R Y (ShelfSpot.short () x z.sm))
  exact ((p.track_recover a z).comp (p.track_read R Y x r)).fuzzy b z.short

variable (s)

lemma recover_peeks :
    (p.fabric.freeze (s:=s) (Paint.pure (a.rig x L))).Peeks Φ
      (p.fabric.freeze ⟨_,Germ.read R Y p.word x H,a.rig x H⟩)
      (p.recover a z) :=
  (p.track_recover a z).peeks ⟨_,z.can,Category.id_comp _⟩

end Ferry
end Net
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
