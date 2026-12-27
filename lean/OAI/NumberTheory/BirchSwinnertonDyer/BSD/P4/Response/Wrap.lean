module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Landing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Token

/-!
# Extracting a detour from the external product

Suppose we have matching vertical arrows of the active, spare and
joint slots, at each end related by a bridge.
Suppose the joint arrow, after repetition, makes a detour via an
already interesting object (the edge wire).
And suppose the unit arrow factors through the spare arrow, after
the same repetition.
Then the active arrow also makes this detour.

Here the detours are in mist; unit factorization and bridges are ordinary.
All movements carry appropriate readability; modulo these and checking
coherence, the lemma is the obvious manipulation of arrows and tensor products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Response
open P2 Log SharedCat Short Net

variable {α I J K : Type} {b : Budget α} {N : Net b} {s : Audience N}
    {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {m : α × ℕ → ℕ}

section
variable {A : Walls α I} {X Y U V : N.Gallery R A}

/-- Readable factorization through another arrow. -/
def Through
    (p : Mural s X) (q : Mural s Y) (f : X ⟶ Y)
    (u : Mural s U) (v : Mural s V) (g : U ⟶ V) : Prop :=
  ∃ a d, p.Reads u a ∧ v.Reads q d ∧ a ≫ g ≫ d = f

namespace Through
variable {p : Mural s X} {q : Mural s Y} {u : Mural s U} {v : Mural s V}
    {f : X ⟶ Y} {g : U ⟶ V}

lemma refl (p : Mural s X) (q : Mural s Y) (f : X ⟶ Y) :
    Through p q f p q f :=
  ⟨_,_,p.reads_id,q.reads_id,by simp⟩

lemma across {a d}
    (ha : p.Bright u a) (hd : q.Bright v d)
    (h : Across a d f g) :
    Through p q f u v g :=
  ⟨_,_,ha.clear.reads,hd.symm.clear.reads, by rw [h.hom_assoc]; simp⟩

lemma trans {X' Y' : N.Gallery R A} {x : Mural s X'} {y : Mural s Y'} {g'}
    (h : Through p q f u v g) (h' : Through u v g x y g') :
    Through p q f x y g' :=
  let ⟨_,_,a,d,e⟩ := h
  let ⟨_,_,a',d',e'⟩ := h'
  ⟨_,_,a.comp a', d'.comp d, by rw [← e, ← e']; simp⟩

variable {B : Walls α J} {D : Walls α K} {X' Y' U' V' : N.Gallery R B}
    {p' : Mural s X'} {q' : Mural s Y'} {u' : Mural s U'} {v' : Mural s V'}
    {f' : X' ⟶ Y'} {g' : U' ⟶ V'}

lemma times (c : Fork A B D)
    (h : Through p q f u v g) (h' : Through p' q' f' u' v' g') :
    Through (p.times c p') (q.times c q') ((tensor c).map f f')
      (u.times c u') (v.times c v') ((tensor c).map g g') :=
  let ⟨_,_,a,d,e⟩ := h
  let ⟨_,_,a',d',e'⟩ := h'
  ⟨_,_,a.times c a',d.times c d', by rw [BiAdd.comp_map,BiAdd.comp_map,e,e']⟩

lemma repeat_lamp (hm : Many.Fits b.bump m)
    (h : Through p q f u v g) :
    Through (p.lamp hm) (q.lamp hm) ((lamp hm).map f)
      (u.lamp hm) (v.lamp hm) ((lamp hm).map g) :=
  (refl (Mural.flock hm) _ (𝟙 _)).times (Net.base A) h

lemma detour (t : Tier N (.ordinary R) B A) (h : Through p q f u v g)
    {E} {via : Lens (scene (.ordinary R) B s) E}
    (d : Detour (u.lens t) via (v.lens t) (t.send.map g)) :
    Detour (p.lens t) via (q.lens t) (t.send.map f) :=
  let ⟨_,_,a,j,e⟩ := h
  d.whisker (a.lens t) (j.lens t) (by rw [← Functor.map_comp, ← Functor.map_comp, e])

end Through

/-- Unit factors, readably, through a repeated arrow. -/
def ShowsUnit
    (hm : Many.Fits b.bump m)
    (p : Mural s X) (q : Mural s Y) (f : X ⟶ Y) : Prop :=
  Through Mural.unit Mural.unit (𝟙 _)
    (p.lamp hm) (q.lamp hm) ((lamp hm).map f)

lemma showsUnit (hm : Many.Fits b.bump m)
    {p : Mural s X} {q : Mural s Y} {u : Mural s U} {f : X ⟶ Y}
    (h : Through u u (𝟙 _) p q f)
    (e : ∃ i, Mural.unit.Bright (u.lamp hm) i) :
    ShowsUnit hm p q f := by
  obtain ⟨i,hi⟩ := e
  have h' := h.repeat_lamp hm
  rw [CategoryTheory.Functor.map_id] at h'
  exact (Through.across hi hi (.id _)).trans h'

end

section
variable [Fintype I] [LinearOrder I]
    {A B : Walls α I} {Y : Walls α Unit} {D : Walls α (Plus I)}
    (c : Cabin M B Y A D)
    {w : N.Fabric I} {v : N.Fabric Unit} {o : N.Fabric (Plus I)}
    {hv : Ready C Y v} {hw : Ready C A w} {ho : Ready C D o}
    (k : Splice c.foyer hv hw ho)
    (hm : Many.Fits b.bump m)
    {y y' : N.Weft Unit} {d d' : N.Weft I} {z z' : N.Weft (Plus I)}
    {ps ps' : N.Ps Unit} {qs qs' : N.Ps I} {rs rs' : N.Ps (Plus I)}
    {p : Reading s v.keys ps} {p' : Reading s v.keys ps'}
    {q : Reading s w.keys qs} {q' : Reading s w.keys qs'}
    {r : Reading s o.keys rs} {r' : Reading s o.keys rs'}
    (l : Ride R Y y ps y' ps')
    (a : Ride R A d qs d' qs')
    (u : Ride R B d qs d' qs')
    (j : Ride R D z rs z' rs')

structure Pairing
    (hv : Ready C Y v) (hw : Ready C A w) (_ho : Ready C D o)
    (p : Reading s v.keys ps) (q : Reading s w.keys qs) (r : Reading s o.keys rs)
    (y : N.Weft Unit) (d : N.Weft I) (z : N.Weft (Plus I)) : Prop where
  fuse : Fuse y ps d qs z rs
  left : (hv.mural p y).Full
  right : (hw.mural q d).Full
  shades : Together p q r

variable (g : Pairing hv hw ho p q r y d z) (g' : Pairing hv hw ho p' q' r' y' d' z')
include g g' k a

lemma wrap
    (h : ShowsUnit hm (hv.mural p y) (hv.mural p' y') (v.ride l)) :
    Through
      ((c.readyB hw).mural q d) ((c.readyB hw).mural q' d') (w.ride u)
      (c.floodMural hm (ho.mural r z)) (c.floodMural hm (ho.mural r' z'))
        ((c.flood hm).map (o.ride j)) := by
  have h₂ := Through.times c.out h
    (Through.refl (hw.mural q d) (hw.mural q' d') (w.ride a))
  have h₁ := Through.across
    (c.latch_bright hw g.fuse.right g.right).symm
    (c.latch_bright hw g'.fuse.right g'.right).symm
    (c.latch_across hw _ _ a u).symm
  have h₃ := Through.across
    (c.zipper_bright hm k g.fuse g.left g.right g.shades)
    (c.zipper_bright hm k g'.fuse g'.left g'.right g'.shades)
    (c.zipper_across hm k _ _ l a j)
  exact (h₁.trans h₂).trans h₃

lemma unwrap {M₀ : Walls α K} (t : Tier N (.ordinary R) M₀ B)
    (h : ShowsUnit hm (hv.mural p y) (hv.mural p' y') (v.ride l))
    {E} {via : Lens (scene (.ordinary R) M₀ s) E}
    (det : Detour (ho.look (c.next hm t) r z) via (ho.look (c.next hm t) r' z')
      ((c.next hm t).hop o j)) :
    Detour ((c.readyB hw).look t q d) via ((c.readyB hw).look t q' d') (t.hop w u) :=
  (wrap c k hm l a u j g g' h).detour t det

end

/-!
## Passage

Use positive Tate carrier to get the unit factorization on the spare:
the first small reading is the unit after repetition (Token). It includes
as a tail in the final reading. In Gallery, choose a retraction for this
tail via a lifted splitting at base. Choose a section of the first reading
using a unary certificate.
-/

variable {Y : Walls α Unit} {u v : OTb b.bump Unit}
    {H L p d : Duration b.bump} {f : N.Ferry} (c : Germ.Boot C b.bump Y f.word)

/-- Wire at unary width u to pin d at width v. -/
abbrev Traverse
    (R : Realization) [R.World] (Y : Walls α Unit)
    (N : Net b) (u v : OTb b.bump Unit) (d : Duration b.bump) :=
  Ride R Y (Weft.fixed (N:=N) u) [] (.fixed v) [iarch () d]

variable (τ : Traverse R Y N u v d)
    (rise : Shift () H u v) (wider : p + H = d)
    (hq : f.fabric.Quiet)

include rise wider hq

lemma retract_pin :
    ∃ g, (f.pinMural c s v d).Reads (f.pinMural c s u p) g ∧
      f.fabric.ride τ ≫ g = f.read R Y u p := by
  let st : Stripe u v (Germ.pinPanel p) (Germ.pinPanel d) (Germ.pinPanel H) :=
    rise.tail (P:=.nil) wider
  obtain ⟨g,hg,e⟩ := (c.split st).1.exists_ret
  have h := hq.track (ps:=[iarch () d]) (qs:=[iarch () p]) (x:=v) (y:=u) g
  refine ⟨_,h.reads (f.frost_pin c s _ _) (f.frost_pin c s _ _) (Paint.reads_pure hg),?_⟩
  let r : Step R Y u .nil u (Germ.pinPanel p) := .sub (List.nil_subset _)
  refine ((f.fabric.track_ride τ (r.trans (st.fst R Y))).comp h).eq
    (f.track_read R Y u p) ?_
  exact (r.arrow_trans_assoc (st.fst R Y) f.word g).symm.trans
    ((congrArg (Germ.read R Y f.word u p ≫ ·) e).trans (Category.comp_id _))

lemma pin_traverse (seed : Germ.Cert c f.baton u p L L) :
    Through (f.pinMural c s u p) (f.pinMural c s u p) (𝟙 _)
      (f.pane c s u L) (f.pinMural c s v d) (f.fabric.ride τ) := by
  obtain ⟨g,hg,eg⟩ := retract_pin c τ (s:=s) rise wider hq
  obtain ⟨a,ea,ha⟩ := f.section_read c seed s hq le_rfl
  exact ⟨_,_,ha.comp (f.wire_pane c seed s le_rfl), hg, by rw [Category.comp_id,eg,ea]⟩

omit rise wider hq

lemma traverse (rise : Shift () H u v) :
    Traverse R Y N u v d :=
  (Ride.inc (fun i => (Twist.reindexHom i.rr i.lift.lin).monotone' rise.le)).trans
    (.sub (List.nil_subset _))

structure Pass
    {f : N.Ferry} (c : Germ.Boot C b.bump Y f.word)
    (m : α × ℕ → ℕ) (u v : OTb b.bump Unit) (p H L d : Duration b.bump) : Prop where
  light : b.Light
  rise : Shift () H u v
  wider : p + H = d
  small : ∀ i, Nonempty (Unique (f.word i).ι)
  quiet : f.fabric.Quiet
  eq : ∀ i, (m i : ℝ) * p.val i = R.b
  seed : Nonempty (Germ.Cert c f.baton u p L L)

lemma Pass.shows {c : Germ.Boot C b.bump Y f.word} (hm : Many.Fits b.bump m)
    (g : Pass (f:=f) c m u v p H L d) :
    ShowsUnit hm (f.pane c s u L) (f.pinMural c s v d) (f.fabric.ride τ) := by
  obtain ⟨seed⟩ := g.seed
  exact showsUnit hm (pin_traverse c τ g.rise g.wider g.quiet seed)
    (f.token c g.light (fun i => (g.small i).some) g.quiet u p hm g.eq s)

/-- The spare and active degrees form the joint degree. -/
def Rectangle (u : OTb b.bump Unit) (a : N.Weft Unit) (Z : N.Weft Ax) : Prop :=
  ∀ i, Z i = knot (i.pin u) (a i)

lemma seamless_one {α : Type} {u : α → ℝ} (p : Span u) :
    Seamless [iarch () p] [] [iarch y p] := by
  rw [iarch_eq,iarch_eq]
  exact Seamless.nil.new _

lemma seamless_two {α : Type} {u : α → ℝ} (p q : Span u) :
    Seamless [iarch () p] [iarch () q] [iarch y p, iarch x q] := by
  simp only [iarch_eq]
  exact (Seamless.nil.old ..).new _

variable (X : Focus s)

lemma solo {V} : (X.mark ()).Fits V [] :=
  (X.nil ()).mono (fun _ _ => rfl)

variable {A B : Walls α Unit} {D : Walls α Ax}
    {w : N.Fabric Unit} {o : N.Fabric Ax}
    (hw : Ready C A w) (ho : Ready C D o)
    {a a' : N.Weft Unit} {Z G : N.Weft Ax}

lemma full_solo :
    (hw.mural (solo X).read a).Full :=
  hw.full_all (fun i t => (solo X i t).armed)

lemma pairing_start (r : Rectangle u a Z) (L : Duration b.bump) :
    Pairing (f.armedReady c) hw ho
      ((f.sheltered L).read (List.nil_subset _)) (solo X).read (duet X L).wire
      (.fixed u) a Z :=
  ⟨⟨secure_nil _,secure_nil _,secure_nil _,r,.nil⟩,
    f.full_pane c s u L, full_solo X hw, fun i t => seamless_two (i.dur L) (X i t)⟩

lemma pairing_end (r : Rectangle v a' G) (d : Duration b.bump) :
    Pairing (f.armedReady c) hw ho
      (f.sheltered d).pure (solo X).read (duet X d).read
      (.fixed v) a' G :=
  ⟨⟨secure_one _ _,secure_nil _,secure_one _ _,r,seamless_one d⟩,
    f.full_pinMural c s v d, full_solo X hw, fun i t => seamless_two (i.dur d) (X i t)⟩

variable {X c}
    (cab : Cabin M B Y A D)
    (k : Splice cab.foyer (f.armedReady c) hw ho)
    (hm : Many.Fits b.bump m)
    {M₀ : Walls α K} (t : Tier N (.ordinary R) M₀ B)
    (h : ∀ i, a i ≤ a' i)

variable {S Q : Cut (OTb b.bump Ax)} {r π : Duration b.bump}
    {T F V : N.Weft Ax}
    {lane : Lane (Plus.ends ()) S H L r T F V X}

include k in
lemma passage
    (price : Pass (f:=f) c m u v p H L d)
    (start : Rectangle u a Z)
    (stop : Rectangle v a' G)
    (land : Landing lane Q d π Z G)
    (go : lane.Opens ho (cab.next hm t) keys) :
    Detour ((cab.readyB hw).port t (solo X) a)
      (ho.port (cab.next hm t) (lane.enter keys) Z)
      ((cab.readyB hw).port t (solo X) a') (t.hop w (.inc h)) :=
  unwrap cab k hm (traverse price.rise) (.inc h) (.inc h) land.ride
    (pairing_start c X hw ho start L) (pairing_end c X hw ho stop d) t
    (price.shows _ hm) (land.detour ho _ go)

end BSD.P4.Response

end OAI.NumberTheory.BirchSwinnertonDyer
