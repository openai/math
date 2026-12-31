module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Stop

/-!
Evaluating an action on books.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

namespace Stop

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {V W Z : Venue I}
variable {x : Book V} {y : Book W} {z : Book Z}

variable {R K : DGCat.{0}} {j : Enh R K} {S : Diag seq R → Prop}
variable {b : Stop R x y} {d : Stop K x z}
    {k : Act R V.A W.A} {h : Act R V.O W.O}
    {M : Passport W Z}
    {u : Brand (Act R V.A Z.A)} {v : Brand (Act R V.O Z.O)}

def fare (M : Passport W Z) (u : Brand (Act R V.A Z.A)) (q : R.Obj)
    (a : Brand (Enh V.A W.A)) :=
  vertex q u * post M.a a

def ticket (M : Passport W Z) (v : Brand (Act R V.O Z.O)) (q : R.Obj)
    (o : Brand (Enh V.O W.O)) :=
  vertex q v * post M.o o

def Played (j : Enh R K) (b : Stop R x y) (d : Stop K x z)
    (k : Act R V.A W.A) (M : Passport W Z)
    (u : Brand (Act R V.A Z.A)) (v : Brand (Act R V.O Z.O)) : Prop :=
  ∀ q L a o, b.Plays q L a o → Brand.Fits a (k.ob q) L.a →
    d.Plays (j.ob q) (M.comp L) (fare M u q a) (ticket M v q o)

variable {t : Enh y.cat z.cat}
    {l : Brand (Enh y.cat Z.C)} {r : I → Brand (Enh y.cat Z.O)} {m : Brand (Enh W.A z.cat)}
    {w : Brand (Act R x.cat z.cat)}

lemma played (fit : M.Fits) (st : M.Stanza y z t l r m)
    (word : w.Fits (d.act.comp j) (send t b.act))
    (plain : pre j d.plain = sent z.m u * Lap.road x.m t k w m b.plain)
    (pin : ∀ i, pre j (d.pin i) = sent (z.q i) w * Lap.road (x.q i) M.o b.act v (r i) (b.pin i)) :
    Played j b d k M u v := by
  rintro q L a o ⟨g,p⟩ mark
  have Wt : (vertex q w).Fits (d.act.ob (j.ob q)) (t.comp (b.act.ob q)) := word.vertex q
  have st' := (st.comp p fit).shift Wt
  have pr : post z.m (fare M u q a)⁻¹ * vertex (j.ob q) d.plain =
      pre L.a m * post t (post y.m a⁻¹ * vertex q b.plain) * pre x.m (vertex q w)⁻¹ := by
    rw [← vertex_pre,plain,map_mul,Lap.road_vertex,vertex_sent]
    have n := Brand.interchange st.plain mark
    rw [post_comp,post_comp] at n
    rw [fare,map_inv,map_mul,map_mul,map_inv,map_inv,map_inv]
    rw [eq_mul_inv_iff_mul_eq.mpr n]
    group
  have pi : (fun i => vertex (j.ob q) (d.pin i) * pre (x.q i) (ticket M v q o)) =
      (fun i => post (z.q i) (vertex q w) *
        (pre (b.act.ob q) (r i) * post M.o (vertex q (b.pin i) * pre (x.q i) o))) := by
    funext i
    rw [← vertex_pre,pin,map_mul,Lap.road_vertex,vertex_sent,ticket,map_mul,map_mul,pre_post]
    group
  rw [Plays,pr,pi]
  exact ⟨_,st'⟩

variable [Stable Z.A] [Stable Z.O]
    {ka : Act K V.A Z.A} {ho : Act K V.O Z.O}
    {pa : Price Z.A.triCat} {po : Price Z.O.triCat} {pz : Price z.cat.triCat}

structure Fare (z : Book Z)
    (pa : Price Z.A.triCat) (po : Price Z.O.triCat) (pz : Price z.cat.triCat) : Prop where
  plain : pa.DirectComplete
  pin : po.DirectComplete
  stage : pz.DirectComplete
  shows : pa.Display pz z.m.h
  sees (i) : pz.Display po (z.q i).h

theorem Fits.play [Stable K] [Nonempty I] (c : b.Fits k h)
    (route : Route S j) (fare : Fare z pa po pz)
    (a : Lap S j pa M.a k ka u)
    (o : Lap S j po M.o h ho v)
    (hy : y.Fits) (hz : z.Fits) (fit : M.Fits) :
    ∃ d : Stop K x z, d.Fits ka ho ∧ Runner S j pz d.act ∧ Played j b d k M u v := by
  obtain ⟨t,l,r,m,st⟩ := fit.stanza hy hz
  inhabit I
  obtain ⟨D,w,d⟩ := o.lift route (fare.sees default) fare.stage fare.pin
    (st.right _) (c.pin _)
  choose pin f p using fun i => d.ascend o route (fare.sees i) fare.stage fare.pin
    (st.right i) (c.pin i)
  obtain ⟨plain,g,h⟩ := a.ascend d route fare.shows fare.plain fare.stage st.plain c.plain
  exact ⟨⟨D,plain,pin⟩,⟨g,f⟩,d.runner,played fit st d.matchAt h p⟩

end Stop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

/-!
# Root stamp on an action

We have three actions (plain/pin/total) and specify the view of their
root functor—for the total action we might have its trip expressed
as a composition (Γ, L). A stamp presents the action at that root.
Thus induces the "pay" arrow.

Two squares:
* on any pin, after identifying the action, the pay arrow is the one
  obtained from the pin stamp.
* on a plain input, the color projection of the pay arrow is the one
  obtained from the plain stamp.

For this we only need the two outside stamps, compatible as in
`Stop.Plays`. The total stamp can be chosen to ensure both squares;
it needn't be unique. These results will also be used before dressing
by spectator arrows.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

set_option backward.isDefEq.lazyProjDelta false

variable {K B D : DGCat.{0}}

structure Stamp (A : Act K B D) (r : K.Obj) (f : Enh B D) where
  root : f ≅ A.h.obj r

namespace Stamp

variable {A : Act K B D} {r : K.Obj} {f : Enh B D}
    (s : Stamp A r f)

def word := sig s.root

lemma fits : s.word.Fits f (A.h.obj r) := Brand.fits s.root

def pay {t} (u : r ⟶ t) : f ⟶ A.h.obj t :=
  s.root.hom ≫ A.h.map u

lemma pay_comp {t k} (u : r ⟶ t) (v : t ⟶ k) :
    s.pay u ≫ A.h.map v = s.pay (u ≫ v) := by
  rw [pay,pay,Functor.map_comp,Category.assoc]

end Stamp

namespace Stop

variable {I : Type} {V W Z : Venue I}

variable {x : Book V} {y : Book W}
    {k : Act K V.A W.A} {h : Act K V.O W.O} {d : Stop K x y}
    {L : Passport V W} {r : K.Obj} {f : Enh x.cat y.cat}

variable {a : Stamp k r L.a} {o : Stamp h r L.o}
    {l : Brand (Enh x.cat W.C)} {v : I → Brand (Enh x.cat W.O)}
    {s : Brand (Enh V.A y.cat)}

structure Invoice (a : Stamp k r L.a) (o : Stamp h r L.o)
    (z : Stamp d.act r f) (v : I → Brand (Enh x.cat W.O)) (s : Brand (Enh V.A y.cat)) :
    Prop where
  pin (i) :
    post (y.q i) z.word * vertex r (d.pin i) = v i * pre (x.q i) o.word
  plain :
    post y.p (post y.m a.word * vertex r d.plain) =
      post y.p (s * pre x.m z.word)

lemma Plays.invoice (p : d.Plays r L a.word⁻¹ o.word⁻¹)
    (t : L.Stanza x y f l v s) :
    ∃ z : Stamp d.act r f, Invoice (L := L) (d := d) a o z v s := by
  obtain ⟨b,q⟩ := p
  obtain ⟨z,⟨e,rfl⟩,c,m⟩ := t.toTrip.compare q.toTrip
  refine ⟨⟨e⟩,?_,?_⟩
  · intro i
    rw [← m i,map_inv, mul_assoc, mul_assoc,inv_mul_cancel,mul_one]
    rfl
  · have u := q.color.trans t.color.symm
    rw [inv_inv, ← c,map_mul (pre x.m),pre_post] at u
    rw [map_mul (post y.p) s]
    exact (mul_right_cancel ((mul_assoc ..).trans (mul_right_cancel u).symm)).symm

variable {z : Stamp d.act r f}

lemma Fits.pin_arrow (e : d.Fits k h) (i : I) {q t : K.Obj} (u : q ⟶ t) :
    Across (vertex q (d.pin i)) (vertex t (d.pin i))
      (postMap (y.q i) (d.act.h.map u)) (preMap (x.q i) (h.h.map u)) :=
  (vertex_natural (e.pin i) u).adapt (send_arrow _ _ _) (pull_arrow _ _ _)

lemma Fits.plain_arrow (e : d.Fits k h) {q t : K.Obj} (u : q ⟶ t) :
    Across (vertex q d.plain) (vertex t d.plain)
      (postMap y.m (k.h.map u)) (preMap x.m (d.act.h.map u)) :=
  (vertex_natural e.plain u).adapt (send_arrow _ _ _) (pull_arrow _ _ _)

lemma Invoice.pin_pay (j : Invoice (L := L) (d := d) a o z v s)
    (e : d.Fits k h) (t : L.Stanza x y f l v s)
    (i : I) {q} (u : r ⟶ q) :
    Across (v i) (vertex q (d.pin i))
      (postMap (y.q i) (z.pay u)) (preMap (x.q i) (o.pay u)) := by
  have arr := e.pin_arrow i u
  have h := (Across.sig_iff (t.right i) arr.left
    (postIso (y.q i) z.root) (preIso (x.q i) o.root)).mpr (by rw [sig_post,sig_pre]; exact j.pin i)
  rw [Stamp.pay,Stamp.pay,postMap_comp,preMap_comp]
  exact h.comp arr

lemma Invoice.plain_pay (j : Invoice (L := L) (d := d) a o z v s)
    (e : d.Fits k h) (t : L.Stanza x y f l v s)
    {q} (u : r ⟶ q) :
    Across (post y.p s) (post y.p (vertex q d.plain))
      (postMap y.p (postMap y.m (a.pay u))) (postMap y.p (preMap x.m (z.pay u))) := by
  have arr := (e.plain_arrow u).post y.p
  have h := (Across.sig_iff (t.plain.post y.p) arr.left
    (postIso y.p (postIso y.m a.root)) (postIso y.p (preIso x.m z.root))).mpr (by
      rw [sig_post,sig_post,sig_post,sig_pre,← map_mul,← map_mul]; exact j.plain)
  rw [Stamp.pay,Stamp.pay,postMap_comp,preMap_comp,postMap_comp,postMap_comp]
  exact h.comp arr

end Stop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
