module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Trip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Cadence.Plane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Drive

/-!
Action on books over actions and a family of passports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

variable {I : Type} {V W Z : Venue I}

structure Stop (K : DGCat.{0}) (x : Book V) (y : Book W) where
  act : Act K x.cat y.cat
  plain : Brand (Act K V.A y.cat)
  pin : I → Brand (Act K x.cat W.O)

namespace Stop

variable {x : Book V} {y : Book W}

structure Fits {K : DGCat.{0}} (b : Stop K x y)
    (k : Act K V.A W.A) (h : Act K V.O W.O) : Prop where
  plain : b.plain.Fits (send y.m k) (pull x.m b.act)
  pin (i) : (b.pin i).Fits (send (y.H.q i) b.act) (pull (x.H.q i) h)

def Plays {K : DGCat.{0}} (b : Stop K x y)
    (q : K.Obj) (L : Passport V W)
    (a : Brand (Enh V.A W.A)) (o : Brand (Enh V.O W.O)) : Prop :=
  ∃ l, L.Stanza x y (b.act.ob q) l
    (fun i => vertex q (b.pin i) * pre (x.H.q i) o)
    (post y.m a⁻¹ * vertex q b.plain)

set_option backward.isDefEq.lazyProjDelta false
variable {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]

section Raw

structure Roll (r : Type) [SmallCategory r] [Preadditive r] [Linear ℚ r] (V W : Venue I) where
  k : Act (cpx r) V.A W.A
  h : Act (cpx r) V.O W.O
  band : Brand (Act (cpx r) V.A W.O)
  L : r → Passport V W
  a : r → Brand (Enh V.A W.A)
  o : r → Brand (Enh V.O W.O)

namespace Roll

variable (g : Roll r V W)

structure Good : Prop where
  band : g.band.Fits (send W.η g.k) (pull V.η g.h)
  fits (q) : (g.L q).Fits
  a (q) : (g.a q).Fits (g.k.ob (cpx.single r q)) (g.L q).a
  o (q) : (g.o q).Fits (g.h.ob (cpx.single r q)) (g.L q).o
  mark (q) :
    vertex (cpx.single r q) g.band * pre V.η (g.o q) = post W.η (g.a q) * (g.L q).tag

def cadence : Cadence r V.u V.d W.u W.d :=
  ⟨g.h,fun q => (g.L q).c,fun q => (g.L q).p,fun i q => (g.L q).yellow i,
    fun q => (post W.d (g.o q) * (g.L q).mint)⁻¹⟩

def left (q) := post W.j (g.a q) * (g.L q).blue

variable {g}

lemma Good.cadence (h : g.Good) : g.cadence.Fits where
  yellow i q := (h.fits q).yellow i
  green q := (((h.o q).post W.d).trans (h.fits q).mint).symm

private lemma cell {T : DGCat.{0}} (A : Enh (cpx r) T) (q : r) :
    (cells A).obj q = A.ob (cpx.single r q) := rfl

lemma Good.plane (h : g.Good) (hx : x.Fits) (hy : y.Fits) :
    g.cadence.Plane x.tent y.tent g.k g.left (fun _ => g.band) (fun _ => True) where
  source := hx.tent
  target := hy.tent
  left q := ((h.a q).post W.j).trans (h.fits q).blue
  right _ := h.band
  square i q j _ := by
    apply congrArg
    rw [cell]
    dsimp only [Book.tent,Cadence.ladder,Ladder.tunnel,Roll.cadence]
    change post (W.u i) (g.left q) *
      (pre V.j ((g.L q).yellow i) * post (g.L q).p (V.bond i) *
       pre V.η (post W.d (g.o q) * (g.L q).mint)⁻¹) =
        pre (g.k.ob (cpx.single r q)) (W.bond i) *
          post W.d (vertex (cpx.single r q) g.band)
    have t := Brand.interchange (hy.venue i) (h.a q)
    rw [post_comp,post_comp] at t
    rw [Roll.left,map_mul,mul_assoc, ← mul_assoc (post _ (Passport.blue _)),
      ← (h.fits q).square i]
    rw [eq_mul_inv_iff_mul_eq.mpr t,eq_mul_inv_iff_mul_eq.mpr (h.mark q)]
    simp only [map_mul,map_inv,pre_post]
    group

variable {b : Stop (cpx r) x y} {l : r → Brand (Enh x.cat W.C)}

lemma play (h : g.Good) (hx : x.Fits) (hy : y.Fits)
    (c : g.cadence.Carries x.H y.H b.act l b.pin)
    (z : g.cadence.FullLyric x.tent y.tent g.k b.act g.left (fun _ => g.band) l b.pin b.plain)
    (q : r) :
    b.Plays (cpx.single r q) (g.L q) (g.a q) (g.o q) := by
  let t := cpx.single r q
  refine ⟨l q,⟨c.left q,?_,?_⟩,?_,?_,?_⟩
  · intro i
    exact ((c.right i).vertex t).trans ((h.o q).pre _)
  · intro i
    have u := c.square i q
    rw [cell] at u
    dsimp only [Cadence.path, Roll.cadence] at u
    change post (W.u i) (l q) *
      (pre x.H.p ((g.L q).yellow i) * post (g.L q).p (bond x.H i) *
      pre (x.H.q i) (post W.d (g.o q) * (g.L q).mint)⁻¹) =
      pre (b.act.ob t) (bond y.H i) * post W.d (vertex t (b.pin i)) at u
    rw [Passport.path, eq_mul_inv_iff_mul_eq.mpr u]
    simp only [map_mul,map_inv,pre_post]
    unfold t
    group
  · exact ((h.a q).symm.post y.m).trans (z.along.vertex t)
  · have u := z.left q
    rw [cell] at u
    dsimp only [Book.tent,Roll.cadence] at u
    change post y.H.p (vertex t b.plain) * pre x.m (l q) * post (g.L q).c x.left =
      pre (g.k.ob t) y.left * g.left q at u
    have v := Brand.interchange hy.left (h.a q)
    rw [post_comp] at v
    rw [map_mul,mul_assoc, mul_assoc,← mul_assoc (post y.H.p (vertex t b.plain)), u,
      Roll.left,← mul_assoc (pre _ y.left),← v,map_inv,map_inv]
    group
  · intro i
    have u := congrArg (vertex (K := (cpx r).bar) t) (z.right i)
    rw [map_mul,map_mul,map_mul,vertex_sent (y.H.q i) b.plain t,
      vertex_pulled x.tent.map (b.pin i) t,vertex_switchIn g.cadence.h (x.tent.right i) t,
      vertex_switchOut g.k (y.tent.right i) t] at u
    dsimp only [Book.tent,Roll.cadence] at u
    change post (y.H.q i) (vertex t b.plain) * pre x.m (vertex t (b.pin i)) *
        post (g.h.ob t) (x.right i) = pre (g.k.ob t) (y.right i) * vertex t g.band at u
    have v := Brand.interchange (hy.right i) (h.a q)
    rw [post_comp] at v
    have w := Brand.interchange (h.o q) (hx.right i)
    rw [pre_comp] at w
    rw [map_mul,map_inv,map_inv,map_mul]
    rw [mul_assoc, mul_assoc, mul_assoc, ← w, ← mul_assoc (pre x.m (vertex t (b.pin i))),
      ← mul_assoc (post (y.H.q i) (vertex t b.plain)), ← mul_assoc (post (y.H.q i) (vertex t b.plain)), u,
      mul_assoc (pre _ _), h.mark, ← mul_assoc (pre _ _), ← v]
    group

lemma Good.stop [SeatLaw] [Nonempty I]
    [Stable W.C] [Stable W.P] [Stable W.O]
    {ac : Set (Price W.C.triCat)} {ae : Set (Price W.P.triCat)}
    {s : Schedule V} (h : g.Good) (hx : x.Fits) (hy : y.Fits)
    (run : s.Runs) (ok : s.Accepts ac ae g.L) :
    ∃ b : Stop (cpx r) x y, b.Fits g.k g.h ∧
      ∀ q, b.Plays (cpx.single r q) (g.L q) (g.a q) (g.o q) := by
  have j : Judging s.c.seal s.o.seal s.p.seal ac ae g.cadence :=
    ⟨run.color,run.pin,ok.finish,ok.pool,ok.displays,ok.price,ok.pinPrice⟩
  have p := h.plane hx hy
  obtain ⟨b,l,v,c⟩ := p.seat s.c.seal s.o.seal s.p.seal s.a.seal j h.cadence (by
    intro i
    obtain ⟨z,e⟩ := run.seeds i
    exact ⟨z,trivial,e⟩)
  obtain ⟨m,z⟩ := p.full_lyric s.c.seal s.o.seal s.p.seal s.a.seal j h.cadence
    run.plain run.covers (fun _ => trivial) c
  exact ⟨⟨b,m,v⟩,⟨z.along,c.right⟩,play h hx hy c z⟩

end Roll
end Raw
end Stop
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
