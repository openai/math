module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carousel.Tent

/-!
# Books and trips

A `Book` for a venue includes a stage and a map from the plain node to
it, fitting both comparisons simultaneously. `Passport.Trip` transports
between stages, again with both comparisons. `Stanza` adds the plain
comparison, respecting left (color) and right (pin) comparisons.

Composition identities here are word-level so the comparisons can be
used further downstream. For two trips with the same passport we can
find an isomorphism respecting left and right; no claim about it
respecting given plain comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall

open _root_.CategoryTheory DG DG.Brand Carousel

variable {I : Type} {V W Z : Venue I}

structure Book (V : Venue I) where
  H : Stage V.u V.d
  m : Enh V.A H.cat
  left : Brand (Enh V.A V.C)
  right : I → Brand (Enh V.A V.O)

namespace Book

variable (x : Book V)

abbrev cat := x.H.cat
abbrev p := x.H.p
abbrev q := x.H.q

def tent : Tent x.H V.A :=
  ⟨V.j,fun _ => V.η,V.bond,x.m,x.left,x.right⟩

structure Fits : Prop where
  venue : V.Fits
  left : x.left.Fits (x.p.comp x.m) V.j
  right (i) : (x.right i).Fits ((x.q i).comp x.m) V.η
  square (i) :
    post (V.u i) x.left * V.bond i = pre x.m (bond x.H i) * post V.d (x.right i)

lemma Fits.tent {x : Book V} (h : x.Fits) : x.tent.Fits := ⟨h.venue,h.left,h.right,h.square⟩

end Book

lemma Venue.Fits.book {V : Venue I} (h : V.Fits) (H : Stage V.u V.d) :
    ∃ m l r, (Book.mk (V := V) H m l r).Fits := by
  obtain ⟨m,l,r,k⟩ := Tent.exists_tent H (y := fun _ => V.η) h
  exact ⟨m,l,r,h,k.left,k.right,k.square⟩

namespace Passport

section

variable (L : Passport V W) (x : Book V) (y : Book W)

def ladder : Ladder x.H y.H :=
  ⟨L.c,L.o,L.p,L.yellow,L.mint⁻¹⟩

def path (i : I) : Brand (Enh x.cat W.P) :=
  pre x.p (L.yellow i) * post L.p (bond x.H i) * pre (x.q i) L.mint⁻¹

structure Trip (f : Enh x.cat y.cat)
    (l : Brand (Enh x.cat W.C)) (r : I → Brand (Enh x.cat W.O)) : Prop where
  left : l.Fits (y.p.comp f) (L.c.comp x.p)
  right (i) : (r i).Fits ((y.q i).comp f) (L.o.comp (x.q i))
  square (i) :
    post (W.u i) l * L.path x i =
      pre f (bond y.H i) * post W.d (r i)

structure Stanza (f : Enh x.cat y.cat)
    (l : Brand (Enh x.cat W.C)) (r : I → Brand (Enh x.cat W.O)) (s : Brand (Enh V.A y.cat)) :
    Prop extends Trip L x y f l r where
  plain : s.Fits (y.m.comp L.a) (f.comp x.m)
  color :
    post y.p s * pre x.m l * post L.c x.left = pre L.a y.left * L.blue
  pin (i) :
    post (y.q i) s * pre x.m (r i) * post L.o (x.right i) = pre L.a (y.right i) * L.tag

end

variable {L : Passport V W} {M : Passport W Z}
    {x : Book V} {y : Book W} {z : Book Z}
    {f : Enh x.cat y.cat} {g : Enh y.cat z.cat}
    {l : Brand (Enh x.cat W.C)} {r : I → Brand (Enh x.cat W.O)} {s : Brand (Enh V.A y.cat)}
    {a : Brand (Enh y.cat Z.C)} {b : I → Brand (Enh y.cat Z.O)} {c : Brand (Enh W.A z.cat)}

lemma path_eq (L : Passport V W) (x : Book V) (y : Book W) (i) :
    (L.ladder x y).path i = L.path x i := by
  simp only [ladder,Ladder.path,path,Book.p,Book.q]

lemma Trip.realized (h : L.Trip x y f l r) : (L.ladder x y).Realized f l r :=
  ⟨h.left,h.right,fun i => by rw [path_eq]; exact h.square i⟩

lemma Fits.ladder (h : L.Fits) (x : Book V) (y : Book W) : (L.ladder x y).Fits :=
  ⟨h.yellow,h.mint.symm⟩

lemma Fits.trip (h : L.Fits) (x : Book V) (y : Book W) : ∃ f l r, L.Trip x y f l r := by
  obtain ⟨f,l,r,g⟩ := (h.ladder x y).realize
  exact ⟨f,l,r,g.left,g.right,fun i => by rw [←path_eq _ _ y]; exact g.square i⟩

lemma Trip.stanza (h : L.Trip x y f l r)
    (hL : L.Fits) (hx : x.Fits) (hy : y.Fits) : ∃ s, L.Stanza x y f l r s := by
  have k := (hL.ladder x y).carry h.realized hx.tent
  obtain ⟨s,p,u,v⟩ := (hy.tent.under L.a).compare k (b := fun _ => L.tag) hL.blue
    (fun _ => hL.tag) (by
      intro i
      simp only [Tent.under,Ladder.carry,Ladder.tunnel,ladder,Book.tent]
      rw [map_inv,←mul_assoc, ←hL.square, mul_inv_cancel_right])
  simp only [Tent.under,Ladder.carry,ladder,Book.tent] at u v
  exact ⟨s,h,p, by rw [mul_assoc]; exact u, fun i => by rw [mul_assoc]; exact v i⟩

lemma Fits.stanza (h : L.Fits) (hx : x.Fits) (hy : y.Fits) :
    ∃ f l r s, L.Stanza x y f l r s := by
  obtain ⟨f,l,r,k⟩ := h.trip x y
  exact ⟨f,l,r,k.stanza h hx hy⟩

section

variable {g : Enh x.cat y.cat} {t : Brand (Enh x.cat y.cat)}

lemma Trip.shift (h : L.Trip x y f l r) (ht : t.Fits g f) :
    L.Trip x y g (post y.p t * l) (fun i => post (y.q i) t * r i) where
  left := (ht.post y.p).trans h.left
  right i := (ht.post (y.q i)).trans (h.right i)
  square i := by
    have sq := interchange (bond_fits y.H i) ht
    rw [post_comp, post_comp] at sq
    rw [map_mul,map_mul,mul_assoc,h.square,←mul_assoc,sq,mul_assoc]

lemma Stanza.shift (h : L.Stanza x y f l r s) (ht : t.Fits g f) :
    L.Stanza x y g (post y.p t * l) (fun i => post (y.q i) t * r i) (s * pre x.m t⁻¹) where
  toTrip := h.toTrip.shift ht
  plain := h.plain.trans (ht.symm.pre _)
  color := by
    rw [map_mul,map_mul, ←pre_post, map_inv,map_inv, mul_assoc _ _ (_*_),
      inv_mul_cancel_left, h.color]
  pin i := by
    rw [map_mul,map_mul, ←pre_post, map_inv,map_inv, mul_assoc _ _ (_*_),
      inv_mul_cancel_left, h.pin]

lemma Trip.compare {a b} (h : L.Trip x y f l r) (k : L.Trip x y g a b) :
    ∃ t : Brand (Enh x.cat y.cat),
      t.Fits f g ∧ post y.p t * a = l ∧ ∀ i, post (y.q i) t * b i = r i := by
  obtain ⟨t,p,u,v⟩ := stage_full y.H (h.left.trans k.left.symm) (b := fun i => r i * (b i)⁻¹)
    (fun i => (h.right i).trans (k.right i).symm) (by
      intro i
      rw [map_mul,map_mul,map_inv,map_inv,
        eq_mul_inv_iff_mul_eq.mpr (h.square i),eq_mul_inv_iff_mul_eq.mpr (k.square i)]
      group)
  exact ⟨t,p,eq_mul_inv_iff_mul_eq.mp u,fun i => eq_mul_inv_iff_mul_eq.mp (v i)⟩

end

lemma path_comp (M : Passport W Z) (L : Passport V W) (x : Book V) (i : I) :
    (M.comp L).path x i =
      pre (L.c.comp x.p) (M.yellow i) * post M.p (L.path x i) *
        pre (L.o.comp (x.q i)) M.mint⁻¹ := by
  simp only [path,comp,Leg.comp,mul_inv_rev,pre_comp,map_mul,map_inv,pre_post,mul_assoc,
    post_comp]

lemma Trip.path_square (h : L.Trip x y f l r) (k : M.Fits) (i : I) :
    post ((Z.u i).comp M.c) l * (M.comp L).path x i =
      pre f (M.path y i) * post (Z.d.comp M.o) (r i) := by
  have e := interchange (k.yellow i) h.left
  have e' := interchange k.mint.symm (h.right i)
  rw [path_comp,←mul_assoc,←mul_assoc,e, mul_assoc _ _ (post M.p _), post_comp,
    ←map_mul,h.square,map_mul,←post_comp, mul_assoc, mul_assoc,e',path]
  simp only [map_mul,pre_post,pre_comp,mul_assoc]

lemma Trip.comp (k : M.Trip y z g a b) (h : L.Trip x y f l r) (hM : M.Fits) :
    (M.comp L).Trip x z (g.comp f) (pre f a * post M.c l)
      (fun i => pre f (b i) * post M.o (r i)) where
  left := Leg.pairFits k.left h.left
  right i := Leg.pairFits (k.right i) (h.right i)
  square i := by
    rw [map_mul,mul_assoc,←post_comp,h.path_square hM,←mul_assoc, ←pre_post, ←map_mul,
      k.square,map_mul,map_mul,post_comp,pre_post,pre_comp,mul_assoc]

lemma Stanza.comp (k : M.Stanza y z g a b c) (h : L.Stanza x y f l r s) (hM : M.Fits) :
    (M.comp L).Stanza x z (g.comp f) (pre f a * post M.c l)
      (fun i => pre f (b i) * post M.o (r i)) (pre L.a c * post g s) where
  toTrip := k.toTrip.comp h.toTrip hM
  plain := Leg.pairFits k.plain h.plain
  color := by
    have e := interchange k.left h.plain
    simp only [post_comp,pre_comp] at e
    simp only [Passport.comp,Leg.comp,post_comp,pre_comp,map_mul,pre_post]
    rw [←mul_assoc, mul_assoc _ _ (pre x.m _), e, ←mul_assoc, mul_assoc _ _ (post _ (pre x.m _)),
      mul_assoc _ (_ * _) _, ←map_mul (post _), ←map_mul (post _), h.color,
      map_mul,←mul_assoc, ←pre_post, ←pre_post, ←map_mul, ←map_mul, k.color,map_mul,mul_assoc]
  pin i := by
    have e := interchange (k.right i) h.plain
    simp only [post_comp,pre_comp] at e
    simp only [Passport.comp,Leg.comp,post_comp,pre_comp,map_mul,pre_post]
    rw [←mul_assoc, mul_assoc _ _ (pre x.m _), e, ←mul_assoc, mul_assoc _ _ (post _ (pre x.m _)),
      mul_assoc _ (_ * _) _, ←map_mul (post _), ←map_mul (post _), h.pin,
      map_mul,←mul_assoc, ←pre_post, ←pre_post, ←map_mul, ←map_mul, k.pin,map_mul,mul_assoc]

lemma refl_stanza (x : Book V) : (refl V).Stanza x x x.cat.eta 1 (fun _ => 1) 1 := by
  refine ⟨⟨?_, fun i => ?_, fun i => ?_⟩, ?_, ?_, fun i => ?_⟩
  all_goals
    simp only [path,refl,Leg.refl,DGCat.Obj.comp_eta,DGCat.Obj.eta_comp,map_one,
      pre_eta,post_eta,inv_one,mul_one,one_mul]
  all_goals exact .refl _

end Passport
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
