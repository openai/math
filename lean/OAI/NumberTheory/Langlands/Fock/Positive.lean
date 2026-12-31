module

public import OAI.NumberTheory.Langlands.Fock.Token
public import OAI.NumberTheory.Langlands.Fock.InsertOne
public import OAI.NumberTheory.Langlands.Fock.Cuts

/-!
# Positive atoms and their product coherence

Use conditional tracking along positive cuts. In coherence diagrams,
these cuts are forced if the source or target is nonzero. In particular
checks involving missing grades do not require separate casework.
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

variable {ι : Type} {a b c d : Finset ι}

public lemma PCut.assoc (p : PCut a b c) {e} (q : PCut c d e) :
    ∃ f, PCut b d f ∧ PCut a f e := by
  obtain ⟨f,r,s⟩ := p.toCut.assoc q.toCut
  exact ⟨f, ⟨r, p.snd, q.snd⟩, ⟨s, p.fst, p.snd.mono r.left⟩⟩

public lemma PCut.unassoc (p : PCut b c d) {e} (q : PCut a d e) :
    ∃ f, PCut a b f ∧ PCut f c e :=
  let ⟨_,r,s⟩ := p.flip.assoc q.flip
  ⟨_,r.flip,s.flip⟩

variable {C D E : Ac.{0}}

public lemma liveL {m : BiAF C D E} {X Y} (h : ¬ IsZeroA (m X Y)) : ¬ IsZeroA X :=
  fun e => h ((m.right Y).map_isZero e)

public lemma liveR {m : BiAF C D E} {X Y} (h : ¬ IsZeroA (m X Y)) : ¬ IsZeroA Y :=
  fun e => h ((m.left X).map_isZero e)

public lemma liveIso {X Y : C} (e : IsoA X Y) (h : ¬ IsZeroA X) : ¬ IsZeroA Y :=
  fun k => h (k.of_iso e)

public lemma eq_live {X Y : C} {f g : Mor X Y} (e : ¬ IsZeroA X → f = g) : f = g := by
  by_cases h : IsZeroA X
  · rw [h.eq_from f, h.eq_from g]
  · exact e h

variable {P : Finset ι → Ac.{0}} {μ : GrMul P} {m : BiAF C C C} {o : C}
  {J : ∀ u, AF (P u) C}

/-- Compatibility on positive atoms. -/
public structure Shell (μ : GrMul P) (m : BiAF C C C) (J : ∀ u, AF (P u) C) where
  fit {a b c : _} (p : PCut a b c) : BiAI (m.pre (J a) (J b)) ((μ p).post (J c))
  live {a b : _} {x : P a} {y : P b} : ¬ IsZeroA (m (J a x) (J b y)) → ∃ c, PCut a b c

namespace Shell

variable (s : Shell μ m J) {x : P a} {y : P b} {z : P c} {X Y Z : C}

public abbrev castProd (p : PCut a b c) (i : Token (J a) x X) (j : Token (J b) y Y) :
    Token (J c) (μ p x y) (m X Y) :=
  Token.prod (s.fit p) i j

include s in
public lemma cut (i : Token (J a) x X) (j : Token (J b) y Y) (h : ¬ IsZeroA (m X Y)) :
    ∃ c, PCut a b c :=
  s.live (liveIso (m.iso i.via j.via) h)

variable (g : GrSym μ)

@[expose] public def Twist (i : Token (J a) x X) (j : Token (J b) y Y) (k : Token (J c) z Z)
    (α : IsoA (m (m X Y) Z) (m X (m Y Z))) : Prop :=
  ∀ {ab bc t} (p : PCut a b ab) (q : PCut ab c t) (r : PCut b c bc) (u : PCut a bc t),
    (s.castProd q (s.castProd p i j) k).Maps (s.castProd u i (s.castProd r j k))
      α.hom (g.assoc p q r u x y z).hom

@[expose] public def Swap (i : Token (J a) x X) (j : Token (J b) y Y)
    (β : IsoA (m X Y) (m Y X)) : Prop :=
  ∀ {c} (p : PCut a b c), (s.castProd p i j).Maps (s.castProd p.flip j i)
    β.hom (g.braid p x y).hom

private lemma twist (i : Token (J a) x X) (j : Token (J b) y Y) (k : Token (J c) z Z) :
    ∃ α, s.Twist g i j k α := by
  by_cases h : ∃ ab t, PCut a b ab ∧ PCut ab c t
  · obtain ⟨ab,t,p,q⟩ := h
    obtain ⟨bc,r,u⟩ := p.assoc q
    obtain ⟨α,hα⟩ := Token.exists_lift (s.castProd q (s.castProd p i j) k)
      (s.castProd u i (s.castProd r j k)) (g.assoc p q r u x y z)
    use α
    intro ab' bc' t' p' q' r' u'
    cases p.unique p'.toCut
    cases q.unique q'.toCut
    cases r.unique r'.toCut
    exact hα
  · have l : IsZeroA (m (m X Y) Z) := by
      by_contra hl
      obtain ⟨_,p⟩ := s.cut i j (liveL hl)
      obtain ⟨_,q⟩ := s.cut (s.castProd p i j) k hl
      exact h ⟨_,_,p,q⟩
    have r : IsZeroA (m X (m Y Z)) := by
      by_contra hr
      obtain ⟨_,r⟩ := s.cut j k (liveR hr)
      obtain ⟨_,u⟩ := s.cut i (s.castProd r j k) hr
      obtain ⟨_,p,q⟩ := r.unassoc u
      exact h ⟨_,_,p,q⟩
    exact ⟨l.iso r, fun p q => (h ⟨_,_,p,q⟩).elim⟩

private lemma swap (i : Token (J a) x X) (j : Token (J b) y Y) :
    ∃ β, s.Swap g i j β := by
  by_cases h : ∃ c, PCut a b c
  · obtain ⟨c,p⟩ := h
    obtain ⟨β,hβ⟩ := Token.exists_lift (s.castProd p i j) (s.castProd p.flip j i) (g.braid p x y)
    exact ⟨β, fun p' => by cases p.unique p'.toCut; exact hβ⟩
  · have l : IsZeroA (m X Y) := by
      by_contra hl
      exact h (s.cut i j hl)
    have r : IsZeroA (m Y X) := by
      by_contra hr
      obtain ⟨_,p⟩ := s.cut j i hr
      exact h ⟨_,p.flip⟩
    exact ⟨l.iso r, fun p => (h ⟨_,p⟩).elim⟩

/-- A draft compatible with positive associators and braidings. -/
public structure Fit (d : Half m o) : Prop where
  twist {a b c : _} {x : _} {y : _} {z : _} {X Y Z : _} (i : Token (J a) x X) (j : Token (J b) y Y) (k : Token (J c) z Z) :
    s.Twist g i j k (d.A X Y Z)
  swap {a b : _} {x : _} {y : _} {X Y : _} (i : Token (J a) x X) (j : Token (J b) y Y) :
    s.Swap g i j (d.B X Y)

private def tag (J : ∀ u, AF (P u) C) (x : (a : Finset ι) × (P a)) :
    Token (J x.1) x.2 (cells J x) :=
  Token.plain _ _

public lemma exists_fit [QLinear C] (coh : g.Coherent)
    (base : Basis (extra o (cells J)) (Extra o (cells J) (Cell J)))
    (one : Once m o) : ∃ d : Half m o, d.toOnce = one ∧ s.Fit g d := by
  choose A hA using fun x y z => s.twist g (tag J x) (tag J y) (tag J z)
  choose B hB using fun x y => s.swap g (tag J x) (tag J y)
  obtain ⟨d, hd, ad, bd⟩ := one.insert base A B (by
    rintro _ _ _ _ _ _ _ _ _ @⟨a,x,x',f⟩ @⟨b,y,y',h⟩ @⟨c,z,z',k⟩
    apply eq_live
    intro l
    obtain ⟨_,p⟩ := s.live (liveL l)
    obtain ⟨_,q⟩ := s.cut (s.castProd p (.plain ..) (.plain ..)) (.plain ..) l
    obtain ⟨_,r,u⟩ := p.assoc q
    exact (((((Token.basic _ f).prod (s.fit p) (Token.basic _ h)).prod (s.fit q)
      (Token.basic _ k)).seq (hA ⟨a,x'⟩ ⟨b,y'⟩ ⟨c,z'⟩ p q r u))).ext
      ((hA _ _ _ p q r u).seq ((Token.basic _ f).prod (s.fit u)
        ((Token.basic _ h).prod (s.fit r) (Token.basic _ k)))) (coh.assoc_nat ..)) (by
    rintro _ _ _ _ _ _ @⟨a,x,x',f⟩ @⟨b,y,y',h⟩
    apply eq_live
    intro l
    obtain ⟨_,p⟩ := s.live l
    exact (((Token.basic _ f).prod (s.fit p) (Token.basic _ h)).seq (hB ⟨a,x'⟩ ⟨b,y'⟩ p)).ext
      ((hB _ _ p).seq ((Token.basic _ h).prod (s.fit p.flip) (Token.basic _ f)))
      (coh.braid_nat ..))
  refine ⟨d, hd, ?_, ?_⟩
  · intro a b c x y z X Y Z i j k ab bc t p q r u
    have h := hA ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ p q r u
    rw [← ad] at h
    exact h.back ((i.compare.prod_id (s.fit p) j.compare).prod_id (s.fit q) k.compare)
      (i.compare.prod_id (s.fit u) (j.compare.prod_id (s.fit r) k.compare)) (d.an ..)
  · intro a b x y X Y i j c p
    have h := hB ⟨a,x⟩ ⟨b,y⟩ p
    rw [← bd] at h
    exact h.back (i.compare.prod_id (s.fit p) j.compare)
      (j.compare.prod_id (s.fit p.flip) i.compare) (d.bn ..)

namespace Fit

variable {s g} {h : Half m o}
    (w : s.Fit g h) (coh : g.Coherent)

include w coh

private lemma symm (i : Token (J a) x X) (j : Token (J b) y Y) :
    h.Symm X Y := by
  apply eq_live
  intro h
  obtain ⟨_,p⟩ := s.cut i j h
  exact ((w.swap i j p).seq (w.swap j i p.flip)).ext (Token.id _) (coh.symmetry ..)

private lemma hex (i : Token (J a) x X) (j : Token (J b) y Y) (k : Token (J c) z Z) :
    h.Hex X Y Z := by
  apply eq_live
  intro live
  obtain ⟨_,p⟩ := s.cut i j (liveL live)
  obtain ⟨_,q⟩ := s.cut (s.castProd p i j) k live
  obtain ⟨_,r,v⟩ := p.assoc q
  obtain ⟨_,t,u⟩ := p.flip.assoc q
  exact ((w.twist i j k p q r v).seq
    ((w.swap i (s.castProd r j k) v).seq (w.twist j k i r v.flip t.flip u))).ext
    (((w.swap i j p).prod (s.fit q) k.id).seq
      ((w.twist j i k p.flip q t u).seq (j.id.prod (s.fit u) (w.swap i k t))))
    (coh.hexagon ..)

private lemma pent {w' : P d} {W : C} (i : Token (J a) x X) (j : Token (J b) y Y)
    (k : Token (J c) z Z) (l : Token (J d) w' W) :
    h.Pent X Y Z W := by
  apply eq_live
  intro live
  obtain ⟨_,p⟩ := s.cut i j (liveL (liveL live))
  obtain ⟨_,m'⟩ := s.cut (s.castProd p i j) k (liveL live)
  obtain ⟨_,f⟩ := s.cut (s.castProd m' (s.castProd p i j) k) l live
  obtain ⟨_,q,t⟩ := p.assoc m'
  obtain ⟨_,u,b'⟩ := t.assoc f
  obtain ⟨_,r,v⟩ := q.assoc u
  obtain ⟨_,r',c'⟩ := m'.assoc f
  cases r.unique r'.toCut
  exact (((w.twist i j k p m' q t).prod (s.fit f) l.id).seq
    ((w.twist i (s.castProd q j k) l t f u b').seq
      (i.id.prod (s.fit b') (w.twist j k l q u r v)))).ext
    ((w.twist (s.castProd p i j) k l m' f r c').seq
      (w.twist i j (s.castProd r k l) p c' v b'))
    (coh.pentagon ..)

public lemma full (gen : Generates (extra o (cells J))) : h.Full := by
  apply h.detect gen
  · rintro (_|i)
    · exact fun _ _ _ => h.pent1 ..
    rintro (_|j)
    · exact fun _ _ => h.pent2 ..
    rintro (_|k)
    · exact fun _ => h.pent3 ..
    rintro (_|l)
    · exact h.pent4 ..
    exact w.pent coh (tag J i) (tag J j) (tag J k) (tag J l)
  · rintro (_|i)
    · exact fun _ _ => h.hex1 ..
    rintro (_|j)
    · exact fun _ => h.hex2 ..
    rintro (_|k)
    · exact h.hex3 ..
    exact w.hex coh (tag J i) (tag J j) (tag J k)
  · rintro (_|i)
    · exact fun _ => h.symm1 ..
    rintro (_|j)
    · exact h.symm2 ..
    exact w.symm coh (tag J i) (tag J j)

end Fit
end Shell
end OAI.NumberTheory.Langlands.Fock
