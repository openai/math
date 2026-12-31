module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Band
public import OAI.NumberTheory.Langlands.Hyper.Extn.Boundary

/-!
# Twisting extensions and placing boundaries
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory HeckeLFunctions

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {A M L : Sys ℂ C}

def Tag.extn {Γ : Type} [Group Γ] (τ : Tag Γ C) (E : Twist Γ) (e : Extn J A M L) :
    Extn J (τ.sys E A) (τ.sys E M) (τ.sys E L) where
  i := τ.hom E e.i
  p := τ.hom E e.p
  inj X _ _ h := LinearMap.ext fun l => e.inj X (DFunLike.congr_fun h l)
  zero X x := LinearMap.ext fun l => e.zero X (x l)
  exact X x hx := by
    obtain ⟨f,hf⟩ := (e.i.app X).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (e.inj X))
    refine ⟨f.comp x, LinearMap.ext fun l => ?_⟩
    obtain ⟨y,hy⟩ := e.exact X (x l) (DFunLike.congr_fun hx l)
    change e.i.app X (f (x l)) = x l
    rw [← hy, ← LinearMap.comp_apply (f := f),hf]; rfl
  surj {X} x := by
    induction x using TwistBy.induction with
    | add _ _ hx hy =>
      exact (hx.and hy).mono (by
        rintro _ _ ⟨⟨x,hx⟩,y,hy⟩
        exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩)
    | single v x =>
      refine (e.surj x).mono ?_
      rintro Y f ⟨y,hy⟩
      refine ⟨TwistBy.single (E.act (τ.tag f) v) y,?_⟩
      exact (TwistBy.post_single (e.p.app Y) _ _).trans (by
        rw [hy]; exact (TwistBy.map_single ..).symm)

namespace Extn

variable {D : Type 1} [SmallCategory D] {K : GrothendieckTopology D} {F : D ⥤ C}
  {A' M' L' : Sys ℂ D}
  {V : Coeff ℂ C} {W : Coeff ℂ D}

def enter (e : Extn J A M L) (u : Cycle (A.single 0) V 1) :
    (scalars ℂ C).Hom L →ₗ[ℂ] AbsH J V :=
  H.post u ∘ₗ (Submodule.subtype _) ∘ₗ e.boundary

lemma transport_enter
    (e : Extn J A M L) (u : Cycle (A.single 0) V 1)
    (r : Extn K A' M' L') (v : Cycle (A'.single 0) W 1)
    (p : Lifts F K J) (f : Cycle (V.pull F) W 0)
    (a : (A.pull F).Hom A') (m : (M.pull F).Hom M') (b : (L.pull F).Hom L')
    (hi : ∀ X x, m.app X (e.i.app _ x) = r.i.app X (a.app X x))
    (hp : ∀ X x, r.p.app X (m.app X x) = b.app X (e.p.app _ x))
    (hv : ∀ X x, f.app X (u.app _ x) = v.app X (a.app X x))
    (l) :
    H.transport p f (e.enter u l) = r.enter v (b.pre (l.pull F)) := by
  have h : ExtOne.post a (ExtOne.restrict p (e.boundary l)) =
      r.boundary (b.pre (l.pull F)) := by
    rw [restrict_boundary]
    exact (e.pull p).natural r a m b hi hp _
  have s (x : AbsH J (A.single 0)) :
      H.post f (H.pull p (H.post u x)) = H.post v (H.post a (H.pull p x)) := by
    rw [H.pull_post,H.post_post,H.post_post]
    exact DFunLike.congr_fun (H.post_congr rfl hv) _
  exact (s (e.boundary l).val).trans (congrArg (H.post v) (congrArg Subtype.val h))

end Extn

end OAI.NumberTheory.Langlands.Hyper

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

/-- Extension throughout the album. -/
structure Trio (A : Album k G H) where
  lo (P : _) : Sys ℂ (A.D P).Test
  mid (P : _) : Sys ℂ (A.D P).Test
  lab (P : _) : Sys ℂ (A.D P).Test
  l : A.Chord lo
  m : A.Chord mid
  h : A.Chord lab
  e (P : _) : Extn (A.D P).J (lo P) (mid P) (lab P)
  inj {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    m.map j ((e Q).i.app Y x) = (e P).i.app X (l.map j x)
  π {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test} (j : A.Hop X Y) (x) :
    (e P).p.app X (m.map j x) = h.map j ((e Q).p.app Y x)

namespace Trio

variable (t : A.Trio)

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)


/-- The extension on the quotient. -/
def down : Extn r.site.J (r.sys t.l) (r.sys t.m) (r.sys t.h) where
  i := .mk (fun _ => (t.e P).i.app _) (fun u => t.inj (r.hop u))
  p := .mk (fun _ => (t.e P).p.app _) (fun u x => (t.π (r.hop u) x).symm)
  inj _ := (t.e P).inj _
  zero _ := (t.e P).zero _
  exact _ := (t.e P).exact _
  surj {X} x := by
    refine r.deck.loc_of_incl ?_ ?_
    · rintro Y f ⟨y,hy⟩ Z g
      refine ⟨t.m.map (r.hop g) y,?_⟩
      rw [(r.sys t.h).res_comp, ← hy]
      exact t.π (r.hop g) y
    · refine ((t.e P).surj (X := r.up X) x).mono ?_
      rintro Y f ⟨y,hy⟩
      exact ⟨y,hy.trans (r.res_incl t.h f x).symm⟩

/-- Twist. -/
def downE (E : Twist Γ) := r.deck.tags.extn E (t.down r)

/-- Placement of the kernel in degree one and internal grade two. -/
structure Place (B : A.Band) where
  power (P : _) : Cycle ((t.lo P).single 0) (B.V P).coeff 1
  natural {P Q : _} {X : (A.D P).Test} {Y : (A.D Q).Test}
    (j : A.Hop X Y) (x) : B.pull j ((power Q).app Y x) =
      (power P).app X (t.l.map j x)
  high (P : _) (X x) : ((B.a P).gr X).Homog 2 ((power P).app X x)

namespace Place

variable {B : A.Band} {t} (c : t.Place B) (E : Twist Γ)

def entry : Cycle ((r.sys t.l).single 0) (B.down r).coeff 1 :=
  .mk (fun _ => (c.power P).app _)
    (fun v => c.natural (r.hop v))
    (fun _ => (c.power P).degree _)
    (fun _ => (c.power P).comm _)

def entryE := r.deck.tags.place E (c.entry r)

lemma high_entryE (X x) :
    ((B.internal r E).gr X).Homog 2 ((c.entryE r E).app X x) :=
  (TwistBy.homog E _ _ _).mpr fun _ => c.high P _ _

/-- Placed class on the quotient. -/
def mark : (scalars _ _).Hom (r.deck.tags.sys E (r.sys t.h)) →ₗ[ℂ] B.total r E :=
  (t.downE r E).enter (c.entryE r E)

def eval {L : (P : _) → Sys ℂ (A.D P).Test} (d : A.Chord L) (l : E →L[ℂ] ℂ) :
    ((r.deck.tags.sys E (r.sys d)).pull r.incl.functor).Hom (L P) :=
  (r.onIncl d).pre (r.deck.plain.eval l (r.sys d))

lemma slice_mark (v : (scalars _ _).Hom (r.deck.tags.sys E (r.sys t.h))) (l)
    (v' : (scalars _ _).Hom (t.lab P))
    (hv : ∀ X x, v.app (r.incl.obj X) x l = v'.app X x) :
    B.slice r E l (c.mark r E v) = (t.e P).enter (c.power P) v' := by
  refine ((t.downE r E).transport_enter (c.entryE r E) (t.e P) (c.power P)
    r.incl.lifts (B.eval r E l) (eval r E t.l l) (eval r E t.m l) (eval r E t.h l)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) v).trans ?_
  exact congrArg ((t.e P).enter (c.power P)) (Cycle.ext (fun X x => hv X x))

variable {r s E} {F : Twist Δ} {b : r.Step s} {u : F →L[ℂ] E}

lemma transport_mark (a : b.Allow u)
    (v : (scalars _ _).Hom (s.deck.tags.sys F (s.sys t.h)))
    (v' : (scalars _ _).Hom (r.deck.tags.sys E (r.sys t.h)))
    (hv : ∀ X x l, t.h.map (b.along X) (v.app (b.F.obj X) x (l.comp u)) = v'.app X x l) :
    B.transport a (c.mark s F v) = c.mark r E v' := by
  refine ((t.downE s F).transport_enter (c.entryE s F) (t.downE r E)
    (c.entryE r E) b.F.lifts (B.arrow a)
    (a.fits.hom (b.onSys t.l)) (a.fits.hom (b.onSys t.m)) (a.fits.hom (b.onSys t.h))
    (fun X x => LinearMap.ext fun _ => t.inj (b.along X) _)
    (fun X x => LinearMap.ext fun _ => t.π (b.along X) _)
    (fun X x => LinearMap.ext fun _ => c.natural (b.along X) _) v).trans ?_
  exact congrArg (c.mark r E) (Cycle.ext fun X x => LinearMap.ext fun l => hv X x l)

end Place
end Trio
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
