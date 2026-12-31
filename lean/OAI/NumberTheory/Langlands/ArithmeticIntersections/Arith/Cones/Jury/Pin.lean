module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cones.Jury.Vote
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NormalizeDeck
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Deck rigidity of the vote
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace Cones.Jury

open CategoryTheory.Langlands

open Filter Aud


section
variable {S : Arith} {X : S.C} {P Z : S.G}

/-- A span presenting a particular playing card. -/
def Pins (X : S.C) (f : Mor Z (S.η X)) (g : Mor Z P) (c : Playing S) : Prop :=
  ∃ (_ : IsBundle X) (h : f.Monic) (k : g.Epic), c = ⟨P,.span X f g h k⟩

namespace Pins

variable {W : S.G} {f : Mor Z (S.η X)} {g : Mor Z P} {c : Playing S}

theorem shift {Y : S.C} (h : X = Y) {Q : S.G} {f' : Mor W (S.η Y)} {g' : Mor W Q}
    (hf : Like f f') (hg : Like g g') (pin : Pins Y f' g' c) : Pins X f g c := by
  cases h
  cases hf.src
  cases hg.tgt
  cases hf.arrow
  cases hg.arrow
  exact pin

variable {f' : Mor W (S.η X)} {g' : Mor W P}

def Link (X : S.C) (f : Mor Z (S.η X)) (g : Mor Z P)
    (f' : Mor W (S.η X)) (g' : Mor W P) : Prop :=
  ∃ k : Mor Z W, k ≫ₐ f' = f ∧ k ≫ₐ g' = g

theorem link (h : Pins X f g c) (k : Pins X f' g' c) :
    Link X f g f' g' := by
  obtain ⟨_,hf,hg,rfl⟩ := h
  obtain ⟨_,hf',hg',e⟩ := k
  have eq : Sq.span f g hf hg = Sq.span f' g' hf' hg' :=
    (CardFrame.with_sq _).mp (eq_of_heq (Sigma.mk.inj e).2)
  have le : f.range ≤ f'.range := by
    rw [← Sq.span_hi hf hg, eq, Sq.span_hi]
  refine ⟨hf'.lift _ le,hf'.lift_seq _ le,Mor.ext fun x => ?_⟩
  apply (Sq.span f' g' hf' hg').uniq (x := f x)
  · exact Sq.span_has.mpr ⟨_, (by rw [← Mor.seq_apply, Mor.Monic.lift_seq]), Mor.seq_apply .. |>.symm⟩
  · rw [← eq]; exact Sq.span_has.mpr ⟨_,rfl,rfl⟩

theorem unique {d : Playing S} (h : Pins X f g c) (k : Pins X f' g' d)
    (l : Link X f g f' g') (r : Link X f' g' f g) : c = d := by
  obtain ⟨_,_,_,rfl⟩ := h
  obtain ⟨_,_,_,rfl⟩ := k
  refine congrArg _ ((CardFrame.with_sq _).mpr (Sq.ext fun x y => ?_))
  rw [Sq.span_has, Sq.span_has]
  constructor
  · obtain ⟨v,rfl,rfl⟩ := l
    rintro ⟨z,rfl,rfl⟩
    exact ⟨v z,by simp⟩
  · obtain ⟨v,rfl,rfl⟩ := r
    rintro ⟨z,rfl,rfl⟩
    exact ⟨v z,by simp⟩

theorem post {D : Arith} {X : S.C} (f : Mor Z (S.η X)) (g : Mor Z P)
    {c : Playing S} (h : Pins X f g c) (m : Map S D) :
    Pins (m.c X) (m.g.map f ≫ₐ (m.fiber.app X).inv) (m.g.map g) (m.send c) := by
  obtain ⟨_,_,_,rfl⟩ := h
  unfold Map.send
  rw [Map.card_span]
  exact ⟨inferInstance,_,_,rfl⟩

end Pins
end

variable [Serre.Available.{0}] {L : Arith} {l : ALim U R (Map.id L)}
  {a : ∀ i, Deck (R i)}
  (j : Jury l) (r s : Trial U a)

abbrev src (x : j.model.aud.Seat) := j.q.carry x

def pinAE (a : ∀ i, Deck (R i))
    (x : j.model.aud.Seat) (y z : l.aud.Seat)
    (f : Mor z.seq (j.src x).seq) (g : Mor z.seq y.seq) : Prop :=
  ∀ᶠ i in U.f, Pins (x.seq.1 i) (playerCoord f i) (playerCoord g i) ⟨_,a i (y.seq.1 i)⟩

abbrev move (z y : l.aud.Seat) := l.g.atMor z.iso y.iso

def pinned (a : ∀ i, Deck (R i))
    (x : j.model.aud.Seat) (y : l.aud.Seat) (c : Playing L) : Prop :=
  ∃ (z : l.aud.Seat) (f : Mor z.seq (j.src x).seq) (g : Mor z.seq y.seq),
    j.pinAE a x y z f g ∧
    Pins x.out (move z (j.src x) f) (move z y g) c

variable {j}

set_option backward.isDefEq.respectTransparency.types false in
theorem pin_link {x : j.model.aud.Seat} {y z w : l.aud.Seat} {f g f' g'}
    (h : j.pinAE a x y z f g) (k : j.pinAE a x y w f' g') :
    Pins.Link x.out (move z (j.src x) f) (move z y g)
      (move w (j.src x) f') (move w y g') := by
  obtain ⟨v,hv⟩ := U.eventually_exists.mp ((h.and k).mono fun _ e => e.1.link e.2)
  let e : Mor z.seq w.seq := Ac.piMor (X := z.seq.1) (Y := w.seq.1) v
  refine ⟨move z w e,?_,?_⟩
  · unfold move
    rw [← AF.atMor_seq]
    unfold AF.atMor
    rw [l.g_cong (e ≫ₐ f') f (hv.mono fun _ => And.left)]
  · unfold move
    rw [← AF.atMor_seq]
    unfold AF.atMor
    rw [l.g_cong (e ≫ₐ g') g (hv.mono fun _ => And.right)]

theorem pin_unique {x : j.model.aud.Seat} {y : l.aud.Seat} {c d : Playing L}
    (h : j.pinned a x y c) (k : j.pinned a x y d) : c = d := by
  obtain ⟨_,_,_,h,hc⟩ := h
  obtain ⟨_,_,_,k,kd⟩ := k
  exact hc.unique kd (pin_link h k) (pin_link k h)

variable (j)

theorem pin_of {X : r.T.C} {P Z : r.T.G}
    {f : Mor Z (r.T.η X)} {g : Mor Z P}
    (h : Pins X f g ⟨_,r.deck P⟩) :
    j.pinned a (j.x r X) (j.y r P) ((j.vote r).send ⟨_,r.deck P⟩) := by
  let k := j.gPencil r
  obtain ⟨t,ht,et⟩ := (k.arrow f).seq (j.fiber_ex r X).choose_spec.2
  obtain ⟨u,hu,eu⟩ := k.arrow g
  refine ⟨j.y r Z,t,u,?_,?_⟩
  · filter_upwards [r.large,ht,hu,(j.cPencil r).calls X] with i p ht hu e
    refine Pins.shift (e p) (ht p) (hu p) ?_
    have m := Pins.post f g h (r.m i p)
    unfold Map.send at m
    rw [r.card] at m
    rw [(hu p).tgt]
    exact m
  · unfold move
    erw [et,eu]
    exact Pins.post f g h (j.vote r)

theorem pin (P : r.T.G) :
    j.pinned a (j.x r (r.deck P).X) (j.y r P) ((j.vote r).send ⟨_,r.deck P⟩) :=
  j.pin_of r ⟨(r.deck P).bundle, _,_, congrArg _ (r.deck P).span_proj.symm⟩

theorem rigid {P : r.T.G} {Q : s.T.G}
    (e : ∀ᶠ i in U.f, ∃ h k, (r.m i h).g P = (s.m i k).g Q) :
    (j.vote r).send ⟨_,r.deck P⟩ = (j.vote s).send ⟨_,s.deck Q⟩ := by
  have eq : j.x r (r.deck P).X = j.x s (s.deck Q).X := by
    apply j.x_eq
    filter_upwards [e] with i hi
    obtain ⟨h,k,t⟩ := hi
    refine ⟨h,k,?_⟩
    change ((r.m i h).card (r.deck P)).X = ((s.m i k).card (s.deck Q)).X
    rw [r.card,s.card,t]
  refine pin_unique (j.pin r P) ?_
  rw [eq,j.y_eq r s e]
  exact j.pin s Q

end Cones.Jury
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
