module

public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Cable
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Gate
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Ticket
public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Assemble
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Cast
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Bound
import OAI.NumberTheory.Langlands.ED.Diagram.Proj
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.ED.Pairing

/-!
# Mirroring frame labels onto slot arrays

Paper 2, attainment argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec Filter _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius Topology

/-! ## Mirroring frame labels by comparison -/

section

variable {I : Type} {U : UFrame I} {S R T : Arith} [Full R]
variable {p : Passage U (fun _ => R) S} {F : TFun R.N T.B} {c : Compass I F}

section simple

variable {X : I → T.B} {A B : S.B} {Y : I → T.B} {C D : S.B} {x : Seen p c X A B}
variable {y : Seen p c Y C D}

def Seen.Hands (x : Seen p c X A B) (y : Seen p c Y C D) : Prop :=
  ∀ r f, c.north.Sees x.pin y.pin r f → ∃ g, x.Tags y f g

variable [RelRules p] [LiftRules p]

theorem Seen.Hands.iso (h : x.Hands y) (k : y.Hands x)
    (e : IsoA A C) {r} (hr : c.north.Sees x.pin y.pin r e.hom) :
    ∃ d : IsoA B D, x.Tags y e.hom d.hom := by
  obtain ⟨f, hf⟩ := h _ _ hr
  obtain ⟨g, hg⟩ := k _ _ (hr.flip e)
  exact ⟨⟨f, g, (hf.seq hg).eq x.tags_aid e.hom_inv,
    (hg.seq hf).eq y.tags_aid e.inv_hom⟩, hf⟩

end simple

variable [Division] {s : Scalar S} {d : Type} [Fintype d]
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
  [StandardBorelSpace H]
variable {P : I → R.N} {Q : S.B} {b : Cable p P Q}
variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {A : FramedList Q d Y}
variable {r : Label (Q ⊗ₒ Q) H} {X : I → T.B} {B : FramedList Q d Y}

structure Mirror (s : Scalar S) (b : Cable p P Q) (r : Label (Q ⊗ₒ Q) H)
    (A B : FramedList Q d Y) (x : Seen p c X (A.A 0) (B.A 0)) : Prop where
  pin : GoodFrame s r A
  slot : GoodFrame s r B
  tags {E} (he : MeasurableSet E) :
    (x.cable b).Tags (x.cable b) (project A.m E) (project B.m E)


variable [RelRules p] [LiftRules p]
variable [FrameAPI] [Full S]

omit [MeasurableInv H] [StandardBorelSpace H] [StandardBorelSpace Y] [Full S] in
theorem Mirror.same {X' : I → T.B} {A' B' : FramedList Q d Y}
    {x : Seen p c X (A.A 0) (B.A 0)} {x' : Seen p c X' (A'.A 0) (B'.A 0)}
    (h : Mirror s b r A B x) (h' : Mirror s b r A' B' x')
    (k : x.Hands x') (k' : x'.Hands x) (e : IsoA (A.A 0) (A'.A 0))
    (he : A.m.iso (e.tensor (.refl Q)) = A'.m)
    {u} (hu : c.north.Sees x.pin x'.pin u e.hom) :
    B.Same B' := by
  obtain ⟨i, hi⟩ := k.iso k' e hu
  refine ⟨i, (iso_iff h.slot.integral h'.slot.integral _).mpr ?_⟩
  intro E hE
  have q := hi.right b
  exact ((h.tags hE).seq q).eq (q.seq (h'.tags hE)) <|
    (iso_iff h.pin.integral h'.pin.integral _).mp he E hE


theorem Mirror.close {x : Seen p c X (A.A 0) (B.A 0)}
    (h : GoodFrame s r A) (l : Lit b r) (hb : s.Horizontal B.A)
    (hp : B.full.Paints B.m)
    (ht : ∀ {E}, MeasurableSet E → (x.cable b).Tags (x.cable b)
      (A.full.proj A.m E 0) (B.full.proj B.m E 0)) :
    Mirror s b r A B x := by
  have g : GoodFrame s r B := by
    refine ⟨⟨hb,hp,?_⟩,h.scalar,h.edge⟩
    apply (FrameAPI.comm (F := B) h.scalar h.edge hb hp).1.mpr
    intro E G he hg
    have q := x.tags_lamp (l G hg).some
    have i := x.tags_assoc b b
    have t := (i.flip (tAssoc ..) (tAssoc ..)).seq (((ht he).right b).seq i)
    exact (t.seq q).eq (q.seq t) (h.rules.leftComm 0 _ _ he hg)
  refine ⟨h,g, fun {_} he => ?_⟩
  rw [h.project_eq he, g.project_eq he]
  exact ht he

variable [PencilExtension.{0}]

theorem mirror {L : Diagram d S.B}
    (h : GoodFrame s r A) (l : Lit b r) (hb : s.Horizontal L) (hq : 0 < brank Q)
    (q : ArrayProj (L.post (tRight Q)) Y) {Z : Width d GaussRat → I → T.B}
    (x : ∀ W, Seen p c (Z W) (A.A W) (L W))
    (hm : ∀ {W V} (f : Division.Arrow W V),
      (x W).Tags (x V) (A.A.map f) (L.map f))
    (ht : ∀ {E}, MeasurableSet E → ∀ W, ((x W).cable b).Tags ((x W).cable b)
      (A.full.proj A.m E W) (q E W)) :
    Glass _ q A.m.law ∧ ∃ m, Mirror s b r A ⟨L,m⟩ (x 0) ∧ Displays _ q A.m.law m := by
  have hf := hb.spect h.scalar hq
  have rk : brank (A.full 0) = brank ((L.post (tRight Q)) 0) := ((x 0).cable b).rank
  have hg : Glass _ q A.m.law := by
    refine ⟨hf.pos, label_prob _ (rk.symm ▸ hf.pos), ?_, ?_, ?_, ?_⟩
    · intro E he W V hw hv f
      have k := (hm f).right b
      exact (k.seq (ht he V)).eq ((ht he W).seq k) ((h.paints.projects he).nat hw hv f)
    · intro E he W
      have k := ht he W
      exact (k.seq k).eq k ((h.paints.projects he).idem W)
    · intro E G he hg hd
      exact ((ht he 0).seq (ht hg 0)).zero <|
        projects_disjoint he hg hd (h.paints.projects he) (h.paints.projects hg)
    · intro E he
      erw [← rk, ← (ht he 0).rank]
      exact projects_rank he (h.paints.projects he)
  obtain ⟨m,hd⟩ := hg.displays
  refine ⟨hg,m,Mirror.close h l hb hd.paints ?_,hd⟩
  intro E he
  erw [hd.proj (hf.determined h.scalar) he]
  exact ht he _

end

/-! ## Slot arrays and mirroring on a parade -/

section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {I : Type} {U : UFrame I} {R : Arith} [Full R]
variable {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
variable {S : Arith} [Full S] {s : Scalar S} {L' : PrimePlaces S}
variable {tape' : Tape L' ℓ} {l' : tape'.Label G} {P : I → R.N} {p : Passage U (fun _ => R) S}
variable {N : S.N} {X : Parade L' ℓ G Unit} {f : Profile G}

structure Band (N : S.N) (X : Parade L' ℓ G Unit) (Y : Type) where
  port (E : Set Y) (W) : (X W).Port (X W) (S.ofN N) (S.ofN N)

namespace Band

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]

def Valid (B : Band N X Y) (l' : tape'.Label G) : Prop :=
  ∀ E, MeasurableSet E → ∀ W, (B.port E W).Valid l'

def slot (B : Band N X Y) (f : Profile G) :
    ArrayProj ((X.slot 0 f).post (tRight (S.nIncl N))) Y :=
  fun E W => (B.port E W).slot 0 f

abbrev Meter (N : S.N) (X : Parade L' ℓ G Unit) (Y : Type) [MeasurableSpace Y]
    (f : Profile G) :=
  Label (X.slot 0 f 0 ⊗ₒ S.nIncl N) Y


abbrev frame (y : Meter N X Y f) : FramedList (S.nIncl N) Unit Y :=
  ⟨X.slot 0 f, y⟩

def DisplaysSlot (B : Band N X Y) (y : Meter N X Y f) : Prop :=
  ∃ μ, Glass _ (B.slot f) μ ∧ Displays _ (B.slot f) μ y

def Paths (B : Band N X Y) (m' : PrimeMotion L' G) (l' : tape'.Label G) (s : Scalar S) :
    Prop :=
  ∀ {f : Profile G}, l'.SlotOK 0 f → f.mass = 1 → ∀ z,
    l'.SlotOK 0 (f.right z) → (f.right z).mass = 1 →
    ∀ (y : Meter N X Y f) (w : Meter N X Y (f.right z)),
      B.DisplaysSlot y → B.DisplaysSlot w → Cohere m'.D s false z (frame y) (frame w)

end Band

structure Observe.Sound (o : Observe I m) : Prop where
  coh : ∀ i, (o.mover i).Coh
  rank : ∀ i X, R.rank ((o.f i).g X) = m.H.rank X

def Observe.Sound.pole {o : Observe I m} (h : o.Sound) : Pole I (m.horiz false).F :=
  ⟨o.f, o.mover, h.coh, h.rank⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {q : TimeMode G} {d : Type} [Fintype d] {b : Cable p P (S.nIncl N)} {v : Place R}
variable {r : Label (S.nIncl N ⊗ₒ S.nIncl N) (Rotation V)} {D : Rod m P d (Columns q d V)}
variable {j : d} {x : Seated p m false l l' D.shift (D.X j) X} {a : Sight D b (D.pin v) j}

structure Balanced (D : Rod m P d (Columns q d V)) (v : Place R)
    (l : tape.Label G) (f : Profile G) : Prop where
  pin : (D.pin v).Sound
  reflects : ∀ i, ((D.pin v).f i).ReflectsRat
  slot : (D.test l 0 f).Sound

def Balanced.compass (h : Balanced D v l f) : Compass I (m.horiz false).F :=
  ⟨h.pin.pole, h.slot.pole, h.reflects⟩


def glanced (h : Balanced D v l f) (hf : l'.SlotOK 0 f)
    (a : Sight D b (D.pin v) j) (x : Seated p m false l l' D.shift (D.X j) X)
    (W : Width Unit) :
    Seen p h.compass (fun i => D.X j i W) (a.a.A W) (X.slot 0 f W) :=
  ⟨a.landing.bridge W, (x.landing 0 hf).bridge W⟩

omit [S.Full] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem glanced_map (h : Balanced D v l f) (hf : l'.SlotOK 0 f)
    (a : Sight D b (D.pin v) j) (x : Seated p m false l l' D.shift (D.X j) X)
    {W W'} (d : Division.Arrow W W') :
    (glanced h hf a x W).Tags (glanced h hf a x W')
      (a.a.A.map d) ((X.slot 0 f).map d) :=
  ⟨fun i => (D.X j i).rel d, a.landing.lifts d, (x.landing 0 hf).lifts d⟩

namespace Band

structure Ready (B : Band N X (Columns q d V))
    (b : Cable p P (S.nIncl N)) (x : Seated p m false l l' D.shift (D.X j) X) : Prop where
  valid : B.Valid l'
  lift {f : Profile G} (hf : l'.SlotOK 0 f) (W) {E} (he : MeasurableSet E) :
    let c := ((x.landing 0 hf).bridge W).tensor b
    c.Lifts c (Post.rotate (D.test l 0 f).mover (D.y j W E)) (B.slot f E W)

omit [S.Full] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem ready [LiftRules p]
    (a : Sight D b (D.pin v) j)
    (hc : ∀ W, (x.seat W).Carries (x.seat W) v) :
    ∃ B : Band N X (Columns q d V), B.Ready b x := by
  classical
  have each (E : Set (Columns q d V)) (he : MeasurableSet E) (W) :=
    (hc W).port P P N N b b (D.y j W E) (LiftRules.liftable (a.lift W E he))
  choose port valid lift using each
  let B : Band N X (Columns q d V) := ⟨fun E =>
    if h : MeasurableSet E then port E h else port ∅ MeasurableSet.empty⟩
  have hB {E} (he : MeasurableSet E) : B.port E = port E he := dite_eq_left he
  refine ⟨B, ?_, ?_⟩
  · intro E he W
    rw [hB he]
    exact valid E he W
  · intro f hf W E he
    unfold slot
    rw [hB he]
    exact lift E he W 0 hf

omit [S.Full] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype d] in
theorem hands [LiftRules p]
    {X' : Parade L' ℓ G Unit} {k : d} {a' : Sight D b (D.pin v) k}
    {x' : Seated p m false l l' D.shift (D.X k) X'}
    (h : Balanced D v l f) (hf : l'.SlotOK 0 f)
    (hc : (x.seat 0).Carries (x'.seat 0) v) :
    (glanced h hf a x 0).Hands (glanced h hf a' x' 0) := by
  intro r g hr
  obtain ⟨k, -, hk⟩ := hc.simple r (LiftRules.liftable hr)
  exact ⟨k.slot 0 f, r, hr, hk 0 hf⟩

variable {B : Band N X (Columns q d V)}

variable [RelRules p] [LiftRules p]
variable [FrameAPI] [PencilExtension.{0}]

omit [MeasurableSpace V] [BorelSpace V]

theorem Ready.meter (hr : B.Ready b x)
    (ha : GoodFrame s r a.a)
    (lp : Lit b r) (hq : 0 < brank (S.nIncl N))
    (h : Balanced D v l f) (hf : l'.SlotOK 0 f)
    (hx : s.Horizontal (X.slot 0 f)) :
    ∃ y : Meter N X (Columns q d V) f, B.DisplaysSlot y ∧
      (∃ u : Sight D b (D.test l 0 f) j, u.a = frame y) ∧
      Mirror s b r a.a (frame y) (glanced h hf a x 0) := by
  obtain ⟨hg,y,hm,hd⟩ := mirror ha lp hx hq (B.slot f) (glanced h hf a x)
    (fun _ => glanced_map h hf a x _)
    (fun he W => Seen.tags_cable (r := D.y j W _) (a.lift W _ he) (hr.lift hf W he))

  refine ⟨y, ⟨_,hg,hd⟩, ⟨⟨frame y,x.landing 0 hf,?_⟩,rfl⟩, hm⟩
  intro W E he
  erw [hd.proj ((hx.spect ha.scalar hq).determined ha.scalar) he]
  exact hr.lift hf W he

theorem meters {X : d → Parade L' ℓ G Unit}
    {x : ∀ j, Seated p m false l l' D.shift (D.X j) (X j)}
    {B : ∀ j, Band N (X j) (Columns q d V)} {a : ∀ j, Sight D b (D.pin v) j}
    (hr : ∀ j, (B j).Ready b (x j))
    (ha : ∀ j, GoodFrame s r (a j).a) (hs : ∀ j k, (a j).Same (a k))
    (lp : Lit b r) (hq : 0 < brank (S.nIncl N))
    (hc : ∀ j k, ((x j).seat 0).Carries ((x k).seat 0) v)
    (h : Balanced D v l f) (hf : l'.SlotOK 0 f)
    (hx : ∀ j, s.Horizontal ((X j).slot 0 f)) :
    ∃ y : ∀ j, Meter N (X j) (Columns q d V) f,
      (∀ j, (B j).DisplaysSlot (y j)) ∧
      (∀ j, ∃ u : Sight D b (D.test l 0 f) j, u.a = frame (y j)) ∧
      (∀ j, GoodFrame s r (frame (y j))) ∧ ∀ j k, (frame (y j)).Same (frame (y k)) := by
  choose y disp sight mir using fun j => (hr j).meter (ha j) lp hq h hf (hx j)
  refine ⟨y,disp,sight,fun j => (mir j).slot, fun j k => ?_⟩
  obtain ⟨e,he,u,hu⟩ := hs j k
  exact (mir j).same (mir k) (hands h hf (hc _ _)) (hands h hf (hc _ _))
    e he (u := u) hu

end Band

end

/-! ## Final carriage inputs -/

section

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R : Arith} [Full R]
variable {L : PrimePlaces R} {ℓ : ℝ} {tape : Tape L ℓ}
variable {S : Arith} [Full S] {L' : PrimePlaces S}
variable {tape' : Tape L' ℓ}

def Small (l : tape.Label G) (l' : tape'.Label G) (f : Profile G) : Prop :=
  l.SlotOK 0 f ∧ l'.SlotOK 0 f ∧ f.mass = 1

structure Relay (l : tape.Label G) (m : PrimeMotion L G)
    (l' : tape'.Label G) (m' : PrimeMotion L' G) (s : Scalar S) : Prop where
  reflect (v c) : (m.twist false v c).ReflectsRat
  twist (v c X) : R.rank ((m.twist false v c).g X) = m.H.rank X
  peaks : ∃ f : ℕ → Profile G, PeaksAt f 1 ∧ ∀ n z, Small l l' ((f n).right z)
  motion : Motion m'.D s false
  paths {N : S.N} {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
      {X : Parade L' ℓ G Unit} (hx : X.Valid l' m' s) (B : Band N X Y) (hb : B.Valid l') :
    B.Paths m' l' s

class Charter [Division] : Prop where
  relay
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G] {I : Type} {U : UFrame I} [U.CI] {R : Arith} [Full R] {sR : Scalar R}
      {L : PrimePlaces R} {m : PrimeMotion L G} {ℓ : ℝ} {tape : Tape L ℓ} {l : tape.Label G}
      {S : Arith} [Full S] {s : Scalar S} {L' : PrimePlaces S} {m' : PrimeMotion L' G}
      {tape' : Tape L' ℓ} {l' : tape'.Label G}
      {p : Passage U (fun _ => R) S} {k : Map R S}
      (scopeR : R.DescentScope) (scope : S.DescentScope)
      (runner : ScalarRunner p k l m sR l' m' s) :
    Relay l m l' m' s

end

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
