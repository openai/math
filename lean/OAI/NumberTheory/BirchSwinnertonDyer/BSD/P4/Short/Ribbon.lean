module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HeightWeight

/-!
# Adding guards
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α}
variable {P Q : Panel b I} {p q r t : Cut (OTb b I)}

namespace Panel

lemma Guard.shift (h : P.Guard p)
    (k : ∀ r ∈ P.cuts, Q.Guard (r+q)) :
    Q.Guard (p+q) := by
  intro A
  have m : QSlot.Move A.X (P.cuts.map (cutMap A.k)) (Q.cuts.map (cutMap A.k))
      (cutMap A.k q).val := by
    refine ⟨(cutMap A.k q).prop, fun r hr => ?_⟩
    obtain ⟨r,hr',rfl⟩ := List.mem_map.mp hr
    have g := k r hr' A
    rw [map_add] at g
    exact g
  rw [map_add]
  exact m.killed (h A)

lemma Guard.tail (h : (P.cons p).Guard q) (r) :
    (P.cons (p+r)).Guard (q+r) := by
  apply h.shift
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact guard_mem (.head _)
  · exact (guard_mem (.tail _ ht)).mono (show t.val ≤ _ from le_add_of_nonneg_right r.2)


lemma Guard.add (h : (P.cons p).Guard r) (k : (P.cons q).Guard t) :
    (P.cons (p+q)).Guard (r+t) := by
  apply h.shift
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · simpa only [add_comm _ u] using k.tail u
  · exact (guard_mem (.tail _ hu)).mono (show u.val ≤ _ from le_add_of_nonneg_right t.2)

variable {V W : Set I}

lemma Armed.add (h : (P.cons p).Armed V) (k : (P.cons q).Armed V) :
    (P.cons (p+q)).Armed V := by
  intro i hi
  obtain ⟨s,hs⟩ := h i hi
  obtain ⟨t,ht⟩ := k i hi
  exact ⟨s+t, by simpa using hs.add ht⟩

end Panel

lemma Chamber.add {V} (h : Chamber V (P.cons p)) (k : Chamber V (P.cons q)) :
    Chamber V (P.cons (p+q)) :=
  ⟨Panel.safe_cons_add.mpr ⟨h.safe,k.safe⟩, h.armed.add k.armed⟩

lemma Chamber.perm {V} (h : Chamber V P) (e : P.cuts.Perm Q.cuts) : Chamber V Q :=
  ⟨h.safe.subperm e.symm.subperm, h.armed.subset e.subset⟩

end BSD.P4.Short


/-!
# Width guarantees
-/

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World]
variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
variable {b : Budget α} {w : α × ℕ → Wrd I}
    {B : α × ℕ → AxBlock ℝ I}
    {m : Cost b I} {V : Set I} {x : OTb b.bump I} {P : Panel b.bump I}

lemma Meter.lit (h : Meter b w m)
    (hp : Chamber V P)
    (hh : Hot (rate₀ b) V x m P.cuts) :
    Lit R B w x P := by
  apply hp.safe.lit hp.armed hh
  intro i _ j
  apply le_trans _ (h.covers i j)
  rw [← WW.margin_neg]
  apply WW.margin_mono
  exact fun a _ _ => neg_le.mpr a.neg_poleHeight_le_lo

lemma Paid.warm {y : Yarn (α × ℕ) I} (h : Paid b M y m)
    (c : Tuned C b.bump B y)
    (hp : Chamber V P)
    (hh : Hot (rate₀ b) V x m P.cuts) :
    c.Warm x P :=
  hp.safe.warm C c.ok hp.armed (hh.mono fun i _ => h.margin c.ok i)

end BSD.P4.Short


/-!
# Exact stripes
-/

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {x y : N.Weft I} {ps qs rs : N.Ps I}

/-- Short exact stripe (vertical steps, valid after appending any stencil). -/
structure Ribbon (x y : N.Weft I) (ps qs rs : N.Ps I) : Prop where
  stripe (i : N.Pt) : Stripe (x i) (y i) (i.see ps) (i.see qs) (i.see rs)

variable {p q r : Cut (OTb b.bump I)}

omit [Finite I] [LinearOrder I] in
lemma UpBy.cut (h : UpBy x y p) :
    Ribbon x y ps ps (p::ps) :=
  ⟨fun i => QSlot.Stripe.cut (p:=i.pinCut p) (h i)⟩

omit [Finite I] [LinearOrder I] in
lemma UpBy.tail (h : UpBy x y q) (e : p+q=r) :
    Ribbon x y (p::ps) (r::ps) (q::ps) :=
  ⟨fun i => QSlot.Stripe.tail (p:=i.pinCut p) (q:=i.pinCut q) (r:=i.pinCut r) (h i)
    (by rw [← map_add,e])⟩

namespace Ribbon
variable (h : Ribbon x y ps qs rs)
include h

lemma first : Ride R B x ps y qs :=
  ⟨fun i => (h.stripe i).fst ..⟩

lemma last : Ride R B y qs y rs :=
  ⟨fun i => (h.stripe i).snd ..⟩


variable (t : Tier N Φ A B) (w : N.Fabric I)

lemma mono (g : N.Secure rs) : Mono (t.hop w h.first) := by
  apply t.mono
  intro i
  have : Mono (i.there.map (w.ride h.first)) := (h.stripe i).mono ((g i).regular R (i.pre B)) (i.pre w.word)
  exact (t.echo i).F.map_mono _

lemma exact (g : N.Secure rs) :
    ExactPair (t.hop w h.first) (t.hop w h.last) :=
  t.exactPair _ _ fun i =>
    ((h.stripe i).exact ((g i).regular R (i.pre B)) (i.pre w.word)).map (t.echo i).F

lemma ses (g : N.Secure rs)
    (lit : ∀ i, Lit R (i.pre B) (i.pre w.word) (x i) (i.see ps)) :
    IsSES (t.hop w h.first) (t.hop w h.last) :=
  t.ses _ _ fun i =>
    ((h.stripe i).ses ((g i).regular R (i.pre B)) (lit i)).map (t.echo i).F

end Ribbon


variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {w : N.Fabric I} {s : Audience N} {k : Stencil s I}

namespace Ready
variable (c : Ready C B w)

/-- Warm after adding the stencil (in particular yielding full murals). -/
def Fever (k : Stencil s I) (x : N.Weft I) (ps : N.Ps I) : Prop :=
  ∀ i u, (c.here i).Warm (x i) (k.add ps i u)

lemma fever {V : Set I} {m : Cost b I} (hp : PaidFor M w m)
    (a : k.Fits V ps)
    (hot : ∀ i u, Hot i.v V (x i) (i.profile m) (k.add ps i u).cuts) :
    c.Fever k x ps :=
  fun i u => (hp.point i).warm (c.here i) (a i u) (hot i u)

lemma full_read (a : k.Fits w.keys ps) (hf : c.Fever k x ps) :
    (c.mural a.read x).Full :=
  c.full hf

lemma clear (a : k.Fits w.keys ps) (d : k.Fits w.keys qs)
    (g : k.Fits w.keys rs)
    (r : Ribbon x y ps qs rs)
    (hf : c.Fever k x ps) :
    (c.mural a.read x).Clear (c.mural d.read y) (w.ride r.first) := by
  intro i u
  let f := (r.stripe i).append (k.panel i u)
  refine ⟨_, ((c.here i).split (a i u) (d i u) (g i u) f (hf i u)).1, ?_⟩
  exact (c.here i).covers (p:=a.read.atPt i u) (q:=d.read.atPt i u)
    (r.first.atPt i) (f.fst ..)


lemma strong (t : Tier N Φ A B)
    (a : k.Fits w.keys ps) (d : k.Fits w.keys qs) (g : k.Fits w.keys rs)
    (r : Ribbon x y ps qs rs)
    (hf : c.Fever k x ps) :
    (c.port t a x).Strong (c.port t d y) (t.hop w r.first) :=
  (c.clear a d g r hf).lens t

end Ready

omit [Finite I] [LinearOrder I] in
lemma Ribbon.perm (h : Ribbon x y ps qs rs) {ps' qs' rs'}
    (a : ps.Perm ps') (d : qs.Perm qs') (g : rs.Perm rs') :
    Ribbon x y ps' qs' rs' :=
  ⟨fun i => QSlot.Stripe.perm (h.stripe i) (a.map i.pinCut) (d.map i.pinCut) (g.map i.pinCut)⟩

lemma secure_one (N : Net b) (p : Cut (OTb b.bump I)) : N.Secure [p] :=
  fun i => Panel.safe_one (i.pinCut p)

lemma secure_nil (N : Net b) : N.Secure ([] : N.Ps I) :=
  fun _ => Panel.safe_nil

lemma Secure.perm (h : N.Secure ps) (e : ps.Perm qs) :
    N.Secure qs :=
  fun i => (h i).subperm (e.symm.map i.pinCut).subperm


lemma Stencil.Fits.add {V} (h : k.Fits V (p::ps)) (g : k.Fits V (q::ps)) :
    k.Fits V ((p+q)::ps) := by
  intro i u
  change Chamber _ ((k.add ps i u).cons (i.pinCut _))
  rw [map_add]
  exact Chamber.add (h i u) (g i u)

lemma Stencil.Fits.perm {V} (h : k.Fits V ps) (e : ps.Perm qs) :
    k.Fits V qs :=
  fun i u => (h i u).perm ((e.map i.pinCut).append_right _)

end BSD.P4.Short.Net


namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {x y : N.Weft I} {ps : N.Ps I} {p q r : Cut (OTb b.bump I)}

lemma Ride.snip (h : q ≤ p) :
    Ride R B x (p::ps) x (q::ps) :=
  ⟨fun i => .stamp (.cons (.refl _ (i.see ps).cuts) (by
    rw [sub_self,add_zero]
    exact i.pinCut.monotone' h))⟩

namespace Tier
variable (t : Tier N Φ A B) (w : N.Fabric I)

lemma higher_mono (h : UpBy x y q) : Mono (t.hop w (ps:=[]) h.ride) :=
  h.cut.mono t w (secure_one N q)

private lemma through_tail {C : Type*} [Category* C] [Abelian C]
    {X A B K Y Z : C} {f : A ⟶ B} {g : B ⟶ K} {h : Y ⟶ Z} {k : Z ⟶ K}
    {a : A ⟶ Y} {d : B ⟶ Z}
    (e : ExactPair f g) (p : h ≫ k = 0) (hm : Mono h)
    (sq : a ≫ h = f ≫ d) (tri : d ≫ k = g)
    {u : X ⟶ B} {v : X ⟶ Y}
    (c : u ≫ d = v ≫ h) (fm : Mono f) :
    ∃ l : X ⟶ A, l ≫ f = u ∧ l ≫ a = v := by
  have haz : u ≫ g = 0 := by rw [← tri, ← Category.assoc,c,Category.assoc,p,comp_zero]
  refine ⟨_,e.lift_f _ haz,?_⟩

  rw [← cancel_mono h, Category.assoc, sq, e.lift_f_assoc, c]

lemma through (h : UpBy x y q) (e : p+q=r)
    {X : N.Mist Φ}
    (u : X ⟶ t.station w y [])
    (v : X ⟶ t.station w x [p])
    (c : u ≫ t.tap w y [r] = v ≫ t.hop w (h.tail e).first) :
    ∃ l, l ≫ t.hop w h.ride = u ∧ l ≫ t.tap w x [p] = v := by
  have g := secure_one N q
  refine through_tail (h.cut.exact t w g) ((h.tail e).exact t w g).zero
    ((h.tail e).mono t w g) ?_ ?_ c (h.cut.mono t w g)
  · simp only [tap,hops]
  · simp only [tap,hops]

end Tier
end BSD.P4.Short.Net


/-!
# Shadow of a station
-/

namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

variable {α I K : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
    {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R} {B : Walls α I} {A : Walls α K}
    {x y z : N.Weft I} {ps qs rs : N.Ps I} {s : Audience N}

variable (t : Tier N Φ A B) (w : N.Fabric I) (k : Stencil s I)
    (i : N.Pt) (a : s i)

namespace Tier

/-- Station on the shadow, as seen by this audience point. -/
abbrev shadow (x : N.Weft I) (ps : N.Ps I) : i.cloud Φ :=
  (t.echo i).F.obj (seat R (i.pre B) (i.pre w.word) (x i) (k.add ps i a))

def dim (e : Ride R B x ps y qs) :
    t.shadow w k i a x ps ⟶ t.shadow w k i a y qs :=
  (t.echo i).F.map (((e.atPt i).append (k.panel i a)).arrow (i.pre w.word))

lemma dims (e : Ride R B x ps y qs) (f : Ride R B y qs z rs) :
    t.dim w k i a e ≫ t.dim w k i a f = t.dim w k i a (e.trans f) := by
  simp only [dim,← Functor.map_comp,Step.arrow_trans]

def fade (x ps) :
    i.skyEval.obj (t.station w x ps) ⟶ t.shadow w k i a x ps :=
  (t.echo i).F.map ((Step.sub (P:=i.see ps) (List.subset_append_left ..)).arrow (i.pre w.word))


lemma darken (e : Ride R B x ps y qs) :
    t.fade w k i a x ps ≫ t.dim w k i a e =
      i.skyEval.map (t.hop w e) ≫ t.fade w k i a y qs := by
  have aux : i.skyEval.map (t.hop w e) =
      (t.echo i).F.map ((e.atPt i).arrow (i.pre w.word)) := rfl
  unfold fade dim
  erw [aux,← (t.echo i).F.map_comp,← (t.echo i).F.map_comp,Step.arrow_trans,Step.arrow_trans]

lemma dim_zero (e : Ride R B x ps y qs)
    {p} (g : (k.add qs i a).Guard p) (h : x i + p.val ≤ y i) :
    t.dim w k i a e = 0 := by
  unfold dim
  rw [g.arrow_zero _ h,Functor.map_zero]

end Tier

namespace Ribbon
variable (d : Ribbon x y ps qs rs)
include d

lemma stripe_shadow :
    Stripe (x i) (y i) (k.add ps i a) (k.add qs i a) (k.add rs i a) :=
  (d.stripe i).append _

variable {k i a}

lemma dim_exact (g : (k.add rs i a).Safe) :
    ExactPair (t.dim w k i a d.first) (t.dim w k i a d.last) :=
  ((d.stripe_shadow k i a).exact (g.regular R (i.pre B)) (i.pre w.word)).map (t.echo i).F

lemma dim_mono (g : (k.add rs i a).Safe) :
    Mono (t.dim w k i a d.first) := by
  have aux := (d.stripe_shadow k i a).mono (g.regular R (i.pre B)) (i.pre w.word)
  exact (t.echo i).F.map_mono (((d.stripe_shadow k i a).fst R _).arrow (i.pre w.word))


lemma dim_ses (g : (k.add rs i a).Safe)
    (l : Lit R (i.pre B) (i.pre w.word) (x i) (k.add ps i a)) :
    IsSES (t.dim w k i a d.first) (t.dim w k i a d.last) :=
  ((d.stripe_shadow k i a).ses (g.regular R (i.pre B)) l).map (t.echo i).F

end Ribbon

namespace Ready
variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {w k}
    (h : Ready C B w)
    (p : k.Fits w.keys ps) (q : k.Fits w.keys qs)

lemma dim_covers (e : Ride R B x ps y qs) :
    (h.port t p x).Covers (h.port t q y) (t.hop w e)
      (i:=⟨i,a⟩) (t.dim w k i a e) :=
  t.darken w k i a e

lemma dim_lift (e : Ride R B x ps y qs) :
    ((h.port t p x).rig ⟨i,a⟩).Lift ((h.port t q y).rig ⟨i,a⟩) (t.dim w k i a e) :=
  (t.echo i).lift ((h.here i).lift (p i a) (q i a) ((e.atPt i).append _))

lemma dim_lsm (r : k.Fits w.keys rs) (d : Ribbon x y ps qs rs)
    (hf : h.Fever k x ps) :
    ((h.port t p x).rig ⟨i,a⟩).LSM ((h.port t q y).rig ⟨i,a⟩)
      (t.dim w k i a d.first) :=
  (t.echo i).lsm ((h.here i).split (p i a) (q i a) (r i a)
    (d.stripe_shadow k i a) (hf i a)).1


lemma dim_lse (r : k.Fits w.keys rs) (d : Ribbon x y ps qs rs)
    (hf : h.Fever k x ps) (p' : k.Fits w.keys ps) :
    ((h.port t q y).rig ⟨i,a⟩).LSE ((h.port t r y).rig ⟨i,a⟩)
      (t.dim w k i a d.last) :=
  (t.echo i).lse ((h.here i).split (p' i a) (q i a) (r i a)
    (d.stripe_shadow k i a) (hf i a)).2

lemma fade_scope :
    t.fade w k i a x [] ≫ t.dim w k i a (.sub (List.nil_subset ps)) =
      (h.scope t p x).read ⟨i,a⟩ := by
  unfold Tier.fade Tier.dim
  erw [← (t.echo i).F.map_comp, Step.arrow_trans]
  rfl

end Ready
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
