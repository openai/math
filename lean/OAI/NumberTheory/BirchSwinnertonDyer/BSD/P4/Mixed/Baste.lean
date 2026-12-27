module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Carousel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.On
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.Sum

/-!
# Tape transfer

We stitch contributions by adding *partial* projectors. If a through+
back pair of coefficient maps is given, pass through the tape; this
is a partial projector "of weight" the round trip coefficient matrix.
Add partial projectors with total weight identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
namespace BSD.P4.Mixed
open P2 Log

/-- Through + back. -/
structure Patch (X A : Coeff) where
  there : Matrix A.ι X.ι ℤ
  back : Matrix X.ι A.ι ℤ
  going : X.IsKEquivariant A there
  returning : A.IsKEquivariant X back

structure Patch.Link {X A Y B : Coeff} (p : Patch X A) (q : Patch Y B)
    (f : Matrix Y.ι X.ι ℤ) (g : Matrix B.ι A.ι ℤ) : Prop where
  there : g * p.there = q.there * f
  back : f * p.back = q.back * g

def Pocket.patch {A X} (p : Pocket A X) : Patch X A :=
  ⟨_, _, p.out.isEquivariant.isKEquivariant, p.ins.isEquivariant.isKEquivariant⟩

lemma Pocket.Step.link {A X B Y} {p : Pocket A X} {q : Pocket B Y}
    {g : A ⟶ B} {f : X ⟶ Y} (h : p.Step q g f) :
    p.patch.Link q.patch f.matrix g.matrix :=
  ⟨congrArg Coeff.Hom.matrix h.out.symm, congrArg Coeff.Hom.matrix h.ins⟩

variable {R : Realization} [R.World] {α : Type} {r : Reel α}
  {a b c x y : UW}

/-- Partial projector. -/
structure Stitch (R : Realization) [R.World] (r : Reel α) (x : UW) where
  weight : Matrix x.ι x.ι ℤ
  f : r.path R x.ι x.ι
  tidy : r.Tidy f
  keep : ∀ i, f i ≫ r.short R x.ι i = r.mat R weight i ≫ r.short R x.ι i
  tail : ∀ i, r.trunc R x.ι i ≫ f i = f i
  onV : ∀ i p n, (r.test R i p n).In x ((R.eye p n).map (f i))
  holds : ∀ i p n {X} (z : X ⟶ (r.test R i p n).reel x.ι),
    (r.test R i p n).In x z →
    z ≫ (R.eye p n).map (f i) = z ≫ (r.test R i p n).mat weight

namespace Stitch

def Plays (m : Stitch R r x) (n : Stitch R r y) (g : Matrix y.ι x.ι ℤ) : Prop :=
  ∀ i, m.f i ≫ r.mat R g i = r.mat R g i ≫ n.f i

instance : Add (Stitch R r x) where
  add m n :=
    { weight := m.weight + n.weight
      f i := m.f i + n.f i
      tidy := m.tidy.add n.tidy
      keep i := by rw [add_comp,m.keep,n.keep,r.mat_add,add_comp]
      tail i := by rw [comp_add,m.tail,n.tail]
      onV i p n' := by rw [Functor.map_add]; exact (m.onV ..).add (n.onV ..)
      holds i p n' _ z k := by rw [Functor.map_add, comp_add,
        m.holds _ _ _ _ k, n.holds _ _ _ _ k, Test.mat_add, comp_add] }

lemma stitch (m : Stitch R r x) (h : m.weight = 1) :
    ∃ u : Tape R r x, u.f = m.f := by
  refine Tape.make _ _ m.tidy (fun i => ?_) m.tail
    (fun i p n => ⟨m.onV i p n, fun z k => ?_⟩)
  · rw [m.keep,h,r.mat_one,id_comp]
  · rw [m.holds _ _ _ _ k,h,Test.mat_one,comp_id]

lemma add_f (m n : Stitch R r x) (i) : (m+n).f i = m.f i + n.f i := rfl

lemma Plays.add {m m' : Stitch R r x} {n n' : Stitch R r y} {g}
    (h : m.Plays n g) (k : m'.Plays n' g) :
    (m + m').Plays (n + n') g := fun i => by
  rw [add_f,add_f,add_comp,comp_add,h,k]

end Stitch

def Stitch.core (x : UW) (u : Tape R r a) (there : Matrix a.ι x.ι ℤ) (back : Matrix x.ι a.ι ℤ)
    (going : x.coeff.IsKEquivariant a.coeff there)
    (returning : a.coeff.IsKEquivariant x.coeff back) : Stitch R r x where
  weight := back * there
  f i := r.mat R there i ≫ u.f i ≫ r.mat R back i
  tidy := (r.mat_tidy ..).comp (u.tidy.comp (r.mat_tidy ..))
  keep i := by rw [assoc,assoc,r.mat_short,← assoc (u.f _),u.keep,
    ← r.mat_short,r.mat_comp_assoc]
  tail i := by rw [r.trunc_mat_assoc,← assoc _ (u.f _),u.tail]
  onV i ℓ n := by rw [Functor.map_comp,Functor.map_comp]
                  exact ((u.on ..).kmap _ returning).pre _
  holds i ℓ n _ z k := by rw [Functor.map_comp,Functor.map_comp,
                          ← assoc, ← assoc, u.holds _ _ _ _ (k.kmap _ going),
                          assoc, ← Test.mat_comp]

def baste (x : UW) (u : Tape R r a) (p : Patch x.coeff a.coeff) : Stitch R r x :=
  Stitch.core x u _ _ p.going p.returning

lemma Patch.Link.bastes {p : Patch x.coeff a.coeff} {q : Patch y.coeff b.coeff} {f g}
    {u : Tape R r a} {v : Tape R r b} (h : p.Link q f g) (k : u.Plays v g) :
    (baste x u p).Plays (baste y v q) f := fun i => by
  simp only [baste, Stitch.core, assoc]
  rw [r.mat_comp,h.back,← r.mat_comp,← assoc (u.f _),k,
    assoc,r.mat_comp_assoc,h.there,r.mat_comp_assoc]

namespace Patch
variable {X Y A B : Coeff}

/-- Summand. -/
def Whole (p : Patch X A) : Prop := p.back * p.there = 1

def ofIso (e : Coeff.KIso A X) : Patch X A :=
  ⟨_,_,e.inv,e.isKEquivariant⟩

lemma ofIso_whole (e : Coeff.KIso A X) : (ofIso e).Whole :=
  e.matrix.val_inv

lemma ofIso_link (e : Coeff.KIso A X) (d : Coeff.KIso B Y)
    {g : Matrix B.ι A.ι ℤ} {f : Matrix Y.ι X.ι ℤ}
    (h : f * e.matrix.val = d.matrix.val * g) :
    (ofIso e).Link (ofIso d) f g := by
  refine ⟨?_, h⟩
  change g * e.matrix.inv = d.matrix.inv * f
  conv_lhs =>
    rw [← Matrix.one_mul g, ← d.matrix.inv_val, Matrix.mul_assoc d.matrix.inv,
        ← h, Matrix.mul_assoc, Matrix.mul_assoc, e.matrix.val_inv, Matrix.mul_one]

end Patch

lemma summand (h : Solo R a α r) (p : Patch x.coeff a.coeff) (w : p.Whole) :
    Solo R x α r :=
  let ⟨u⟩ := h
  let ⟨t,_⟩ := (baste x u p).stitch w
  ⟨t⟩

lemma Evergreen.transfer (h : Evergreen (Solo R a)) (x : UW)
    (e : Coeff.KIso a.coeff x.coeff) :
    Evergreen (Solo R x) :=
  h.imp fun _ k => summand k _ (Patch.ofIso_whole e)

lemma Evergreen.iso (h : Evergreen (Solo R a)) (x : UW)
    (e : a.coeff ≅ x.coeff) :
    Evergreen (Solo R x) :=
  h.transfer x (.ofIso e)

lemma Evergreen.sum (h : Evergreen (Solo R a)) (k : Evergreen (Solo R b))
    (x : UW) (e : x.coeff = a.coeff.sum b.coeff) :
    Evergreen (Solo R x) := by
  obtain ⟨p,q,t⟩ :
      ∃ (p : Pocket a.coeff x.coeff) (q : Pocket b.coeff x.coeff),
        p.e + q.e = 𝟙 _ := by
    rw [e]
    exact ⟨⟨_,_,Coeff.inl_fst ..⟩, ⟨_,_,Coeff.inr_snd ..⟩, Coeff.fst_inl_add_snd_inr ..⟩
  refine h.pair k ?_
  rintro α r ⟨u⟩ ⟨v⟩
  obtain ⟨s,_⟩ := (baste x u p.patch + baste x v q.patch).stitch (congrArg Coeff.Hom.matrix t)
  exact ⟨s⟩

variable {z : UW}

lemma Rod.finish (s : Rod x y z)
    {a : Stitch R r x} {b : Stitch R r y} {c : Stitch R r z}
    (i : a.Plays b s.i.matrix) (p : b.Plays c s.p.matrix)
    (A : a.weight = 1) (B : b.weight = 1) (C : c.weight = 1) :
    s.Suite R α r :=
  let ⟨u,hu⟩ := a.stitch A
  let ⟨v,hv⟩ := b.stitch B
  let ⟨w,hw⟩ := c.stitch C
  ⟨u,v,w,fun j => by rw [hu,hv]; exact i j, fun j => by rw [hv,hw]; exact p j⟩

lemma suite_summand {t : Rod a b c} (s : Rod x y z)
    (h : t.Suite R α r)
    {p : Patch x.coeff a.coeff} {q : Patch y.coeff b.coeff} {k : Patch z.coeff c.coeff}
    (i : p.Link q s.i.matrix t.i.matrix)
    (j : q.Link k s.p.matrix t.p.matrix)
    (u : p.Whole) (v : q.Whole) (w : k.Whole) :
    s.Suite R α r :=
  let ⟨_,_,_,l,r⟩ := h
  s.finish (i.bastes l) (j.bastes r) u v w

lemma Evergreen.transport {t : Rod a b c} (h : Evergreen (t.Suite R)) (s : Rod x y z)
    (p : Coeff.KIso a.coeff x.coeff) (q : Coeff.KIso b.coeff y.coeff)
    (k : Coeff.KIso c.coeff z.coeff)
    (i : s.i.matrix * p.matrix.val = q.matrix.val * t.i.matrix)
    (j : s.p.matrix * q.matrix.val = k.matrix.val * t.p.matrix) :
    Evergreen (s.Suite R) :=
  h.imp fun _ g => suite_summand s g (Patch.ofIso_link _ _ i) (Patch.ofIso_link _ _ j)
    (Patch.ofIso_whole p) (Patch.ofIso_whole q) (Patch.ofIso_whole k)

lemma Tape.zero (u : Tape R r a) (v : Tape R r b) :
    u.Plays v 0 := fun _ => by rw [r.mat_zero,comp_zero,zero_comp]

lemma Carousel.wind {s : Rod a b c} (x : UW)
    (z : Carousel s.i s.p x.coeff) (h : s.Suite R α r) :
    Plays R x z.d.matrix α r := by
  obtain ⟨u,v,w,i,p⟩ := h
  let A := baste x u z.a.patch
  let B := baste x v z.b.patch
  let C := baste x w z.c.patch
  obtain ⟨t,e⟩ := (A+B+C).stitch (congrArg Coeff.Hom.matrix z.all)
  have h₁ : A.Plays B z.d.matrix := z.ha.link.bastes i
  have h₂ : B.Plays C z.d.matrix := z.hb.link.bastes p
  have h₃ : C.Plays A z.d.matrix := z.hc.link.bastes (w.zero u)
  refine ⟨t,fun j => ?_⟩
  rw [e, ((h₁.add h₂).add h₃) j, Stitch.add_f, Stitch.add_f, add_comm, ← add_assoc,
      ← Stitch.add_f, ← Stitch.add_f]

end BSD.P4.Mixed

end OAI.NumberTheory.BirchSwinnertonDyer
