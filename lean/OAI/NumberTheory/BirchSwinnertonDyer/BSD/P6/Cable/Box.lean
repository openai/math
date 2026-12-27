module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Signals

/-! # Override-pole gates for finite signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Cable
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}

namespace Signal

/-- Gates permit the prefix pin via two-place presentation. -/
structure Gates (s : Signal V R W) (b : PBase W I) (X : I → Oval V R)
    (d t : PLevel b.u) : Prop where
  valid i : s.D.Gate (X i) (d i) (t i)

variable {s : Signal V R W} {b : PBase W I} {X Y : I → Oval V R}
variable {d e t u : PLevel b.u}

@[instance_reducible]
def Good.head (hx : s.Good b X) : PLevel b.u :=
  ⟨fun i => (X i).head, hx.moderate_head⟩

@[instance_reducible]
def Good.override (hx : s.Good b X) (d : PLevel b.u) : PLevel b.u where
  val i := (X i).head + s.D.S.card * d i
  moderate := by
    push_cast
    exact hx.moderate_head.add ((Moderate.const ..).mul d.moderate)

lemma Good.gates (hx : s.Good b X) (hd : hx.head ≤ d) (ht : hx.override d ≤ t) :
    s.Gates b X d t :=
  ⟨fun i => .of_le (hd i) (ht i)⟩

lemma Gates.mono (g : s.Gates b X d t) (he : ∀ i, (X i).head ≤ e i)
    (hd : e ≤ d) (ht : t ≤ u) : s.Gates b X e u :=
  ⟨fun i => (g.valid i).mono (he i) (hd i) (ht i)⟩

lemma Gates.reindex (g : s.Gates b X d t) {J : Type} {r : J → I} {c : PBase W J}
    (hr : b.CanReindex c r) :
    s.Gates c (fun j => X (r j)) (d.reindex hr) (t.reindex hr) :=
  ⟨fun j => g.valid (r j)⟩

/-- High anchor on the negative side. -/
@[instance_reducible]
def Good.upper (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d) :
    s.Anch b X where
  atPole i := s.D.high (d i)
  small := s.D.small_high d.moderate
  high i := (X i).high s.D (hd i)

/-- Band window at p on the positive side. -/
@[instance_reducible]
def range {w : I → ℝ} (d t : PLevel w) : Span w where
  l i := -(t i)
  r i := d i
  ml := t.moderate.neg
  mr := d.moderate

namespace Gates
variable (g : s.Gates b X d t)

lemma head (hx : s.Good b X) (g : s.Gates b X d t) : hx.head ≤ d :=
  fun i => (g.valid i).depth

@[instance_reducible]
def pole (g : s.Gates b X d t) {m : Finset Bool} (hm : m.Nonempty) : s.Anch b X where
  atPole i := s.D.pole (d i) (t i) m
  small := s.D.small_pole m d.moderate t.moderate
  high i := (g.valid i).high hm

lemma pole_apply {m : Finset Bool} (hm : m.Nonempty) (i) :
    g.pole hm i = s.D.pole (d i) (t i) m := rfl

abbrev p (g : s.Gates b X d t) := g.pole (Finset.singleton_nonempty false)
abbrev q (g : s.Gates b X d t) := g.pole (Finset.singleton_nonempty true)
abbrev top (g : s.Gates b X d t) := g.pole Finset.univ_nonempty

lemma p_val (i) : (range d t).l i = -g.p i s.D.p := by
  simp [p, pole_apply, range]

lemma q_val (i) : (range d t).r i = -g.q i s.D.p := by
  simp [q, pole_apply, range]

lemma top_val (i) : (range d t).l i = -g.top i s.D.p := by
  simp [top, pole_apply, range]

lemma p_le (i) : g.p i ≤ g.top i := s.D.pole_subset (d i) (t i) (Finset.subset_univ {false})
lemma q_le (i) : g.q i ≤ g.top i := s.D.pole_subset (d i) (t i) (Finset.subset_univ {true})

end Gates

namespace Good

abbrev band (hx : s.Good b X) (d t : PLevel b.u) := hx.B s.D.p (range d t)

variable (hx : s.Good b X) (g : s.Gates b X d t)

abbrev fromP (g : s.Gates b X d t) :=
  hx.inc g.p g.top g.p_le

abbrev fromQ (g : s.Gates b X d t) :=
  hx.inc g.q g.top g.q_le

abbrev readP (g : s.Gates b X d t) :=
  hx.read g.p s.D.p (range d t) (fun i => (g.p_val i).le)

abbrev readTop (g : s.Gates b X d t) :=
  hx.read g.top s.D.p (range d t) (fun i => (g.top_val i).le)

lemma splitQ : Splits (hx.fromQ g) (hx.readTop g) :=
  hx.bump s.D.p g.q g.top (fun _ => s.D.bump_true ..) (range d t) g.top_val g.q_val

@[reassoc] lemma fromP_read : hx.fromP g ≫ hx.readTop g = hx.readP g :=
  hx.inc_read ..

end Good

end Signal

/-! A basis-free notation for the two-place split presentation. -/
section
variable {K : Type*} [Category* K] [Preadditive K]
variable {A B D E : K}

open Limits Preadditive

structure TwineSplit (f : A ⟶ D) (g : B ⟶ D) (π : D ⟶ E) where
  r : D ⟶ A
  t : D ⟶ B
  s : E ⟶ D
  f_π : f ≫ π = 0
  g_π : g ≫ π = 0
  s_π : s ≫ π = 𝟙 E
  total : r ≫ f + t ≫ g + π ≫ s = 𝟙 D
  f_r : f ≫ r = 𝟙 A
  g_r : g ≫ r = 0
  f_t : f ≫ t = 0
  g_t : g ≫ t = 𝟙 B

/-- Split presentation; in fact the three summands are independent. -/
def Twine (f : A ⟶ D) (g : B ⟶ D) (π : D ⟶ E) : Prop :=
  Nonempty (TwineSplit f g π)

namespace Twine

variable {f : A ⟶ D} {g : B ⟶ D} {π : D ⟶ E}

def split (h : Twine f g π) : TwineSplit f g π := Classical.choice h

lemma splitEpi (h : Twine f g π) : IsSplitEpi π :=
  ⟨⟨h.split.s, h.split.s_π⟩⟩

lemma epi (h : Twine f g π) : Epi π := by
  have := h.splitEpi
  infer_instance

@[reassoc] lemma left (h : Twine f g π) : f ≫ π = 0 := h.split.f_π
@[reassoc] lemma right (h : Twine f g π) : g ≫ π = 0 := h.split.g_π

def desc (h : Twine f g π) {Z : K} (k : D ⟶ Z) : E ⟶ Z := h.split.s ≫ k

@[reassoc]
lemma desc_eq (h : Twine f g π) {Z : K} (k : D ⟶ Z)
    (hf : f ≫ k = 0) (hg : g ≫ k = 0) : π ≫ h.desc k = k := by
  have := congrArg (· ≫ k) h.split.total
  simpa [hf, hg, desc] using this

lemma map (h : Twine f g π) {L : Type*} [Category* L] [Preadditive L] (F : K ⥤ L)
    [F.Additive] : Twine (F.map f) (F.map g) (F.map π) := by
  obtain ⟨p⟩ := h
  refine ⟨⟨F.map p.r, F.map p.t, F.map p.s,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [← Functor.map_comp, ← Functor.map_add, p.f_π, p.g_π, p.s_π, p.total,
      p.f_r, p.g_r, p.f_t, p.g_t, CategoryTheory.Functor.map_id, Functor.map_zero]

lemma compose {K' : K} {u : D ⟶ K'} {v : K' ⟶ E}
    (h : Splits g u) (k : Splits (f ≫ u) v) : Twine f g (u ≫ v) := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := k
  let r := u ≫ q.r
  have rf : f ≫ r = 𝟙 A := by rw [← q.i_r, Category.assoc]
  have rg : g ≫ r = 0 := by rw [show r = _ from rfl, ← Category.assoc, p.zero, zero_comp]
  refine ⟨⟨r, p.r - r ≫ f ≫ p.r, q.s ≫ p.s,
    ?_, ?_, ?_, ?_, rf, rg, ?_, ?_⟩⟩
  · rw [← Category.assoc, q.zero]
  · rw [p.zero_assoc, zero_comp]
  · rw [Category.assoc, p.s_p_assoc, q.s_p]
  · have hu : p.r ≫ g = 𝟙 D - u ≫ p.s := eq_sub_of_add_eq p.total
    have hv : q.r ≫ f ≫ u = 𝟙 K' - v ≫ q.s := eq_sub_of_add_eq q.total
    dsimp only [r]
    simp only [sub_comp, Category.assoc, hu, comp_sub, Category.comp_id]
    rw [← Category.assoc f u p.s, ← Category.assoc q.r (f ≫ u), hv]
    simp only [sub_comp, Category.id_comp, comp_sub, Category.assoc]
    abel
  · rw [comp_sub, ← Category.assoc, rf, Category.id_comp, sub_self]
  · rw [comp_sub, ← Category.assoc, rg, zero_comp, sub_zero, p.i_r]

end Twine
end

end BSD.P6.Cable

/-!
# Static port data

Internal interface to hide heavy Laurent-coordinate construction.
Data are specified pointwise throughout; this is important because
the resulting objects and maps are definitionally compatible with
reindexing parameters.
-/

namespace BSD.P6.Cable
open CategoryTheory P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Log P4 Wide SharedCat

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C]
variable {I V : Type} {R : Type*} [Ring R] {W : C}



namespace Mechanism

structure Piece (W : C) where
  l : RList
  e : Matrix l l (End W)

abbrev Piece.list (p : I → Piece W) := fun i => (p i).l

abbrev Piece.mat (p : I → Piece W) : PMatrix (End W) (list p) (list p) :=
  fun i => (p i).e

structure Certified (b : PBase W I) (p : I → Piece W) : Prop where
  format : PFormat b.u (Piece.list p)
  depth : ∀ i r c, (p i).l.d r ≠ (p i).l.d c → (p i).e r c = 0
  supported : ∀ i r c, (p i).e r c ∈ b.S i
  weight : Weight (PCoord.param b.u) (fun _ => 0) (Piece.mat p).entry
  idem : Piece.mat p * Piece.mat p = Piece.mat p
  thin : ∀ i, ((p i).l).Thin

variable {b : PBase W I}

@[instance_reducible] def Certified.obj {p : I → Piece W}
    (h : Certified b p) : PCat b where
  l := Piece.list p
  e := Piece.mat p
  format := h.format
  depth := h.depth
  supported := h.supported
  weight := h.weight
  idem := h.idem

structure CanSend (P Q : PCat b) (a : ℝ) (M : PMatrix (End W) Q.l P.l) : Prop where
  right : M * P.e = M
  left : Q.e * M = M
  supported : ∀ i r c, M i r c ∈ b.S i
  decay : M.const.Decay b 0 (PMatrix.drop a)

variable [CostLinear ℝ C]

def CanSend.map {P Q : PCat b} {a : ℝ} {M : PMatrix (End W) Q.l P.l}
    (h : CanSend P Q a M) : P ⟶ Q :=
  PCat.ofStatic M h.right h.left h.supported (a := min a 0)
    (h.decay.weaken (min_le_right ..) (PMatrix.drop_mono (min_le_left ..)))

variable {s : Signal V R W} {X Y Z : I → Oval V R}

open Signal

/-- Negative side. -/
structure Minus (s : Signal V R W) where
  piece : Oval V R → Piece W
  cert {I : Type} {b : PBase W I} {X : I → Oval V R}
    (hx : s.Good b X) : Certified b (fun i => piece (X i))
  up (x : Oval V R) (d : ℕ) (hd : x.head ≤ d) :
    Matrix ((piece x).l.cut d) (x.wide.E (s.D.high d)).shape (End W)
  up_carries {I : Type} {b : PBase W I} {X : I → Oval V R}
    (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d) :
    Carries (hx.E (hx.upper hd)) ((cert hx).obj.cut d)
      (fun i => up (X i) (d i) (hd i))

namespace Minus
variable (k : Minus s) (hx : s.Good b X)

abbrev ports (hx : s.Good b X) := (k.cert hx).obj
abbrev castUp {d : PLevel b.u} (hd : hx.head ≤ d) := (k.up_carries hx hd).send

structure RulesHere (b : PBase W I) : Prop where
  iso {X : I → Oval V R} (hx : s.Good b X) {d : PLevel b.u} (hd : hx.head ≤ d) :
    IsIso (k.castUp hx hd)
  shift {X : I → Oval V R} (hx : s.Good b X)
    {d e : PLevel b.u} (hd : hx.head ≤ d) (he : d ≤ e) :
    k.castUp hx hd ≫ (k.ports hx).cutπ d e =
      hx.inc (hx.upper hd) (hx.upper (hd.trans he)) (fun i => s.D.high_mono (he i)) ≫
        k.castUp hx (hd.trans he)

end Minus

/-- Positive side. -/
structure PlusBox (s : Signal V R W) where
  piece : Oval V R → Piece W
  cert {I : Type} {b : PBase W I} {X : I → Oval V R}
    (hx : s.Good b X) : Certified b (fun i => piece (X i))
  route (x y : Oval V R) (f : x.wide ⟶ y.wide)
    (hf : ∀ v ∉ s.D.S, (f.localMap v).Allows 0 0) :
    Matrix (piece y).l (piece x).l (End W)
  band (x : Oval V R) {d t : ℕ} (g : s.D.Gate x d t) :
    Matrix ((piece x).l.cut d)
      ((x.wide.band s.D.p).B (-t) d).shape (End W)
  canSend {I : Type} {b : PBase W I} {X Y : I → Oval V R}
    (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f) :
    CanSend (cert hx.toGood).obj (cert hy.toGood).obj a
      (fun i => route (X i) (Y i) (f i) (fun _ => hf.out i))
  band_carries {I : Type} {b : PBase W I} {X : I → Oval V R}
    (hx : s.Good b X) {d t : PLevel b.u} (g : s.Gates b X d t) :
    Carries (hx.band d t) ((cert hx).obj.cut d) (fun i => band (X i) (g.valid i))

namespace PlusBox
variable (k : PlusBox s)

abbrev y (hx : s.Good b X) := (k.cert hx).obj

abbrev mapY (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f) :
    k.y hx.toGood ⟶ k.y hy.toGood :=
  (k.canSend hx hy hf).map

abbrev bandTo (hx : s.Good b X) {d t : PLevel b.u} (g : s.Gates b X d t) :
    hx.band d t ⟶ (k.y hx).cut d :=
  (k.band_carries hx g).send

variable [Nontrivial V]

structure RulesHere (b : PBase W I) : Prop where
  id {X : I → Oval V R} (hx : s.Ready b X) :
    k.mapY hx hx hx.idReady = 𝟙 _
  add {X Y : I → Oval V R} (hx : s.Ready b X) (hy : s.Ready b Y)
    {f g : ∀ i, (X i).wide ⟶ (Y i).wide} {a b' c : ℝ}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b b' g)
    (hk : s.ReadyMap b c (fun i => f i + g i)) :
    k.mapY hx hy hk = k.mapY hx hy hf + k.mapY hx hy hg
  comp {X Y Z : I → Oval V R} (hx : s.Ready b X) (hy : s.Ready b Y) (hz : s.Ready b Z)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {g : ∀ i, (Y i).wide ⟶ (Z i).wide} {a b' c : ℝ}
    (hf : s.ReadyMap b a f) (hg : s.ReadyMap b b' g)
    (hk : s.ReadyMap b c (fun i => f i ≫ g i)) :
    k.mapY hx hy hf ≫ k.mapY hy hz hg = k.mapY hx hz hk
  vanishes {X Y : I → Oval V R} (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f)
    (i : I) (d e : ℕ) (hd : (X i).head ≤ d) (he : (Y i).head ≤ e)
    (ha : (f i).Allows (s.D.low d) (s.D.low e))
    (r c) (hr : ((k.y hy.toGood).l i).d r ≤ e) (hc : d < ((k.y hx.toGood).l i).d c) :
    (k.mapY hx hy hf).floor i r c = 0
  splits {X : I → Oval V R} (hx : s.Good b X) {d t : PLevel b.u} (g : s.Gates b X d t) :
    Splits (hx.readP g) (k.bandTo hx g)
  natural {X Y : I → Oval V R} (hx : s.Ready b X) (hy : s.Ready b Y)
    {f : ∀ i, (X i).wide ⟶ (Y i).wide} {a : ℝ} (hf : s.ReadyMap b a f)
    {d t e u : PLevel b.u} (g : s.Gates b X d t) (g' : s.Gates b Y e u)
    (hl : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.l i) (range e u |>.l i))
    (hr : ∀ i, ((f i).localMap s.D.p).Allows (range d t |>.r i) (range e u |>.r i))
    (ha : ∀ i, (f i).Allows (s.D.low (d i)) (s.D.low (e i))) :
    k.bandTo hx.toGood g ≫ (k.mapY hx hy hf).cut d e =
      hx.onB hy.toGood hf.toGoodMap s.D.p (range d t) (range e u) hl hr ≫ k.bandTo hy.toGood g'

end PlusBox

variable [Nontrivial V]

/-- Joint output of the construction (both port signs). -/
structure Box (s : Signal V R W) where
  minus : Minus s
  plus : PlusBox s
  minus_valid {I : Type} (b : PBase W I) : minus.RulesHere b
  plus_valid {I : Type} (b : PBase W I) : plus.RulesHere b

end Mechanism
end BSD.P6.Cable

end OAI.NumberTheory.BirchSwinnertonDyer
