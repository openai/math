module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Rate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.WireLaw
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Price worlds and their isometries

`World` packages the parameters of a price problem. We intentionally do not include
junction-plan hypotheses here: some of the price calculus does not need them.

`Link w A B` packages an isomorphism respecting energy and calls. We use these
to reorganize computations freely.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

structure Gap (H : Type) where
  d : H → H → ℝ
  nonneg (x y) : 0 ≤ d x y
  symm (x y) : d x y = d y x
  self (x) : d x x = 0

abbrev Gap.dist {H : Type} (g : Gap H) (x y : H × ℝ) :=
  √(g.d x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2)

structure World (I : Type) (C : Ac.{0}) [Tensor C] [QLinear C] (H : Type) [Zero H] where
  t : Timer I
  k : Kit C
  g : Gap H
  b : Deck I C H
  law : b.Law t k
  wire : b.WireLaw t k g.d

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable (w : World I C H)

abbrev World.Valid (A : Rack I C H) := A.Valid w.t w.k
abbrev World.mass (A : Rack I C H) := A.mass w.t w.k
abbrev World.Safe (A B : Rack I C H) := Directed.Safe w.t w.k A B

structure Link (A B : Rack I C H) where
  iso (i) : IsoA (A.obj i) (B.obj i)
  safe : w.Safe A B (fun i => (iso i).hom)
  safe_inv : w.Safe B A (fun i => (iso i).inv)
  clean : w.b.isometry A B iso

variable {w} {A B D E : Rack I C H}

namespace Link

abbrev map (e : Link w A B) : Arr A.obj B.obj := fun i => (e.iso i).hom

lemma src (e : Link w A B) : w.Valid A := e.safe.src
lemma tgt (e : Link w A B) : w.Valid B := e.safe.tgt
lemma balance (e : Link w A B) : A.energy = B.energy := e.safe.balance
lemma zero (e : Link w A B) : w.b.call A B e.map 0 = 0 := e.clean.1

abbrev symm (e : Link w A B) : Link w B A :=
  ⟨fun i => (e.iso i).symm, e.safe_inv, e.safe, e.clean.symm⟩

/-- Passing ambient validities and using integral isos. -/
def make (ha : w.Valid A) (hb : w.Valid B) (e : A.energy = B.energy)
    (f : ∀ i, IsoA (A.obj i) (B.obj i))
    (free : ∀ i, w.k.Free (f i).hom ∧ w.k.Free (f i).inv)
    (h : w.b.isometry A B f) :
    Link w A B :=
  ⟨f, ⟨ha,hb,e, .of_free (.of_forall fun i => (free i).1)⟩,
    ⟨hb,ha,e.symm, .of_free (.of_forall fun i => (free i).2)⟩, h⟩

def refl (ha : w.Valid A) : Link w A A where
  iso _ := .refl _
  safe := safe_id ha
  safe_inv := safe_id ha
  clean :=
    let h : w.b.clean A A (fun i => aid (A.obj i)) := by
      simp only [Deck.clean, w.law.id ha, neg_zero, le_refl, sup_of_le_left, mul_zero]
    ⟨h,h⟩

def assoc (ha : w.Valid A) (hb : w.Valid B) (hd : w.Valid D) :
    Link w ((A.pair B).pair D) (A.pair (B.pair D)) :=
  make ((ha.pair hb).pair hd) (ha.pair (hb.pair hd))
    (add_assoc A.energy B.energy D.energy) _ (fun _ => w.k.free_assoc ..) (w.law.assoc ha hb hd)

def braid (ha : w.Valid A) (hb : w.Valid B) :
    Link w (A.pair B) (B.pair A) :=
  make (ha.pair hb) (hb.pair ha)
    (add_comm A.energy B.energy) _ (fun _ => w.k.free_braid ..) (w.law.braid ha hb)

def lunit (ha : w.Valid A) :
    Link w (.pair .one A) A :=
  make ((Rack.valid_one ..).pair ha) ha
    (zero_add A.energy) _ (fun _ => w.k.free_lunit ..) (w.law.lunit ha)

def runit (ha : w.Valid A) :
    Link w (A.pair .one) A :=
  make (ha.pair (Rack.valid_one ..)) ha
    (add_zero A.energy) _ (fun _ => w.k.free_runit ..) (w.law.runit ha)

lemma call_pre_le (e : Link w A B) {f} (hf : w.Safe B D f) (x) :
    w.b.call A D (fun i => e.map i ≫ₐ f i) x ≤ w.b.call B D f x := by
  simpa only [e.zero, zero_add] using w.law.seq (f := e.map) e.safe hf 0 x

lemma call_post_le (e : Link w A B) {f} (hf : w.Safe D A f) (x) :
    w.b.call D B (fun i => f i ≫ₐ e.map i) x ≤ w.b.call D A f x := by
  simpa only [e.zero, add_zero] using w.law.seq (g := e.map) hf e.safe x 0

lemma call_pre (e : Link w A B) {f} (hf : w.Safe B D f) :
    w.b.call A D (fun i => e.map i ≫ₐ f i) = w.b.call B D f := by
  funext x
  refine le_antisymm (e.call_pre_le hf x) ?_
  have he : (fun i => e.symm.map i ≫ₐ e.map i ≫ₐ f i) = f := by
    funext i
    rw [← Mor.seq_assoc, show e.symm.map i ≫ₐ e.map i = aid _ from (e.iso i).inv_hom, Mor.aid_seq]
  exact (congrArg (fun h => w.b.call B D h x) he.symm).le.trans
    (e.symm.call_pre_le (e.safe.seq hf) x)

lemma call_post (e : Link w A B) {f} (hf : w.Safe D A f) :
    w.b.call D B (fun i => f i ≫ₐ e.map i) = w.b.call D A f := by
  funext x
  refine le_antisymm (e.call_post_le hf x) ?_
  have he : (fun i => (f i ≫ₐ e.map i) ≫ₐ e.symm.map i) = f := by
    funext i
    rw [Mor.seq_assoc, show e.map i ≫ₐ e.symm.map i = aid _ from (e.iso i).hom_inv, Mor.seq_aid]
  exact (congrArg (fun h => w.b.call D A h x) he.symm).le.trans
    (e.symm.call_post_le (hf.seq e.safe) x)

lemma call_eq (e : Link w A D) (e' : Link w B E)
    {f g} (hf : w.Safe A B f) (hg : w.Safe D E g)
    (comm : ∀ᶠ i in w.t.fl, f i ≫ₐ e'.map i = e.map i ≫ₐ g i) :
    w.b.call A B f = w.b.call D E g := by
  rw [← e.call_pre hg, ← e'.call_post hf]
  exact w.law.cong (hf.seq e'.safe) (e.safe.seq hg) comm

def trans (e : Link w A B) (e' : Link w B D) : Link w A D where
  iso i := (e.iso i).trans (e'.iso i)
  safe := e.safe.seq e'.safe
  safe_inv := e'.safe_inv.seq e.safe_inv
  clean := ⟨(congrFun (e.call_pre e'.safe) 0).trans e'.zero,
    (congrFun (e'.symm.call_pre e.safe_inv) 0).trans e.symm.zero⟩

end Link

namespace World

lemma spectator_left (w : World I C H) {f} (hd : w.Valid D) (hf : w.Safe A B f) (x) :
    w.b.call (D.pair A) (D.pair B) (fun i => D.obj i ◁ₐ f i) x =
      w.mass D * w.b.call A B f x := by
  refine Eq.trans ?_ (w.law.spectator hf hd x)
  exact congrFun (Link.call_eq (.braid hd hf.src) (.braid hd hf.tgt)
    ((safe_id hd).tensor hf) (hf.tensor (safe_id hd))
    (.of_forall fun i => tBraid_nat _ _)) x

lemma call_tensor_le (w : World I C H) {f g} (hf : w.Safe A B f) (hg : w.Safe D E g) (x y) :
    w.b.call (A.pair D) (B.pair E) (fun i => f i ⊗ₐ g i) (x+y) ≤
      w.mass D * w.b.call A B f x + w.mass B * w.b.call D E g y := by
  have he : (fun i => f i ⊗ₐ g i) =
      fun i => f i ▷ₐ D.obj i ≫ₐ B.obj i ◁ₐ g i := by
    funext i
    rw [← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  unfold mass
  rw [he, ← w.law.spectator hf hg.src, ← w.spectator_left hf.tgt hg]
  exact w.law.seq (hf.tensor (safe_id hg.src)) ((safe_id hf.tgt).tensor hg) x y

lemma clean_tensor (w : World I C H) {f g} (hf : w.Safe A B f) (hg : w.Safe D E g)
    (h : w.b.clean A B f) (k : w.b.clean D E g) :
    w.b.clean (A.pair D) (B.pair E) (fun i => f i ⊗ₐ g i) := by
  unfold Deck.clean at *
  refine le_antisymm ?_ (w.law.nonneg (hf.tensor hg) _)
  simpa only [h,k,mul_zero,add_zero] using w.call_tensor_le hf hg 0 0

end World

def Link.tensor (e : Link w A B) (e' : Link w D E) : Link w (A.pair D) (B.pair E) where
  iso i := (e.iso i).tensor (e'.iso i)
  safe := e.safe.tensor e'.safe
  safe_inv := e.safe_inv.tensor e'.safe_inv
  clean := ⟨w.clean_tensor e.safe e'.safe e.clean.1 e'.clean.1,
    w.clean_tensor e.safe_inv e'.safe_inv e.clean.2 e'.clean.2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
