module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Spark
import OAI.NumberTheory.Langlands.FiniteArrowSums
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.CategoryTheory.Langlands.TensorBiadditivity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Shut.Little

/-!
# Dueling circuit identities

A session can close immediately, or splice in channels b,a on the
return and forward legs respectively.

The bin xy splice instead applies one x-step to an opened session,
then a y-step rejoined behind the counter (similarly yx). These identities
are string equalities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open scoped Ac

namespace Duel

variable {C : Ac.{0}} [Tensor C]

structure Session (X Y Z : C) where
  M : C
  start : Mor X (M ⊗ₒ Z)
  finish : Mor (M ⊗ₒ Z) Y

variable {X Y Z a a' a'' b b' b'' : C}

abbrev Session.closed (s : Session X Y Z) : Mor X Y :=
  s.start ≫ₐ s.finish

abbrev Session.opened (s : Session X Y Z) : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z) :=
  Directed.opened s.start s.finish

def touch (f : Mor (X ⊗ₒ Z) (Y ⊗ₒ Z)) (e : Mor a (a' ⊗ₒ Z)) (t : Mor (b ⊗ₒ Z) b') :
    Mor (X ⊗ₒ a ⊗ₒ b) (Y ⊗ₒ a' ⊗ₒ b') :=
  X ◁ₐ ((e ≫ₐ (tBraid ..).hom) ▷ₐ b ≫ₐ (tAssoc ..).hom) ≫ₐ
    (tAssoc ..).inv ≫ₐ f ▷ₐ _ ≫ₐ (tAssoc ..).hom ≫ₐ
    Y ◁ₐ ((tBraid ..).hom ≫ₐ (tAssoc ..).hom ≫ₐ a' ◁ₐ t)

namespace Session

variable (s : Session X Y Z)

/-- Half of a splice: b-channel and shuffles in preparation for a. -/
def half (a : C) (g : Channel Z b b') :
    Mor (X ⊗ₒ a ⊗ₒ b) ((s.M ⊗ₒ a ⊗ₒ Z) ⊗ₒ b') :=
  s.start ▷ₐ _ ≫ₐ (tInterchange ..).hom ≫ₐ
    _ ◁ₐ ((tBraid ..).hom ≫ₐ g ≫ₐ (tBraid ..).hom) ≫ₐ
    (tAssoc ..).inv ≫ₐ (tAssoc ..).hom ▷ₐ _

def endHalf (a b : C) : Mor ((s.M ⊗ₒ a ⊗ₒ Z) ⊗ₒ b) (Y ⊗ₒ a ⊗ₒ b) :=
  (tAssoc ..).inv ▷ₐ _ ≫ₐ (tAssoc ..).hom ≫ₐ
    (tInterchange ..).hom ≫ₐ s.finish ▷ₐ _

def splice (f : Channel Z a a') (g : Channel Z b b') :
    Mor (X ⊗ₒ a ⊗ₒ b) (Y ⊗ₒ a' ⊗ₒ b') :=
  s.half a g ≫ₐ (s.M ◁ₐ f) ▷ₐ b' ≫ₐ s.endHalf a' b'

lemma splice_wire (f : Mor a a') (g : Mor b b') :
    s.splice (f ▷ₐ Z) (g ▷ₐ Z) = s.closed ⊗ₐ f ⊗ₐ g := by
  dsimp only [splice,half,endHalf,tInterchange,closed]
  strings

lemma splice_xy (xe : Mor a (a' ⊗ₒ Z)) (xt : Mor (b ⊗ₒ Z) b')
    (yt : Mor (a' ⊗ₒ Z) a'') (ye : Mor b' (b'' ⊗ₒ Z)) :
    s.splice (across xe yt) (xt ≫ₐ ye) =
      touch s.opened xe xt ≫ₐ Y ◁ₐ rejoin yt ye := by
  dsimp only [splice,half,endHalf,tInterchange,touch,rejoin,across,opened,Directed.opened]
  strings

lemma splice_yx (yt : Mor (a ⊗ₒ Z) a') (ye : Mor b (b' ⊗ₒ Z))
    (xe : Mor a' (a'' ⊗ₒ Z)) (xt : Mor (b' ⊗ₒ Z) b'') :
    s.splice (yt ≫ₐ xe) (across ye xt) =
      X ◁ₐ rejoin yt ye ≫ₐ touch s.opened xe xt := by
  dsimp only [splice,half,endHalf,tInterchange,touch,rejoin,across,opened,Directed.opened]
  strings

lemma splice_through {k : Kit C} (f : Channel Z a a') (g : Channel Z b b') {m r}
    (hf : Through k f r) (hm : k.rank s.M ≤ m) :
    Through k (s.splice f g) ((m*r)*k.rank b') := by
  have h := ((through_src k (aid _)).mono hm).tensor hf
  exact ((h.tensor (through_src k (aid b'))).post _).pre _

end Session

variable {I : Type}

/-- A family of sessions. We will assume an exponential bound
on memory and on the number of sessions. -/
def Beam (L : Label I) (A B W : I → C) :=
  ∀ i, L i → Session (A i) (B i) (W i)

namespace Beam

open CategoryTheory.Langlands

variable {L S : Label I} {A B W : I → C} {U V : Duo I C} (m : Beam L A B W)

def closed : Arr A B :=
  fun i => ∑ᶠ l, (m i l).closed

abbrev plus (A : I → C) (U : Duo I C) (i : I) : C := A i ⊗ₒ U.obj i

def flare (x : XStep S W W U V) : Arr (plus A U) (plus B V) :=
  fun i => ∑ᶠ s, ∑ᶠ l, touch (m i l).opened (x.emit i s) (x.take i s)

def slice (i : I) (f : Channel (W i) a a') (g : Channel (W i) b b') :=
  ∑ᶠ l, (m i l).splice f g

def branch (d : Bin S W W U V) : Arr (plus A U) (plus B V) :=
  fun i => ∑ᶠ s, ∑ᶠ l, m.slice i (d.chanA i s l) (d.chanB i s l)

def rest (p : Plan W W) : Arr (plus A p.src) (plus B p.tgt) :=
  fun i => m.slice i (p.err i) (p.qb i ▷ₐ _)

lemma identity (p : Plan W W) (i) (h : p.Identity i) :
    m.closed i ⊗ₐ p.qa i ⊗ₐ p.qb i = (∑ᶠ b, m.branch (p.bin b) i) + m.rest p i := by
  have e : m.slice i (p.qa i ▷ₐ _) (p.qb i ▷ₐ _) = m.closed i ⊗ₐ p.qa i ⊗ₐ p.qb i := by
    simp only [slice,closed,Session.splice_wire,finsum_tMap]
  rw [← e]
  apply h (m.slice i)
  · intro f g k
    simp only [slice,Session.splice,tMap_add,add_tMap,Mor.add_seq,Mor.seq_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
  · intro f g k
    simp only [slice,Session.splice,Session.half,tMap_add,Mor.add_seq,Mor.seq_add]
    exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

variable {D : Duo I C}

lemma branch_xy (x : XStep S W W U D) (y : YStep S W W D V) :
    m.branch (.xy D x y) = fun i => m.flare x i ≫ₐ B i ◁ₐ y.turn i := by
  funext i
  unfold flare branch
  rw [Mor.finsum_seq]
  refine finsum_congr fun s => ?_
  unfold YStep.turn
  rw [tMap_finsum, Mor.seq_finsum]
  refine finsum_congr fun l => ?_
  rw [Mor.finsum_seq]
  exact finsum_congr fun _ => Session.splice_xy ..

lemma branch_yx (x : XStep S W W D V) (y : YStep S W W U D) :
    m.branch (.yx D x y) = fun i => A i ◁ₐ y.turn i ≫ₐ m.flare x i := by
  funext i
  unfold flare branch
  rw [Mor.seq_finsum]
  refine finsum_congr fun s => ?_
  unfold YStep.turn
  rw [tMap_finsum,Mor.finsum_seq]
  refine finsum_congr fun l => ?_
  rw [Mor.seq_finsum]
  exact finsum_congr fun _ => Session.splice_yx ..

end Beam

end Duel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

/-!
# Single-loop separation

A positive priced witness using a closed loop may be separated:

* Expand by the two-junction plan. Boundary connectors are
  themselves visible at price zero. Each bin now separates the
  x-step from a clean vertical turn on the y-step.
* One bin must still see a positive priced witness through its
  x-step. Otherwise summing finitely many bins gives a zero for
  the boundary priced witness too. The (exponentially low rank)
  error term in this inference does not matter, by the rank cut
  lemma and a bound on total memory.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open scoped NNReal

namespace Duel.Beam

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {L : Label I} {W : I → C}

omit [QLinear C] in
/-- Memory ranks bounded by an exponential on top of the reference energy. -/
def Tight (t : Timer I) (k : Kit C) (e : I → ℝ)
    {A B : I → C} (m : Beam L A B W) :=
  ∃ (f : I → ℝ) (r : ℝ), ExpBound t f e r ∧
    ∀ᶠ i in t.fl, ∀ l, k.rank (m i l).M ≤ f i

variable (w : World I C H) (A B : Rack I C H) (m : Beam L A.obj B.obj W)
variable (c : ℝ≥0)

/-- Invisibility through any small x-step. -/
def Dim (ε z : ℝ) :=
  ∀ {S : Label I}, Small w.t S ε →
    ∀ {U V : Duo I C} {r : ℝ} {x : XStep S W W U V}, x.Valid w.t w.k r →
      Shut w (A.pair (U.rack c)) (B.pair (V.rack c)) (m.flare x) z

variable {w A B m c} {ε z : ℝ}

private lemma branch_shut
    (h : Dim w A B m c ε z) (a : w.Valid A) (b : w.Valid B)
    {S} (s : Small w.t S ε) {U V : Duo I C} {d : Bin S W W U V}
    (v : d.Valid w.t w.k) :
    Shut w (A.pair (U.rack c)) (B.pair (V.rack c)) (m.branch d) z := by
  cases d with
  | xy M x y =>
    obtain ⟨_,vx,vy⟩ := v
    rw [branch_xy]
    simpa only [add_zero] using Shut.seq (h s vx) (Shut.wl (vy.shut c) b)
  | yx M x y =>
    obtain ⟨_,vx,vy⟩ := v
    rw [branch_yx]
    simpa only [zero_add] using Shut.seq (Shut.wl (vy.shut c) a) (h s vx)

lemma not_dim (plans : HasDuels w.t w.k w.b.obs)
    (p : PortBounds w.t w.k W) (s : Modest w.t L)
    (tight : m.Tight w.t w.k A.energy)
    (h : Spark w A B m.closed z)
    (c : ℝ≥0) (pos : 0 < ε) :
    ¬ Dim w A B m c ε z := by
  intro dim
  obtain ⟨a,small⟩ := s
  obtain ⟨f,r,bound,mem⟩ := tight
  obtain ⟨T,top⟩ := exists_gt (max 0 (a+r))
  obtain ⟨tp,tr⟩ := max_lt_iff.mp top
  obtain ⟨q,v⟩ := plans p p pos tp
  have spark := v.spark h c
  apply spark.not_shut
  have qa := Size.expBound v.qa.src.sized
  have qb := Size.expBound v.qb.tgt.sized
  rw [← v.qb.balance] at qb
  have cut := small.bound.mul ((bound.mul (qa.mul (exp_linear w.t (-T)))).mul qb)
  rw [zero_add, add_zero, add_assoc A.energy] at cut
  exact Shut.of_sum_error spark.safe (v.identity.mono (m.identity q))
    (fun j => branch_shut dim h.safe.src h.safe.tgt v.slack (v.valid j)) (by
      filter_upwards [mem,v.through] with i mi vi
      exact Through.finsum fun l => (m i l).splice_through _ _ vi (mi l))
    cut (by linarith)

end Duel.Beam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
