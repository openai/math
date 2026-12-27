module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pins
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Across
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope

/-!
# Refinable motions

We study operations on refined scalar systems across matching
twists. The matching predicate need not be given globally by
inequalities; it suffices to have stability under matched increments
by **ordinary** twists. A positive slope interval inside (0,1]
governs those increments. Refinement asks for splitting into a
finite sum of partial motions on thinner and thinner slope intervals.
A single actual slope need not be specified, even on the summands
or locally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2
open Common.Hodge MeasureTheory Filter
open scoped Topology NNReal Cut

open P4 Log

variable {p : Nat.Primes} {I : Type}

abbrev OrdTw (I : Type) := Twist I Pole Seam
abbrev RefTw (p : Nat.Primes) (I : Type) := Twist I (RefinedPole p) Seam
abbrev refineTw (p : Nat.Primes) : OrdTw I →+o RefTw p I := ordTw _
abbrev MatchRel (p : Nat.Primes) (I : Type) := RefTw p I → RefTw p I → Prop

/-- Stability under matched increments. -/
structure Shape (J : Slope) (r : MatchRel p I) : Prop where
  hi : J.hi ≤ 1
  inc {a b} : r a b → ∀ x y : OrdTw I, (∀ t ∈ J, t • x ≤ y) →
    r (a + refineTw p x) (b + refineTw p y)

section Refinement

variable {C C' D E : Type*} [Category* C] [Category* C'] [Category* D] [Category* E]
  [Preadditive D] [Preadditive E]
  {F : C ⥤ D} {X : RefTw p I ⥤ C}
  {F' : C' ⥤ D} {Y : RefTw p I ⥤ C'} {r : MatchRel p I}

/-- A slope band with arbitrarily fine resolutions. -/
structure Refinable (J : Slope) (f : Across F F' X Y r) : Prop where
  shape : Shape J r
  split (ε : ℝ) : 0 < ε →
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Slope) (s : ι → MatchRel p I)
      (inc : ∀ i a b, r a b → s i a b)
      (g : ∀ i, Across F F' X Y (s i)),
      (∀ i, K i ≤ J) ∧ (∀ i, (K i).length ≤ ε) ∧
      (∀ i, Shape (K i) (s i)) ∧ f = ∑ i, (g i).restrict (inc i)

lemma Refinable.one (f : Across F F' X Y r) (h : Shape 1 r) : Refinable 1 f := by
  refine ⟨h, fun ε hε =>
    ⟨Unit, inferInstance, fun _ => 1, fun _ => r, fun _ _ _ => id,
      fun _ => f, fun _ => le_rfl, fun _ => ?_, fun _ => h, ?_⟩⟩
  · simpa using hε.le
  · ext; simp

lemma Refinable.map {J} {f : Across F F' X Y r} (h : Refinable J f)
    (G : D ⥤ E) [G.Additive] : Refinable J (f.map G) := by
  refine ⟨h.shape, fun ε hε => ?_⟩
  obtain ⟨ι,fin,K,s,inc,g,hK,hε,hs,e⟩ := h.split ε hε
  refine ⟨ι,fin,K,s,inc,fun i => (g i).map G,hK,hε,hs,?_⟩
  ext
  rw [e]
  simp only [Across.map_app, Across.sum_app, Across.restrict_app, G.map_sum]

end Refinement

variable {R R' : Realization} [R.World] [R'.World] {z z' : ℝ}

/-- Partial motion on refined scalar systems. -/
abbrev Motion [Finite I] [LinearOrder I] (M : Refinement R z p p) (M' : Refinement R' z' p p)
    (n : ℕ) (B : AxBlock (Refinement.Axis z) I) (B' : AxBlock (Refinement.Axis z') I)
    {D : Type*} [Category* D]
    (F : Obj (RawOver (M.palettePlus n B.s)) ⥤ D)
    (F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ D) (r : MatchRel p I) :=
  Across (Across.charts I F) (Across.charts I F') ((M.fplus n).mat B) ((M'.fplus n).mat B') r

abbrev ray (p : Nat.Primes) (I : Type) := (atlas (RefinedPole p)).rays I Seam

lemma refineTw_bump [Finite I] (p) (c : Chart I) (w : ℝ) :
    refineTw p (((atlas Pole).rays I Seam).bump c w) =
      (ray p I).bump c w := by
  let := Fintype.ofFinite I
  rw [RayData.bump_eq, RayData.bump_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun b _ => ordTw_unary _ i ((atlas Pole).ray b w)

/-- Window increment, **signed** duration. -/
def winInc (p : Nat.Primes) (i : I) : ℝ →+o OrdTw I :=
  (Twist.unaryHom i).comp (Pole.window p)

lemma winInc_mul (p) (i : I) (x y : ℝ) :
    winInc p i (x*y) = x • winInc p i y := by
  change Twist.unary i (Pole.window p _) = x • Twist.unary i (Pole.window p y)
  rw [← Twist.unary_smul, Pole.window_eq, Pole.window_eq, smul_smul, mul_assoc]

lemma refineTw_winInc (p) (i : I) (d : ℝ≥0) :
    refineTw p (winInc p i d) = (window p i d).val :=
  ordTw_unary _ i (Pole.window p d)

lemma refineTw_sector (S : TopologicalSpace.Clopens (PhasePlace p)) (i : I) (d) :
    refineTw p (wsector S i d).val = (wsector S i d).val :=
  ordTw_unary _ i _

namespace Shape

variable {J} {r : MatchRel p I} (h : Shape J r) {a b : RefTw p I}
include h

lemma le_one {t} (ht : t ∈ J) : t ≤ 1 :=
  ht.2.trans h.hi

lemma add_self (hab : r a b) {x : OrdTw I} (hx : 0 ≤ x) :
    r (a + refineTw p x) (b + refineTw p x) :=
  h.inc hab _ _ fun _ ht => smul_le_of_le_one_left hx (h.le_one ht)

lemma bump [Finite I] (hab : r a b) (c) (w : Cut ℝ) :
    r (a + (ray p I).bump c w) (b + (ray p I).bump c w) := by
  rw [← refineTw_bump]
  exact h.add_self hab (map_nonneg _ w.2)

lemma add_sector (hab : r a b) (S : TopologicalSpace.Clopens (PhasePlace p)) (i) (d) :
    r (a + (wsector S i d).val) (b + (wsector S i d).val) := by
  rw [← refineTw_sector]
  exact h.add_self hab (wsector S i d).2

lemma win_add_sub (hab : r a b) (i : I) (u v u' v' : ℝ≥0)
    (le : ∀ t ∈ J, t * (u - v : ℝ) ≤ (u' - v' : ℝ)) :
    r (a + (window p i u).val - (window p i v).val)
      (b + (window p i u').val - (window p i v').val) := by
  rw [add_sub_assoc, add_sub_assoc b]
  simp only [← refineTw_winInc, ← map_sub]
  apply h.inc hab
  intro t ht
  rw [← winInc_mul]
  exact (winInc ..).monotone' (le t ht)

lemma win_add_self (hab : r a b) (i) (u) :
    r (a + (window p i u).val) (b + (window p i u).val) :=
  h.add_sector hab ⊤ i u

lemma win_sub (hab : r a b) (i) (u v : ℝ≥0) (le : (v : ℝ) ≤ J.lo * u) :
    r (a - (window p i u).val) (b - (window p i v).val) := by
  simpa using h.win_add_sub hab i 0 u 0 v fun t ht => by
    simpa using le.trans (mul_le_mul_of_nonneg_right ht.1 u.2)

lemma pair_sub (hab : r a b) (i j) (E E' : Seam) (le : ∀ t ∈ J, E' ≤ t • E) :
    r (a - .pair i j E) (b - .pair i j E') := by
  rw [sub_eq_add_neg, sub_eq_add_neg,
    ← ordTw_pair (RefinedPole p) i j E, ← ordTw_pair (RefinedPole p) i j E',
    ← map_neg, ← map_neg]
  apply h.inc hab
  intro t ht
  rw [smul_neg, neg_le_neg_iff, ← Twist.pair_smul]
  exact (Twist.pairHom i j).monotone' (le t ht)

lemma corners (ps qs) : Shape J (Corners r ps qs) :=
  ⟨h.hi, fun c x y le => c.add (fun _ _ hab => h.inc hab x y le)⟩

lemma win_corner (hab : r a b) (i) (u v : ℝ≥0) (le : (v : ℝ) ≤ J.lo * u) :
    Corners r [window p i u] [window p i v] a b :=
  .single hab (h.win_sub hab i u v le)

end Shape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Two
