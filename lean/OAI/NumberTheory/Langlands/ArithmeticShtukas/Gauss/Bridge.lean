module

public import OAI.NumberTheory.Langlands.EN.Splice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cloud
public import OAI.NumberTheory.Langlands.EN.PullSplit
public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Available pools of states

A closed convex locus in the ultralimit geometry, stable under tensors
and relabelings. Split extraction is possible exactly on a dyadic tower.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open EN Lab

variable {K : LabelKit} {I : Type*}

structure Pool (G : Geo K) (U : Ultrafilter I) where
  has {A} : (I → State G A) → Prop
  shaded (A) : Shaded U (has (A:=A))
  steady {A} (x : State G A) : has (fun _ => x)
  rewire {A B} (e : Gate A B) {x} : has x → has (fun i => push e (x i))
  both {A B} (x : I → State G A) (y : I → State G B) :
    has (fun i => x i ⊗ₑ y i) ↔ has x ∧ has y

variable {G : Geo K} {U : Ultrafilter I} {A B : Lab K}

namespace Pool

variable (P : Pool G U)

lemma shade {x : I → State G A}
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, P.has y ∧ ∀ᶠ i in U, dist (x i) (y i) ≤ ε) :
    P.has x := (P.shaded A).shade h

lemma gate (e : Gate A B) (x : I → State G A) :
    P.has (fun i => push e (x i)) ↔ P.has x :=
  ⟨fun h => by simpa using P.rewire e.symm h, P.rewire _⟩

def pull {K' : LabelKit} (F : KitFun K' K) : Pool (G.pull F) U where
  has x := P.has (fun i => repeated (x i))
  shaded A := P.shaded (F A)
  steady _ := P.steady _
  rewire _ _ h := P.rewire _ h
  both _ _ := (P.gate _ _).trans (P.both _ _)

lemma pull_has₂ {K' : LabelKit} (F : KitFun K' K) {A B : Lab K'}
    (x : I → State (G.pull F) (A.prod B)) :
    (P.pull F).has x ↔ P.has (fun i => repeated₂ (x i)) :=
  (P.gate _ _).symm

variable {P} {x : I → State G A}

lemma has.light (hx : P.has x) : Light U x := (P.shaded _).light hx

lemma has.push (hx : P.has x) (e : Gate A B) : P.has (fun i => push e (x i)) :=
  P.rewire _ hx

lemma has.tens (hx : P.has x) {y : I → State G B} (hy : P.has y) :
    P.has (fun i => x i ⊗ₑ y i) := (P.both ..).mpr ⟨hx,hy⟩

lemma has.interp (hx : P.has x) {y} (hy : P.has y) (t : ℝ) :
    P.has (fun i => interp (x i) (y i) t) := (P.shaded _).interp hx hy _

lemma has.factors {z : I → State G (A.prod B)}
    (hz : P.has (fun i => splitProj (z i))) :
    P.has (fun i => (split (z i)).1) ∧ P.has (fun i => (split (z i)).2) :=
  (P.both _ _).mp hz

end Pool

def SwapAid (G : Geo K) : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)), dist (splitProj x) x ≤
    2 * dist (push (swapFirst A B) (x ⊗ₑ x)) (x ⊗ₑ x)

private lemma swapProj (x : State G (A.prod B)) :
    push (swapFirst A B) (splitProj x ⊗ₑ splitProj x) = splitProj x ⊗ₑ splitProj x := by
  have e : (swapFirst A B).trans (.shuffle ..) =
      (Gate.shuffle ..).trans ((Gate.swap ..).prod (.refl _)) := by ext; all_goals rfl
  apply push_injective (.shuffle A B A B)
  unfold splitProj
  rw [← push_trans, e, push_trans, push_shuffle, push_prod, push_swap, push_refl]

private lemma d_le (sw : SwapAid G) (x a : State G (A.prod B)) :
    dist (splitProj x) x ≤ dist a x +
      2 * dist (a ⊗ₑ a) (push (swapFirst A B) (a ⊗ₑ a)) := by
  rw [dist_comm (a ⊗ₑ a), dist_comm _ x]
  apply le_trans (splitProj_min x (split a).1 (split a).2)
  exact (dist_triangle x a (splitProj a)).trans
    (add_le_add (dist_comm ..).le ((dist_comm ..).le.trans (sw a)))

lemma Pool.splitTower (P : Pool G U) (sw : SwapAid G)
    {a b : ℕ → Lab K} (x : ∀ n, I → State G ((a n).prod (b n))) (hx : ∀ n, P.has (x n))
    (e : ∀ n, let L := (a (n+1)).prod (b (n+1)); Gate (L.prod L) ((a n).prod (b n)))
    (x2 : ∀ n i, push (e n) (x (n+1) i ⊗ₑ x (n+1) i) = x n i)
    (y2 : ∀ n i, push (e n) (splitProj (x (n+1) i) ⊗ₑ splitProj (x (n+1) i)) =
      splitProj (x n i)) :
    P.has (fun i => splitProj (x 0 i)) := by
  apply dyadic_shade x (fun n i => splitProj (x n i)) (fun n => P.shaded _) hx
    (fun n => (hx n).light.map (lipschitz_splitProj G _ _))
    (fun n z => push (e n) (z ⊗ₑ z))
    (fun n z => push (e n) (push (swapFirst ..) (z ⊗ₑ z)))
    (fun _ _ hz => (hz.tens hz).push _)
    (fun _ _ hz => ((hz.tens hz).push _).push _)
    _ _ x2 y2 (by intro n i; rw [swapProj, y2])
  · intro n i z; rw [dist_push]; exact d_le sw _ _
  · intro n z w; rw [dist_push, dist_tens_sq, two_mul]
  · intro n z w; rw [dist_push, dist_push, dist_tens_sq, two_mul]

lemma Pool.splitSplice (P : Pool G U) (sw : SwapAid G)
    {L : LabelKit} (F : ℕ → KitFun L K) {a b : Lab L}
    (s : ∀ n, Splice (G.pull (F (n+1))) (G.pull (F (n+1))) (G.pull (F n)))
    (e : ∀ n (A : Lab L), Gate (((F (n+1)) A).prod ((F (n+1)) A)) ((F n) A))
    (coh : ∀ n {A : Lab L} (z : State (G.pull (F (n+1))) A),
      repeated ((s n).join z z) = push (e n A) (repeated z ⊗ₑ repeated z))
    (x : ∀ n, I → State (G.pull (F n)) (a.prod b))
    (hx : ∀ n, (P.pull (F n)).has (x n))
    (x2 : ∀ n i, (s n).join (x (n+1) i) (x (n+1) i) = x n i) :
    (P.pull (F 0)).has (fun i => splitProj (x 0 i)) := by
  rw [P.pull_has₂]; simp_rw [repeated₂_splitProj]
  let m n := (F n).mul a b
  let g n := (((m (n+1)).prod (m (n+1))).trans (e n _)).trans (m n).symm
  have d n (z : State (G.pull (F (n+1))) (a.prod b)) :
      push (g n) (repeated₂ z ⊗ₑ repeated₂ z) = repeated₂ ((s n).join z z) := by
    unfold repeated₂ g m
    rw [coh, push_trans, push_trans, push_prod, push_push_symm]
  apply P.splitTower sw (fun n i => repeated₂ (x n i))
    (fun n => (P.pull_has₂ ..).mp (hx n)) g
  · intro n i; rw [d, x2]
  · intro n i
    rw [← x2 n i, ← repeated₂_splitProj, d, ← repeated₂_splitProj]
    unfold splitProj
    rw [Splice.join_tens, Splice.split_join]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

/-!
# Comparing specialization with an actual realization
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter EN Lab

universe v

variable {I J : Type*} {K : LabelKit} {G : Geo K} {A B : Lab K}
    {U : Ultrafilter I} {V : Ultrafilter J} {P : Pool G U}

/-- A comparison through a complete ambient. Left is nonexpanding,
right isometric, constants agree. -/
structure Span (U : Ultrafilter I) (V : Ultrafilter J) (X : Type*) [PseudoMetricSpace X]
    [Zero X] where
  D : Type v
  [metric : MetricSpace D]
  [cat : CAT0 D]
  [complete : CompleteSpace D]
  left : Cloud U X → D
  right : Cloud V X → D
  le (x y) : dist (left x) (left y) ≤ dist x y
  iso : Isometry right
  diag (x : X) : left (puff U (fun _ => x)) = right (puff V (fun _ => x))

attribute [instance] Span.metric Span.cat Span.complete

def Span.gap {X : Type*} [PseudoMetricSpace X] [Zero X] (S : Span U V X)
    (x : I → X) (y : J → X) : ℝ :=
  dist (S.left (puff U x)) (S.right (puff V y))

structure Bridge (P : Pool G U) (V : Ultrafilter J) where
  span (A : Lab K) : Span.{v} U V (State G A)
  rewire {A B : Lab K} (e : Gate A B) {x y} (hx : P.has x) (hy : Light V y) :
    (span B).gap (fun i => push e (x i)) (fun j => push e (y j)) = (span A).gap x y
  tensor {A B : Lab K} {x y z w} (hx : P.has x) (hy : Light V y) (hz : P.has z) (hw : Light V w) :
    (span (A.prod B)).gap (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) ^ 2 =
      (span A).gap x y ^ 2 + (span B).gap z w ^ 2

variable {x : I → State G A} {y : J → State G A}
    {z : I → State G B} {w : J → State G B}

lemma Light.push (hx : Light U x) (e : Gate A B) : Light U (fun i => push e (x i)) := by
  simpa [Light] using hx

lemma light_tens : Light U (fun i => x i ⊗ₑ z i) ↔ Light U x ∧ Light U z := by
  constructor
  · rintro ⟨C,h⟩
    simp_rw [← zero_tens_zero G A B] at h
    exact ⟨⟨C, h.mono (fun i hi => (dist_left_le_dist_tens ..).trans hi)⟩,
      ⟨C, h.mono (fun i hi => (dist_right_le_dist_tens ..).trans hi)⟩⟩
  · rintro ⟨⟨C,h⟩, ⟨D,h'⟩⟩
    refine ⟨C+D,?_⟩
    filter_upwards [h,h'] with i hi hi'
    rw [← zero_tens_zero]
    apply (dist_triangle _ (0 ⊗ₑ z i) _).trans
    rw [dist_tens_tens_right, dist_tens_tens_left]
    exact add_le_add hi hi'

lemma Light.tens (hx : Light U x) (hz : Light U z) : Light U (fun i => x i ⊗ₑ z i) :=
  light_tens.mpr ⟨hx,hz⟩

namespace Bridge

variable (S : Bridge.{v} P V)

def gap (x : I → State G A) (y : J → State G A) : ℝ := (S.span A).gap x y

lemma gap_nonneg (x : I → State G A) (y : J → State G A) : 0 ≤ S.gap x y := dist_nonneg

lemma gap_gate (e : Gate A B) (hx : P.has x) (hy : Light V y) :
    S.gap (fun i => push e (x i)) (fun j => push e (y j)) = S.gap x y := S.rewire e hx hy

lemma gap_tens (hx : P.has x) (hy : Light V y) (hz : P.has z) (hw : Light V w) :
    S.gap (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) ^ 2 =
      S.gap x y ^ 2 + S.gap z w ^ 2 := S.tensor hx hy hz hw

structure Sends (x : I → State G A) (y : J → State G A) : Prop where
  has : P.has x
  light : Light V y
  zero : S.gap x y = 0

lemma steady (a : State G A) : S.Sends (fun _ => a) (fun _ => a) :=
  ⟨P.steady a, light_const a, dist_eq_zero.mpr ((S.span _).diag _)⟩

lemma sends_tens :
    S.Sends (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) ↔ S.Sends x y ∧ S.Sends z w := by
  constructor
  · intro h
    obtain ⟨hx,hz⟩ := (P.both ..).mp h.has
    obtain ⟨hy,hw⟩ := light_tens.mp h.light
    have he := S.gap_tens hx hy hz hw
    rw [h.zero, zero_pow (by decide)] at he
    obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he.symm
    exact ⟨⟨hx,hy,by simpa using a⟩,⟨hz,hw,by simpa using b⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨h.has.tens k.has, h.light.tens k.light, ?_⟩
    simpa [h.zero,k.zero] using S.gap_tens h.has h.light k.has k.light

def pull {L} (F : KitFun L K) : Bridge.{v} (P.pull F) V where
  span A := S.span (F A)
  rewire e _ _ hx hy := S.rewire (F.gate e) hx hy
  tensor hx hy hz hw := by
    rename_i a b x y z w
    change P.has (fun i => repeated (x i)) at hx
    change P.has (fun i => repeated (z i)) at hz
    change Light V (fun j => repeated (y j)) at hy
    change Light V (fun j => repeated (w j)) at hw
    exact (congrArg (· ^ 2) (S.rewire (F.mul a b) (hx.tens hz) (hy.tens hw))).trans
      (S.tensor hx hy hz hw)

lemma pull_sends {L} (F : KitFun L K) {a} (x : I → State (G.pull F) a)
    (y : J → State (G.pull F) a) :
    (S.pull F).Sends x y ↔ S.Sends (fun i => repeated (x i)) (fun j => repeated (y j)) :=
  ⟨fun h => ⟨h.has,h.light,h.zero⟩, fun h => ⟨h.has,h.light,h.zero⟩⟩

variable {S}

lemma Sends.eq (h : S.Sends x y) :
    (S.span A).left (puff U x) = (S.span A).right (puff V y) :=
  dist_eq_zero.mp h.zero

lemma Sends.push (h : S.Sends x y) (e : Gate A B) :
    S.Sends (fun i => push e (x i)) (fun j => push e (y j)) :=
  ⟨h.has.push e, h.light.push e, (S.gap_gate e h.has h.light).trans h.zero⟩

lemma Sends.tens (h : S.Sends x y) (k : S.Sends z w) :
    S.Sends (fun i => x i ⊗ₑ z i) (fun j => y j ⊗ₑ w j) :=
  (S.sends_tens).mpr ⟨h,k⟩

variable (S)

lemma gap_triangle (x x' : I → State G A) (y y' : J → State G A) :
    S.gap x y ≤ dist (puff U x) (puff U x') + S.gap x' y' + dist (puff V y) (puff V y') := by
  rw [dist_comm (puff V y), ← (S.span A).iso.dist_eq]
  refine (dist_triangle _ ((S.span A).right (puff V y')) _).trans (add_le_add ?_ le_rfl)
  exact (dist_triangle _ ((S.span A).left (puff U x')) _).trans
    (add_le_add ((S.span A).le ..) le_rfl)

lemma gap_near {x' : I → State G A} {y' : J → State G A}
    (hx' : Light U x') (hy' : Light V y') {a b : ℝ}
    (hx : ∀ᶠ i in U, dist (x i) (x' i) ≤ a)
    (hy : ∀ᶠ j in V, dist (y j) (y' j) ≤ b) :
    S.gap x y ≤ a + S.gap x' y' + b :=
  (S.gap_triangle ..).trans (add_le_add
    (add_le_add (le_of_tendsto ((hx'.near _ hx).dist hx') hx) le_rfl)
    (le_of_tendsto ((hy'.near _ hy).dist hy') hy))

lemma sends_near (h : ∀ ε : ℝ, 0 < ε → ∃ x' y', S.Sends x' y' ∧
      (∀ᶠ i in U, dist (x i) (x' i) ≤ ε) ∧ (∀ᶠ j in V, dist (y j) (y' j) ≤ ε)) :
    S.Sends x y := by
  constructor
  · apply P.shade
    intro ε hε
    obtain ⟨_,_,k,hx,_⟩ := h ε hε
    exact ⟨_,k.has,hx⟩
  · obtain ⟨_,_,k,_,hy⟩ := h 1 one_pos
    exact k.light.near _ hy
  · refine le_antisymm (le_of_forall_pos_lt_add ?_) (S.gap_nonneg ..)
    intro ε hε
    obtain ⟨_,_,k,hx,hy⟩ := h (ε/3) (by positivity)
    refine (S.gap_near k.has.light k.light hx hy).trans_lt ?_
    rw [k.zero]; linarith

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

end

/-! Construct a `Pool`: criterion (erasing a factor). -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open _root_.Filter EN Lab

variable {K : LabelKit} {I : Type*}

/-- For a closed convex locus, to descend availability from tensors, it
suffices to test when one factor is near zero (along varying spectators).
-/
structure Seed (G : Geo K) (U : Ultrafilter I) where
  has {A} : (I → State G A) → Prop
  shaded (A) : Shaded U (has (A:=A))
  steady {A} (x : State G A) : has (fun _ => x)
  rewire {A B} (e : Gate A B) {x} : has x → has (fun i => push e (x i))
  tensor {A B} {x : I → State G A} {y : I → State G B} :
    has x → has y → has (fun i => x i ⊗ₑ y i)
  erasable {A} {x : I → State G A} (hx : Light U x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (B : Lab K) (y : I → State G B),
      has (fun i => x i ⊗ₑ y i) ∧ ∀ᶠ i in U, dist (y i) 0 ≤ ε) : has x

variable {G : Geo K} {U : Ultrafilter I} {A B : Lab K}

namespace Seed

private noncomputable def stale (y : State G B) : State G (B.prod B) :=
  interp (y ⊗ₑ 0) (0 ⊗ₑ y) (1/2)

private lemma half (y : State G B) : dist (stale y) 0 ^ 2 ≤ dist y 0 ^ 2 * (1/2) := by
  unfold stale
  refine (dist_interp_sq_le _ _ _ (by norm_num) (by norm_num)).trans ?_
  rw [dist_tens_zero_sq, dist_tens_zero_sq, dist_tens_sq, dist_self, dist_comm 0 y]
  exact le_of_eq (by ring)

variable (s : Seed G U) {x : I → State G A} {y : I → State G B}

private lemma step (h : s.has (fun i => x i ⊗ₑ y i)) :
    s.has (fun i => x i ⊗ₑ stale (y i)) := by
  have h1 : s.has (fun i => x i ⊗ₑ y i ⊗ₑ (0 : State G B)) := by
    simpa only [push_assoc] using s.rewire (.assoc ..) (s.tensor h (s.steady _))
  have h2 : s.has (fun i => x i ⊗ₑ (0 : State G B) ⊗ₑ y i) := by
    simpa only [push_prod, push_swap, push_refl] using
      s.rewire ((Gate.refl A).prod (.swap ..)) h1
  simpa only [interp_tens, interp_self, stale] using (s.shaded _).interp h1 h2 (1/2)

lemma erase (h : s.has (fun i => x i ⊗ₑ y i)) : s.has x := by
  obtain ⟨hx,C,hC⟩ := light_tens.mp ((s.shaded _).light h)
  have aux (n : ℕ) : ∃ (D : Lab K) (y' : I → State G D), s.has (fun i => x i ⊗ₑ y' i) ∧
      ∀ᶠ i in U, dist (y' i) 0 ^ 2 ≤ C^2 * (1/2)^n := by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ⟨_,_,h,hC.mono fun i hi => pow_le_pow_left₀ dist_nonneg hi 2⟩
    | succ n ih =>
      obtain ⟨_,_,hy,hb⟩ := ih
      refine ⟨_,_,s.step hy, hb.mono fun i hi => (half _).trans ?_⟩
      rw [pow_succ _ n, ← mul_assoc]
      gcongr
  apply s.erasable hx
  intro ε hε
  have lim : Tendsto (fun n : ℕ => C^2 * (1/2)^n) atTop (nhds 0) :=
    mul_zero (C^2) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  obtain ⟨n, hn⟩ := (lim.eventually (ge_mem_nhds (sq_pos_of_pos hε))).exists
  obtain ⟨_,_,hy,hb⟩ := aux n
  exact ⟨_,_,hy,hb.mono fun i hi => le_of_sq_le_sq (hi.trans hn) hε.le⟩

lemma erase_right (h : s.has (fun i => x i ⊗ₑ y i)) : s.has y :=
  s.erase (y:=x) (by simpa only [push_swap] using s.rewire (.swap ..) h)

def pool : Pool G U where
  has := s.has
  shaded := s.shaded
  steady := s.steady
  rewire := s.rewire
  both _ _ := ⟨fun h => ⟨s.erase h, s.erase_right h⟩,
    fun h => s.tensor h.1 h.2⟩

end Seed
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
