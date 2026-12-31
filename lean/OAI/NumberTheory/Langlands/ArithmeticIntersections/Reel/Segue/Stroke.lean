module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Axis
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur

/-!
# Replacements from Print
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands

open Literal Panel BL BF Filter BLine Theater
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
variable {A : Row (FB C)}

variable {X Y Z : Block} {M N : Ink X Y (Cp p)} {k b : ℝ}

structure Safe (M : Ink X Y (Cp p)) (k : ℝ) : Prop where
  blue : M.Blue
  bound : M.Bound k

lemma Safe.small (m : Safe M k) : M.pull.Small :=
  ⟨m.blue.pull_fixed, k, m.blue.pull_bound m.bound⟩

lemma Safe.seq {P : Ink Y Z (Cp p)} (m : Safe M k) (n : Safe P b) :
    Safe (M.seq P) (k+b) :=
  ⟨seg_seq_blue m.blue n.blue, m.bound.seq n.bound⟩

variable [Subsingleton (Eval C)] {d : Shelf p (BF C)} (h : d.Ready)
  (x : 0 < X.rank) (y : 0 < Y.rank) (z : 0 < Z.rank)

lemma stroke_bound (m : Safe M k) : Bound (stroke h x y M) k := by
  simpa using h.cost_bound 1 m.small (m.blue.pull_bound m.bound)

lemma stroke_seq {P : Ink Y Z (Cp p)} (m : Safe M k) (n : Safe P b) :
    stroke h x y M ≫ₐ stroke h y z P = stroke h x z (M.seq P) := by
  refine ((h.law 1).seq m.small n.small).symm.trans (congrArg (d 1).map ?_)
  funext l
  ext i j
  apply (algebraMap _ (Cp p)).injective
  rw [(m.seq n).blue.map_pull]
  simp only [Ink.seq, Matrix.mul_apply, map_sum, map_mul, m.blue.map_pull, n.blue.map_pull]

lemma stroke_id : stroke h x x (.id X) = aid _ := by
  refine Eq.trans (congrArg (d 1).map ?_) ((h.law 1).id X)
  funext l
  ext i j
  apply (algebraMap _ (Cp p)).injective
  rw [seg_id_blue.map_pull]
  by_cases e : i = j <;> simp [Ink.id, Matrix.one_apply, e]

lemma stroke_zero : stroke h x y 0 = 0 := by
  refine Eq.trans (congrArg (d 1).map ?_) ((h.law 1).zero X Y)
  funext l
  ext i j
  change Function.invFun (algebraMap _ (Cp p)) 0 = 0
  rw [← map_zero (algebraMap (QpBar p) (Cp p))]
  exact Function.leftInverse_invFun (algebraMap (QpBar p) (Cp p)).injective _

lemma stroke_sub {r : ℝ} (m : Safe M k) (n : Safe N b) (bound : (M-N).Bound r) :
    Bound (stroke h x y M - stroke h x y N) r := by
  have v : (M-N).Blue := by
    filter_upwards [m.blue, n.blue] with E hm hn
    exact fun l i j => E.sub_mem (hm l i j) (hn l i j)
  have e : stroke h x y M - stroke h x y N = stroke h x y (M-N) := by
    refine ((h.law 1).sub m.small n.small).symm.trans (congrArg (d 1).map ?_)
    funext l
    ext i j
    apply (algebraMap _ (Cp p)).injective
    rw [v.map_pull, Pi.sub_apply, Matrix.sub_apply, map_sub, m.blue.map_pull, n.blue.map_pull]
    rfl
  rw [e]
  exact stroke_bound h x y ⟨v, bound⟩

abbrev insertWire (i : ∀ l, X.idx l → Y.idx l) : Wire (slot h x) (slot h y) :=
  d.arrow 1 (.put i)
abbrev selectWire (i : ∀ l, X.idx l → Y.idx l) : Wire (slot h y) (slot h x) :=
  d.arrow 1 (.sel i)

lemma insert_bound (i : ∀ l, X.idx l → Y.idx l) :
    Bound (insertWire h x y i) 0 := by
  simpa using h.cost_bound 1 (Ink.Small.put i) (.put _)
lemma select_bound (i : ∀ l, X.idx l → Y.idx l) :
    Bound (selectWire h x y i) 0 := by
  simpa using h.cost_bound 1 (Ink.Small.sel i) (.sel _)

lemma stroke_insert (m : Safe M k) (i : ∀ l, Z.idx l → X.idx l) (P : Ink Z Y (Cp p))
    (e : ∀ l a b, M l a (i l b) = P l a b) :
    insertWire h z x i ≫ₐ stroke h x y M = stroke h z y P := by
  refine ((h.law 1).seq (.put i) m.small).symm.trans (congrArg (d 1).map ?_)
  funext l
  ext a b
  rw [Ink.put_seq]
  exact congrArg (Function.invFun (algebraMap (QpBar p) (Cp p))) (e l a b)

lemma stroke_select (m : Safe M k) (i : ∀ l, Z.idx l → Y.idx l) (P : Ink X Z (Cp p))
    (e : ∀ l a b, M l (i l a) b = P l a b) :
    stroke h x y M ≫ₐ selectWire h z y i = stroke h x z P := by
  refine ((h.law 1).seq m.small (.sel i)).symm.trans (congrArg (d 1).map ?_)
  funext l
  ext a b
  rw [Ink.seq_sel]
  exact congrArg (Function.invFun (algebraMap (QpBar p) (Cp p))) (e l a b)

variable (c : Canvas U V) (δ : PosReal) (w : Target A p) (r : ℝ) {n : ℕ}

lemma block_pos (n : ℕ) : 0 < (block δ n).rank :=
  mul_pos (show 0 < ((n + 2 : ℕ) : ℝ) by positivity) δ.prop

abbrev rowWire (j : Fin (n+2)) :=
  insertWire h (X := jet δ) δ.prop (block_pos δ n) fun _ i => (j, i)
abbrev jetWire (v : Fin n → Pt V.P) (z : Ground p) :=
  stroke h (block_pos δ n) (X := block δ n) (Y := jet δ) δ.prop
    (readings δ c.pin (V.focus c.x) v (V.focus z))

variable [LMS.CompletionTheory.{0}]

@[expose] def Delivered : Prop :=
  ∃ (m : ℕ) (v : Fin m → Pt V.P), (∀ i, v i ∈ c.poles) ∧ Function.Injective v ∧
    (∀ y ∈ c.points, Safe (readings δ c.pin (V.focus c.x) v y) r) ∧
    Nonempty (Print c w r (rowWire h δ 0) (jetWire h c δ v))

variable {c w} {u : Ground p → FB.system C A} {m : Ground p → ℝ}

lemma successful_of_delivered (fit : Fits c u m w)
    (step : ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 < t ∧
      ∀ δ : PosReal, (δ : ℝ) ≤ t → Delivered h c δ w r) :
    Successful h c u (A.point w.o) m := by
  intro ε e
  let r := ε / 2
  have r0 := half_pos e
  obtain ⟨t, t0, go⟩ := step r r0
  refine ⟨min r t, lt_min r0 t0, fun δ d => ?_⟩
  obtain ⟨n, v, poles, inj, safe, ⟨P⟩⟩ := go δ (le_min_iff.mp d).2
  refine ⟨n, v, -w.d, poles, inj, ?_, ?_⟩
  · refine ⟨block_pos δ n, fun y a => (safe y a).blue, ⟨r, fun y a => (safe y a).bound⟩,
      .id _, seg_id_blue, ⟨0, .id⟩, fun y a => ?_⟩
    have e' : ∀ L : Ink (block δ n) (jet δ) (Cp p), (Ink.id _).seq L = L :=
      fun L => funext fun _ => Matrix.mul_one _
    rw [e', sub_self]
    exact ⟨.zero, readings_fills _ _ v y⟩
  intro Y R alt M tune
  obtain ⟨b, hb⟩ := alt.bound
  obtain ⟨S, sb, ⟨k, sk⟩, approx⟩ := alt.can
  have ss : Safe S k := ⟨sb, sk⟩
  have sr y a : Safe (R y) b := ⟨alt.blue y a, hb y a⟩
  obtain ⟨bm, km, N, bn, kn, left, right⟩ := tune.mono (min_le_left ..)
  have sm : Safe M r := ⟨bm, km⟩
  have sn : Safe N r := ⟨bn, kn⟩
  have j : 0 < (jet δ).rank := δ.prop
  let t' : IsoA (bd C (seats h δ).obj) (bd C (seats h δ).obj) :=
    ⟨stroke h j j M, stroke h j j N, by rw [stroke_seq h _ _ _ sm sn, left, stroke_id],
      by rw [stroke_seq h _ _ _ sn sm, right, stroke_id]⟩
  refine Print.copy t' P fit r0.le r0.le (add_halves ε).le
    (fun z => stroke h alt.pos j (R (V.focus z))) (stroke h _ alt.pos S) b
    (fun z hz => stroke_bound h _ _ (sr _ ⟨z, hz, rfl⟩))
    (fun z hz => ?_) (fun z hz => ?_) (stroke_bound h _ _ sm) (stroke_bound h _ _ sn)
    _ (fun z hz => congrArg (pad · A) (stroke_seq h _ _ _ (sr _ ⟨z, hz, rfl⟩) sm).symm)
  · have a : V.focus z ∈ c.points := ⟨z, hz, rfl⟩
    rw [stroke_seq h _ _ _ ss (sr _ a)]
    exact (stroke_insert h _ _ _ (ss.seq (sr _ a)) _ (.id _) (approx _ a).2).trans
      (stroke_id h _)
  · have a : V.focus z ∈ c.points := ⟨z, hz, rfl⟩
    rw [stroke_seq h _ _ _ ss (sr _ a)]
    exact stroke_sub h _ _ (ss.seq (sr _ a)) (safe _ a) (approx _ a).1

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
