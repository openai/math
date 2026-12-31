module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Cyl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Fruit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Splitter

/-!
Preparation on a board by splitting a slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb
local notation "see" => U.pass bb

variable {X Y Z : (U.brew fun _ => B).N} {d ε δ : ℝ}
local notation "G" => U.bconst B
local notation "L" => Wires.eval (Cloud.W E) d
local notation "A" => Running.activeAt (Cloud.R E) d


/-- Both approximations to a slot map. -/
structure Shelter (P : Pod B D)
    (m : a.Ends I → Mor ((L) X) ((L) Y)) (lo hi : ℝ) where
  Z : (E).N
  plus : a.Ends I → Mor ((L) Z) ((L) X)
  minus : a.Ends I → Sb ((L) Y)
  inKer (z) : (plus z).range ≤ (m z).ker
  cover (z) : (m z).range ≤ minus z
  lower (z) : lo ≤ rk (plus z).range
  upper (z) : rk (minus z) ≤ hi
  line : Line P plus
  paint : Paint P minus 0

variable {m : a.Ends I →
  Mor ((U.brew fun _ => B).W.eval d X) ((U.brew fun _ => B).W.eval d Y)}
variable {lo hi : ℝ}

omit [B.Central] in
lemma rk_cyl [ExtensionKit.{0,0}] (p : Sb ((L) X)) (T : (E).N) :
    rk ((E).R.cyl T p) = rk p * (E).W.rank T := (E).R.sb_cyl T p

def Shelter.wr [ExtensionKit.{0,0}] (h : Shelter P m lo hi) (T : (E).N) :
    Shelter P (fun z => (A).wr (m z) T) (lo * (E).W.rank T) (hi * (E).W.rank T) where
  Z := h.Z ⊗ₒ T
  plus z := (A).wr (h.plus z) T
  minus z := (E).R.cyl T (h.minus z)
  inKer z := by
    rw [← Running.cyl_range, ← Running.cyl_ker]
    exact (E).R.cyl_mono T (h.inKer z)
  cover z := by
    rw [← Running.cyl_range]
    exact (E).R.cyl_mono T (h.cover z)
  lower z := by
    rw [← Running.cyl_range, rk_cyl]
    exact mul_le_mul_of_nonneg_right (h.lower z) ((E).W.rank_nonneg T)
  upper z := by
    rw [rk_cyl]
    exact mul_le_mul_of_nonneg_right (h.upper z) ((E).W.rank_nonneg T)
  line := h.line.wr T
  paint := by simpa only [zero_mul] using h.paint.cyl T

variable {J : Type} [Fintype J] {R T : B.N}

open Splitter

structure Shards (P : Pod B D) (b : Board a J R T d)
    (m : a.Ends I → Mor ((L) X) ((L) Y)) (δ : ℝ) where
  f : a.Ends I → J → Mor ((L) X) ((L) (G R))
  g : a.Ends I → J → Mor ((L) Y) ((L) (G T))
  lf (j) : Line P (fun z => f z j)
  lg (j) : Line P (fun z => g z j)
  nf (z) : rk (null Finset.univ (f z)) ≤ δ
  ng (z) : rk (null Finset.univ (g z)) ≤ δ
  size : len (E).C ((L) X) = (Fintype.card J : ℝ) * len (E).C ((L) (G R))
  error (z j) : rk (err (m z) (b.test U j z) (f z j) (g z j)).range ≤ δ

lemma Shelter.fruit (h : Shelter P m lo hi) {b : Board a J R T d}
    (s : Shards P b m δ) (de : δ ≤ ε) (small : (Fintype.card J : ℝ) * δ + δ ≤ ε)
    (low : (Fintype.card J : ℝ) * b.capacity - ε + δ ≤ lo)
    (high : hi ≤ (Fintype.card J : ℝ) * b.size + ε) :
    Nonempty (b.Fruit P U ε) := by
  classical
  refine ⟨⟨h.Z, (fun j z => h.plus z ≫ₐ s.f z j), (fun j z => eye (h.minus z) (s.g z) j),
    fun j => h.line.seq (s.lf j), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have hp : Paint P (fun z => alone (h.minus z) (s.g z) j) (0+0) :=
      h.paint.meet (Paint.inf _ (fun i z => (s.g z i).ker) (fun i _ => (s.lg i).ker))
    refine ((s.lg j).push hp (δ := δ) (fun z => ?_)).weaken (by simpa using de)
    rw [cost]
    exact (rk_mono inf_le_right).trans (s.ng z)
  · intro j z
    rw [Mor.range_seq]
    exact (into _ _ (s.g z j) (h.inKer z)).trans ((s.error z j).trans de)
  · intro j z
    apply (onto (fun i => b.test U i z) (s.f z) (s.g z) (h.cover z) s.size j).trans
    refine le_trans (add_le_add ?_ (s.nf z)) small
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => s.error z j
  · intro z
    simp only [Mor.range_seq]
    apply le_of_add_le_add_right
    exact low.trans ((h.lower z).trans ((estimate _ _ (s.f z)).trans
      (add_le_add le_rfl ((rk_mono inf_le_right).trans (s.nf z)))))
  · intro z
    exact (Splitter.total ..).trans ((h.upper z).trans high)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
