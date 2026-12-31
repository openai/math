module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Echo

/-!
# Bending detection through an extra seam
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio Function Filter
open scoped ENNReal Tower

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {E : Point}

variable {T : Zoom E} {L : Fabric T.target.R (Paint K)} {S : Finset (Place ℚ)}
  {k : ℝ} {x y : ℕ} {a c : ℝ} {d : Paint K}

  {D D' : Day K E} {M : Mallet T L D.scalar} {M' : Mallet T L D'.scalar}
  {J N : Set (Paint K)} {δ : ℝ} {j : ℤ}

namespace Gauge

variable (S x y T D c)
variable (g : Gauge K)

lemma read_eq (u) :
    g.read (T:=T) S x y D c J d u =
      D.move T y x g.F.flip g.δ c (g.fee S y) (g.sub x y J) le_rfl 1
        (inlay T (D.lit x c) (Set.subset_insert ..) d 1 u) := by
  symm
  apply twice_tri
  intro; exact fun _ => rfl

lemma inlay_read (n : g.cuts x y J ⊆ N) (u) :
    inlay T (D.lit y g.δ) n (g.outD S y d) 1 (g.read S x y D c J d u) =
      D.move T y x g.F.flip g.δ c (g.fee S y) ((g.sub x y J).trans n) le_rfl 1
        (inlay T (D.lit x c) ((Set.subset_insert ..).trans n) d 1 u) := by
  rw [g.read_eq, Day.inlay_move,pass_trans]

lemma read_inlay (n : J ⊆ N) (u) :
    g.read S x y D c N d (inlay T (D.lit x c) n d 1 u) =
      inlay T (D.lit y g.δ) (Set.insert_subset_insert n) (g.outD S y d) 1
        (g.read S x y D c J d u) := by
  rw [g.inlay_read,g.read_eq,pass_trans]

end Gauge

/-- Reading a single generator gives matched outputs. -/
def Audible (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    (s : Spark L S k x y c d) (g : Gauge K) : Prop :=
  Echo M M'
    (g.read S x y D c ∅ d (s.burn M))
    (g.read S x y D' c ∅ d (s.burn M'))

variable {s : Spark L S k x y c d} {g : Gauge K}

lemma Audible.insert (h : Audible M M' s g) (m : M.Aligned) (m' : M'.Aligned)
    (b : Bits (g.cuts x y J)) :
    (g.badge S x y M M' c J d).Match (s.insert M J) (s.insert M' J) := by
  change Echo M M' (g.read S x y D c J d _) (g.read S x y D' c J d _)
  unfold Spark.insert
  rw [g.read_inlay,g.read_inlay]
  exact Echo.insert m m' h _ b

structure Veer (t : Lunge L S k x y c J d) (g : Gauge K) (G : Seam K)
    (N : Set (Paint K)) : Prop where
  nn : 0 ≤ t.f.fee S k x
  l : g.cuts x y J ⊆ N
  r : (Gauge.mk g.δ G).cuts t.z y ∅ ⊆ N

namespace Veer
variable {t : Lunge L S k x y c J d} {G : Seam K}
    (v : Veer t g G N)

include v

lemma le : (Gauge.mk g.δ G).outD S y t.e ≤ g.outD S y d :=
  add_le_add_left ((le_add_of_nonneg_right v.nn).trans t.pay) _

lemma lf : {seam x t.z t.f.e} ⊆ N := t.sub.trans ((Set.subset_insert ..).trans v.l)
lemma ls : {seam y x g.F.flip} ⊆ N := (g.sub ..).trans v.l
lemma rs : {seam y t.z G.flip} ⊆ N := ((Gauge.mk g.δ G).sub ..).trans v.r
lemma fee : g.fee S y ≤ t.f.fee S k x + g.fee S y := le_add_of_nonneg_left v.nn

def Turn (D : Day K E) : Prop :=
  ∀ i, (((D.ferry y x g.F.flip g.δ c (g.fee S y) v.ls).op i).comp
    ((D.ferry x t.z t.f.e c t.a (t.f.fee S k x) v.lf).op i)) =
    ((D.ferry y t.z G.flip g.δ t.a (g.fee S y) v.rs).op i).pay v.fee

lemma ride (h : v.Turn D) :
    inlay T (D.lit y g.δ) v.l (g.outD S y d) 1 (g.read S x y D c J d (t.burn M)) =
    grow T (D.lit y g.δ) N v.le 1 (inlay T (D.lit y g.δ) v.r _ 1
      ((Gauge.mk g.δ G).read S t.z y D t.a ∅ t.e (t.spark.burn M))) := by
  rw [g.inlay_read, (Gauge.mk g.δ G).inlay_read,Lunge.burn, Day.inlay_move,Spark.insert,
    pass_trans]
  unfold Day.move
  rw [run_post, run_comp]
  simp only [show ∀ i, _ from h]
  rfl

lemma match_lunge (h : v.Turn D) (h' : v.Turn D')
    (m : M.Aligned) (m' : M'.Aligned) (b : Bits N)
    (l : L.Covers N (g.cuts x y J))
    (p : ∀ i, (D.lit y g.δ i).Covers N (g.cuts x y J))
    (q : ∀ i, (D'.lit y g.δ i).Covers N (g.cuts x y J))
    (a : Audible M M' t.spark (Gauge.mk g.δ G)) :
    (g.badge S x y M M' c J d).Match (t.burn M) (t.burn M') := by
  change Echo M M' (g.read S x y D c J d _) (g.read S x y D' c J d _)
  refine Echo.thin m m' v.l b l p q ?_
  rw [v.ride h,v.ride h']
  refine Echo.rise m m' ?_ b v.le
  exact Echo.insert m m' a v.r b

end Veer

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
