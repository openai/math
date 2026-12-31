module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Flame
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Fills.Match

/-!
# Matching extended generators and extracting naturality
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
  {J : Set (Paint K)}

def Spark.insert (s : Spark L S k x y c d) (M : Mallet T L D.scalar) (J) :=
  inlay T (D.lit x c) (Set.empty_subset J) d 1 (s.burn M)

/-- A movement arrow under the positive Tate-width criterion. -/
structure Hop (f : Flint K) (a c : ℝ) : Prop where
  source : 0 ≤ a
  high : f.b < c
  lt : a < Real.exp f.l * c

/-- Movement applied to a generator. -/
structure Lunge (L : Fabric T.target.R (Paint K)) (S : Finset (Place ℚ)) (k : ℝ)
    (x y : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K) where
  f : Flint K
  short : f.short
  a : ℝ
  e : Paint K
  hop : Hop f a c
  z : ℕ
  ne : x ≠ z
  out : z ≠ y
  sub : {f.mark x z} ⊆ J
  pay : e + f.fee S k x ≤ d
  spark : Spark L S k z y a e

def Lunge.burn (t : Lunge L S k x y c J d) (M : Mallet T L D.scalar) :=
  D.move T x t.z t.f.e c t.a (t.f.fee S k x) t.sub t.pay 1 (t.spark.insert M J)

structure Kindled (M : Mallet T L D.scalar) (S : Finset (Place ℚ)) (k : ℝ)
    (x y : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K) : Prop where
  stone : Earth T.target (D.room T x c J d 1)
  finite : mlen T.target (D.room T x c J d 1) ≠ ⊤
  fills : Fills T.target (fun v => ∃ s : Spark L S k x y c d, s.insert M J = v)

structure Lace (M : Mallet T L D.scalar) (M' : Mallet T L D'.scalar)
    (S : Finset (Place ℚ)) (k : ℝ) (x y : ℕ) (c : ℝ) (J : Set (Paint K)) (d : Paint K) where
  left : Kindled M S k x y c J d
  right : Kindled M' S k x y c J d
  iso : D.room T x c J d 1 ≃ₗ[T.target.R] D'.room T x c J d 1
  spark (s : Spark L S k x y c d) : iso (s.insert M J) = s.insert M' J
  lunge (t : Lunge L S k x y c J d) : iso (t.burn M) = t.burn M'

namespace Lace

variable (l : Lace M M' S k x y c J d)
variable {I : Set (Paint K)} {z : ℕ} {e : Paint K}

lemma link (r : Lace M M' S k z y a I e)
    (f : D.room T z a I e 1 →ₗ[T.target.R] D.room T x c J d 1)
    (g : D'.room T z a I e 1 →ₗ[T.target.R] D'.room T x c J d 1)
    (comm : ∀ s : Spark L S k z y a e,
      l.iso (f (s.insert M I)) = g (s.insert M' I))
    (v) : l.iso (f v) = g (r.iso v) := by
  refine r.left.fills.ext r.left.stone l.right.stone
    (l.iso.toLinearMap.comp f) (g.comp r.iso.toLinearMap) ?_ _
  rintro _ ⟨s,rfl⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,r.spark]
  exact comm s

lemma inlay_eq (r : Lace M M' S k x y c I d) (h : I ⊆ J) (v) :
    l.iso (inlay T (D.lit x c) h d 1 v) = inlay T (D'.lit x c) h d 1 (r.iso v) := by
  refine l.link r _ _ (fun s => ?_) _
  unfold Spark.insert
  rw [pass_trans,pass_trans]
  exact l.spark s

lemma grow_eq (r : Lace M M' S k x y c J e) (m : M.Aligned) (m' : M'.Aligned)
    (le : e ≤ d) (v) :
    l.iso (grow T (D.lit x c) J le 1 v) = grow T (D'.lit x c) J le 1 (r.iso v) := by
  refine l.link r _ _ (fun s => ?_) _
  unfold Spark.insert
  rw [← inlay_grow,← inlay_grow,grow_burn m,grow_burn m']
  exact l.spark (s.grow le)

lemma raise (r : Lace M M' S k x y a J d)
    (g : Scorch D S k) (g' : Scorch D' S k) (n : x ≠ y) (le : a ≤ c) (v) :
    l.iso (D.raise T x a c J d 1 v) = D'.raise T x a c J d 1 (r.iso v) := by
  refine l.link r _ _ (fun s => ?_) _
  unfold Spark.insert
  rw [← Day.inlay_raise,← Day.inlay_raise,g.raise_burn s n le,g'.raise_burn s n le]
  exact l.spark (s.raise le)

lemma move (r : Lace M M' S k z y a I e)
    (f : Flint K) (short : f.short) (h : Hop f a c) (n : x ≠ z) (out : z ≠ y)
    (sub : {f.mark x z} ⊆ J) (inc : I ⊆ J) (pay : e + f.fee S k x ≤ d) (v) :
    l.iso (D.move T x z f.e c a _ sub pay 1 (inlay T (D.lit z a) inc e 1 v)) =
      D'.move T x z f.e c a _ sub pay 1 (inlay T (D'.lit z a) inc e 1 (r.iso v)) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
  refine l.link r _ _ (fun s => ?_) _
  simp only [LinearMap.comp_apply,Spark.insert,pass_trans]
  exact l.lunge ⟨f,short,a,e,h,z,n,out,sub,pay,s⟩

end Lace

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
