module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Send
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Badge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Brief
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Round
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectSensors

/-!
# Badges for arch-slot changes measured mod p^(n²)

Length via the whole-arithmetic-arrow fn. The explicit Biprod vector
convention for len and the arithmetic-eye convention yield identical
rank costs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail

open _root_.CategoryTheory CategoryTheory P2 Log Hol P5.Lie
open scoped ENNReal

open Probe RAb SharedCat Proj.Hom Filter

section

variable {P : Probe} {X : P.RAb}

private lemma evalSplit (a : Raw (End X)) :
    ∃ (f : X.vec a.shape ⟶ (Raw.evaluate X).obj a) (g : _ ⟶ X.vec a.shape),
      g ≫ f = 𝟙 _ ∧
      (∀ i, basis X i ≫ f = (Raw.evaluateFrame a).incl i) ∧
      (∀ i, g ≫ coord X i = (Raw.evaluateFrame a).proj i) := by
  let h := Raw.evaluateFrame a
  refine ⟨∑ i, coord X i ≫ h.incl i, piLift h.proj, ?_, ?_, ?_⟩
  · simp_rw [Preadditive.comp_sum, coord, ← Category.assoc, piLift_proj]
    exact h.total
  · intro i
    simp_rw [Preadditive.comp_sum, basis_coord_assoc]
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, Category.id_comp]
    · intro j _ ne
      rw [ite_eq_right ne, Limits.zero_comp]
    · simp
  · intro i; exact piLift_proj ..

private lemma erkVec {a b : Raw (End X)} (x : a ⟶ b) :
    erk (vecMat x.matrix) = erk ((Raw.evaluate X).map x) := by
  obtain ⟨f, g, gf, incl, _⟩ := evalSplit a
  obtain ⟨i, j, ji, _, pj⟩ := evalSplit b
  have hf : Epi f := epi_of_epi_fac gf
  have hj : Mono j := mono_of_mono_fac ji
  have e : vecMat x.matrix = f ≫ (Raw.evaluate X).map x ≫ j := by
    refine basis_ext fun k => pi_ext fun l => ?_
    rw [show proj _ l = coord X l from rfl, Category.assoc, vecMat_ext,
      ← Category.assoc (basis X k), incl]
    simp only [Category.assoc, pj, Raw.evaluate_entry]; rfl
  rw [e, erk_epi_comp, erk_comp_mono]

end

variable {R : Realization} {p : Nat.Primes}

lemma len_le {X Y : Raw R.A} (x : X ⟶ Y) (p : Nat.Primes) (k : ℕ) :
    (R.lie p).len (x.finite p).matrix k ≤
      ENNReal.ofReal (R.rankA.raw x * (k * Real.log p.val)) := by
  refine le_trans ?_ (R.erk_eye_le p k x)
  change (R.lie p).len ((R.lie p).Fm (x.matrix.map R.W.aAQ)) k ≤ _
  rw [R.lie_Fm_int, R.lieLen_erk, R.vecRed_afi]
  exact (erkVec ((Raw.baseChange (R.reduce (p.val ^ k))).map x)).le

variable {I : Type} {n : I → ℕ}

def Blot (p : Nat.Primes) (n : I → ℕ) {A B : I → Raw (R.F p)} (x : ∀ i, A i ⟶ B i) : Prop :=
  (R.lie p).Badge n (fun i => (x i).matrix)

namespace Blot

variable {A B : I → Raw (R.F p)} {x y : ∀ i, A i ⟶ B i}
  {X Y Z : I → Raw R.A}

lemma congr (hx : Blot p n x) (e : ∀ i, x i = y i) : Blot p n y := funext e ▸ hx

lemma add (hx : Blot p n x) (hy : Blot p n y) :
    Blot p n (fun i => x i + y i) :=
  Ops.Badge.add hx hy

lemma neg (hx : Blot p n x) : Blot p n (fun i => -x i) := by
  obtain ⟨f,g⟩ := hx
  exact ⟨fun i => (f i).neg, g.of_le fun i => (Ops.Laws.len_neg (f i) _).le⟩

private lemma ai {X Y : Raw R.A} (x : X ⟶ Y) (p : Nat.Primes) :
    (R.lie p).AI x.rational.matrix :=
  (R.lie_AI p).mpr ⟨x.matrix, rfl⟩

lemma comp {x : ∀ i, A i ⟶ (Y i).finite p} (hx : Blot p n x) (f : ∀ i, Y i ⟶ Z i) :
    Blot p n (fun i => x i ≫ (f i).finite p) :=
  Ops.Badge.left (fun i => (ai (f i) p).finite) hx

lemma brief (hx : Blot p n x) :
    (R.lie p).Brief n (fun i => (x i).matrix) :=
  ⟨1, one_pos, by simpa only [Blot, one_smul] using hx⟩

lemma sum {L : Type} [Fintype L] {x : L → ∀ i, A i ⟶ B i} (h : ∀ j, Blot p n (x j)) :
    Blot p n (fun i => ∑ j, x j i) := by
  simp only [Blot, Raw.matrix_sum]
  exact Ops.Badge.sum fun j _ => h j

lemma ultra {f : ∀ i, X i ⟶ Y i} (h : Blot p n (fun i => (f i).finite p))
    (c : (R.lie p).Cheap n (fun i => am (f i))) :
    (R.lie p).Ultra n (fun i => am (f i)) :=
  Ops.ultra_of_rank c.heavy (Ops.rank_of_len (fun i => ai (f i) p) c
    (Ops.Badge.small h))

lemma printed {y : ∀ i, (X i).finite p ⟶ (Y i).finite p}
    {t : ∀ i, X i ⟶ Z i} {e : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, Prints (n i ^ 2) (y i) (e i) (t i)) :
    Blot p n (fun i => (t i).finite p - y i ≫ (e i).finite p) := by
  unfold Blot
  have d (i) : (R.lie p).FI ((mord p (n i) : ℚ)⁻¹ •
      ((t i).finite p - y i ≫ (e i).finite p).matrix) := (h i).delta
  convert Ops.Badge.mord (n := n) d using 1
  funext i
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀
    (Nat.cast_ne_zero.mpr (mord_pos ..).ne')]


lemma length {f : ∀ i, X i ⟶ Y i}
    (small : Negligible n (fun i => (R.lie p).len ((f i).finite p).matrix (n i ^ 2))) :
    Blot p n (fun i => (f i).finite p) :=
  ⟨fun i => (ai (f i) p).finite, small⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rail.Blot
