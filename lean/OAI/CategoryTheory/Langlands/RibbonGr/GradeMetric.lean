module
public import OAI.CategoryTheory.Langlands.RibbonGr.GrProd
public import OAI.CategoryTheory.Langlands.RibbonGr.GradeMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import Mathlib.Topology.UniformSpace.Equiv

/-! # Rank metric topology and completeness after grading -/

@[expose] public section
noncomputable section
namespace OAI.CategoryTheory.Langlands.RibbonGr

open NumberTheory.Langlands
open ArithmeticIntersections Arith
open scoped Ac

section
variable {α β γ : Type}
  [Lattice α] [Ranked α] [MetricSpace α] [RankMetric α]
  [Lattice β] [Ranked β] [MetricSpace β] [RankMetric β]
  [Lattice γ] [Ranked γ] [MetricSpace γ] [RankMetric γ]

def biLip {A B : Type} [MetricSpace A] [MetricSpace B] (e : A ≃ B) (K L : NNReal)
    (h : ∀ x y, dist (e x) (e y) ≤ K * dist x y ∧ dist x y ≤ L * dist (e x) (e y)) :
    A ≃ᵤ B where
  toEquiv := e
  uniformContinuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := K) (fun x y => (h x y).1)).uniformContinuous
  uniformContinuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := L) (f := e.symm) (fun x y =>
      by simpa using (h (e.symm x) (e.symm y)).2)).uniformContinuous

def uniformScale (e : α ≃o β) (w : ℝ) (hw : 0 < w)
    (h : ∀ x, rk (e x) = w * rk x) : α ≃ᵤ β :=
  biLip e.toEquiv ⟨w,hw.le⟩ ⟨w⁻¹, by positivity⟩ fun x y => by
    have hd : dist (e x) (e y) = w * dist x y := by
      rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq, ← e.map_sup, ← e.map_inf, h, h]
      ring
    refine ⟨hd.le, ?_⟩
    change dist x y ≤ w⁻¹ * dist (e x) (e y)
    rw [hd, inv_mul_cancel_left₀ hw.ne']

def uniformSum (e : α × β ≃o γ) (h : ∀ x, rk (e x) = rk x.1 + rk x.2) :
    α × β ≃ᵤ γ :=
  biLip e.toEquiv 2 1 fun x y => by
    have hd : dist (e x) (e y) = dist x.1 y.1 + dist x.2 y.2 := by
      rw [dist_eq_rdist, rdist_eq, ← e.map_sup, ← e.map_inf, h, h]
      simp only [dist_eq_rdist, rdist_eq, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
      ring
    simp only [OrderIso.coe_toEquiv, hd, NNReal.coe_ofNat, NNReal.coe_one, Prod.dist_eq, one_mul]
    rw [two_mul]
    exact ⟨add_le_add (le_max_left ..) (le_max_right ..),
      max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)⟩
end

variable {R : Arith}

/-- Auxiliary name solely to guide typeclass inference at graded objects. -/
abbrev genSb {R : Arith} (X : Gr R.G) := Sb (C := (extn R).G) X

def cutsGen (i : ℝ) (A : R.G) : Sb A ≃ᵤ genSb (inc i A) :=
  uniformScale (β := genSb (inc i A)) (cuts i A) _ (Real.exp_pos _) (rank_cut i)

def sumGen {A B : (extn R).G} {i : ℝ} (ha : Single A i) (hb : proj B i = 0) :
    Sb A × Sb B ≃ᵤ Sb (bip A B) :=
  uniformSum (α := Sb A) (β := Sb B) (γ := Sb (bip A B))
    (prodIso ha hb) (fun _ => (rk₀ R).lift.prod ..)

def isoGen {A B : (extn R).G} (e : IsoA A B) : Sb A ≃ᵤ Sb B :=
  uniformScale e.sub 1 zero_lt_one (fun X =>
    ((rk₀ R).lift.push e.hom_monic X).trans (one_mul _).symm)

instance graded_lengthComplete [LengthComplete R.G] : LengthComplete (extn R).G := by
  apply lengthComplete_iff.mpr
  intro X
  induction X using split_all with
  | @one A i ha =>
    apply (isoGen ha.incIso).completeSpace_iff.mp
    exact (cutsGen i (U A)).completeSpace_iff.mp inferInstance
  | iso e ih => exact (isoGen e).completeSpace_iff.mp ih
  | plus ha hb ih ih' => exact (sumGen ha hb).completeSpace_iff.mp inferInstance

/-! Repeat the argument on torsion lattices. -/

theorem isT_iff (X : (extn R).C) : IsTorsion X ↔ IsTorsion (U X) :=
  ⟨fun h => tor_iff.mp h.zero, fun h => ⟨tor_iff.mpr h⟩⟩

section
variable {A B : (extn R).C} [IsTorsion A] [IsTorsion B]

def sumTor {i : ℝ} (ha : Single A i) (hb : proj B i = 0) :
    Sb A × Sb B ≃ᵤ Sb (bip A B) :=
  uniformSum (α := Sb A) (β := Sb B) (γ := Sb (bip A B))
    (prodIso ha hb) (fun _ => (deg₀ R).lift.prod ..)

def isoTor (e : IsoA A B) : Sb A ≃ᵤ Sb B :=
  uniformScale e.sub 1 zero_lt_one (fun X =>
    ((deg₀ R).lift.push e.hom_monic X).trans (one_mul _).symm)
end

theorem oneTor [Complete R] {A : (extn R).C} {i : ℝ} [h : IsTorsion A] (ha : Single A i) :
    CompleteSpace (Sb A) := by
  let B := U A
  let B' : (extn R).C := inc i B
  have ht : IsTorsion B := (isT_iff _).mp h
  have : IsTorsion B' := (isT_iff _).mpr ht
  apply (isoTor (A := B') ha.incIso).completeSpace_iff.mp
  exact (uniformScale (β := Sb B') (cuts i B) _ (Real.exp_pos _) (deg_cut i)).completeSpace_iff.mp
    inferInstance

instance [Complete R] : Complete (extn R) where
  complete_torsion X hx := by
    let P (A : (extn R).C) := ∀ [IsTorsion A], CompleteSpace (Sb A)
    refine split_induction (IsTorsion (R := extn R)) P
      (fun _ hf => IsTorsion.of_monic hf) (fun ha _ _ => oneTor ha) ?_ X hx
    suffices ∀ {A B T : (extn R).C} {i}, Single A i → proj B i = 0 → IsoA (bip A B) T →
      IsTorsion A → IsTorsion B → IsTorsion T → P A → P B → P T from @this
    intro A B T i ha hb e hA hB _ ih ih' _
    have : CompleteSpace (Sb A) := ih
    have : CompleteSpace (Sb B) := ih'
    apply (isoTor e).completeSpace_iff.mp
    exact (sumTor ha hb).completeSpace_iff.mp inferInstance
