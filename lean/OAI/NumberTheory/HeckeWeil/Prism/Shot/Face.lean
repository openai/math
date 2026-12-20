module

public import OAI.NumberTheory.HeckeWeil.Prism.Shot.Tile

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.HeckeWeil.Prism

open T Bell MvPolynomial

variable {K : Type} [Field K] {T : Tariff K} [Quiet T]
variable {P : Price Site T}
variable {A : Type} [CommRing A] [Algebra K A]
variable {Y : Type}

private lemma peak_aux {s p : MvPolynomial Y A} {n} (hs : s.IsHomogeneous n)
    (hp : p.IsHomogeneous 1) (y : A) (m : ℕ) (d : Y →₀ ℕ) (le : n + m ≤ d.degree) :
    (s * (C y + p) ^ m).coeff d = (s * p ^ m).coeff d := by
  rw [add_comm, add_pow, Finset.mul_sum, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro i hi hne
    rw [← map_natCast (C (σ := Y) (R := A)), ← map_pow]
    have e := hs.mul (((hp.pow i).mul (isHomogeneous_C Y (y ^ (m - i)))).mul
      (isHomogeneous_C Y ((m.choose i) : A)))
    exact e.coeff_eq_zero (by simp at hi; omega)
  · simp

private lemma peak {s p : MvPolynomial Y A} {n} (hs : s.IsHomogeneous n)
    (hp : p.IsHomogeneous 1) (y : A) (m : ℕ) (d : Y →₀ ℕ) :
    let v := (s * (C y + p) ^ m).coeff d
    let w := -(d.degree : ℝ) + (n + (m : ℝ))
    (v ≠ 0 → 0 ≤ w) ∧ (s * p ^ m).coeff d = if w = 0 then v else 0 := by
  have h : IsHomogeneous (s * p ^ m) (n + m) := by simpa using hs.mul (hp.pow m)
  have k (a b : ℝ) : 0 ≤ -a + b ↔ a ≤ b := by rw [add_comm, ← sub_eq_add_neg, sub_nonneg]
  simp only [k, neg_add_eq_zero, ← Nat.cast_add, Nat.cast_le, Nat.cast_inj]
  constructor
  · contrapose!; intro lt
    rw [peak_aux hs hp _ _ _ lt.le]
    exact h.coeff_eq_zero lt.ne'
  · split
    · exact (peak_aux hs hp y m d (by omega)).symm
    · exact h.coeff_eq_zero (by omega)

namespace Tile

variable (t : Tile)

/-- Tile packet. -/
@[reducible] def raw (y : A) : Feat A :=
  Feature.prod fun i => tapFeat y (t.pairs i)

lemma play_raw [SaleAPI] (y : A) : t.play P y = bell P (t.raw y) := (bell_prod _).symm

/-- Total tile degree. -/
def total (d : t.I → ℕ) := ∑ i, d i

lemma raw_val (y : A) (d : t.I → ℕ) : (t.raw y).val d = y ^ t.total d :=
  (Finset.prod_pow_eq_pow_sum ..)

lemma raw_score (y : A) : (t.raw y).v.Score (fun d => (t.total d : ℝ)) := by
  have h := scoreWeightSum (v := (t.raw y).v)
    (fun i (d : t.I → ℕ) => (d i : ℝ)) Finset.univ
    (fun i _ => .site (t.pairs i).site (fun _ _ h => congrArg _ (h i rfl)))
  simpa only [total, Nat.cast_sum] using h

end Tile

variable [Fintype Y]

private lemma trunks_neg (r : Y → Pair Site) :
    (trunks K A r).v.Score (fun d : Y →₀ ℕ => -(d.degree : ℝ)) := by
  simp only [degree_eq, Nat.cast_sum, ← Finset.sum_neg_distrib]
  exact scoreWeightSum (fun i (d : Y →₀ ℕ) => -(d i : ℝ)) _
    fun i _ => .site (r i).site (fun _ _ h => congrArg (fun n : ℕ => -(n : ℝ)) (h i rfl))

lemma bill_vertex [SaleAPI] (r : Y → Pair Site) (a : Tile) (b : Y → Tile)
    {p : MvPolynomial Y A} (hp : p.IsHomogeneous 1) (y : A) :
    bill r ((∏ i, (b i).play P (X i)) * a.play P p) ≤
      bill r ((∏ i, (b i).play P (X i)) * a.play P (C y + p)) := by
  simp_rw [Tile.play_raw, ← bell_prod, ← bell_mul, bill_bell]
  let F := Feature.prod (fun i => (b i).raw (X (R := A) i))
  let n (d : F.X) := ∑ i, (b i).total (d i)
  have hom (d) : (F.val d).IsHomogeneous (n d) :=
    IsHomogeneous.prod _ (fun i => ((b i).raw (X i)).val (d i)) _ fun i _ => by
      erw [Tile.raw_val]
      exact isHomogeneous_X_pow ..
  have score : F.v.Score (fun d => (n d : ℝ)) := by
    simp only [n, Nat.cast_sum]
    refine scoreWeightSum (fun i (d : F.X) => ((b i).total (d i) : ℝ)) _ fun i _ => ?_
    exact ((b i).raw_score (X (R := A) i)).comap (fun (d : F.X) => d i) (fun _ _ _ h => h i)
  let H (z : MvPolynomial Y A) := (trunks K A r).onF (F * a.raw z)
  let w (i : (Y →₀ ℕ) × F.X × (a.I → ℕ)) :=
    -(i.1.degree : ℝ) + (n i.2.1 + (a.total i.2.2 : ℝ))
  have hw : (H (C y + p)).v.Score w :=
    ((trunks_neg (K := K) (A := A) r).comap Prod.fst le_sup_left).add
      ((score.comap (W := (H (C y + p)).v) (fun i => i.2.1) (fun _ _ _ h => h.2.1)).add
        ((a.raw_score (C y + p)).comap (W := (H (C y + p)).v)
          (fun i => i.2.2) (fun _ _ _ h => h.2.2)))
  have e (z) (i : (Y →₀ ℕ) × F.X × (a.I → ℕ)) :
      (H z).val i = (F.val i.2.1 * z ^ a.total i.2.2).coeff i.1 := by
    rw [← Tile.raw_val]; rfl
  change bell P (H p) ≤ bell P (H (C y + p))
  refine le_trans (le_of_eq ?_) (face_le hw (fun (i : (Y →₀ ℕ) × F.X × (a.I → ℕ)) => ?_))
  · refine eq_congr (fun i : (Y →₀ ℕ) × F.X × (a.I → ℕ) => i)
      (fun (i : (Y →₀ ℕ) × F.X × (a.I → ℕ)) => ⟨i, rfl⟩) (fun _ _ _ => Iff.rfl) (fun _ => rfl)
      (fun (i : (Y →₀ ℕ) × F.X × (a.I → ℕ)) => ?_)
    change (H p).val i = if w i = 0 then (H (C y + p)).val i else 0
    rw [e, e]
    exact (peak (hom i.2.1) hp y _ _).2
  · rw [e]; exact (peak (hom i.2.1) hp y _ _).1

end OAI.NumberTheory.HeckeWeil.Prism
