module

public import OAI.NumberTheory.BSD.C04.B.Complete.JetLocal
import OAI.NumberTheory.RankCircuits.Place.Weak

/-!
# Simultaneous jet splitting

Combines placewise integral right inverses by weak approximation.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

/-- Simultaneous choice in a nonempty affine space of finite arrays:
integral at every place over p where an integral solution exists. -/
private theorem simultaneous {F : Type} [Field F] [NumberField F]
    {ι X : Type} [Finite ι] [Nonempty X] (a : X → ι → F)
    (ha : ∀ (x y : X) (c : F), ∃ z : X, ∀ i, a z i = a x i + c * (a y i - a x i))
    (p : Nat.Primes) :
    ∃ x, ∀ v : FinEmb F p, (∃ y, ∀ i, ‖v (a y i)‖ ≤ 1) → ∀ i, ‖v (a x i)‖ ≤ 1 := by
  classical
  let P (v : FinEmb F p) (x : X) := ∀ i, ‖v (a x i)‖ ≤ 1
  suffices h : ∀ s : Finset (FinEmb F p), (∀ v ∈ s, ∃ x, P v x) → ∃ x, ∀ v ∈ s, P v x by
    simpa using h {v | ∃ x, P v x} (by simp)
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert v s _ ih =>
    intro hs
    obtain ⟨x, hx⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    obtain ⟨y, hy⟩ := hs v (Finset.mem_insert_self ..)
    have bound (w : FinEmb F p) : ∃ r : ℝ, 0 < r ∧ ∀ t : F, ‖w t‖ < r →
        ∀ i, ‖w (t * (a y i - a x i))‖ ≤ 1 := by
      obtain ⟨M, hM⟩ := (Set.finite_range fun i => ‖w (a y i - a x i)‖).bddAbove
      have hpos : 0 < max M 1 := by positivity
      refine ⟨1 / max M 1, by positivity, ?_⟩
      intro t ht i
      rw [map_mul, norm_mul]
      apply le_trans (mul_le_mul_of_nonneg_left
        ((hM (Set.mem_range_self i)).trans (le_max_left M 1)) (norm_nonneg _))
      exact (le_div_iff₀ hpos).mp ht.le
    choose r hr hr' using bound
    obtain ⟨c, hc, hc'⟩ := weak_single v 1 (by simp) r hr
    obtain ⟨z, hz⟩ := ha x y c
    refine ⟨z, ?_⟩
    intro w hw i
    by_cases h : padAV w = padAV v
    · change padAV w _ ≤ 1
      rw [h, hz, show a x i + (c : F) * (a y i - a x i) =
        a y i + ((c : F) - 1) * (a y i - a x i) by ring]
      change ‖v _‖ ≤ 1
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (hy i) (hr' v _ (by rw [map_sub]; exact hc v rfl) i))
    · have hw' : w ∈ s := (Finset.mem_insert.mp hw).resolve_left (fun hv => h (hv ▸ rfl))
      rw [hz, map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans
        (max_le (hx w hw' i) (hr' w _ (hc' w h) i))

/-- If separate at one place, a simultaneous choice integral at every such place. -/
public theorem JetLocalAPI.split_all [JetLocalAPI]
    {E : Geo} {p : Nat.Primes} (good : E.Good p) (e : ℂ ≃+* Cp p)
    {ι : Type} [Fintype ι] {F : Amb} [NumberField F] (P : ι → Pt)
    (hP : ∀ i, P i ∈ Defined E F)
    (sep : Pairwise fun i j => E.rho (.fin e) (P i - P j) = 1)
    (n : ℕ) (d : ι → ℕ) (hd : ∀ i, d i ≤ n) (hs : ∑ i, d i < n) :
    ∃ B : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, ∀ i,
      jetRows E n F (P i) p (hd i) * B i = 1 ∧
      (∀ j, i ≠ j → jetRows E n F (P i) p (hd i) * B j = 0) ∧
      (∀ k l, B i k l ∈ F) ∧
      ∀ e' : ℂ ≃+* Cp p, (Pairwise fun i j => E.rho (.fin e') (P i - P j) = 1) →
        ∀ k l, ‖e' (B i k l)‖ ≤ 1 := by
  let J i := jetRows E n F (P i) p (hd i)
  let X := {B : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ // ∀ i,
    J i * B i = 1 ∧ (∀ j, i ≠ j → J i * B j = 0) ∧ ∀ k l, B i k l ∈ F}
  let a (x : X) : (Σ i, Fin n × Fin (d i)) → F
    | ⟨i, k, l⟩ => ⟨_, (x.2 i).2.2 k l⟩
  let v (e' : ℂ ≃+* Cp p) : FinEmb F p := e'.toRingHom.comp F.val.toRingHom
  have has (e') (he : Pairwise fun i j => E.rho (.fin e') (P i - P j) = 1) :
      ∃ x, ∀ t, ‖v e' (a x t)‖ ≤ 1 := by
    obtain ⟨B, hB⟩ := JetLocalAPI.split good e' P hP he n d hd hs
    refine ⟨⟨B, fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1⟩⟩, ?_⟩
    rintro ⟨i, k, l⟩
    exact (hB i).2.2.2 k l
  have ha (x y : X) (c : F) : ∃ z, ∀ t, a z t = a x t + c * (a y t - a x t) := by
    refine ⟨⟨fun i => x.1 i + (c : ℂ) • (y.1 i - x.1 i), ?_⟩, ?_⟩
    · intro i
      refine ⟨?_, ?_, ?_⟩
      · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, (x.2 i).1, (y.2 i).1,
            sub_self, smul_zero, add_zero]
      · intro j hij
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, (x.2 i).2.1 j hij, (y.2 i).2.1 j hij,
            sub_self, smul_zero, add_zero]
      · intro k l
        exact add_mem ((x.2 i).2.2 k l) <| mul_mem c.2 <|
          sub_mem ((y.2 i).2.2 k l) ((x.2 i).2.2 k l)
    · rintro ⟨i, k, l⟩; rfl
  have : Nonempty X := ⟨(has e sep).choose⟩
  obtain ⟨x, hx⟩ := simultaneous a ha p
  refine ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2.1, (x.2 i).2.2, ?_⟩⟩
  intro e' he k l
  exact hx _ (has e' he) ⟨i, k, l⟩

end OAI.NumberTheory.BSD.AG
