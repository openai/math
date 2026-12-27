module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sharp.Conclusion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.FlagFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.LocalLenOf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.EulerCell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StaticExact


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Sharp
open SharedCat Canvas

open Graph Rect P3.Vol

private lemma quotient_basis {Y : Primary} {z : Nat.Primes} {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℚ_[z] (Y.dR z)) (m : ι → ℕ)
    (h : ∀ i, m i ≤ Y.height ∧ b i ∈ Y.flag z (m i) ∧
      (0 < m i → Y.Silent z (m i - 1) (b.coord i))) :
    Nonempty (Module.Basis {i // 0 < m i} ℚ_[z] (Y.tangent z)) := by
  classical
  refine ⟨.mk (v := fun i => Y.tan z (b i)) ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hy := (h i).2.2 i.2
    calc
      _ = b.coord i (∑ j, f j • b j) := by
        rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp
        · intro j _ ne
          simp [show (j : ι) ≠ i by exact fun e => ne (Subtype.ext e)]
      _ = 0 := by
        refine hy _ (Y.flag_mono z (Nat.zero_le _) ?_)
        rw [Y.flag_zero, ← Y.ker_tan, LinearMap.mem_ker]
        simpa using hf
  · rintro v -
    obtain ⟨x,rfl⟩ := Y.tan_surjective z v
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rcases Nat.eq_zero_or_pos (m i) with e|p
    · have ht := (h i).2.1
      rw [e,Y.flag_zero,← Y.ker_tan,LinearMap.mem_ker] at ht
      rw [ht]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i,p⟩,rfl⟩

variable (B : Basin) {p : Site} {M : Type} (w : Swatch p M)

private lemma face_rank (z : Nat.Primes) (I : Slab) (F : Finset ℝ) (ne : F.Nonempty)
    (h : ↑F ⊆ B.model.axes) (hY : w.Y.height ≤ 1) :
    QForm.rank (((nominal B w).ink.pigment .main).sight.cell (I.flat.plate F ne)) =
      QForm.rank (packed B w.Y) *
        (max (Real.exp I.hi - Real.exp I.lo) 0 / B.R.b) ^ F.card := by
  obtain ⟨ι,_,b,hb⟩ := w.Y.flag_basis z
  choose m hm using hb
  obtain ⟨q⟩ := quotient_basis b m hm
  let A := I.flat.plate F ne
  calc
    _ = B.R.rankA.raw (𝟙 ((Backdrop.nominal B.toContext).cellZ w.Y A)) := by
      rw [B.R.rankA_raw, B.R.evalLat.map_id, Lat.rank_id]
      rfl
    _ = _ := by
      rw [plate_rank _ A h z b m hm,
        packed_rank_of B w z ((B.pool.jetJ w.Y z).onBasis q)]
      have e : ∑ i, (↑(m i) / B.R.b) ^ A.face.card =
          (Fintype.card {i // 0 < m i} : ℝ) * (1 / B.R.b) ^ F.card := by
        rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
        symm
        apply Fintype.sum_of_injective _ Subtype.val_injective
        · intro i hi
          have hz : m i = 0 := Nat.eq_zero_of_not_pos (fun p => hi ⟨⟨i,p⟩,rfl⟩)
          rw [hz,Nat.cast_zero,zero_div,zero_pow (Finset.card_pos.mpr A.nonempty).ne']
        · intro i
          rw [le_antisymm ((hm i).1.trans hY) i.2, Nat.cast_one]
          rfl
      rw [e]
      change _ * (∏ _j ∈ F, max (Real.exp I.hi - Real.exp I.lo) 0) = _
      rw [Finset.prod_const,mul_assoc,← mul_pow,one_div,inv_mul_eq_div]

private lemma euler {J : Finset ℝ} {C : Type*} [Category* C] [Abelian C]
    (L : Len C ℝ) {X : Subsets J ⥤ C} (R : Removals X)
    (d t : ℝ) (h : ∀ i, L (X.obj i) = d * t ^ i.val.card) :
    L (crest X) = d * (t-1)^J.card := by
  classical
  let ℓ := P2.LocalLen.total L
  apply mul_left_cancel₀ (pow_ne_zero J.card (neg_ne_zero.mpr (one_ne_zero' ℝ)))
  calc
    _ = ℓ.euler ((cubeFr J).cochain X) := by
      rw [ℓ.euler_supported J.card _, zpow_natCast]
      · rfl
      intro n hn
      rcases lt_or_gt_of_ne hn with lt | gt
      · exact R.exactAt n lt
      refine .of_isZero ((IsZero.iff_id_eq_zero _).mpr ?_)
      apply Cell.π_ext
      intro s e
      rw [cubeFr_deg] at e
      have := Finset.card_le_card s.property
      omega
    _ = d * ∑ i ∈ J.powerset, ∏ _j ∈ i, (-t) := by
      let : Fintype {i // i ⊆ J} := Fintype.ofFinite (Subsets J)
      rw [ℓ.euler_cochain _ X (fun _ => trivial),
        Finset.sum_subtype J.powerset (fun _ => Finset.mem_powerset), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cubeFr_deg, zpow_natCast, Finset.prod_const, neg_eq_neg_one_mul t, mul_pow,
        show ℓ.len (X.obj i) = _ from h i]
      ring
    _ = _ := by
      rw [← Finset.prod_one_add, Finset.prod_const, mul_left_comm _ d, ← mul_pow]
      ring

theorem crest_rank {J : Finset ℝ} (h : ↑J ⊆ B.model.axes) {I : Slab}
    (c : Fort ((nominal B w).valid .main) J I.flat)
    (head : Nonempty (packed B w.Y ≅ c.foot)) (hY : w.Y.height ≤ 1) :
    QForm.rank (crest c.cube) = QForm.rank (packed B w.Y) *
      (max (Real.exp I.hi - Real.exp I.lo) 0 / B.R.b - 1)^J.card := by
  refine euler QForm.rank c.rem _ _ ?_
  rintro ⟨F, f⟩
  rcases Finset.eq_empty_or_nonempty F with rfl|ne
  · simp only [Finset.card_empty, pow_zero, mul_one]
    exact QForm.rank.len_iso head.some.symm
  · exact (QForm.rank.len_iso (c.side.app ⟨F,f,ne⟩).symm).trans
      (face_rank B w ⟨2,Nat.prime_two⟩ I F ne ((Finset.coe_subset.mpr f).trans h) hY)

end BSD.P4.Sharp

end OAI.NumberTheory.BirchSwinnertonDyer
