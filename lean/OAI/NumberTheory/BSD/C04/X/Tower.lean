module
import Mathlib.FieldTheory.Galois.GaloisClosure
public import OAI.NumberTheory.BSD.C04.High
public import OAI.NumberTheory.ShaFiniteness.Green.Defined
import OAI.NumberTheory.BSD.C04.B.Complete.Contact
import OAI.NumberTheory.BSD.Good

noncomputable section

namespace OAI.NumberTheory.BSD.C04

open BSD.C02 RankCircuits RankCircuits.EC ShaFiniteness NumberField Real Filter Topology

private lemma gal_sup {k L : Type} [Field k] [Field L] [Algebra k L]
    (F K : IntermediateField k L) (_ : IsGalois k F) (_ : IsGalois k K) :
    IsGalois k ↥(F ⊔ K) := inferInstance

private def extend (F : NF) (K : Amb) [NumberField K] [IsGalois ℚ K] : NF where
  field := F.field ⊔ K
  gal := gal_sup _ _ F.gal (inferInstanceAs (IsGalois ℚ K))
  complex := by
    let := (IntermediateField.inclusion
      (show F.field ≤ F.field ⊔ K from le_sup_left)).toAlgebra
    exact isTotallyComplex_of_algebra F _

private lemma extend_left (F : NF) (K : Amb) [NumberField K] [IsGalois ℚ K] :
    F ≤ extend F K :=
  le_sup_left (a := F.field) (b := K)

private lemma extend_right (F : NF) (K : Amb) [NumberField K] [IsGalois ℚ K] :
    K ≤ (extend F K).field :=
  le_sup_right (a := F.field) (b := K)

/-- Exhaust all finite fields above a threshold. -/
public theorem exists_exhausting (F : NF) :
    ∃ (K : NF → NF) (u : Ultrafilter NF), (∀ i, F ≤ K i) ∧ Exhausts u K := by
  have : Nonempty NF := ⟨F⟩
  have : IsDirectedOrder NF := ⟨fun G H => ⟨extend G H.field, extend_left .., extend_right ..⟩⟩
  refine ⟨fun i => extend F i.field, .of atTop, fun i => extend_left .., ?_⟩
  intro K _
  apply Ultrafilter.of_le
  filter_upwards [eventually_ge_atTop (extend F (hull K))] with i hi
  exact le_trans (le_hull K) (le_trans (extend_right F _)
    (le_trans (NF.le_def.mp hi) (extend_right F i.field)))

private lemma small_log (S : ℝ) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N ^ C → S + 5 * log m ≤ ε * N := by
  have h1 : Tendsto (fun N : ℕ => log N / N) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => S / N + (5*C) * (log N / N)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := S) |>.div_atTop tendsto_natCast_atTop_atTop).add
      (h1.const_mul (5*(C:ℝ)))
    simpa only [mul_zero, add_zero] using h
  filter_upwards [eventually_gt_atTop 0, h2.eventually (ge_mem_nhds hε)]
    with N hN h m hm hm'
  have hs : S + 5 * C * log N ≤ ε * N := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp
    rwa [add_div, mul_div_assoc]
  have hh : log m ≤ (C : ℝ) * log N := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hm')
  linarith

private lemma tower (s : Finset Geo) (F : NF) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N ^ C →
      ∃ K : NF, F ≤ K ∧ K.R ≤ ε * N ∧ ∀ E ∈ s, grid m ≤ Defined E K.field := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    have ht : Tendsto (fun N : ℕ => ε * N) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hε
    filter_upwards [ht.eventually (eventually_ge_atTop F.R)] with N hN m _ _
    exact ⟨F, le_rfl, hN, by simp⟩
  | @insert E s _ ih =>
    have S : (goodPrimes E)ᶜ |>.Finite := goodPrimes_cofinite E
    have good : ∀ p ∉ S.toFinset, E.Good p := by simp [goodPrimes]
    filter_upwards [ih (half_pos hε),
      small_log (∑ p ∈ S.toFinset, log p.val) C (half_pos hε)] with N h1 h2 m hm hm'
    obtain ⟨K, hK, hR, hg⟩ := h1 m hm hm'
    have : NeZero m := ⟨hm.ne'⟩
    refine ⟨extend K (gridField E m), le_trans hK (extend_left ..), ?_, ?_⟩
    · refine le_trans (rdLog_sup K.field (gridField E m)) ?_
      refine le_trans (add_le_add hR
        ((rdLog_gridField E _ good m).trans (h2 m hm hm'))) ?_
      linarith
    · intro E' h
      rw [← gridField_le]
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact extend_right ..
      · exact le_trans (gridField_le.mpr (hg _ h')) (NF.le_def.mp (extend_left ..))

/-- Adjoin simultaneous grids of polynomially growing order. -/
public theorem large_gridTower (s : Finset Geo) (F : NF) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N ^ C →
      ∃ K : NF, F ≤ K ∧ K.R ≤ N ∧ ∀ E ∈ s, grid m ≤ Defined E K.field := by
  simpa only [one_mul] using tower s F C zero_lt_one

end OAI.NumberTheory.BSD.C04
