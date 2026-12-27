module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Formalism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Hadamard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Reflection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Hecke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MFunc.Boundary


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common ArtinRep MFunc
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- Direct consequences of Hecke theory (linear character case). -/
private theorem line_aux (A : ArtinRep K) (hd : A.dim = 1) :
    let f := xi (A.coind ℚ)
    Matches (raw (A.coind ℚ)) f ∧ f.FE ∧ (∀ z, 0 ≤ f.ord z) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 → ‖f z‖ ≤ C * (1 + ‖z‖)^2) ∧
    (A = triv K → ∀ z, conj (f (1 - conj z)) = f z) := by
  let := Places.canonical K
  obtain ⟨F, hr, hf, hg, ε, he, ht, eqn⟩ := hecke A hd
  have hm (s : ℂ) (hs : 1 < s.re) : F s = raw (A.coind ℚ) s := (hr s hs).trans (raw_coind A hs).symm
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  let g := ofEntire F (fun z => hf.analyticAt z) ⟨2, (hm 2 h₂).trans_ne (raw_ne _ h₂)⟩
  dsimp only
  rw [xi, continuation_eq (show Matches _ g from hm)]
  refine ⟨hm, FE.of_equation ε he eqn, fun z => ord_nonneg.mpr (hf.analyticAt z), hg, ?_⟩
  intro h z
  change conj (F _) = F z
  rw [eqn, ht h, one_mul]

private theorem xi_exists (A : ArtinRep ℚ) : Matches (raw A) (xi A) ∧ (xi A).FE := by
  obtain ⟨n, B, c, hd, h⟩ := brauer A
  have hm := match_combo h _ (fun i => (line_aux _ (hd i)).1)
  rw [xi, continuation_eq hm]
  exact ⟨hm, FE.prod _ _ (fun i _ => (line_aux _ (hd i)).2.1.zpow _)⟩

theorem xi_right (A : ArtinRep ℚ) : Matches (raw A) (xi A) :=
  (xi_exists A).1

theorem xi_fe (A : ArtinRep ℚ) : (xi A).FE :=
  (xi_exists A).2

theorem xi_coind_right [Places K] (A : ArtinRep K) (s : ℂ) (hs : 1 < s.re) :
    xi (A.coind ℚ) s = (s * (s-1)) ^ A.invDim * Y (A.coind ℚ) s * A.euler.L s :=
  (xi_right _ s hs).trans (raw_coind A hs)

section Relations

variable {A A' : ArtinRep ℚ} {ι : Type} [Fintype ι] {B : ι → ArtinRep ℚ} {c : ι → ℤ}

theorem xi_combo (h : Combo A B c) : xi A = ∏ i, xi (B i) ^ c i :=
  continuation_eq (match_combo h _ (fun _ => xi_right _))

theorem ord_combo (h : Combo A B c) (z : ℂ) :
    (xi A).ord z = ∑ i, c i * (xi (B i)).ord z := by
  simp [xi_combo h]

theorem xi_conj (h : Conj A A') : xi A = (xi A').conjugate := by
  apply ext_right
  intro z hz
  rw [conjugate_apply, xi_right _ z hz, xi_right _ _ (by simpa), raw_conj h hz]

theorem xi_eq (h : ∀ g, A.character g = A'.character g) : xi A = xi A' := by
  have he : Combo A (fun _ : Unit => A') (fun _ => 1) := by intro g; simp [h]
  simpa using xi_combo he

theorem xi_coind_self (R : ArtinRep ℚ) : xi (R.coind ℚ) = xi R :=
  xi_eq (character_coind_self _ R)

end Relations

theorem xi_line_nonneg (A : ArtinRep K) (hd : A.dim = 1) (z : ℂ) :
    0 ≤ (xi (A.coind ℚ)).ord z :=
  (line_aux A hd).2.2.1 z

theorem xi_line_strip (A : ArtinRep K) (hd : A.dim = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 →
      ‖xi (A.coind ℚ) z‖ ≤ C * (1 + ‖z‖)^2 :=
  (line_aux _ hd).2.2.2.1

section Dedekind

variable (K)

theorem xi_triv_nonneg (z : ℂ) : 0 ≤ (xi ((triv K).coind ℚ)).ord z :=
  xi_line_nonneg _ dim_triv z

theorem xi_triv_flip (z : ℂ) : xi ((triv K).coind ℚ) (1-z) = xi ((triv K).coind ℚ) z := by
  have h : Conj (triv K) (triv K) := by intro; simp
  conv_lhs => rw [xi_conj (h.coind ℚ), conjugate_apply, map_sub, map_one]
  exact (line_aux _ dim_triv).2.2.2.2 rfl z

private theorem xi_triv_boundary {s : ℂ} (hs : s.re = 1) :
    (xi ((triv K).coind ℚ)).ord s = 0 := by
  let := Places.canonical K
  have hm := xi_coind_right (triv K)
  rw [invDim_triv] at hm
  exact trivial_boundary K (xi_triv_nonneg K) hm hs

end Dedekind

private theorem xi_line_boundary (A : ArtinRep K) (hd : A.dim = 1) {s : ℂ} (hs : s.re = 1) :
    (xi (A.coind ℚ)).ord s = 0 := by
  obtain ⟨E, _, _, _, n, B, hB, ⟨i, hi⟩, h⟩ := cyclic A hd
  have he := (ord_combo h s).symm.trans (xi_triv_boundary E hs)
  simp only [one_mul] at he
  rw [← hi]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => xi_line_nonneg _ (hB j) s)).mp he i (Finset.mem_univ i)

theorem xi_right_ord (A : ArtinRep ℚ) {s : ℂ} (hs : 1 ≤ s.re) : (xi A).ord s = 0 := by
  rcases hs.eq_or_lt with he | he
  · obtain ⟨n, B, c, hd, h⟩ := brauer A
    rw [ord_combo h]
    exact Finset.sum_eq_zero fun i _ => by rw [xi_line_boundary _ (hd i) he.symm, mul_zero]
  · exact ord_zero.mpr ((xi_right A s he).trans_ne (raw_ne A he))

theorem xi_outside (A : ArtinRep ℚ) {s : ℂ} (hs : ¬InStrip s) : (xi A).ord s = 0 := by
  by_cases hs' : 1 ≤ s.re
  · exact xi_right_ord A hs'
  rw [← (xi_fe A).ord_reflect]
  exact xi_right_ord A (by
    simp
    exact le_of_not_gt fun hp => hs ⟨hp, not_le.mp hs'⟩)

theorem xi_inStrip (A : ArtinRep ℚ) {s : ℂ} (h : (xi A).ord s ≠ 0) : InStrip s := by
  by_contra hs; exact h (xi_outside A hs)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
