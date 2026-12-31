module

public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.RedDegree

/-!
# Ramification and discriminant bounds on congruence towers
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ZpMatRep

open NumberTheory.Langlands

open Filter PNT Real

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section General

variable {G : Type*} [Group G] (ρ : ZpMatRep p G ι)

lemma eq_of_barRep {x y : G} (h : ρ.barRep.ρ x = ρ.barRep.ρ y) :
    ρ x = ρ y := by
  have he : ρ.bar x = ρ.bar y := Matrix.toLin'.injective h
  exact Matrix.ext fun i j =>
    Subtype.ext ((algebraMap ℚ_[p] (QpBar p)).injective (congrArg (fun M => M i j) he))

lemma red_one_of_barRep {x : G} (h : ρ.barRep.ρ x = 1) (m : ℕ) :
    ρ.red m x = 1 := by
  rw [← map_one (ρ.red m), red_apply, red_apply, eq_of_barRep ρ (h.trans (map_one _).symm)]

end General

namespace RedBoundsProof

variable
  (hun : ∀ (K : GField) (v : FinPlace ℚ),
    v.Unram K ↔ ∀ g ∈ AbsGal.inertia v.Comp, K.proj (v.loc.galMap g) = 1)
  (hev : ∀ (K : GField), ∀ᶠ v : FinPlace ℚ in cofinite, v.Unram K)
  (ρ : ZpMatRep p (AbsGal ℚ) ι) (hc : ρ.barRep.IsContinuous) (hr : ρ.barRep.FinitelyRamified)
  (K : GField)

include hun hc

private lemma unram (v : FinPlace ℚ) (m : ℕ) (hv : v.Unram K)
    (hρ : ρ.barRep.UnramifiedAt v) :
    v.Unram (K ⊔ ρ.level m : GField) := by
  refine (hun _ _).mpr fun g hg => (ρ.proj_sup_level hc K m _).mpr ?_
  exact ⟨(hun K v).mp hv g hg, ρ.red_one_of_barRep (hρ g hg) m⟩

include hev hr

private lemma outside :
    ∃ S, ∀ m, UnramifiedOutside (K ⊔ ρ.level m : GField) S := by
  let bad := {v : FinPlace ℚ | v.Unram K ∧ ρ.barRep.UnramifiedAt v}ᶜ
  have hf : bad.Finite := (hev K).and hr
  refine ⟨(hf.image FinPlace.p).toFinset, fun m v hv => ?_⟩
  have hh : v.Unram K ∧ ρ.barRep.UnramifiedAt v := by
    by_contra h
    apply hv
    rw [Set.Finite.mem_toFinset]
    exact ⟨v, h, rfl⟩
  exact unram hun ρ hc K v m hh.1 hh.2

private lemma logRD_linear [DiscBound] :
    ∃ c : ℝ, ∀ m : ℕ, 1 ≤ m → logRD (K ⊔ ρ.level m : GField) ≤ c * m := by
  obtain ⟨S,hS⟩ := outside hun hev ρ hc hr K
  let s : ℝ := ∑ q ∈ S, log (q : ℕ)
  let n := Fintype.card ι ^ 2
  refine ⟨|log K.d + s| + n * log p, fun m hm => ?_⟩
  apply (DiscBound.upper (hS m)).trans
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : 0 < K.d := K.d_pos
  calc
    _ ≤ log ((K.d : ℝ) * ((p : ℝ) ^ m) ^ n) + s := by
      gcongr
      · exact_mod_cast (K ⊔ ρ.level m : GField).d_pos
      · exact_mod_cast ρ.d_sup_level_le hc K m
    _ = (log K.d + s) + (n * log p) * m := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
      ring
    _ ≤ _ := by
      rw [add_mul]
      gcongr
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hm))

private lemma away [AwayDiscBound] :
    ∃ c : ℝ, ∀ m : ℕ, 1 ≤ m →
      ∀ v : FinPlace (K ⊔ ρ.level m : GField), v.p.val = p →
      logRD (K ⊔ ρ.level m : GField) ≤
        (absDiffExp v.Comp : ℝ) / absRamIndex v.Comp * log p + c := by
  obtain ⟨S,hS⟩ := outside hun hev ρ hc hr K
  let b := (K ⊔ ρ.level 1 : GField).d
  refine ⟨log b + ∑ q ∈ S, log (q : ℕ), fun m hm v hv => ?_⟩
  obtain ⟨k,hk⟩ := ρ.d_sup_level_eq hc K hm
  rw [← add_assoc]
  exact AwayDiscBound.away (hS m) ⟨p, Fact.out⟩ v (Subtype.ext hv) b k hk

omit hc hr in
theorem proved [DiscBound] [AwayDiscBound] : RedBounds where
  unram_sup_level := unram hun
  outside_sup_level := outside hun hev
  logRD_sup_level r h i k := logRD_linear hun hev r h i k
  logRD_away_sup_level r h i k := away hun hev r h i k

end RedBoundsProof
end OAI.ArithmeticGeometry.Langlands.ZpMatRep
