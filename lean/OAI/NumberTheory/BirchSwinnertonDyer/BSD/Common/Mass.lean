module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Herbrand.Upper
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PlaceLaws

/-!
# Recovering the upper filtration from its mass function

For nonidentity g, let mass(g) be the integral on (-1,∞) of the
uniform law on the upper group, evaluated at g. Summing min(mass(g),mass(h))
over all h (counting the identity term as mass(g)) recovers the length
of the interval where g belongs to the upper group.

Thus this function determines the filtration. It computes by simple
counting in lower numbering, and pushes forward by fiberwise sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set
open scoped Classical

namespace BSD.Common

variable {G H : Type*} [Group G] [Group H]

section
variable [Finite G] [Finite H]

lemma Law.map_coset (φ : G →* H) (S : Subgroup G) (g : G) :
    (coset S g).map φ = coset (S.map φ) (φ g) := by
  let φ' : S →* S.map φ := φ.subgroupMap S
  have hs : Function.Surjective φ' := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  rw [coset, coset, ← map_uniform_of_surjective φ' hs, map_map, map_map]
  congr 1
  funext x
  exact map_mul φ _ _

lemma Law.map_subgroup (φ : G →* H) (S : Subgroup G) :
    (subgroup S).map φ = subgroup (S.map φ) := by
  rw [subgroup, map_coset, map_one]; rfl

lemma Law.subgroup_bot_apply {g : G} (hg : g ≠ 1) :
    subgroup ⊥ g = 0 := by simp [point_apply,hg]
end


namespace Herbrand

/-- Mass function (junk value at one). -/
def mass [Finite G] (U : ℝ → Subgroup G) (g : G) : ℝ :=
  ∫ r in Ioi (-1 : ℝ), Law.subgroup (U r) g

lemma mass_nonneg [Finite G] (U : ℝ → Subgroup G) (g : G) :
    0 ≤ mass U g :=
  integral_nonneg fun _ ↦ Law.nonneg _ _

namespace IsUpper

variable {U : ℝ → Subgroup G}

lemma integrable_mass [Finite G] (h : IsUpper U) {g : G} (hg : g ≠ 1) :
    IntegrableOn (fun r ↦ Law.subgroup (U r) g) (Ioi (-1 : ℝ)) :=
  h.integrableOn_Ioi (fun S ↦ Law.subgroup S g) (Law.subgroup_bot_apply hg) _

lemma integral_expect [Fintype G] (h : IsUpper U)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : G → E) (hf : f 1 = 0) :
    ∫ r in Ioi (-1 : ℝ), (Law.subgroup (U r)).expect f =
      ∑ g, mass U g • f g := by
  simp_rw [Law.expect_eq]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun g _ ↦ ?_)
    rw [integral_smul_const]
    rfl
  · intro g _
    by_cases hg : g = 1
    · simp [hg,hf]
    · exact (h.integrable_mass hg).smul_const _


lemma mass_map [Fintype G] [Finite H] (h : IsUpper U) (φ : G →* H)
    (g : H) (hg : g ≠ 1) [DecidableEq H] :
    mass (fun r ↦ (U r).map φ) g = ∑ x with φ x = g, mass U x := by
  simp_rw [mass, ← Law.map_subgroup, Law.map_apply]
  rw [h.integral_expect _ (by simp [hg.symm])]
  simp [Finset.sum_filter,mass]

section
variable [Finite G]

omit [Finite G] in
private lemma comparable (h : IsUpper U) (g x : G) :
    (∀ r, g ∈ U r → x ∈ U r) ∨ (∀ r, x ∈ U r → g ∈ U r) := by
  by_cases a : ∀ r, g ∈ U r → x ∈ U r
  · exact Or.inl a
  push Not at a
  obtain ⟨r,hg,hx⟩ := a
  exact Or.inr fun s hx' ↦ h.anti (le_of_not_ge fun hs ↦ hx (h.anti hs hx')) hg

private lemma mass_le (h : IsUpper U) {g x : G} (hg : g ≠ 1) (hx : x ≠ 1)
    (he : ∀ r, g ∈ U r → x ∈ U r) :
    mass U g ≤ mass U x := by
  apply integral_mono (h.integrable_mass hg) (h.integrable_mass hx)
  intro r
  by_cases h' : g ∈ U r
  · simp [Law.subgroup_apply, h', he r h']
  · simpa [Law.subgroup_apply, h'] using (Law.subgroup (U r)).nonneg x


private lemma mass_restrict (h : IsUpper U) {g : G} (hg : g ≠ 1) (x : G) [DecidableEq G] :
    ∫ r in Ioi (-1 : ℝ), (if g ∈ U r then Law.subgroup (U r) x else 0) =
      if x = 1 then mass U g else min (mass U g) (mass U x) := by
  by_cases a : ∀ r, g ∈ U r → x ∈ U r
  · have e (r) : (if g ∈ U r then Law.subgroup (U r) x else 0) =
        Law.subgroup (U r) g := by
      split
      · rename_i hr; simp [Law.subgroup_apply, hr, a r hr]
      · rename_i hr; simp [Law.subgroup_apply, hr]
    simp_rw [e]
    split
    · rfl
    · rw [min_eq_left (h.mass_le hg ‹_› a)]; rfl
  · have hx : x ≠ 1 := by rintro rfl; exact a (fun _ _ ↦ Subgroup.one_mem _)
    have b := (h.comparable g x).resolve_left a
    rw [_root_.ite_eq_right hx, min_eq_right (h.mass_le hx hg b)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp
    split
    · rfl
    · rename_i hr; simp [Law.subgroup_apply, mt (b r) hr]

private def cut (g : G) (S : Subgroup G) : ℝ := if g ∈ S then 1 else 0

private lemma integ_cut (h : IsUpper U) {g : G} (hg : g ≠ 1) :
    IntegrableOn (cut g ∘ U) (Ioi (-1 : ℝ)) :=
  h.integrableOn_Ioi (cut g) (by simp [cut,hg]) _


private lemma length_iff (h : IsUpper U) {g : G} (hg : g ≠ 1)
    {r : ℝ} (hr : -1 < r) :
    g ∈ U r ↔ r + 1 ≤ ∫ t in Ioi (-1 : ℝ), cut g (U t) := by
  let f t := cut g (U t)
  have split (s : ℝ) (hs : -1 ≤ s) :
      (∫ t in Ioi (-1 : ℝ), cut g (U t)) =
      (∫ t in Ioc (-1) s, f t) + ∫ t in Ioi s, f t := by
    rw [← Ioc_union_Ioi_eq_Ioi hs]
    exact setIntegral_union (by grind) measurableSet_Ioi
      ((h.integ_cut hg).mono_set Ioc_subset_Ioi_self)
      ((h.integ_cut hg).mono_set (Ioi_subset_Ioi hs))
  have length (s : ℝ) (hs : -1 ≤ s) :
      (∫ _t in Ioc (-1) s, (1 : ℝ)) = s + 1 := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith)]
    simp
  constructor
  · intro a
    rw [split r hr.le, setIntegral_congr_fun measurableSet_Ioc
      (g := fun _ ↦ (1 : ℝ)) (show EqOn f _ (Ioc (-1) r) from fun _ ht ↦
        _root_.ite_eq_left (h.anti ht.2 a)), length r hr.le]
    refine le_add_of_nonneg_right (integral_nonneg fun _ ↦ ?_)
    simp only [f,cut]; split <;> norm_num

  · contrapose!
    intro a
    obtain ⟨s₀,hs₀,he⟩ := h.locally_left r
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hs₀ hr)
    obtain ⟨hs₁,hs₂⟩ := max_lt_iff.mp hs
    have b : g ∉ U s := by rw [he s ⟨hs₁,hs'.le⟩]; exact a
    rw [split s hs₂.le, setIntegral_congr_fun measurableSet_Ioi
      (g := fun _ ↦ (0 : ℝ)) (show EqOn f _ (Ioi s) from fun t ht ↦
        _root_.ite_eq_right (fun hm ↦ b (h.anti (le_of_lt ht) hm))), integral_zero, add_zero]
    apply lt_of_le_of_lt _ (show s+1 < r+1 from by linarith)
    rw [← length s hs₂.le]
    refine integral_mono (h.integrableOn_Ioc (cut g) _ _) (integrable_const _) ?_
    intro
    simp only [f,cut]; split <;> norm_num

end

/-- Recover membership from the mass function. -/
lemma mem_iff [Fintype G] (h : IsUpper U) {g : G} (hg : g ≠ 1)
    {r : ℝ} (hr : -1 < r) [DecidableEq G] :
    g ∈ U r ↔ r + 1 ≤ ∑ x : G,
      if x = 1 then mass U g else min (mass U g) (mass U x) := by
  rw [h.length_iff hg hr]
  have e (S : Subgroup G) :
      cut g S = ∑ x, if g ∈ S then Law.subgroup S x else 0 := by
    by_cases hg : g ∈ S <;> simp [hg,cut]
  simp_rw [e]
  rw [integral_finsetSum]
  · simp_rw [h.mass_restrict hg]
  · exact fun x _ ↦ h.integrableOn_Ioi (fun S ↦ if g ∈ S then Law.subgroup S x else 0) (by simp [hg]) _


lemma eq_of_mass [Finite G] (h : IsUpper U) {V : ℝ → Subgroup G} (h' : IsUpper V)
    (he : ∀ g ≠ 1, mass U g = mass V g) :
    U = V := by
  let := Fintype.ofFinite G
  have help (r : ℝ) (hr : -1 < r) : U r = V r := by
    ext g
    by_cases hg : g = 1
    · simp [hg]
    rw [h.mem_iff hg hr,h'.mem_iff hg hr,he g hg]
    apply iff_of_eq; congr 1
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    split
    · rfl
    · rw [he x ‹_›]
  funext r
  by_cases hr : r ≤ 0
  · rw [h.nonpos hr,h'.nonpos hr]; exact help _ (by norm_num)
  exact help _ (by linarith)

end IsUpper

/-- Number of lower groups containing g (set to zero at the identity). -/
def jump (L : ℕ → Subgroup G) (g : G) : ℕ := sInf {i | g ∉ L i}

@[simp] lemma jump_one (L : ℕ → Subgroup G) : jump L 1 = 0 := by
  simp [jump]

lemma jump_of_notMem {L : ℕ → Subgroup G} {g : G} (h : g ∉ L 0) :
    jump L g = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (show 0 ∈ {i | g ∉ L i} from h))

namespace IsLower

variable {L : ℕ → Subgroup G}


lemma lt_jump (h : IsLower L) {g : G} (hg : g ≠ 1) (i : ℕ) :
    i < jump L g ↔ g ∈ L i := by
  have hn : g ∉ L (jump L g) := by
    obtain ⟨n,hn⟩ := h.eventually_bot.exists
    exact Nat.sInf_mem (show {i | g ∉ L i}.Nonempty from ⟨n,by simpa [hn]⟩)
  constructor
  · intro a
    by_contra b
    exact a.not_ge (Nat.sInf_le (show i ∈ {i | g ∉ L i} from b))
  · intro a
    exact lt_of_not_ge fun b ↦ hn (h.anti b a)

lemma mass_eq [Finite G] (h : IsLower L) {g : G} (hg : g ≠ 1) :
    mass (upper L) g = (jump L g : ℝ) / Nat.card (L 0) := by
  rw [mass, h.integral (fun S ↦ Law.subgroup S g) (Law.subgroup_bot_apply hg),
    tsum_eq_sum (s := Finset.range (jump L g))]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ (Nat.card (L 0) : ℝ)⁻¹)]
    · simp [div_eq_mul_inv]
    · intro i hi
      rw [Law.subgroup_apply, _root_.ite_eq_left ((h.lt_jump hg i).mp (Finset.mem_range.mp hi)), smul_eq_mul]
      have : (Nat.card (L i) : ℝ) ≠ 0 := by simp [NeZero.ne]
      field_simp
  · intro i hi
    rw [Law.subgroup_apply, _root_.ite_eq_right (by rwa [← h.lt_jump hg, ← Finset.mem_range]), smul_zero]

end IsLower
end Herbrand
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
