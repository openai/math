module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror
public import OAI.NumberTheory.Langlands.BdR.Filtration
import Mathlib.RingTheory.Henselian

/-!
Pole bounds and scalar roots in BdR.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Mirror

open Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {r : Mirror p G} {I : Type}

def Level {J : Type} (Y : Matrix I J (BdR p)) (n : ℤ) := ∀ i j, Y i j ∈ BdR.fil p n

def Edge (Y : Sq p I) := Level Y 0 ∧ ¬Level Y 1

variable [PeriodRingFacts]

open BdR

open Polynomial in
private lemma root_in_plus {x : BdRPlus p} (hx : BdRPlus.theta p x ≠ 0) {d : ℕ} (hd : 0 < d) :
    ∃ a, a ^ d = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (BdRPlus.theta p x) hd
  have zn : z ≠ 0 := fun e => hx (by rw [← hz, e, zero_pow hd.ne'])
  obtain ⟨a, ha⟩ := (BdRPlus.dvr p).surjective z
  let P := X ^ d - C x
  have he : P.eval a ∈ RingHom.ker (BdRPlus.theta p) := by
    simp [P, ha, hz]
  have hu : IsUnit ((derivative P).eval a) := by
    apply (BdRPlus.dvr p).isUnit
    simp [P, derivative_X_pow, ha, hd.ne', zn]
  have : IsAdicComplete (RingHom.ker (BdRPlus.theta p)) (BdRPlus p) := by
    rw [(BdRPlus.dvr p).ker]
    exact (BdRPlus.dvr p).adic
  obtain ⟨b, hb, _⟩ := HenselianRing.is_henselian P (monic_X_pow_sub_C _ hd.ne') _ he (hu.map _)
  exact ⟨b, by simpa [P, IsRoot, sub_eq_zero] using hb⟩

lemma root_exists {x : BdR p} (hx : x ∈ fil p 0) (h : x ∉ fil p 1) {d : ℕ} (hd : 0 < d) :
    ∃ a : BdR p, a ^ d = x ∧ a ∈ fil p 0 ∧ a ∉ fil p 1 := by
  obtain ⟨x, rfl⟩ := mem_fil_zero.mp hx
  have hn : BdRPlus.theta p x ≠ 0 := by rw [← coeff_plus, ne_eq, coeff_eq_zero hx]; exact h
  obtain ⟨a, rfl⟩ := root_in_plus hn hd
  refine ⟨algebraMap _ _ a, (map_pow _ _ _).symm, plus_mem_fil _, ?_⟩
  rw [show (1 : ℤ) = 0 + 1 by rfl, ← coeff_eq_zero (plus_mem_fil _), coeff_plus]
  intro e
  exact hn (by rw [map_pow, e, zero_pow hd.ne'])

variable {x : BdR p} {Y : Sq p I}

lemma Level.smul {n m : ℤ} (hy : Level Y n) (hx : x ∈ fil p m) : Level (x • Y) (m + n) :=
  fun i j => mul_mem_fil hx (hy i j)

lemma Edge.exists {Y : Sq p I} (h : Edge Y) :
    ∃ i j, coeff p 0 (Y i j) ≠ 0 := by
  by_contra! hn
  exact h.2 (fun i j => (coeff_eq_zero (h.1 i j)).mp (hn i j))

lemma Edge.smul (h : Edge Y) (hx : x ∈ fil p 0) (hne : x ∉ fil p 1) :
    Edge (x • Y) := by
  refine ⟨by simpa only [add_zero] using h.1.smul hx, fun h₁ => ?_⟩
  obtain ⟨i, j, n⟩ := h.exists
  have := (coeff_eq_zero (mul_mem_fil hx (h.1 i j))).mpr (h₁ i j)
  rw [coeff_mul hx (h.1 i j), mul_eq_zero, or_iff_left n, coeff_eq_zero hx] at this
  exact hne this

lemma Edge.of_smul (h : Edge Y) (h' : Edge (x • Y)) :
    x ∈ fil p 0 ∧ x ∉ fil p 1 := by
  obtain ⟨i, j, n⟩ := h.exists
  obtain ⟨a, ha⟩ := mem_fil_zero.mp (h.1 i j)
  rw [← ha, coeff_plus] at n
  obtain ⟨u, rfl⟩ := (BdRPlus.dvr p).isUnit n
  refine ⟨?_, fun hx => h'.2 (by simpa only [add_zero] using h.1.smul hx)⟩
  have := mul_mem_fil (h'.1 i j) (plus_mem_fil ((u⁻¹ : Units _) : BdRPlus p))
  rwa [Matrix.smul_apply, smul_eq_mul, ← ha, mul_assoc, ← map_mul, Units.mul_inv, map_one,
    mul_one] at this

variable [Fintype I]

lemma Level.mul {n m : ℤ} {Z : Sq p I} (hy : Level Y n) (hz : Level Z m) :
    Level (Y * Z) (n + m) :=
  fun i j => Submodule.sum_mem _ fun k _ => mul_mem_fil (hy i k) (hz k j)

lemma rescale (hne : Y ≠ 0) : ∃ x : BdR p, x ≠ 0 ∧ Edge (x • Y) := by
  obtain ⟨i, j, n⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  have : Nonempty I := ⟨i⟩
  choose m hm using fun i j => BdR.exists_mem_fil (Y i j)
  have lower : Set.Nonempty {d | Level Y d} := by
    refine ⟨⨅i, ⨅j, m i j, fun i j => fil_anti p ?_ (hm i j)⟩
    exact le_trans (ciInf_le (Finite.bddBelow_range _) i) (ciInf_le (Finite.bddBelow_range _) j)
  have upper : ∃ b, ∀ z, Level Y z → z ≤ b := by
    obtain ⟨b, hb, h⟩ := exists_lead n
    refine ⟨b, fun z hz => le_of_not_gt fun hlt => h <| (coeff_eq_zero hb).mpr <|
      fil_anti p hlt (hz i j)⟩
  obtain ⟨b, hb, hg⟩ := Int.exists_greatest_of_bdd upper lower
  refine ⟨t p ^ (-b), zpow_ne_zero _ (t_ne_zero p), ?_, ?_⟩
  · simpa using hb.smul (t_zpow_mem_fil (-b))
  intro h
  have := h.smul (t_zpow_mem_fil b)
  rw [smul_smul, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (t_ne_zero p)), one_smul] at this
  exact (lt_add_one b).not_ge (hg _ this)

variable [DecidableEq I] {R : G → Sq p I} {Z : Sq p I}

omit [PeriodRingFacts] in
lemma unit_smul (u : IsUnit Y) (h : x ≠ 0) : IsUnit (x • Y) := u.smul (Units.mk0 _ h)

lemma Calm.level (h : r.Calm R Y) (u : IsUnit Y) (h' : r.Calm R Z) {n : ℤ} (l : Level Y n) :
    Level Z n := by
  obtain ⟨A, rfl⟩ : Y ∣ Z := u.dvd
  have la : Level A 0 := by
    intro i j
    have ha : ∀ᶠ g in 𝓝 1, r.op g (A i j) = A i j := by
      filter_upwards [h, h'] with g hg hg'
      rw [Matrix.map_mul, ← mul_assoc, hg] at hg'
      exact congr($(u.mul_left_cancel hg') i j)
    obtain ⟨a, e⟩ := (r.smooth _).mp ha
    rw [← e]
    exact bar_mem_fil _
  simpa using l.mul la

lemma Calm.edge (h : r.Calm R Y) (u : IsUnit Y) (h' : r.Calm R Z) (u' : IsUnit Z)
    (l : Edge Y) : Edge Z :=
  ⟨h.level u h' l.1, fun hz => l.2 (h'.level u' h hz)⟩

omit [PeriodRingFacts] in
lemma to_calm (h : r.Calm R Y) (u : IsUnit Y) (ne : Z ≠ 0)
    (hz : ∀ᶠ g in 𝓝 1, ∃ c : BdR p, R g * Z.map (r.op g) = c • Z) :
    ∃ x : BdR p, x ≠ 0 ∧ r.Calm R (x • Z) := by
  obtain ⟨A, rfl⟩ : Y ∣ Z := u.dvd
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! ha
    exact ne (by rw [show A = 0 from Matrix.ext ha, mul_zero])
  refine ⟨(A i j)⁻¹, inv_ne_zero n, ?_⟩
  filter_upwards [h, hz] with g hg hg'
  obtain ⟨c, hc⟩ := hg'
  rw [Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, hc, smul_smul, map_inv₀]
  congr 1
  rw [Matrix.map_mul, ← mul_assoc, hg, ← mul_smul_comm] at hc
  have e : r.op g (A i j) = c * A i j := congr($(u.mul_left_cancel hc) i j)
  apply mul_right_cancel₀ n
  rw [mul_assoc, ← e, inv_mul_cancel₀ ((map_ne_zero _).mpr n), inv_mul_cancel₀ n]

/-- Continuity at residue suffices to remove finite projective scalar
ambiguity near the identity. -/
def Mild (R : G → Sq p I) : Prop :=
  R 1 = 1 ∧ (∀ g, Level (R g) 0) ∧
    ∀ i j, Continuous fun g => coeff p 0 (R g i j)

open Polynomial in
lemma calm_of_root {d : ℕ} (hd : 0 < d) (h : Mild R) (hy : Edge Y)
    (e : ∀ᶠ g in 𝓝 1, ∃ c : BdR p, c ^ d = 1 ∧ R g * Y.map (r.op g) = c • Y) :
    r.Calm R Y := by
  obtain ⟨i, j, n⟩ := hy.exists
  let f (g : G) := coeff p 0 ((R g * Y.map (r.op g)) i j)
  have hf : Continuous f := by
    have expr : f = fun g => ∑ k, coeff p 0 (R g i k) * (r.i g • coeff p 0 (Y k j)) := by
      ext g
      unfold f
      rw [ Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change BdR.coeff p (0 + 0) (_ * (r.i g • Y k j)) = _
      rw [coeff_mul (h.2.1 g i k) (smul_mem_fil _ (hy.1 k j)), coeff_smul _ (hy.1 k j),
        zpow_zero, one_smul]
    rw [expr]
    exact continuous_finsetSum _ fun k _ => (h.2.2 i k).mul (r.continuous.smul continuous_const)
  have f1 : f 1 = BdR.coeff p 0 (Y i j) := by
    unfold f
    rw [h.1, one_mul, map_apply]
    change BdR.coeff p 0 (r.i 1 • _) = _
    rw [map_one, one_smul]
  let P : (QpBar p)[X] := X ^ d - C 1
  have test : ∀ᶠ g in 𝓝 1, ∀ b ∈ ({x | x ∈ P.roots} : Set _),
      f g = algebraMap _ (Cp p) b * f 1 → b = 1 := by
    refine (Set.Finite.eventually_all (Multiset.finite_toSet _)).mpr fun b _ => ?_
    by_cases hb : b = 1
    · exact Eventually.of_forall fun _ _ => hb
    have ne : f 1 ≠ algebraMap _ (Cp p) b * f 1 := by
      rw [f1]
      exact fun he => hb ((algebraMap _ (Cp p)).injective (by
        rw [map_one]
        exact mul_right_cancel₀ n (by rw [one_mul, ← he])))
    filter_upwards [(hf.tendsto 1).eventually_ne ne] with g hg he
    exact (hg he).elim
  filter_upwards [e, test] with g hg ht
  obtain ⟨c, hc, he⟩ := hg
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ P.roots, algebraMap _ _ b = c := by
    rw [← Multiset.mem_map, ← (IsAlgClosed.splits P).roots_map]
    unfold P
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      Polynomial.mem_roots (X_pow_sub_C_ne_zero hd _)]
    simp [IsRoot, hc]
  rw [he, ht b hb, map_one, one_smul]
  rw [f1]
  unfold f
  rw [he, Matrix.smul_apply, smul_eq_mul]
  simpa only [add_zero, coeff_bar] using coeff_mul (bar_mem_fil b) (hy.1 i j)

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
