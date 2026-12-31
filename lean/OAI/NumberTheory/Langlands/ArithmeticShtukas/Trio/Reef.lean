module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Pivot
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Patches by cyclotomic truncation
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

open Border Cyc

abbrev spin := ℤ_[c.d.p]ˣ

/-- The patch for g consists of times in a coset tagged by g⁻¹
(because tracks see the inverse rotation). -/
def tag (n : ℕ) (g : c.spin) := (trunc _ n g)⁻¹

def zone (n : ℕ) (g : c.spin) : Set c.T.Z :=
  {z | c.d.chip n z.2 = c.tag n g}

lemma closed_zone (n : ℕ) (g : c.spin) : IsClosed (c.zone n g) := by
  let v := fun z : c.T.Z => (c.d.chi z.2).val - (g⁻¹).val
  have e : c.zone n g = {z | v z ∈ RingHom.ker (PadicInt.toZModPow n)} := by
    ext z
    simp only [v,Set.mem_ofPred_eq,RingHom.mem_ker,map_sub,sub_eq_zero]
    change _ ↔ (c.d.chip n z.2).val = (trunc _ n g⁻¹).val
    rw [map_inv,← Units.ext_iff]
    exact .rfl
  simp_rw [e, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact isClosed_le ((Units.continuous_val.comp
    (c.d.chi.continuous.comp continuous_snd)).sub continuous_const).norm continuous_const

abbrev zone_meas (n) (g) := (c.closed_zone n g).measurableSet

lemma card_pos (n) : 0 < ((c.D.patch n).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨_,c.D.one_mem n⟩

namespace Ribbon
variable {c} (r : c.Ribbon) (n : ℕ)

def reef (g : c.spin) (a) := (r.b.layer a).restrict (c.zone_meas n g)

lemma turn {h} (hh : h ∈ c.d.good) {g g'} (e : c.tag n g * c.d.chip n h = c.tag n g') (a) :
    (r.reef n g a).right (1,h) = r.reef n g' a := by
  ext z
  simp only [Profile.right_apply, reef, Profile.coe_restrict]
  have iff : z * (1,h)⁻¹ ∈ c.zone n g ↔ z ∈ c.zone n g' := by
    simp [zone, ← e, mul_inv_eq_iff_eq_mul]
  by_cases m : z ∈ c.zone n g'
  · rw [Set.indicator_of_mem m, Set.indicator_of_mem (iff.mpr m),
      ← Profile.right_apply,r.stable.right hh]
  · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem (mt iff.mp m)]

lemma balance (a) (g g') : (r.reef n g a).mass = (r.reef n g' a).mass := by
  obtain ⟨h,hh,eq⟩ := c.v.lifts (g*g'⁻¹)
  have e : c.tag n g * c.d.chip n h = c.tag n g' := by
    change _ * trunc _ n (c.d.chi h) = _
    simp [tag,eq]
  rw [← turn r n hh e, Profile.mass_right]

lemma total (a) : ∑ g ∈ c.D.patch n, r.reef n g a = r.b.layer a := by
  ext z
  obtain ⟨g,hg,e⟩ := patch_bij.surjOn (Set.mem_univ (c.d.chip n z.2)⁻¹)
  rw [Profile.sum_apply, Finset.sum_eq_single_of_mem g hg]
  · rw [reef,Profile.coe_restrict,Set.indicator_of_mem]
    simp [zone,tag,e]
  intro g' hg' h
  rw [reef,Profile.coe_restrict,Set.indicator_of_notMem]
  intro m
  exact h (patch_bij.injOn hg' hg (by rw [e,m]; exact inv_inv _ |>.symm))

def patch (g : c.spin) (a : ℝ) : c.Plate :=
  ⟨r.reef n g a,n,fun {h} hh => r.turn n hh.1 (by
    rw [show c.d.chip n h = 1 from hh.2,mul_one]) a⟩

lemma lesser (g a) : r.patch n g a ≤ r.panel a := by
  intro z
  change r.reef n g a z ≤ r.b.layer a z
  rw [reef,Profile.coe_restrict]
  by_cases h : z ∈ c.zone n g
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact (r.b.layer a).nonneg z

lemma mass (g a) :
    (r.patch n g a).f.mass = (r.panel a).f.mass / (c.D.patch n).card := by
  change (r.reef n g a).mass = (r.b.layer a).mass / _
  rw [eq_div_iff (c.card_pos n).ne',← r.total n,Profile.mass_sum,mul_comm]
  exact (Finset.sum_eq_card_nsmul (fun g' _ => r.balance n a g' g)).trans
    (nsmul_eq_mul _ _) |>.symm

lemma support (g a z) (hz : (r.patch n g a).f z ≠ 0) :
    z ∈ r.b.cell ∧ z ∈ c.zone n g := by
  change r.reef n g a z ≠ 0 at hz
  rw [reef,Profile.coe_restrict] at hz
  by_cases h : z ∈ c.zone n g
  · rw [Set.indicator_of_mem h] at hz
    exact ⟨by_contra fun e => hz (r.b.outside e _),h⟩
  · exact (hz (Set.indicator_of_notMem h _)).elim

end Ribbon

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
