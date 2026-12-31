module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.Contained
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile
import OAI.ArithmeticGeometry.Langlands.BracketInclusion

/-!
# Spectral capacity: digit agreement

Demanding a ball that's already available in spectral capacity means that,
at slightly smaller depth, it is implied by finitely many strict digit
bounds nearby. Apply the implication to the vector projected to a single
cell. Hence the actual digit profiles agree exactly with capacity depths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped ENNReal Topology
open Reading DigitRing

variable {p : ℕ} [Fact p.Prime]

lemma depth_between (p : ℕ) [Fact p.Prime] {x y : ℝ≥0∞} (h : x < y) :
    ∃ r : ℚ, x < ENNReal.ofReal (r * Real.log p) ∧ ENNReal.ofReal (r * Real.log p) < y := by
  obtain ⟨b,hx,hy⟩ := exists_between h
  have hxb := ENNReal.toReal_strict_mono (hy.trans_le le_top).ne hx
  obtain ⟨r,hr,hb⟩ := exists_depth_btwn p hxb
  exact ⟨_, (ENNReal.lt_ofReal_iff_toReal_lt (h.trans_le le_top).ne).mpr hr,
    (le_trans (ENNReal.ofReal_le_ofReal hb.le) ENNReal.ofReal_toReal_le).trans_lt hy⟩

lemma depth_le (p : ℕ) [Fact p.Prime] {x y : ℝ≥0∞}
    (h : ∀ r : ℚ, ENNReal.ofReal (r * Real.log p) < x → ENNReal.ofReal (r * Real.log p) ≤ y) :
    x ≤ y := by
  by_contra! hg
  obtain ⟨_,h₁,h₂⟩ := depth_between p hg
  exact h₁.not_ge (h _ h₂)

namespace Spectrum

open ArithmeticGeometry.Langlands

variable {X : Type} [Finite X]
variable {N L : Type} {holds : Book N → Set L → Prop} (S : Spectrum p holds)
local notation "R" => AinfC p
local notation "W" t:max => DigitRing p (S.A t)

variable (a : Apt N) (t : ℝ) (x : L → X)
local notation "D" => S.cutData t a

/-- Weight vector projected to one cell. -/
def localWeight (c : Cell Plane) (i : X) : W t :=
  (S.digitCuts t a).proj c (S.weigh t x i)

lemma free_of_offers {q} {w : DigitRow p X} {r}
    (h : S.Offers a t x q w r) :
    S.capacity a t x q (w.reading.ball (r * Real.log p)) = 0 := by
  rw [capacity_def]
  exact Capacity.gen_eq_zero
    (fun i : Σ w, {r // S.Offers a t x q w r} =>
      i.1.reading.ball (i.2.val * Real.log p)) ⟨w,r,h⟩

variable [DigitLaws]

lemma proj_evalDigit (c) (y : X → R) :
    (S.digitCuts t a).proj c (S.evalDigit t x y) =
      ∑ᶠ i, y i • S.localWeight a t x c i := by
  let := Fintype.ofFinite X
  simp_rw [evalDigit_apply, finsum_eq_sum_of_fintype, map_sum, (D).digitProj_smul]
  rfl

lemma contained_digit (c) (k) (y : X → R) (r : ℚ) :
    Contained (S.localWeight a t x c) ((digit k y).ball (r * Real.log p)) ↔
    ENNReal.ofReal (r * Real.log p) ≤
      depth k ((S.digitCuts t a).proj c (S.evalDigit t x y)) := by
  have ht : Torsion p (boxRect p k r) :=
    ⟨k,fun z => Ideal.mul_mem_right z _ (boxRect_pow p k r)⟩
  simp only [digit,slice_digit,contained_ideal flat ht,depth_rect,proj_evalDigit]

private def Near (q : Plane) (U : Submodule R (X → R)) : Prop :=
  ∃ c : Cell Plane, q ∈ c ∧
    (∀ z ∈ c, S.capacity a t x z U = 0) ∧
    ∀ d ≤ c, Contained (S.localWeight a t x d) U

private lemma offers_near {q} {w : DigitRow p X} {r}
    (h : S.Offers a t x q w r) :
    Near S a t x q (w.reading.ball (r * Real.log p)) := by
  obtain ⟨c,hq,hc⟩ := (D).lt_digitProfile_iff.mp h
  exact ⟨c,hq,
    fun _ hz => S.free_of_offers a t x (hc.trans_le ((D).depth_le_digitProfile _ _ hz)),
    fun d hd => (S.contained_digit ..).mpr
      (hc.le.trans ((D).depth_digitProj_mono _ hd _))⟩

private lemma inf_near {q} {ι : Type} (U : ι → Submodule R (X → R))
    (ht : ∀ i, Torsion p (U i)) (h : ∀ i, Near S a t x q (U i)) (s : Finset ι) :
    Near S a t x q (s.inf U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact ⟨⊤, by simp, fun _ _ => Capacity.top _, fun _ _ => contained_top _⟩
  | insert i s _ ih =>
    obtain ⟨c,hc,h₁,h₂⟩ := ih
    obtain ⟨d,hd,g₁,g₂⟩ := h i
    rw [Finset.inf_insert,inf_comm]
    exact ⟨c ⊓ d,⟨hc,hd⟩,fun z hz =>
      (Capacity.inf_eq_zero ..).mpr ⟨h₁ z hz.1,g₁ z hz.2⟩,
      fun _ he => contained_inf flat (ht i)
        (h₂ _ (he.trans inf_le_left)) (g₂ _ (he.trans inf_le_right))⟩

private lemma approx_near {q V b} (h : S.capacity a t x q V < b) :
    ∃ U, Near S a t x q U ∧ boxOut p U V < b := by
  rw [capacity_def,Capacity.gen_apply,iInf_lt_iff] at h
  obtain ⟨s, hs⟩ := h
  refine ⟨_, S.inf_near a t x _ (fun _ => (valid_digit ..).torsion _)
    (fun i => ?_) s, hs⟩
  exact S.offers_near a t x (w := i.1) i.2.property

lemma usc (U) : UpperSemicontinuous (fun q => S.capacity a t x q U) := by
  intro q _ h
  obtain ⟨V,⟨c,hc,g,-⟩,hb⟩ := S.approx_near a t x h
  filter_upwards [c.isOpen.mem_nhds hc] with z hz
  exact ((S.capacity a t x z).le_boxOut (g z hz) U).trans_lt hb

private lemma profile_near {q} {u : Reading p X} (hu : u.Valid)
    {r : ℚ} (h : ENNReal.ofReal (r * Real.log p) < S.profile a t x u q) :
    Near S a t x q (u.ball (r * Real.log p)) := by
  obtain ⟨e,hi,h'⟩ := depth_between p h
  have hd : r < e := by
    by_contra! hh
    exact hi.not_ge (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hh) (boxLog_pos p).le))
  have pos : 0 < ENNReal.ofReal ((e-r : ℚ) * Real.log p) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Rat.cast_pos.mpr (sub_pos.mpr hd)) (boxLog_pos p))
  obtain ⟨U,⟨c,hc,g,g'⟩,hs⟩ := S.approx_near a t x (((S.le_profile hu).mp h'.le).trans_lt pos)
  have le : U ≤ u.ball (r * Real.log p) := by
    obtain ⟨k,hk⟩ := hu.torsion (e * Real.log p)
    intro z hz
    simpa [sub_mul] using (hu.bracket (sub_pos.mpr hd).le).mp
      (boxBracket_smul_mem k hz (hk z) hs)
  exact ⟨c,hc, fun z hz => nonpos_iff_eq_zero.mp
    (((S.capacity a t x z).anti le).trans_eq (g z hz)),
    fun d hd => (g' d hd).mono le⟩

lemma lsc {u : Reading p X} (hu : u.Valid) :
    LowerSemicontinuous (S.profile a t x u) := by
  intro q _ h
  obtain ⟨r,hi,h'⟩ := depth_between p h
  obtain ⟨c,hc,g,-⟩ := S.profile_near a t x hu h'
  filter_upwards [c.isOpen.mem_nhds hc] with z hz
  exact hi.trans_le ((S.le_profile hu).mpr (g z hz))

/-- Exact agreement with the digit profile. -/
lemma agreement (k) (y : X → R) (q) :
    S.profile a t x (digit k y) q = S.digitProfile a k (S.evalDigit t x y) q := by
  apply le_antisymm
  · refine depth_le p fun r hr => ?_
    obtain ⟨c,hc,-,g⟩ := S.profile_near a t x (valid_digit k y) hr
    exact ((S.contained_digit ..).mp (g c le_rfl)).trans ((D).depth_le_digitProfile _ _ hc)
  · exact depth_le p fun r hr => (S.le_profile (valid_digit k y)).mpr
      (S.free_of_offers a t x (w := ⟨k,y⟩) hr)

/-- Criterion via actual containment, for a whole cell. -/
lemma contained_cell (c) {u : Reading p X} (hu : u.Valid) (r : ℚ) :
    Contained (S.localWeight a t x c) (u.ball (r * Real.log p)) ↔
    ∀ q ∈ c, ENNReal.ofReal (r * Real.log p) ≤ S.profile a t x u q := by
  obtain ⟨ι,_,k,y,e⟩ := hu.model' (r * Real.log p)
  simp_rw [S.le_profile hu,e _ le_rfl, contained_iInf flat
    (fun i => (valid_digit (k i) (y i)).torsion _), Capacity.iInf_eq_zero,
    S.contained_digit, ← S.le_profile (valid_digit ..), S.agreement]
  exact ⟨fun h q hq i => (h i).trans ((D).depth_le_digitProfile _ _ hq),
    fun h i => (D).digit_glue (.of_forall fun q hq => h q hq i) (fun hq => h 0 hq i)⟩

end Spectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
