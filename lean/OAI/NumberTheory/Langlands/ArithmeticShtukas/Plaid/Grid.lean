module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.Fringe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Combining the scales

Tag grid at n⁻⁵, later strip tolerance n⁻¹⁰, rectangle tiles n⁻¹¹.
The extraction modulus n⁴ thus beats grid diameters (even after
conjugation).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open Set Filter MeasureTheory Topology
open scoped Pointwise

variable {A : Type} {d : ℕ} [Group A] [TopologicalSpace A] [MeasurableSpace A]

noncomputable section

def scale (n : ℕ) : ℝ := (n : ℝ)⁻¹

lemma shrinks : Tendsto scale atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop

lemma positive : ∀ᶠ n in atTop, 0 < scale n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold scale
  positivity

lemma decays (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun n => scale n ^ k) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa [hk] using shrinks.pow k,positive.mono fun _ h => pow_pos h k⟩

variable [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
  [SecondCountableTopology A] [BorelSpace A] {μ : Measure A} [μ.IsHaarMeasure]
  {C : CubeChart A d} {l : A → ℝ}
  [Plaque.Tiling] {s : Jordan μ}

namespace Pitch

lemma tiles (p : Pitch μ C l) (s : Jordan μ) :
    ∀ᶠ n : ℕ in atTop, ∃ t : Finpartition s, t.parts.card ≤ n ^ (11*d+1) ∧
      Tight l (2*scale n ^ 11) t := by
  have decay := decays 11 (by decide)
  obtain ⟨N,t,hN,-,ev⟩ := p.weave s decay
  have limit := hN.mul shrinks
  rw [mul_zero] at limit
  filter_upwards [limit.eventually (eventually_lt_nhds C.pos), ev, eventually_gt_atTop 0,
      (decay.mono_right nhdsWithin_le_nhds).eventually (eventually_lt_nhds zero_lt_one)]
    with n bound h hn small
  refine ⟨t n,h.2.trans ?_, fun a ha => ?_⟩
  · have pos : 0 < (n : ℝ) := by positivity
    unfold CubeChart.mass scale at bound
    rw [← pow_mul, mul_assoc, mul_assoc, ← pow_succ, inv_pow, ← mul_assoc, ← div_eq_mul_inv,
      div_lt_iff₀ (by positivity), mul_comm C.c, mul_lt_mul_iff_left₀ C.pos] at bound
    exact_mod_cast bound.le
  · obtain ⟨z,hz⟩ := h.1 a ha
    refine ⟨z,fun x hx => (hz x hx).trans ?_⟩
    have : 0 ≤ scale n := by unfold scale; positivity
    nlinarith [pow_nonneg this 11]

def offsets (X Y : Jordan μ) := (closure (X : Set A))⁻¹ * closure (Y : Set A)

lemma pairs (p : Pitch μ C l) (s U V : Jordan μ)
    (sub : offsets U V ⊆ interior (s : Set A)) :
    ∀ᶠ n : ℕ in atTop, ∃ u : Finpartition U, ∃ v : Finpartition V,
      u.parts.card ≤ n ^ (11*d+1) ∧ v.parts.card ≤ n ^ (11*d+1) ∧
      ∀ X ∈ u.parts, ∀ Y ∈ v.parts, offsets X Y ⊆ interior (s : Set A) ∧
        ∀ x ∈ offsets X Y, ∀ y ∈ offsets X Y, l (y⁻¹*x) < scale n ^ 10 := by
  obtain ⟨B,hB,conj⟩ := p.conjugation _ s.isJordan.compact
  have ev : ∀ᶠ n in atTop, 8*(B+2)*scale n < 1 :=
    (shrinks.const_mul _).eventually (eventually_lt_nhds (by simp))
  filter_upwards [ev,positive,p.tiles U,p.tiles V] with n small pos hu hv
  obtain ⟨u,cu,tu⟩ := hu
  obtain ⟨v,cv,tv⟩ := hv
  refine ⟨u,v,cu,cv,fun X hX Y hY => ?_⟩
  have sub' : offsets X Y ⊆ interior (s : Set A) :=
    (mul_subset_mul (inv_subset_inv.mpr (closure_mono (u.le hX)))
      (closure_mono (v.le hY))).trans sub
  refine ⟨sub',fun x hx y hy => ?_⟩
  have ys := subset_closure (interior_subset (sub' hy))
  obtain ⟨a,ha,b,hb,ex⟩ := hx
  obtain ⟨a',ha',b',hb',ey⟩ := hy
  have : y⁻¹*x = y⁻¹*(a*a'⁻¹)*y * (b'⁻¹*b) := by rw [← ex,← ey]; simp [mul_assoc]
  rw [this]
  calc
    _ ≤ _ := p.right _ _
    _ ≤ B * (4 * (2 * scale n ^ 11)) + 2 * (4 * (2 * scale n ^ 11)) := by
      apply add_le_add
      · refine (conj y ys _).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
        simpa using tu.diam p X hX a⁻¹ a'⁻¹ ha ha'
      · exact mul_le_mul_of_nonneg_left (tv.diam p Y hY _ _ hb' hb) (by norm_num)
    _ < _ := by linarith [mul_lt_mul_of_pos_right small (pow_pos pos 10)]

lemma collar (p : Pitch μ C l) (t : ℕ → Finpartition s) (v : ℕ → Jordan μ)
    (sub : ∀ n, v n ≤ s) (cost : Tendsto (fun n => μ.real (v n)) atTop (𝓝 0))
    (f : ∀ᶠ n in atTop, Fringe l (scale n ^ 10) (t n) (v n)) :
    Collar s t := by
  classical
  intro P
  obtain ⟨w,sub',cost',f'⟩ := p.static_strip P (decays 10 (by decide))
  refine ⟨fun n => v n ⊔ w n,fun n => sup_le (sub _) (sub' _),?_,fun U V h => ⟨11*d+1,?_⟩⟩
  · have := cost.add cost'
    rw [zero_add] at this
    exact squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le ..) this
  · filter_upwards [p.pairs s U V h,f,f'] with n pairs hf hf'
    obtain ⟨u,z,cu,cz,g⟩ := pairs
    refine ⟨u,z,cu,cz,fun X hX Y hY => ?_⟩
    obtain ⟨small,diam⟩ := g X hX Y hY
    refine or_iff_not_imp_left.mpr fun hn => ?_
    obtain ⟨x,hx,bad⟩ := not_subset.mp hn
    obtain ⟨a,ha,A₁⟩ := hf x (small hx) (fun hv => bad (interior_mono subset_union_left hv))
    obtain ⟨b,hb,A₂⟩ := hf' x (small hx) (fun hw => bad (interior_mono subset_union_right hw))
    have sub : offsets X Y ⊆ interior (↑(a ⊓ b) : Set A) := by
      rw [Jordan.coe_inf, interior_inter]
      intro y hy
      exact ⟨A₁ y (small hy) (diam x hx y hy), A₂ y (small hy) (diam x hx y hy)⟩
    refine ⟨_,?_,sub⟩
    rw [Finpartition.parts_inf]
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩⟩
    intro e
    rw [e] at sub
    exact Jordan.notMem_bot _ (interior_subset (sub hx))

public lemma texture (p : Pitch μ C l) : Texture l μ := by
  refine ⟨open_component p.ok.toLocal,fun r hr => ?_⟩
  obtain ⟨s,full,cs,mem,sub⟩ := full_mini μ r hr
  obtain ⟨t,tidy,tight,v,hv,cost,f⟩ := p.dynamic_strip s (decays 5 (by decide))
  simp only [← pow_mul] at f
  refine ⟨s,cs,mem,sub,t,⟨fun n => tidy n full, fun T hT => ?_⟩,p.collar t v hv cost f⟩
  obtain ⟨B,hB,conj⟩ := p.conjugation _ (cs.inv.mul hT)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tight.and (eventually_gt_atTop 0))
  let e n := B * (4 * (scale n + scale n^6))
  refine ⟨fun n => if N ≤ n then e n else (n : ℝ)^4,?_,?_⟩
  · have t : Tendsto e atTop (𝓝 0) := by
      simpa using ((shrinks.add (shrinks.pow 6)).const_mul 4).const_mul B
    apply t.congr'
    filter_upwards [eventually_ge_atTop N] with n hn using (ite_eq_left hn).symm
  · intro n g hg a ha x hx y hy
    dsimp only
    split
    · rename_i hn
      obtain ⟨tag,pos⟩ := hN n hn
      rw [show g⁻¹*x*y⁻¹*g = (y⁻¹*g)⁻¹ * (y⁻¹*x) * (y⁻¹*g) by simp [mul_assoc]]
      specialize conj _ (mul_mem_mul (inv_mem_inv.mpr ((t n).le ha hy)) hg) (y⁻¹*x)
      have diam := tag.diam p a ha y x (subset_closure hy) (subset_closure hx)
      apply le_trans (mul_le_mul_of_nonneg_left
        (conj.trans (mul_le_mul_of_nonneg_left diam hB.le)) (by positivity))
      apply le_of_eq
      unfold e scale
      field_simp
    · exact mul_le_of_le_one_right (by positivity) (p.cap _)

end Pitch
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
