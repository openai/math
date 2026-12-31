module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Reach
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CoreAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SuccessiveAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Stairs

/-!
# Lower estimate for one placed test
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource.Good

open FiniteTest

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ} [T2Space G] [SecondCountableTopology G]
  [GermSpecAPI] {k : KernelSource R G} {w : ℝ} {A : R.Bundle}

variable {i : Request G A} (z y : TimeGroup G) (X : ℝ → A.Cut)

omit [T2Space G] [SecondCountableTopology G] in
private lemma eventually_allows (k : KernelSource R G) (w : ℝ)
    (hs : s.Valid m) {e : ℝ} (he : s.Reach m i e) :
    ∀ᶠ F in k.focusing w z,
      ∀ (U : Profile.Cell G) (t : ℝ), 0 < t → (∀ u ∈ U, t ≤ i.f.right y u) →
        Allows s m F U t A X (fun n => s.act A (y*tauBack n) i.target)
          (fun n => gap (X n) (s.act A z i.target) + e) := by
  obtain ⟨he,S,ho,hS,T,hT,hf,h⟩ := he
  have hu : ∀ᶠ x in 𝓝 z, ∀ u ∈ tsupport i.f, z*x⁻¹*u ∈ S := by
    let f (p : TimeGroup G × TimeGroup G) := z*p.1⁻¹*p.2
    obtain ⟨U,V,hU,_,hz,hV,h⟩ := generalized_tube_lemma
      (isCompact_singleton (x := z)) i.f.hasCompactSupport
      (ho.preimage (show Continuous f by unfold f; fun_prop)) (by
        rintro ⟨x,u⟩ ⟨rfl,hu⟩
        simpa [f] using hS hu)
    exact mem_of_superset (hU.mem_nhds (hz rfl)) (fun x hx u hu => @h (x,u) ⟨hx,hV hu⟩)
  have hv : ∀ᶠ x in 𝓝 z, scale x ≤ 4/3 * scale z :=
    (continuous_scale.tendsto z).eventually (ge_mem_nhds (by linarith [scale_pos z]))
  have hF := k.aims_focusing w z
  filter_upwards [hF.support (hu.and hv), hF.le hT] with F hF hsmall
  intro U t ht hw
  let Z := s.act A z i.target
  refine ⟨fun _ => add_nonneg (gap_nonneg ..) he, ⟨A.rank + e, fun _ =>
    add_le_add (A.cut_gap_le ..) le_rfl⟩, 3/2, by norm_num, ?_⟩
  intro γ hγ u hu α ha ha' b hlo hhi
  let θ := γ.theta s
  have hy := scale_pos (u*θ)
  have hb := (mul_pos hy (add_pos ha ht)).trans_le hlo
  have hd := mul_pos hs.pos hb
  have ht' : t ≤ i.f (u*y⁻¹) := hw u hu
  obtain ⟨hx,hx'⟩ := hF (show u*θ ∈ Function.support F from (ha.trans_le ha').ne')
  have hz : z * (y * θ)⁻¹ ∈ S := by
    simpa [mul_assoc] using hx (u*y⁻¹) (subset_closure
      (show u*y⁻¹ ∈ Function.support i.f from (ht.trans_le ht').ne'))
  have hd' : m*b ≤ m * (4 * scale z * T) :=
    mul_le_mul_of_nonneg_left (hhi.trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul hx'
        (add_le_add (ha'.trans (hsmall _)) (ht'.trans (hf _)))
        (add_pos ha ht).le (hy.le.trans hx')) (by norm_num)).trans_eq (by ring))) hs.pos.le
  have hl : (γ.lim fun j => gap (X j.1) Z + e) = (γ.lim fun j => gap (X j.1) Z) + e :=
    ((γ.tendsto_gap (fun j => X j.1) (fun _ => Z)).add_const e).limUnder_eq
  rw [γ.directed_eq, hl, mul_add]
  apply (gap_triangle _ (γ.bar A (m*b) (fun _ => Z)) _).trans
  refine add_le_add ?_ ((gap_le_rdist ..).trans (h z y γ hγ hz hd hd'))
  simpa only [max_eq_left hd.le] using (hγ.good hs.places).gap_bar_le A (m*b) X (fun _ => Z)

lemma pass_test [Arith.Ambient R] [SuccessiveAPI] (hk : k.Good s m)
    (hw : 0 ≤ w) (hi : s.Core A i.target) :
    k.Pass w z A X (fun n => k.test s w A i.target i.f (y*tauBack n))
      (fun n => scale z * i.f.mass * (gap (X n) (s.act A z i.target) + s.err m i)) := by
  intro ε hε
  let g := i.f.right y
  let e := s.err m i
  let c := scale z * i.f.mass
  let p u δ := k.mult * u * (g.mass + g.suppCell.size * δ)
  let u := scale z / k.mult
  have p0 : p u 0 = c := by
    unfold p u g c
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hk.mult_pos.ne', Profile.mass_right]
  let cost u δ := p u δ * δ + |p u δ - c| * (A.rank + e)
  have tc : Tendsto (cost u) (𝓝[>] 0) (𝓝 0) := by
    have ct : Continuous (cost u) := by unfold cost p; fun_prop
    have e0 : cost u 0 = 0 := by simp [cost,p0]
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [e0] using ct.tendsto 0
  have ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (ht.and (tc.eventually (gt_mem_nhds hε))).exists
  have ct : Continuous (fun t => cost t δ) := by unfold cost p; fun_prop
  have ht : ∀ᶠ F in k.focusing w z, cost (F.moment / k.focal F) δ ≤ ε :=
    ((ct.tendsto u).comp (RankLaws.moment_focal k w z)).eventually (ge_mem_nhds hδ')
  have hr := Sample.reach_of_err_lt
    (show s.err m i < e + δ from lt_add_of_pos_right e hδ)
  have he := s.err_nonneg m i
  have h := k.aims_focusing w z
  filter_upwards [eventually_allows z y X k w hk.sample hr, ht, hk.focal_pos w z,
    h.lsc, h.le hδ] with F ha hc hp hf hM
  simp only [test, Profile.right_mul]
  apply (hk.gain_profile hw hf hM hi.neutral (hi.family.cheap y) g
    (fun n => add_nonneg (gap_nonneg ..) (add_nonneg he hδ.le)) ha).mono
  intro n
  let x := gap (X n) (s.act A z i.target)
  let a := p (F.moment / k.focal F) δ
  have h₁ : (a - c) * (x+e) ≤ |a-c| * (A.rank + e) :=
    mul_le_mul (le_abs_self _) (add_le_add (A.cut_gap_le ..) le_rfl)
      (add_nonneg (gap_nonneg ..) he) (abs_nonneg _)
  have h₂ : a * (x + (e + δ)) ≤ c * (x + e) + ε := by
    change a*δ + |a-c| * (A.rank+e) ≤ ε at hc
    linarith only [h₁,hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ hp.le)
  rw [← mul_assoc]
  unfold a p
  rw [← mul_assoc, mul_left_comm (k.focal F) k.mult, mul_div_cancel₀ _ hp.ne']
  exact le_rfl

variable [Arith.Ambient R] [CoreAPI] [SuccessiveAPI]

lemma pass_prior (hk : k.Good s m) (hw : 0 ≤ w) (ha : A.Neutral) (g : Profile G) :
    k.Pass w z A X
      (fun n => (tLeft A.gen).sub (k.ker w (g.right (tauBack n))))
      (fun n => scale z * g.mass * rk (X n)) := by
  have h := hk.sample.action
  let i : Request G A := ⟨⊥,g⟩
  have he : s.err m i = 0 :=
    (Sample.small_err ha hk.sample h).clear _ A.d_bot
  simpa only [test, i, one_mul, h.act_bot ha, Sb.bot_boxPlus, gap, inf_bot_eq,
    Sb.rk_bot, sub_zero, he, add_zero] using hk.pass_test z 1 X hw (i := i) (h.core_bot ha)

end KernelSource.Good
end OAI.NumberTheory.Langlands.ArithmeticIntersections
