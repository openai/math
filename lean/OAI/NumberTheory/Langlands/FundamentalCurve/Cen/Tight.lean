module

public import OAI.NumberTheory.Langlands.LProfile.Shave

/-!
# Uniform inner margin by semicontinuity

Approximating profiles supported on finite slabs, with a *uniform* choice at
each stage n of a neighborhood and height for a mating Tiny profile.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

open Set
namespace Margin

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [SecondCountableTopology G]

variable (G) in
def hood : ℕ → Set (TimeGroup G) :=
  (𝓝 (1 : TimeGroup G)).exists_antitone_basis.choose

def eps (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

variable (P : LProfile G) (n : ℕ) (x : TimeGroup G)

abbrev Inside (a : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 x, |t.1.toAdd| < (n : ℝ) ∧
    ∀ y ∈ hood G n, a + eps n / scale (t * y⁻¹) ≤ P (t * y⁻¹)

def relief : ℝ := sSup (insert 0 {a | Inside P n x a})

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
lemma basis : (𝓝 (1 : TimeGroup G)).HasAntitoneBasis (hood G) :=
  (𝓝 (1 : TimeGroup G)).exists_antitone_basis.choose_spec

lemma upper : P x ∈ upperBounds (insert 0 {a | Inside P n x a}) := by
  rintro a (rfl | ha)
  · exact P.nonneg x
  have h := (show Inside P n x a from ha).self_of_nhds.2 1
    (mem_of_mem_nhds (basis.mem n))
  rw [inv_one, mul_one] at h
  exact (le_add_of_nonneg_right <| div_nonneg (by unfold eps; positivity) (scale_pos x).le).trans h

lemma le {b : ℝ} (hb : 0 ≤ b) (h : ∀ a, Inside P n x a → a ≤ b) :
    relief P n x ≤ b :=
  csSup_le (by simp) (by rintro a (rfl|ha); exact hb; exact h a ha)

lemma nn : 0 ≤ relief P n x :=
  le_csSup ⟨_, upper P n x⟩ (mem_insert _ _)

lemma ge {a : ℝ} (ha : Inside P n x a) : a ≤ relief P n x :=
  le_csSup ⟨_, upper P n x⟩ (Or.inr ha)

lemma lower : LowerSemicontinuous (relief P n) := by
  intro x b hb
  obtain ⟨a,ha,hba⟩ := exists_lt_of_lt_csSup (by simp) hb
  rcases ha with rfl | ha
  · exact .of_forall fun _ => hba.trans_le (nn ..)
  exact (show Inside P n x a from ha).eventually_nhds.mono fun y hy =>
    hba.trans_le (ge P n y hy)

lemma pos (hx : 0 < relief P n x) :
    |x.1.toAdd| < (n : ℝ) ∧
      ∀ y ∈ hood G n, relief P n x + eps n / scale (x * y⁻¹) ≤ P (x * y⁻¹) := by
  obtain ⟨a,ha,hax⟩ := exists_lt_of_lt_csSup (by simp) hx
  replace ha : Inside P n x a := ha.resolve_left hax.ne'
  refine ⟨ha.self_of_nhds.1, fun y hy => ?_⟩
  rw [← le_sub_iff_add_le]
  refine le P n x ?_ (fun b hb => le_sub_iff_add_le.mpr (hb.self_of_nhds.2 y hy))
  exact hax.le.trans (le_sub_iff_add_le.mpr (ha.self_of_nhds.2 y hy))

lemma rich {a : ℝ} (ha : a < P x) : ∀ᶠ n in atTop, Inside P n x a := by
  obtain ⟨c,hac,hc⟩ := exists_between ha
  let δ := (c-a)/2 * scale x
  have hδ : 0 < δ := mul_pos (by linarith) (scale_pos _)
  have lt : a + δ / scale x < c := by
    rw [mul_div_cancel_right₀ _ (scale_pos x).ne']
    linarith
  have cont : Continuous (fun z : TimeGroup G => a + δ / scale z) :=
    continuous_const.add (continuous_const.div (by unfold scale; fun_prop)
      (fun _ => (scale_pos _).ne'))
  have ok : ∀ᶠ z in 𝓝 x, a + δ / scale z < P z :=
    ((cont.continuousAt.eventually (gt_mem_nhds lt)).and (P.lower x c hc)).mono
      fun _ h => h.1.trans h.2
  have mov : Tendsto (fun p : TimeGroup G × TimeGroup G => p.1 * p.2⁻¹)
      (𝓝 (x,1)) (𝓝 x) := by
    simpa using! ((continuous_fst.mul continuous_snd.inv).tendsto (x,(1 : TimeGroup G)))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (mov.eventually ok)
  obtain ⟨j,hj⟩ := basis.mem_iff.mp hV
  filter_upwards [eventually_ge_atTop j, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop |x.1.toAdd|),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hδ)] with n hn hr he
  have hs : Continuous (fun z : TimeGroup G => |z.1.toAdd|) := by fun_prop
  filter_upwards [hs.continuousAt.eventually (gt_mem_nhds hr), hU] with t ht hu
  refine ⟨ht, fun y hy => ?_⟩
  have hm := hUV (a := (t,y)) ⟨hu, hj (basis.antitone hn hy)⟩
  exact le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right he (scale_pos _).le)) hm.le

end Margin

open Margin

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]

variable (P : LProfile G) (n : ℕ)

/-- Increasing exhaustion by uniform rectangle payloads. -/
def tighten : LProfile G :=
  LProfile.ofLE P (relief P n) (nn P n) (lower P n)
    (fun x => csSup_le (by simp) (upper P n x))

lemma tighten_le : tighten P n ≤ P :=
  fun x => csSup_le (by simp) (upper P n x)

lemma slab_tighten {x : TimeGroup G} (h : 0 < tighten P n x) :
    |x.1.toAdd| < (n : ℝ) :=
  (pos P n x h).1

lemma tighten_mono : Monotone (tighten P) := by
  intro n m h x
  refine Margin.le P n x (nn P m x) (fun a ha => ge P m x ?_)
  filter_upwards [ha] with t ht
  refine ⟨ht.1.trans_le (by exact_mod_cast h), fun y hy =>
    le_trans ?_ (ht.2 y (basis.antitone h hy))⟩
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (by unfold eps; gcongr) (scale_pos _).le)

lemma tendsto_tighten (x : TimeGroup G) :
    Tendsto (fun n => tighten P n x) atTop (𝓝 (P x)) := by
  refine tendsto_order.2 ⟨?_, fun _ h => .of_forall fun n =>
    (tighten_le P n x).trans_lt h⟩
  intro a ha
  obtain ⟨c,hac,hc⟩ := exists_between ha
  exact (rich P x hc).mono fun n hn => hac.trans_le (ge P n x hn)

lemma tendsto_mass_tighten :
    Tendsto (fun n => (tighten P n).mass) atTop (𝓝 P.mass) :=
  P.tendsto_mass_of_le (tighten_le P) (tendsto_tighten P)

variable (G) in
lemma rect_tighten :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
      ∀ F : LProfile G, F.Tiny U c → ∀ Q : LProfile G, Q.Rect (tighten Q n) F := by
  refine ⟨_, basis.mem n, eps n, by unfold eps; positivity, ?_⟩
  intro F hF Q x y hx hy
  exact le_trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (hF y hy).2 (scale_pos _).le))
    ((pos Q n x hx).2 y (hF y hy).1)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
