module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Damping
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GermCenter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.DecayComp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dominated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-! # Boundary jets

Suppose the coefficient damping profile is at least linear plus a
positive power. Then on the corresponding closed disk we have all
center jets, including at **boundary** points. Each jet coefficient
satisfies the original weight estimate. Centering respects composition;
it is continuous on weighted families.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.P3.Vol Filter Topology

namespace BSD.Depth.Damping

/-- Room to take jets on the disk of log-radius `b`. -/
def Room (a : Damping) (b : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ β > (0:ℝ), ∀ n : ℕ, b * n + c * (n : ℝ) ^ β ≤ a.d n

theorem room_linear {b s : ℝ} (h : b < s) : (linear s).Room b :=
  ⟨s-b, sub_pos.mpr h, 1, one_pos, fun _ => by
    rw [Real.rpow_one, linear_d, ← add_mul, add_sub_cancel]⟩

variable {a : Damping}
variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]

/-- Damping test for a single series. -/
abbrev Single (a : Damping) {X Y : C} (f : Series X Y) :=
  a.Test (fun _ : Unit => 0) (fun _ => 0) (fun _ => f)

variable {I : Type*} {u w : I → ℝ} {X Y : I → C} {F : ∀ i, Series (X i) (Y i)}
  {A B D : C} {f g : Series A B}

theorem Test.single (h : a.Test u w F) (i : I) : a.Single (F i) :=
  ((h.pull (fun _ : Unit => i)).mono (.const _ (u i))).of_le_add (.const _ (w i))
    fun _ => (zero_add _).ge

theorem Single.test (h : a.Single f) (u : I → ℝ) : a.Test u (fun _ => 0) (fun _ => f) :=
  (h.pull (fun _ => ())).mono (.const _ 0)

theorem Single.comp {g : Series B D} (h : a.Single f) (k : a.Single g) : a.Single (f ≫ g) :=
  (WSys.Law.comp h k).of_le fun _ => (zero_add _).le

theorem Single.tame (h : a.Single f) (n : ℕ) : Tame (f n) :=
  h.weight.tame ((),n)

/-- Truncate to approximate by entire series. -/
theorem Single.approx (h : a.Single f) :
    ∃ g : ℕ → Series A B, (∀ i, IsEntire (g i)) ∧
      a.Test (fun _ => 0) (fun _ => 0) g ∧ Tendsto g atTop (𝓝 f) := by
  refine ⟨_, ?_, ?_, (Formal.hasSum_monomial f).tendsto_sum_nat⟩
  · exact fun _ => IsEntire.sum fun _ _ => IsEntire.monomial (h.tame _) _
  · refine Test.iff.mpr ((h.test (fun _ : ℕ => 0)).weight.of_ocost_le fun i t => ?_)
    rw [Formal.sum_monomial_apply]
    split <;> simp

variable {𝕜 : Type*} [RCLike 𝕜] [Linear 𝕜 C] [CostLinear 𝕜 C]
    {b : ℝ} {z : I → 𝕜} {x : 𝕜}

private theorem bin_le (hx : ‖x‖ ≤ Real.exp b) (m n : ℕ) :
    ‖Formal.bin x 1 m n‖ ≤ Real.exp ((n:ℝ) * ell m + b * m - b * n) := by
  rcases lt_or_ge m n with h | h
  · rw [Formal.bin_of_lt _ _ h, norm_zero]; positivity
  simp only [Formal.bin, one_pow, mul_one, norm_mul, norm_pow, RCLike.norm_natCast]
  rw [add_sub_assoc, ← mul_sub, ← Nat.cast_sub h, Real.exp_add, Real.exp_nat_mul, exp_ell,
    mul_comm b, Real.exp_nat_mul, Nat.abs_cast]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity) (by positivity)
  exact_mod_cast le_trans (Nat.choose_le_pow m n)
    (Nat.pow_le_pow_left (Nat.le_add_left m 1) n)

private theorem terms (h : a.Test u w F) (ha : a.Room b)
    (hz : ∀ i, ‖z i‖ ≤ Real.exp b) (n : ℕ) :
    ∃ G : Grading u (fun _ => ℕ),
      (∀ i j, G.deg i = G.deg j) ∧
      Weight G.param (G.decay w) (fun p => Formal.bin (z p.1) 1 p.2 n • F p.1 p.2) := by
  obtain ⟨c,hc,β,hβ,hs⟩ := ha
  let G := (DecayRate.const u hc).powGrading (Grading.nat u) hβ
  refine ⟨G, fun _ _ => rfl, ScaledWeight.mono ?_ ((DecayRate.const u hc).poly_powGrading (Grading.nat u) hβ)⟩
  refine ((h.weight.reindex (fun p : Σ _ : I, ℕ => (p.1,p.2))).smul
    (fun p => bin_le (hz p.1) p.2 n)).of_le_add
    (p := fun p => n * ell p.2 - b * n) (by growth_bound) ?_
  intro p
  simp only [G,Grading.decay,DecayRate.powGrading_deg,Grading.nat_deg]
  linarith [hs p.2, Nat.floor_le (show 0 ≤ c * (p.2:ℝ) ^ β by positivity)]

theorem Test.center (h : a.Test u w F) (ha : a.Room b)
    (hz : ∀ i, ‖z i‖ ≤ Real.exp b) (n : ℕ) :
    Weight u w (fun i => Formal.center (F i) (z i) 1 n) := by
  obtain ⟨G,_,h⟩ := terms h ha hz n
  exact Weight.tsum (F := fun i m => Formal.bin (z i) 1 m n • F i m) G h

theorem Single.hasSum_center (h : a.Single f) (ha : a.Room b)
    (hx : ‖x‖ ≤ Real.exp b) (n : ℕ) :
    HasSum (fun m => Formal.bin x 1 m n • f m) (Formal.center f x 1 n) := by
  obtain ⟨G,_,h⟩ := terms h ha (fun _ => hx) n
  exact (Weight.summable (F := fun _ m => Formal.bin x 1 m n • f m)
    (w := fun _ => 0) G h ()).hasSum

theorem Test.tendsto_center {F : I → Series A B} {l : Filter I}
    (h : a.Test (fun _ => 0) (fun _ => 0) F) (ha : a.Room b)
    (hz : ∀ i, ‖z i‖ ≤ Real.exp b) (hx : Tendsto z l (𝓝 x))
    (hf : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => Formal.center (F i) (z i) 1) l (𝓝 (Formal.center f x 1)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨i⟩ := (Filter.nonempty_of_neBot l)
  refine Formal.tendsto_iff.mpr fun n => ?_
  obtain ⟨G,e,h⟩ := terms h ha hz n
  refine Weight.tendsto_tsum (G.reindex fun _ => i) ?_ fun m => ?_
  · simpa only [Grading.param, Grading.decay, show ∀ j, G.deg j = G.deg i from (e · i),
      abs_zero, zero_add, zero_sub, Grading.reindex_deg] using
        h.reindex (fun p : I × ℕ => ⟨p.1,p.2⟩)
  · exact ((tendsto_const_nhds.mul (hx.pow _)).mul tendsto_const_nhds).smul
      (Formal.tendsto_iff.mp hf m)

theorem Single.center_comp {g : Series B D} (h : a.Single f) (k : a.Single g)
    (ha : a.Room b) (hx : ‖x‖ ≤ Real.exp b) :
    Formal.center (f ≫ g) x 1 = Formal.center f x 1 ≫ Formal.center g x 1 := by
  obtain ⟨F,hF,h,hf⟩ := h.approx
  obtain ⟨G,hG,k,hg⟩ := k.approx
  have e : a.Test (fun _ => 0) (fun _ => 0) (fun i => F i ≫ G i) :=
    (h.comp k).of_le fun _ => (zero_add _).le
  exact tendsto_nhds_unique
    (e.tendsto_center ha (fun _ => hx) tendsto_const_nhds (Formal.tendsto_comp hf hg))
    ((Formal.tendsto_comp (h.tendsto_center ha (fun _ => hx) tendsto_const_nhds hf)
      (k.tendsto_center ha (fun _ => hx) tendsto_const_nhds hg)).congr fun i =>
        ((hF i).center_comp (hG i) x 1).symm)

theorem Test.eval (h : a.Test u w F) (ha : a.Room b)
    (hz : ∀ i, ‖z i‖ ≤ Real.exp b) :
    Weight u w (fun i => Formal.eval (F i) (z i)) := by
  simpa using h.center ha hz 0

theorem Single.eval_comp {g : Series B D} (h : a.Single f) (k : a.Single g)
    (ha : a.Room b) (hx : ‖x‖ ≤ Real.exp b) :
    Formal.eval (f ≫ g) x = Formal.eval f x ≫ Formal.eval g x := by
  simpa [Formal.comp_apply] using congrFun (h.center_comp k ha hx) 0

theorem Single.hasSum_eval (h : a.Single f) (ha : a.Room b) (hx : ‖x‖ ≤ Real.exp b) :
    HasSum (fun m => x^m • f m) (Formal.eval f x) := by
  simpa using h.hasSum_center ha hx 0

theorem Test.tendsto_eval {F : I → Series A B} {l : Filter I}
    (h : a.Test (fun _ => 0) (fun _ => 0) F) (ha : a.Room b)
    (hz : ∀ i, ‖z i‖ ≤ Real.exp b) (hx : Tendsto z l (𝓝 x))
    (hf : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => Formal.eval (F i) (z i)) l (𝓝 (Formal.eval f x)) := by
  simpa using Formal.tendsto_iff.mp (h.tendsto_center ha hz hx hf) 0

end BSD.Depth.Damping

end OAI.NumberTheory.BirchSwinnertonDyer
