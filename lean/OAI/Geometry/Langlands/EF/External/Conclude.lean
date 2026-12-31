module

public import OAI.Geometry.Langlands.EF.GlueAPI
public import OAI.Geometry.Langlands.EF.Template.Cover
public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
public import OAI.NumberTheory.Langlands.Tensor.Flats
public import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
import OAI.NumberTheory.Langlands.Tensor.Limit
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import OAI.Geometry.Langlands.EF.Template.Cable
import OAI.Geometry.Langlands.EF.External.Obstruction
import OAI.Geometry.Langlands.EF.Frame

/-!
# From EF core to modular flats

Assuming the templates can be produced from the cover principle, use
the core argument (`GlueTheorem`) in the world of rational modular
prices to get modular flats of every dimension.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.External

open NumberTheory.Langlands.Tensor Template

abbrev Realized {V : Type} : (V → V → ℝ) → Prop :=
  Comparisons.Realizes (Modular (K := ℚ))

abbrev Related (V : Type) (x y : Test V ℚ) : Prop :=
  ∀ [Finite V] [Nonempty V], Modular x y

variable [ModularAPI]

section
variable [ModularExtensionAPI] [CurvatureAPI]

def world : World where
  Has := Realized
  pull h := h.pull
  smul h := h.smul
  closed := Comparisons.isClosed_realizes _
  realize {V d} h := by
    obtain ⟨p, hp, rp, gap⟩ := h
    rcases isEmpty_or_nonempty V with _|_
    · let : MetricSpace V := MetricSpace.induced isEmptyElim
        (show Function.Injective (isEmptyElim : V → ℝ) from fun {x} => isEmptyElim x) inferInstance
      exact ⟨V, inferInstance, ⟨fun x => isEmptyElim x⟩,
        ⟨p, hp, rp, fun x => isEmptyElim x⟩, id, fun x => isEmptyElim x⟩
    · obtain ⟨Y, _, _, hs, q, hq, rq, f, rfl⟩ :=
        ModularAPI.rules.extension ModularAPI.simulation hp rp
      refine ⟨Y, inferInstance, cat hs hq, ⟨q, hq.toLaw, rq, hq.gap_eq⟩, f, ?_⟩
      intro i j
      rw [← gap, Price.along_gap, hq.gap_eq]
end

variable [SpectrumAPI]

theorem unit_config : Realized (fun i j : Bool => if i = j then 0 else 1) := by
  have exists_point : ∃ p ∈ spectrum Bool ℚ 1, p.Respects Modular := by
    by_contra h
    have bad : Modular ((2 : ℕ) : Test Bool ℚ) (1 : ℕ) :=
      ModularAPI.rules.compare ModularAPI.saturated (by norm_num : (0:ℝ) < 1) (by simp)
        (fun p hp r => (h ⟨p, hp, r⟩).elim)
    exact (by decide : ¬ 2 ≤ (1 : ℕ)) (ModularAPI.reflect bad)
  obtain ⟨p, ⟨hp, hn⟩, r⟩ := exists_point
  rw [hp.two, Tariff.side_trivial, add_zero, WithBot.coe_eq_coe] at hn
  have w := mul_right_cancel₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hn
  refine ⟨p, hp, r, ?_⟩
  intro i j
  dsimp only
  rcases eq_or_ne i j with rfl|h
  · rw [hp.gap_self, ite_eq_left rfl]
  · rw [p.gap_def, show ({i,j} : Finset Bool) = Finset.univ by
      cases i <;> cases j <;> first | contradiction | decide,
      w]
    simp [h]

theorem cover : CoverPrinciple (@Realized) Related := by
  intro V D S I _ _ _ _ _ _ f g x y len _ _
  let := Fintype.ofFinite V
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  let s := ∑ i, cable g (y i)
  have lower {p : Price V ℚ} (hp : p.Law .trivial) (i : I) :
      ↑(length g (y i) (p.gap .trivial) * Real.log 2) ≤ p s := by
    rw [← price_cable hp]
    unfold s
    rw [hp.sum_tests]
    exact le_soft _ (fun j => p (cable g (y j))) i
  have nz : s ≠ 0 := by
    obtain ⟨q, hq, _⟩ := unit_config.pull (fun _ : V => false)
    intro hz
    have h := lower hq (Classical.arbitrary _)
    rw [hq.bot.mpr hz] at h
    exact (WithBot.bot_lt_coe _).not_ge h
  refine ModularAPI.rules.compare ModularAPI.saturated (by norm_num : (0:ℝ) < 1) nz ?_
  rintro p ⟨hp, _⟩ r
  obtain ⟨i, le⟩ := len (p.gap .trivial) ⟨p, hp, r, fun _ _ => rfl⟩
  rw [price_cable hp]
  exact le_trans (WithBot.coe_le_coe.mpr
    (mul_le_mul_of_nonneg_right le (Real.log_nonneg (by norm_num)))) (lower hp i)

variable [ModularExtensionAPI] [CurvatureAPI] [PoweringAPI] [ExtensionAPI]

public theorem conclude (glue : GlueTheorem)
    (templates : ∀ {Has}, CoverPrinciple Has
        (fun V x y => ∀ [Finite V] [Nonempty V], Modular x y) →
      TemplatePrinciple Has) :
    Comparisons.Flats (Modular (K := ℚ)) := by
  intro k
  rw [← Comparisons.realizes_dist_iff]
  change world.Has (dist (α := Flat k))
  have : FrameAPI := frameAPI
  induction k with
  | zero =>
    rw [show (dist (α := Flat 0)) = fun _ _ => 0 by
      ext x y; rw [Subsingleton.elim x y, dist_self]]
    exact unit_config.pull (fun _ => false)
  | succ k ih =>
    by_contra rank
    change world.RankLE k at rank
    rcases Nat.eq_zero_or_pos k with rfl|hp
    · refine rank.no_frame unit_config (fun a => a.2) (by norm_num : (0:ℝ) < 1/2) ?_ ?_
      · rintro ⟨_, _|_⟩ <;> norm_num [axisOpp]
      · exact fun _ _ h => (h (Subsingleton.elim (α := Fin 1) _ _)).elim
    · obtain ⟨q, hq, rq⟩ := (Comparisons.realizes_dist_iff ..).mp ih
      exact obstruction hp (glue world k hp rank (templates cover)) hq rq

end OAI.Geometry.Langlands.EF.External
