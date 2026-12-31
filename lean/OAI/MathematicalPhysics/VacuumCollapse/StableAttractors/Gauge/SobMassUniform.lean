module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

-- internal

/-!
# Integrating symbols with common majorant

Suppose on a neighborhood `U` we have jet estimates parameterized by
`t`, with common derivative costs and size bounded by `a t`. If `a`
is integrable, so is the family of jets, and this integration respects
derivatives (`intJet_uniform`) and bounds (`sym_integral_uniform`).
No `t` regularity needed beyond measurability.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open MeasureTheory Filter Topology

variable {G : Gauge} {α : Type*} [MeasurableSpace α]

/-- Standard majorant times size. -/
theorem MassDom.majorant {μ : Measure α} {b : α → ℝ}
    (hb : Integrable b μ) (r : ℋ ℝ) : G.MassDom μ (fun t => r * b t) r := /-impl-/ by
  refine ⟨.all (hb.const_mul _), ?_⟩
  simp_rw [norm_mul, integral_const_mul]
  simpa only [mul_one] using (Dom.refl (a := r)).norm.mul (Dom.const _)

variable [Nonempty α] {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [Finite ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {μ : ℋ (Measure α)} {x : ℋ E} {U : ℋ (Set E)} {f : ℋ (E → α → F)}
  {p : ℋ (α → Prop)} {c : ℋ (ι → ℝ)} {a : ℋ (α → ℝ)}

theorem intJet_uniform
    (hU : Ev (U ∈ 𝓝 x)) (hm : Ev (∀ y ∈ U, AEStronglyMeasurable (f y) μ))
    (hp : Ev (∀ᵐ t ∂μ, p t)) (ha : Ev (Integrable a μ))
    (h : ∀ y : ℋ E, Ev (y ∈ U) → ∀ t : ℋ α, Ev (p t) →
      G.Sym k (fun z => f z t) y c (a t))
    (n : ℕ) (hn : n ≤ k) :
    Ev (IntJet n μ f x) := /-impl-/ by
  have hr : Ev (∀ t, p t → ∀ y ∈ U, CAt n (fun z => f z t) y) :=
    Ev.forall_imp.mpr fun t ht => Ev.forall_imp.mpr fun y hy => (h y hy t ht).uc n hn
  have hd : Ev (∀ w : List ι, w.length ≤ n → ∃ b : α → ℝ, Integrable b μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ U, ‖pds w (fun z => f z t) y‖ ≤ b t) := by
    refine Ev.forall_words fun w hw => ?_
    obtain ⟨B, _, hB⟩ := Dom.uniform
      (x := fun i : E × α => pds w (fun z => f z i.2) i.1)
      (a := fun i => a i.2 * (w.map c).prod)
      (p := fun i => i.1 ∈ U ∧ p i.2) fun i hi =>
        (h _ (hi.mono And.left) _ (hi.mono And.right)).bound w ((Nat.cast_le.mpr hw).trans hn)
    evt [hp, ha, hB]
    exact ⟨_, (ha.mul_const _).abs.const_mul B,
      hp.mono fun t ht y hy => hB.2 (y, t) ⟨hy, ht⟩⟩
  evt [hU, hm, hp, hr, hd]
  exact intJet_dominated hU hm (hp.mono hr) fun w hw => hd w (Nat.cast_le.mp hw)

theorem sym_integral_uniform {r : ℋ ℝ}
    (hU : Ev (U ∈ 𝓝 x)) (hm : Ev (∀ y ∈ U, AEStronglyMeasurable (f y) μ))
    (hp : Ev (∀ᵐ t ∂μ, p t)) (ha : G.MassDom μ a r)
    (h : ∀ y : ℋ E, Ev (y ∈ U) → ∀ t : ℋ α, Ev (p t) →
      G.Sym k (fun z => f z t) y c (a t)) :
    Ev (Integrable (f x) μ) ∧
    G.Sym k (fun y => ∫ t, f y t ∂μ) x c r := /-impl-/ by
  have hj := intJet_uniform hU hm hp ha.int h
  exact ⟨(hj 0 bot_le).mono fun j => j.int [] le_rfl,
    sym_integral_of_jet_on hj hp ha (h x (hU.mono fun h => mem_of_mem_nhds h))⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
