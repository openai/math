module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalScri
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBump
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Extending the gauge

The rule for rescaling into Bondi gauge is specified only at boundary points.
We show the conformal factor can indeed be chosen C² through the boundary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Normalization

set_option autoImplicit false

open SmoothBranching
open Set Filter Topology SmoothBranching.Cau.Plus
open scoped ContDiff

variable {n : ℕ}

-- Relative scalar convex selection (method of `Mfd.exists_selection`).

lemma select {M : Mfd n} {D : Set M} {k : ℕ∞ω} (hk : k ≤ ∞) (reg : Reg M k)
    (s : M → Set ℝ) (hs : ∀ x, Convex ℝ (s x))
    (hl : ∀ x ∈ D, ∃ f : M → ℝ, ∀ᶠ y in 𝓝 x, CdAt M line k f y ∧ f y ∈ s y) :
    ∃ f : M → ℝ, ∀ x ∈ D, CdAt M line k f x ∧ f x ∈ s x := by
  rcases D.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · exact ⟨0, by rw [he]; simp⟩
  let P x f := CdAt M line k f x ∧ f x ∈ s x
  choose! f hf using hl
  choose! b cd range plate support _ using fun x hx =>
    M.exists_bump (show {y | P y (f x)} ∈ 𝓝 x from hf x hx)
  have lin : IsLindelof D := .of_coe
  obtain ⟨t, ht, sub, cov⟩ := lin.elim_nhds_subcover (fun x => {y | b x =ᶠ[𝓝 y] 1})
    (fun x hx => (plate x hx).eventually_nhds)
  obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (cov hx₀)
  obtain ⟨a, rfl⟩ := ht.exists_eq_range ⟨y, hy⟩
  have ha i := sub (a i) ⟨i, rfl⟩

  let blend i x z := b (a i) x * f (a i) x + (1 - b (a i) x) * z
  let F : ℕ → M → ℝ → ℝ := Nat.rec (fun _ => id)
    (fun i F x z => F x (blend i x z))

  have congr {x g h} (hg : P x g) (he : h =ᶠ[𝓝 x] g) : P x h :=
    ⟨hg.1.congr_of_eventuallyEq he, he.eq_of_nhds.symm ▸ hg.2⟩
  have ok (x i) {g} (hg : P x g) : P x (fun y => F i y (g y)) := by
    induction i generalizing g with
    | zero => exact hg
    | succ i ih =>
      apply ih (g := fun y => blend i y (g y))
      by_cases hx : x ∈ tsupport (b (a i))
      · have hu := support _ (ha i) hx
        have hb := (cd _ (ha i)).cdAt (reg x) hk
        have hr := range _ (ha i) x
        exact ⟨(hb.mul hu.1).add ((cdAt_const.sub hb).mul hg.1),
          hs x hu.2 hg.2 hr.1 (sub_nonneg.mpr hr.2) (add_sub_cancel _ _)⟩
      · apply congr hg
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx]
        intro w hw
        simp [blend, hw]

  refine ⟨fun x => limUnder atTop (fun j => F j x 0), fun x hx => ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi : b (a _) =ᶠ[𝓝 x] 1⟩ := mem_iUnion₂.mp (cov hx)
  have hmem : x ∈ tsupport (b (a i)) := subset_tsupport _ (hi.eq_of_nhds.trans_ne one_ne_zero)

  apply congr (ok x i (support _ (ha i) hmem))
  filter_upwards [hi] with w hw
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with j hj
  suffices ∀ z, F i w (f (a i) w) = F j w z from this 0
  induction j, hj using Nat.le_induction with
  | base =>
    intro z
    change _ = F i w (blend i w z)
    simp [blend, hw]
  | succ j _ ih => exact fun z => ih (blend j w z)

variable {X : Mfd 4} {c : Collar X} {s : Bondi X}

lemma retract (hc : c.Good) {x} (hx : x ∈ c.D \ c.P) :
    ∃ p : X → X, CdAt X X 2 p x ∧
      ∀ᶠ y in 𝓝 x, p y ∈ c.D \ c.P ∧ (y ∈ c.D \ c.P → p y = y) := by
  obtain ⟨e, he⟩ := hc.chart x hx
  have rel : ∀ᶠ y in 𝓝 x, (y ∈ c.D \ c.P ↔ e y 0 = 0) := by
    filter_upwards [he.side] with y hy
    rw [Set.mem_sdiff, hy.1, hy.2, not_lt, ← ge_antisymm_iff]
  let q (z : V 4) := z - z 0 • (Pi.single 0 1 : V 4)
  let p := e.symm ∘ (q ∘ e)
  have zero z : q z 0 = 0 := by simp [q]
  have cd : CdAt (flat 4) (flat 4) 2 q (e x) := cdAt_flat_iff.mpr (by unfold q; fun_prop)
  have stay : (q ∘ e) x = e x := by simp [q, rel.self_of_nhds.mp hx]
  have cd' := cd.comp _ (he.chart.cdAt he.source)
  have tar : (q ∘ e) x ∈ e.target := by rw [stay]; exact e.map_source he.source
  have cd'' : CdAt X X 2 p x := (he.chart.symm_cdAt tar).comp _ cd'
  have px : p x = x := by rw [show p x = e.symm ((q ∘ e) x) from rfl, stay, e.left_inv he.source]
  have t : Tendsto p (𝓝 x) (𝓝 x) := by simpa [px] using cd''.continuousAt.tendsto

  refine ⟨p, cd'', ?_⟩
  filter_upwards [rel, t.eventually rel, cd'.continuousAt (e.open_target.mem_nhds tar),
    e.open_source.mem_nhds he.source] with y ry py ty sy
  constructor
  · apply py.mpr
    rw [show e (p y) = (q ∘ e) y from e.right_inv ty]
    exact zero _
  · intro hy
    simp [p, q, ry.mp hy, e.left_inv sy]

/-- Extend the round factor positively and smoothly to the collar. -/
public lemma extend (hc : c.Good) (h : s.Frame c) :
    ∃ r : X → ℝ, (∀ x, 0 < r x) ∧ (∀ x ∈ c.D, CdAt X line 2 r x) ∧
      EqOn r s.scale (c.D \ c.P) := by
  classical
  let S := c.D \ c.P
  have pos : ∀ y ∈ S, 0 < s.scale y := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ : y ∈ s.e '' s.dom := h.image.symm ▸ hy
    exact h.scale_pos _ hz
  let K (y : X) := {t | 0 < t ∧ (y ∈ S → t = s.scale y)}
  have conv y : Convex ℝ (K y) := fun _ ta _ tb _ _ a b ab =>
    ⟨convex_Ioi (0 : ℝ) ta.1 tb.1 a b ab,
     fun hy => convex_singleton _ (ta.2 hy) (tb.2 hy) a b ab⟩
  have reg : Reg X 2 := hc.atlas.of_le (by decide)
  have loc x (hx : x ∈ c.D) : ∃ f : X → ℝ, ∀ᶠ y in 𝓝 x, CdAt X line 2 f y ∧ f y ∈ K y := by
    by_cases hx' : x ∈ c.P
    · refine ⟨fun _ => 1, ?_⟩
      filter_upwards [hc.regular.isOpen.mem_nhds hx'] with y hy
      exact ⟨cdAt_const, zero_lt_one, fun h => (h.2 hy).elim⟩
    obtain ⟨p, pd, ph⟩ := retract hc ⟨hx, hx'⟩
    have sub : p ⁻¹' S ∈ 𝓝 x := ph.mono fun _ h => h.1
    have cd := ((h.scale_cd _ ph.self_of_nhds.1).comp x pd.cdWithinAt
      (mapsTo_preimage p S)).cdAt sub
    refine ⟨s.scale ∘ p, ?_⟩
    filter_upwards [cd.eventually reg reg_line (by decide), ph] with y cy py
    exact ⟨cy, pos _ py.1, fun hy => congrArg s.scale (py.2 hy)⟩
  obtain ⟨f, hf⟩ := select (by decide) reg K conv loc
  refine ⟨(fun y => if 0 < f y then f y else 1), ?_, ?_, ?_⟩
  · intro x; dsimp only; split
    · assumption
    · exact zero_lt_one
  · intro x hx
    obtain ⟨cd, px, _⟩ := hf x hx
    exact cd.congr_of_eventuallyEq
      ((cd.continuousAt.eventually (lt_mem_nhds px)).mono fun _ hy => ite_eq_left hy)
  · intro x hx
    obtain ⟨_, px, eq⟩ := hf x hx.1
    exact (ite_eq_left px).trans (eq hx)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Normalization
