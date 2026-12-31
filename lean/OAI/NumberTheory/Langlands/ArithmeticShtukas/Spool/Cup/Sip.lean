module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim

/-! Erosion with one atom, valid for all focusing profiles. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup

open Filter ArithmeticIntersections FundamentalCurve.Contact
open scoped Topology
open _root_.MeasureTheory TimeGroup

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]

variable (c : Cup G)

structure Sip (w : ℝ) (f : Profile G) : Prop where
  fit : f.mass ≤ w
  safe : ∀ x, 0 < f x → ∀ y ∈ c.hot, x * y ∈ c.rim
  edge : ∀ x, 0 < f x → f x + c.fill / x.scale ≤ c.height

variable [T2Space G] [SecondCountableTopology G]

theorem eventually_sip {R : Arith} (k : KernelSource R G) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ f in k.focusing w 1, c.Sip w f := by
  obtain ⟨U,V,hU,_,h1,hV,hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (1 : TimeGroup G))) c.compact
      (c.opened.preimage continuous_mul)
      (by rintro ⟨x,y⟩ ⟨rfl,hy⟩; change 1 * y ∈ c.rim; simpa using c.inside hy)
  obtain ⟨d, hd, hd'⟩ := exists_between c.slack
  have hg : {x : TimeGroup G | c.fill / x.scale < d} ∈ 𝓝 1 :=
    (continuousAt_const.div continuous_scale.continuousAt (scale_pos (1 : TimeGroup G)).ne').eventually
      (gt_mem_nhds (by simpa using hd))
  have h := k.aims_focusing w 1
  filter_upwards [h.mass.eventually_le_const hw, h.le (sub_pos.mpr hd'),
    h.support (hU.mem_nhds (h1 rfl)), h.support hg] with f m e hU hg
  refine ⟨m,fun x h y hy => hUV (a := (x,y)) ⟨hU h.ne', hV hy⟩, fun x h => ?_⟩
  exact (add_le_add (e x) (show c.fill / x.scale < d from hg h.ne').le).trans (sub_add_cancel ..).le

variable {c} {w : ℝ} {f : Profile G}

set_option backward.isDefEq.respectTransparency.types false in
theorem Sip.erode (h : c.Sip w f) {a z b : TimeGroup G} (hot : a / z / b ∈ c.hot)
    (μ : Measure (TimeGroup G)) :
    ∃ U, Erodes (f.right a) U (c.poured.right b) ∧
      U.fee μ = ENNReal.ofReal (a.scale * c.fill) * μ {z⁻¹} := by
  let bnd := (mul_pos a.scale_pos c.pos).le
  refine ⟨.strip (measurableSet_singleton z⁻¹)
    (by rw [isClosed_singleton.closure_eq]; exact isCompact_singleton) ⟨_,bnd⟩, ?_, ?_⟩
  · intro t r hf hr
    rw [Profile.coe_strip] at hr ⊢
    by_cases he : r = z⁻¹
    swap
    · simp [he] at hr
    subst r
    rw [Profile.right_apply] at hf ⊢
    rw [Profile.right_apply, Set.indicator_of_mem (Set.mem_singleton _), poured, Profile.coe_strip]
    have hy := h.safe _ hf _ hot
    simp [div_eq_mul_inv, ← mul_assoc] at hy
    rw [Set.indicator_of_mem hy]
    have hh := h.edge _ hf
    rw [scale_mul, scale_inv, ← div_eq_mul_inv t.scale, div_div_eq_mul_div, mul_comm c.fill] at hh
    exact hh
  · rw [Profile.fee_strip, ENNReal.ofReal_eq_coe_nnreal bnd]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Cup
