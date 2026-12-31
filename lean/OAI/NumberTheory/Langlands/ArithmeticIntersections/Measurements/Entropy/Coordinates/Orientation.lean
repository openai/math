module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Zoom.Margin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SpectrumAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ProfileTools

/-!
# Changing apartment coordinates

Companion for Measurements W, K.

In the abstract spectrum interface the apartment is oriented (`Apt`).
Reversing the orientation produces no change to frequency projections
after the corresponding coordinate change (reversing horizontal coordinate).
Projections for axial half spaces (nonzero threshold) are independent
even of which apartment is used.

* For half spaces (nonzero threshold) we are just using the coincidence
  `Spectrum.proj_half_eq` available when both normal vector and its
  negative match (as book sites).
* For `proj_swap` we want all cells. Even cells described using inequalities
  with zero threshold can be decided by the above half spaces locally
  off the cell boundary. We pass from there to equality by `glue`
  (and separately considering frequency zero).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates

open Zoom Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- Reverse horizontal coordinate. -/
def flipX : Plane ≃ₗᵢ[ℝ] Plane :=
  Complex.conjLIE.trans (.neg ℝ)

lemma flipX_re (q) : (flipX q).re = -q.re := by simp [flipX]

lemma flipX_im (q) : (flipX q).im = q.im := by simp [flipX]

lemma flipX_flipX (q) : flipX (flipX q) = q := by apply Complex.ext <;> simp [flipX_re, flipX_im]

lemma flipX_inner (p q) : ⟪flipX p, q⟫ = ⟪p, flipX q⟫ := by
  simpa [flipX_flipX] using flipX.inner_map_map p (flipX q)

lemma site_swap {N : Type*} (a : Apt N) (q : Plane) :
    a.swap.site (flipX q) = a.site q := by
  simp [Apt.site, flipX_re, flipX_im]

/-- Change of cell coordinates (adapted from `Cell.dilate`). -/
def revCell (c : Cell Plane) : Cell Plane where
  carrier := flipX ⁻¹' c
  finite_half := by
    classical
    obtain ⟨s, hs⟩ := c.finite_half
    refine ⟨s.image fun i => (flipX i.1, i.2), ?_⟩
    rw [Cell.carrier_eq_coe] at hs
    ext
    simp only [hs, mem_preimage, mem_iInter, mem_half, Finset.forall_mem_image, flipX_inner]
  decision := by
    rcases c.decision with h | h
    · exact .inl (by simpa using h)
    · right; intro hz; apply h
      simpa using flipX.continuous.closure_preimage_subset (c : Set Plane) hz

lemma mem_revCell {q c} : q ∈ revCell c ↔ flipX q ∈ c := .rfl

lemma revCell_involutive : Function.Involutive revCell := by
  intro c; ext; simp [mem_revCell, flipX_flipX]

lemma revCell_dilate (x) (c : Cell Plane) : revCell (c.dilate x) = (revCell c).dilate x := by
  ext; simp only [mem_revCell, Cell.mem_dilate, map_smul]

lemma revCell_low (v r) : revCell (low v r) = low (flipX v) r := by
  ext; simp only [mem_revCell, mem_low, flipX_inner]

lemma revCell_inf (c d) : revCell (c ⊓ d) = revCell c ⊓ revCell d := rfl
lemma revCell_bot : revCell ⊥ = ⊥ := rfl

lemma exists_band (v q : Plane) {U : Set ℝ} (h : U ∈ 𝓝 ⟪v, q⟫) :
    ∃ r s : Bar, q ∈ band v r s ∧ ∀ z ∈ band v r s, ⟪v, z⟫ ∈ U := by
  obtain ⟨_, _, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨r, ha, hl⟩ := Bar.between hl
  obtain ⟨s, hr, hb⟩ := Bar.between hr
  refine ⟨r, s, mem_band.mpr ⟨hl, hr⟩, fun z hz => ?_⟩
  obtain ⟨h₁, h₂⟩ := mem_band.mp hz
  exact sub ⟨ha.trans h₁, h₂.trans hb⟩

/-- Subclass given by half spaces off the zero threshold. -/
private inductive Basic : Cell Plane → Prop where
  | base (v r) : Basic (low v r)
  | inf {c d} : Basic c → Basic d → Basic (c ⊓ d)

private lemma basic_basis {q : Plane} {U : Set Plane} (h : U ∈ 𝓝 q) :
    ∃ d : Cell Plane, q ∈ d ∧ Basic d ∧ (d : Set Plane) ⊆ U := by
  let e := Complex.equivRealProdCLM
  have : e.symm ⁻¹' U ∈ 𝓝 (q.re, q.im) :=
    e.symm.continuous.continuousAt (show U ∈ 𝓝 (e.symm (e q)) by simpa)
  obtain ⟨A, ha, B, hb, hsub⟩ := mem_nhds_prod_iff.mp this
  obtain ⟨r, s, h₁, h₁'⟩ := exists_band 1 q (U := A) (by simpa [Complex.inner] using ha)
  obtain ⟨t, u, h₂, h₂'⟩ := exists_band Complex.I q (U := B) (by simpa [Complex.inner] using hb)
  have basic v r s : Basic (band v r s) := .inf (.base ..) (.base ..)
  refine ⟨_, Cell.mem_inf.mpr ⟨h₁, h₂⟩, .inf (basic ..) (basic ..), ?_⟩
  rintro z ⟨h₃, h₄⟩
  have : e z ∈ A ×ˢ B :=
    ⟨show z.re ∈ A by simpa [Complex.inner] using h₁' z h₃,
     show z.im ∈ B by simpa [Complex.inner] using h₂' z h₄⟩
  simpa using hsub this

private lemma basic_decide {c : Cell Plane} {q : Plane}
    (h : q ∈ c ∨ q ∉ closure (c : Set Plane)) :
    ∃ d : Cell Plane, q ∈ d ∧ Basic d ∧ (d ⊓ c = d ∨ d ⊓ c = ⊥) := by
  rcases h with h | h
  · obtain ⟨d, hq, hd, hdc⟩ := basic_basis (c.isOpen.mem_nhds h)
    exact ⟨d, hq, hd, .inl (inf_eq_left.mpr hdc)⟩
  · obtain ⟨d, hq, hd, hdc⟩ := basic_basis (isClosed_closure.isOpen_compl.mem_nhds h)
    refine ⟨d, hq, hd, .inr ?_⟩
    exact le_bot_iff.mp (fun _ hx => (hdc hx.1 (subset_closure hx.2)).elim)

lemma match_inf {R : Type*} [CommRing R] {P Q : CellCuts Plane R}
    {c c' d d'} (hc : P.proj c = Q.proj c') (hd : P.proj d = Q.proj d') :
    P.proj (c ⊓ d) = Q.proj (c' ⊓ d') := by
  ext
  rw [← P.proj_proj, hc, hd, Q.proj_proj]

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds) (t : ℝ)

/-- Projections for opposite open half spaces (nonzero threshold) are complementary;
so `half_iff` suffices to compare projections if both vectors match. -/
lemma match_low {a b : Apt N} {v w : Plane}
    (h : a.site v = b.site w) (hn : a.site (-v) = b.site (-w)) (r : Bar) :
    (S.cuts t a).proj (low v r) = (S.cuts t b).proj (low w r) :=
  AddMonoidHom.ext (S.proj_half_eq r.ne h hn)

lemma axial_low (a b : Apt N) {v : Plane} (h : v.re = 0) (r) :
    (S.cuts t a).proj (low v r) = (S.cuts t b).proj (low v r) :=
  match_low S t (by simp [Apt.site, h]) (by simp [Apt.site, h]) _

lemma axial_band (a b : Apt N) {v : Plane} (h : v.re = 0) (r s) :
    (S.cuts t a).proj (band v r s) = (S.cuts t b).proj (band v r s) :=
  match_inf (axial_low S t a b (v := -v) (by simp [h]) (-r)) (axial_low S t a b h s)

variable (a : Apt N)

private lemma proj_swap_basic {d} (h : Basic d) :
    (S.cuts t a.swap).proj (revCell d) = (S.cuts t a).proj d := by
  induction h with
  | base v r =>
    rw [revCell_low]
    exact match_low S t (site_swap _ _) (by rw [← map_neg, site_swap]) _
  | inf _ _ h k =>
    rw [revCell_inf]
    exact match_inf h k

/-- A signal invisible off center is captured on any central basic neighborhood. -/
private lemma capture {R : Type*} [CommRing R] {P : CellCuts Plane R} {x : R}
    (vanish : ∀ c : Cell Plane, ¬ c.IsCentral → P.proj c x = 0)
    {d} (hd : Basic d) : d.IsCentral → P.On d x := by
  induction hd with
  | base v r =>
    intro hr
    rw [inside]; apply vanish
    intro hr'
    exact (mem_low.mp hr).not_gt (mem_high.mp hr')
  | inf _ _ h k =>
    intro hcen; exact (h hcen.1).inf (k hcen.2)

theorem proj_swap (c) :
    (S.cuts t a.swap).proj (revCell c) = (S.cuts t a).proj c := by
  let P := S.cuts t a
  let Q := S.cuts t a.swap
  ext x
  let y := Q.proj (revCell c) x - P.proj c x
  -- Off the boundary, localize using basic neighborhoods. The discrepancy vanishes there.
  have agree {q} (hq : q ∈ c ∨ q ∉ closure (c : Set Plane)) :
      ∃ d : Cell Plane, q ∈ d ∧ Basic d ∧ P.proj d y = 0 := by
    obtain ⟨d, hm, hd, dec⟩ := basic_decide hq
    have eb : Q.proj (revCell d) = P.proj d := proj_swap_basic S t a hd
    refine ⟨d, hm, hd, ?_⟩
    unfold y
    rw [map_sub, P.proj_proj, ← eb, Q.proj_proj, ← revCell_inf]
    rcases dec with h | h
    · rw [h, eb, sub_self]
    · rw [h, revCell_bot, Q.proj_bot, P.proj_bot, sub_self]
  have vanish (d : Cell Plane) (hn : ¬ d.IsCentral) : P.proj d y = 0 := by
    apply eq_zero_of_grade
    intro r
    apply S.glue hn
    filter_upwards [c.closure_ae_eq] with q hq _
    obtain ⟨e, he, -, hy⟩ :=
      agree (q := q) (or_iff_not_imp_right.mpr fun h => (Iff.of_eq hq).mp (not_not.mp h))
    exact ⟨e, he, hy.symm ▸ grade_zero⟩
  obtain ⟨d, hm, hd, hy⟩ := agree c.decision
  exact sub_eq_zero.mp ((capture vanish hd hm).proj_eq.symm.trans hy)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Coordinates
