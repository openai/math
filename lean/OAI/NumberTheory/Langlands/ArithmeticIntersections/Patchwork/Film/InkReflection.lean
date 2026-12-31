module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film.Shine
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-! # Reflection via upper envelope prices

All sequences of lower apron choices are realized by charts; hence price
against any fixed static chart is bounded (at each, eventually, finite
stage). Assuming subharmonicity of the upper apron envelope price at each
finite stage, deduce reflection. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film

open scoped Ac
open Filter Topology Set BLine Charts.Price

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {S : Specs I}
variable {L : LabelCat C S.sensors} [L.Law] {A B : Row L.cat}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
variable {F : Film L} {R : F.price.Recovery}

private lemma wpsh_exp [CompleteSpace K] [IsAlgClosed K] (hu : IsOpen U)
    {f : K → ℝ} (h : WPSHOn U f) : WPSHOn U (fun z => Real.exp (f z)) := by
  apply BoundPSH.wpshOn _ hu
  constructor
  · intro x hx
    obtain ⟨c,hc⟩ := (h x hx).boundedAt
    exact ⟨Real.exp c, hc.mono fun _ w => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      exact (le_abs_self _).trans w⟩
  · intro z hz b hb
    have := ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hb)).symm).mp hb
    exact ((h _ hz).upper_pt _ this).mono fun _ iy =>
      ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hb)).symm).mpr iy
  · intro b hb g hg w z hz
    let a := f z
    let d := Real.exp a
    have d0 : 0 ≤ d := (Real.exp_pos _).le
    have v : WPSHOn U (fun x => d * (f x + (1 - a))) :=
      (h.add (wpshOn_const _)).const_mul d0
    have eq : Real.exp (f z) = d * (f z + (1 - a)) := by dsimp [d,a]; ring
    rw [eq]
    apply v.boundPSH.compare b hb g hg _ z hz
    intro x hx
    filter_upwards [w x hx] with y hy
    refine le_trans ?_ hy
    have : f y + (1 - a) ≤ Real.exp (f y - a) := by
      linarith [Real.add_one_le_exp (f y - a)]
    refine (mul_le_mul_of_nonneg_left this d0).trans (le_of_eq ?_)
    rw [show d = Real.exp a from rfl, ← Real.exp_add]
    ring_nf

def Ink.blot (a : F.Ink K A) (y : F.charts A) (J : ℝ) (i : I) (z : K) : EReal :=
  ⨆ c ∈ a i z, F.meter y J i c

/-- Subharmonic pricing. -/
structure Ink.Lit (a : F.Ink K A) (U : Set (BLine K)) : Prop where
  available : ∀ᶠ i in F.U.f, ∀ z, pt z ∈ U → (a i z).Nonempty
  envelope (y : F.charts A) {J : ℝ} (hJ : 0 < J) :
    ∀ᶠ i in F.U.f,
      (∃ lo hi : ℝ, ∀ z, pt z ∈ U → a.blot y J i z ∈ Icc (lo : EReal) (hi : EReal)) →
      WPSHOn U (fun z => (a.blot y J i z).toReal)

variable {a : F.Ink K A} {l : Fleck I K F.charts A} {J : ℝ}

namespace Shines

variable (p : F.Lawful) (r : F.Results) (s : Tendsto F.s F.U.f atTop)
variable (h : Shines R U a l)

private lemma norm_unscale {s : ℝ} (hs : 0 < s) (t b : ℝ) :
    normalized s t ↑(s * (b + t)) = ↑b := by
  rw [normalized, ← EReal.coe_mul, inv_mul_cancel_left₀ hs.ne', ← EReal.coe_add,
    add_neg_cancel_right]

include p r s h

lemma bounds (y : F.charts A) (hJ : 0 < J) :
    ∀ᶠ i in F.U.f, ∃ lo hi : ℝ, ∀ z c, pt z ∈ U → c ∈ a i z →
      F.meter y J i c ∈ Icc (lo : EReal) (hi : EReal) := by
  let lo i := F.s i * (-F.s i + charge A J i)
  let hi i := F.s i * (F.s i + charge A J i)
  suffices ∀ᶠ i in F.U.f, ∀ z c, pt z ∈ U → c ∈ a i z →
      F.meter y J i c ∈ Icc (lo i : EReal) (hi i : EReal) from
    this.mono fun _ w => ⟨_, _, w⟩
  by_contra bad
  rw [← Ultrafilter.eventually_not] at bad
  push Not at bad
  obtain ⟨v,hv⟩ := evChoice bad
  obtain ⟨c,hc⟩ := evChoice hv
  obtain ⟨x,_,m⟩ := h.realize v c (hc.mono fun _ w => ⟨w.1,w.2.1⟩)
  have t := m.meter p r y hJ
  have upper := t.eventually_lt (EReal.tendsto_coe_atTop.comp s) (r.finite .rfl _ _ _ hJ)
  have pos : 0 < F.price x (aid _) y J :=
    (div_pos_iff_of_pos_right A.dim_pos).mp ((Real.exp_pos _).trans_le (R.lower x y hJ))
  have low : ⊥ < x.strip.val (aid _) y.strip J := by
    apply lt_of_le_of_ne bot_le
    intro e
    apply (ENNReal.ofReal_pos.mpr pos).ne
    rw [← r.exp_price .rfl _ _ _ hJ, ← e, expAt.bot hJ]
  have lower := (EReal.tendsto_coe_atBot.comp (tendsto_neg_atTop_atBot.comp s)).eventually_lt t low
  obtain ⟨i,hc',hl,hu⟩ := (hc.and (lower.and upper)).exists
  apply hc'.2.2
  constructor
  · by_contra! lt
    apply hl.not_ge
    have w := normalized.mono (p.scale i) (charge A J i) lt.le
    rw [norm_unscale (p.scale _)] at w
    exact w
  · by_contra! lt
    apply hu.not_ge
    have w := normalized.mono (p.scale i) (charge A J i) lt.le
    rw [norm_unscale (p.scale _)] at w
    exact w

lemma blot_bounds (j : a.Lit U) (y : F.charts A) (hJ : 0 < J) :
    ∀ᶠ i in F.U.f, ∃ lo hi : ℝ, ∀ z, pt z ∈ U →
      a.blot y J i z ∈ Icc (lo : EReal) (hi : EReal) := by
  filter_upwards [j.available, h.bounds p r s y hJ] with i b w
  obtain ⟨lo,hi,w⟩ := w
  refine ⟨lo,hi,fun z hz => ⟨?_,iSup₂_le fun c hc => (w z c hz hc).2⟩⟩
  obtain ⟨c,hc⟩ := b z hz
  exact le_iSup₂_of_le c hc (w z c hz hc).1

lemma hits (j : a.Lit U) (y : F.charts A) (hJ : 0 < J)
    (v : I → K) (hv : ∀ᶠ i in F.U.f, pt (v i) ∈ U) :
    ∃ x ∈ l.over v,
      nlim F.U F.s (charge A J) (fun i => a.blot y J i (v i)) =
        x.strip.val (aid _) y.strip J := by
  have near : ∀ᶠ i in F.U.f, ∃ c ∈ a i (v i),
      a.blot y J i (v i) ≤ F.meter y J i c + ↑(1 : ℝ) := by
    filter_upwards [hv, h.blot_bounds p r s j y hJ] with i hy hb
    obtain ⟨lo,hi,hb⟩ := hb
    let d := (a.blot y J i (v i)).toReal
    have eq : (d : EReal) = a.blot y J i (v i) :=
      EReal.coe_toReal ((hb _ hy).2.trans_lt (by simp)).ne
        (lt_of_lt_of_le (by simp) (hb _ hy).1).ne'
    have lt : (↑(d - 1) : EReal) < a.blot y J i (v i) := by
      rw [← eq]
      exact_mod_cast (by linarith : d - 1 < d)
    simp only [Ink.blot, lt_iSup_iff] at lt
    obtain ⟨c,hc,lt⟩ := lt
    refine ⟨c,hc,?_⟩
    have w := add_le_add_left lt.le (↑(1 : ℝ) : EReal)
    rw [← EReal.coe_add, sub_add_cancel, eq] at w
    exact w
  obtain ⟨c,hc⟩ := evChoice near
  obtain ⟨x,hx,m⟩ := h.realize v c (hv.and (hc.mono fun _ w => w.1))
  refine ⟨x,hx,?_⟩
  have eq : nlim F.U F.s (charge A J) (fun i => F.meter y J i (c i)) = _ :=
    tendsto_nhds_unique (nlim.tendsto ..) (m.meter p r y hJ)
  rw [← eq]
  apply le_antisymm
  · exact nlim.mono_of_error p.scale (tendsto_const_nhds.div_atTop s) EventuallyEq.rfl
      (hc.mono fun _ w => w.2)
  · exact nlim.mono p.scale EventuallyEq.rfl
      (hc.mono fun i w => le_iSup₂_of_le (c i) w.1 le_rfl)


lemma reflects [IsAlgClosed K] [CompleteSpace K] (hu : IsOpen U) (j : a.Lit U) :
    l.Reflects F.price F.U.ultra U := by
  intro J hJ y
  let t i z := (F.s i)⁻¹ * (a.blot y J i z).toReal + -charge A J i
  let q i z := A.dim⁻¹ * Real.exp (J⁻¹ * t i z)
  have bd := h.blot_bounds p r s j y hJ
  refine ⟨q, ?_, ?_⟩
  · filter_upwards [bd, j.envelope y hJ] with i b w
    have wp : WPSHOn U (t i) :=
      ((w b).const_mul (inv_nonneg.mpr (p.scale i).le)).add (wpshOn_const _)
    exact (wpsh_exp hu (wp.const_mul (inv_nonneg.mpr hJ.le))).const_mul
      (inv_nonneg.mpr A.dim_pos.le)
  · intro v hv
    obtain ⟨x,hx,eq⟩ := h.hits p r s j y hJ v hv
    refine ⟨x,hx,?_⟩
    have lim := nlim.tendsto F.U F.s (charge A J) (fun i => a.blot y J i (v i))
    rw [eq] at lim
    have lim' := expAt.tendsto hJ tendsto_const_nhds lim

    have tt := (ENNReal.tendsto_toReal
      ((expAt.lt_top hJ).mpr (r.finite .rfl x (aid _) y hJ)).ne).comp lim'
    rw [Charts.Price.Q, div_eq_inv_mul]
    refine (tt.const_mul A.dim⁻¹).congr' ?_
    filter_upwards [bd,hv] with i b hi
    obtain ⟨lo,hi',b⟩ := b
    have e : (t i (v i) : EReal) =
        normalized (F.s i) (charge A J i) (a.blot y J i (v i)) := by
      dsimp only [t]
      rw [EReal.coe_add, EReal.coe_mul, normalized,
        EReal.coe_toReal ((b _ hi).2.trans_lt (by simp)).ne
          (lt_of_lt_of_le (by simp) (b _ hi).1).ne']
    simp only [Function.comp_apply, ← e, expAt.coe, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      div_eq_inv_mul, q]

end Shines

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Film
