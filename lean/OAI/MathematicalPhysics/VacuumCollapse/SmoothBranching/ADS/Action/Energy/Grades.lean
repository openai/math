module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height.APIEnergyHeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIMapMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAdapterRecovery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDNorm

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRegularity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Graded Sobolev bounds for continuation and persistence

Here begins the a priori estimate on the *full* action state from
propagation of its temporal curvature energy. Used for uniqueness,
continuation, and improving the bootstrap. Compare the energy
estimates and continuation arguments of ADS `xlocal`, `ydegree`.

We work in the ultrapower throughout, even when establishing
classical estimates. In particular all Sobolev estimates feed
directly into big-O calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped PolyFamily Ultra.Auction Ultra.Grow

open Ultra Set CEFE Height
open MeasureTheory
open scoped FastInstances FastInstances.Normed ContDiff
open Adapter (NL)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

section

/-- A physical slab. `l,r` are left and right endpoints in time.
No a priori ordering. -/
structure Box where
  l : Hy ℝ
  r : Hy ℝ

variable {w v : Box} {j k : ℕ} {r s t a b c d : Hy ℝ}
  {u u' : Hy (ESU → E)} {f f' : Hy (ESU → F)}

namespace Box

variable (w)

abbrev I [UIdx] := Icc w.l w.r

abbrev S [UIdx] := iSlab w.I

abbrev vol [UIdx] := iSlabVol w.I

/-- Sobolev norm. -/
def fee [UIdx] (k : ℕ) (u : ESU → E) := dNorm k w.vol u

lemma nn (k : ℕ) (u : Hy (ESU → E)) : Ev (0 ≤ w.fee k u) :=
  Filter.Eventually.of_forall (fun _ => dNorm_nonneg)

abbrev Wide := Ev (w.l + 1/4 ≤ w.r)

/-- Sub-box. -/
abbrev Sub (v : Box) := Ev (v.l ≤ w.l ∧ w.r ≤ v.r)

end Box

/-- Smooth on the whole cylinder. -/
abbrev Smooth (u : Hy (ESU → E)) := Ev (Cm ESU ∞ u)

lemma onBox {u : ESU → E} (hu : Cm ESU ∞ u) {s : Set ESU} :
    ∀ x ∈ s, CmAt ESU k u x :=
  fun x _ => (hu x).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

lemma Smooth.good (hu : Smooth u) (w : Box) (k : ℕ) : Ev (DGood k w.vol u) :=
  Ev.mono hu fun h => .of_iSlab isCompact_Icc (onBox h)

namespace Smooth

lemma add (h : Smooth u) (g : Smooth u') : Smooth (u + u') :=
  Ev.mono (h.and g) fun h => h.1.add h.2

lemma sub (h : Smooth u) (g : Smooth u') : Smooth (u - u') :=
  Ev.mono (h.and g) fun h => h.1.sub h.2

lemma comp (h : Smooth u) {H : E → F} (hc : ContDiff ℝ ∞ H) : Smooth (H ∘ u) :=
  Ev.mono h fun g => g.postcomp hc

lemma bilin (h : Smooth u) (g : Smooth f) (L : NL E (NL F G)) :
    Smooth (fun x => L (u x) (f x)) :=
  Ev.mono (h.and g) fun h => (h.1.postcomp L.contDiff).clm_apply h.2

lemma eds (h : Smooth u) (is : List (Fin 4)) : Smooth (Ederivs is u) :=
  Ev.mono h fun g p => (g p).frDs ESU.isDFrame is (by
    rw [← WithTop.coe_natCast, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top)

end Smooth

/-! ## Sobolev bounds (both big and little) -/

inductive Strength
  | big
  | little

abbrev Strength.rel (σ : Strength) : Hy ℝ → Hy ℝ → Prop :=
  match σ with
  | .big => Bound
  | .little => Little

variable {σ : Strength}

namespace Strength.rel

lemma pre (h : σ.rel b c) (g : a ≲ b) : σ.rel a c := by
  cases σ
  · exact g.trans h
  · exact g.trans_little h

lemma post (h : σ.rel a b) (g : b ≲ c) : σ.rel a c := by
  cases σ
  · exact Bound.trans h g
  · exact Little.trans_bound h g

lemma zero : σ.rel 0 a := by
  cases σ
  · exact Bound.zero
  · exact Little.zero

lemma add (h : σ.rel a c) (g : σ.rel b c) : σ.rel (a+b) c := by
  cases σ
  · exact Bound.add h g
  · exact Little.add h g

end Strength.rel

structure Cost (σ : Strength) (w : Box) (k : ℕ) (u : Hy (ESU → E)) (a : Hy ℝ) : Prop where
  sm : Smooth u
  fee : σ.rel (w.fee k u) a

abbrev Big := Cost (E := E) .big
abbrev Tiny := Cost (E := E) .little

namespace Cost

lemma pay (h : Cost σ w k u a) (g : a ≲ b) : Cost σ w k u b :=
  ⟨h.sm, h.fee.post g⟩

lemma big (h : Tiny w k u a) : Big w k u a :=
  ⟨h.sm, Little.bound h.fee⟩

lemma save (h : Big w k u a) (g : a ≺₀ b) : Tiny w k u b :=
  ⟨h.sm, Bound.trans_little h.fee g⟩

lemma ample (h : Big w k u a) : w.fee k u ≲ a := h.fee

lemma small (h : Tiny w k u a) : w.fee k u ≺₀ a := h.fee

lemma self (w : Box) (k : ℕ) (h : Smooth u) : Big w k u (w.fee k u) :=
  ⟨h, Bound.rfl⟩

lemma of_le (h : Cost σ w k u a) (hu : Smooth f)
    (g : Ev (v.fee j f ≤ w.fee k u)) : Cost σ v j f a :=
  ⟨hu, h.fee.pre (.of_le (v.nn _ _) g)⟩

lemma down (h : Cost σ w k u a) (hj : j ≤ k) : Cost σ w j u a :=
  h.of_le h.sm (.of_forall (dNorm_order hj))

lemma eds (h : Cost σ w k u a) (is : List (Fin 4)) (hj : j + is.length ≤ k) :
    Cost σ w j (Ederivs is u) a :=
  h.of_le (h.sm.eds is) (.of_forall (dNorm_eds hj))

lemma deriv (h : Cost σ w (k+1) u a) (i : Fin 4) :
    Cost σ w k (Ederiv i u) a :=
  h.eds [i] le_rfl

lemma shrink (h : Cost σ w k u a) (g : v.Sub w) : Cost σ v k u a := by
  apply h.of_le h.sm
  filter_upwards [g, h.sm.good w k] with i hs hu
  apply hu.dNorm_mono_measure
  refine Measure.restrict_mono ?_ le_rfl
  exact fun _ hx => ⟨Icc_subset_Icc hs.1 hs.2 hx.1, hx.2⟩

lemma congr (h : Cost σ w k u a) (g : Ev (u = u')) : Cost σ w k u' a :=
  h.of_le (by
    filter_upwards [g, h.sm] with i e hi; rwa [← e]) (g.mono fun e => by rw [e])

lemma add (h : Cost σ w k u a) (g : Cost σ w k u' a) : Cost σ w k (u + u') a :=
  ⟨h.sm.add g.sm, (h.fee.add g.fee).pre (.of_le (w.nn _ _) (by
    filter_upwards [h.sm.good w k, g.sm.good w k] with i h g
    exact h.dNorm_add g))⟩

lemma sub (h : Cost σ w k u a) (g : Cost σ w k u' a) : Cost σ w k (u - u') a :=
  ⟨h.sm.sub g.sm, (h.fee.add g.fee).pre (.of_le (w.nn _ _) (by
    filter_upwards [h.sm.good w k, g.sm.good w k] with i h g
    exact h.dNorm_sub g))⟩

lemma clm (h : Cost σ w k u a) (L : NL E F) : Cost σ w k (L ∘ u) a := by
  refine ⟨h.sm.comp L.contDiff, h.fee.pre ?_⟩
  calc
    _ ≲ ‖L‖ * w.fee k u := .of_le (w.nn _ _) <| (h.sm.good w k).mono fun g => g.dNorm_clm L
    _ ≲ _ := by ugrow []

lemma zero : Cost (E := E) σ w k 0 a :=
  ⟨Ev.of_forall cm_const, Strength.rel.zero.pre (.of_ev_eq (.of_forall (by
    simp [Box.fee, dNorm, Ederivs, frDs_zero])))⟩

lemma prod (h : Cost σ w k u a) (g : Cost σ w k f a) :
    Cost σ w k (fun p => (u p, f p)) a := by
  apply ((h.clm (ContinuousLinearMap.inl ℝ E F)).add (g.clm (ContinuousLinearMap.inr ℝ E F))).congr
  apply Ev.of_forall; intro i; ext x <;> simp

lemma sum {ι : Type} (s : Finset ι) {u : Hy (ι → ESU → E)}
    (h : ∀ i, Cost σ w k (u i) a) : Cost σ w k (fun p => ∑ i ∈ s, u i p) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih => simp only [Finset.sum_insert hs]; exact (h i).add ih

end Cost

/-! ## Sup bounds -/

def Cap (w : Box) (u : Hy (ESU → E)) (a : Hy ℝ) : Prop :=
  ∃ b : Hy ℝ, b ≲ a ∧ Ev (∀ p ∈ w.S, ‖u p‖ ≤ b)

namespace Cap

section
omit [NormedSpace ℝ E]

lemma pay (h : Cap w u a) (g : a ≲ b) : Cap w u b :=
  h.imp fun _ t => ⟨t.1.trans g, t.2⟩

lemma add (h : Cap w u a) (g : Cap w u' a) : Cap w (u + u') a := by
  obtain ⟨b, hb, hu⟩ := h
  obtain ⟨c, hc, hu'⟩ := g
  refine ⟨b+c, hb.add hc, ?_⟩
  filter_upwards [hu, hu'] with i h g x hx
  exact (norm_add_le ..).trans (add_le_add (h x hx) (g x hx))

lemma sub (h : Cap w u a) (g : Cap w u' a) : Cap w (u - u') a := by
  obtain ⟨b, hb, hu⟩ := h
  obtain ⟨c, hc, hu'⟩ := g
  refine ⟨b+c, hb.add hc, ?_⟩
  filter_upwards [hu, hu'] with i h g x hx
  exact (norm_sub_le ..).trans (add_le_add (h x hx) (g x hx))

lemma zero : Cap (E := E) w 0 a :=
  ⟨0, .zero, Ev.of_forall fun _ _ => by simp⟩

lemma shrink (h : Cap w u a) (g : v.Sub w) : Cap v u a :=
  h.imp fun _ t => ⟨t.1, by
    filter_upwards [t.2, g] with i h g x hx
    exact h x ⟨Icc_subset_Icc g.1 g.2 hx.1, hx.2⟩⟩

lemma congr (h : Cap w u a) (g : Ev (u = u')) : Cap w u' a :=
  h.imp fun _ t => ⟨t.1, by
    filter_upwards [t.2, g] with i h g; rwa [← g]⟩

lemma limited (h : Cap w u 1) : ∃ B : ℝ, 0 ≤ B ∧ Ev (∀ p ∈ w.S, ‖u p‖ ≤ B) := by
  obtain ⟨b, ⟨B, hB, hb⟩, hu⟩ := h
  refine ⟨B, hB.le, ?_⟩
  filter_upwards [hb, hu] with i hb hu x hx
  exact (hu x hx).trans ((le_abs_self _).trans (by simpa using hb))

end

lemma clm (h : Cap w u a) (L : NL E F) : Cap w (L ∘ u) a := by
  obtain ⟨b, hb, hu⟩ := h
  refine ⟨‖L‖ * b, by ugrow [hb], hu.mono fun g x hx => (L.le_opNorm _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (g x hx) (norm_nonneg _)

lemma bilin (h : Cap w u a) (g : Cap w f b) (L : NL E (NL F G)) :
    Cap w (fun p => L (u p) (f p)) (a * b) := by
  obtain ⟨c, hc, hu⟩ := h.clm L
  obtain ⟨d, hd, hf⟩ := g
  refine ⟨c*d, hc.mul hd, ?_⟩
  filter_upwards [hu, hf] with i h g x hx
  exact ((L _).le_opNorm _).trans (mul_le_mul (h x hx) (g x hx) (norm_nonneg _)
    ((norm_nonneg _).trans (h x hx)))

end Cap

/-! ## Sobolev estimates on wide slabs -/

section
open scoped RealLinear
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma Cost.cap [RM.LocalPWAPI] (h : Big w k u a) (hw : w.Wide) (hk : 3 ≤ k) :
    Cap w u a := by
  obtain ⟨C, -, hC⟩ := RM.slabEstimates E k 0
  refine ⟨C * w.fee k u, by ugrow [h.ample], ?_⟩
  filter_upwards [hw, h.sm] with i hw hu p hp
  exact (hC hw).1.sup (onBox hu) (w := []) hk hp

lemma Cost.mult [System] [API] (h : Big w k u a) (g : Cost σ w j f b)
    (hw : w.Wide) (hk : 6 ≤ k) (hj : j ≤ k) (L : NL E (NL F G)) :
    Cost σ w j (fun p => L (u p) (f p)) (a * b) := by
  obtain ⟨C, -, hC⟩ := API.multiplier L hk
  refine ⟨h.sm.bilin g.sm L, Strength.rel.pre (b := C * w.fee k u * w.fee j f) ?_ ?_⟩
  · cases σ
    · exact Bound.mul (by ugrow [h.ample]) g.ample
    · exact Bound.mul_little (by ugrow [h.ample]) g.small
  · refine .of_le (w.nn _ _) ?_
    filter_upwards [hw, h.sm, g.sm] with i hw hu hf
    exact hC j hj _ _ (by rlinear [hw]) hu hf

variable [RM.LocalPWAPI]

omit [FiniteDimensional ℝ G]

lemma Cost.tame_eds (h : Big w k u a) (g : Big w k f b)
    (hw : w.Wide) (hu : Cap w u c) (hf : Cap w f d) (L : NL E (NL F G))
    (s t : List (Fin 4)) (hk : j + s.length + t.length ≤ k) :
    Big w j (fun p => L (Ederivs s u p) (Ederivs t f p)) (|c*b| + |d*a|) := by
  obtain ⟨x, hx, hu⟩ := hu
  obtain ⟨y, hy, hf⟩ := hf
  obtain ⟨C, -, hC⟩ := RM.dNorm_bilin_eds L s t hk
  refine ⟨(h.sm.eds s).bilin (g.sm.eds t) L, Bound.trans
    (y := C * (x * w.fee k f + y * w.fee k u)) ?_ ?_⟩
  · refine .of_le (w.nn _ _) ?_
    filter_upwards [hw, h.sm, g.sm, hu, hf] with i hw hs gs hu hf
    exact hC hw (onBox hs) (onBox gs) hu hf
  · ugrow [h.ample, g.ample, hx, hy]

lemma Cost.tame (h : Big w k u a) (g : Big w k f b)
    (hw : w.Wide) (hu : Cap w u c) (hf : Cap w f d) (L : NL E (NL F G)) :
    Big w k (fun p => L (u p) (f p)) (|c*b| + |d*a|) :=
  h.tame_eds g hw hu hf L [] [] le_rfl

omit [RM.LocalPWAPI] in
lemma range_two (h : Cap w u 1) (g : Cap w u' 1) :
    ∃ K, IsCompact K ∧ Ev (MapsTo u w.S K ∧ MapsTo u' w.S K) := by
  obtain ⟨r, -, hr⟩ := h.limited
  obtain ⟨s, -, hs⟩ := g.limited
  refine ⟨_, isCompact_closedBall (0 : E) (max r s), ?_⟩
  filter_upwards [hr, hs] with i h g
  exact ⟨fun _ hx => mem_closedBall_zero_iff.mpr (le_max_of_le_left (h _ hx)),
    fun _ hx => mem_closedBall_zero_iff.mpr (le_max_of_le_right (g _ hx))⟩

omit [RM.LocalPWAPI] [FiniteDimensional ℝ F] in
lemma Cap.comp_sub (h : Cap w (u - u') a) (hu : Cap w u 1) (hu' : Cap w u' 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) :
    Cap w (H ∘ u - H ∘ u') a := by
  obtain ⟨K, hK, maps⟩ := range_two hu hu'
  obtain ⟨L, hL⟩ :=
    (hH.of_le (by simp)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  obtain ⟨b, hb, h⟩ := h
  refine ⟨L * b, by ugrow [hb], ?_⟩
  filter_upwards [maps, h] with i m g x hx
  exact (hL.norm_sub_le (m.1 hx) (m.2 hx)).trans (mul_le_mul_of_nonneg_left (g _ hx) L.coe_nonneg)

lemma Cost.comp_sub (h : Big w k (u - u') a) (hw : w.Wide) (hk : 3 ≤ k)
    (hu : Cap w u 1) (g : Big w k u' 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) :
    Big w k (H ∘ u - H ∘ u') a := by
  have hu' := g.cap hw hk
  obtain ⟨K, hK, maps⟩ := range_two hu hu'
  obtain ⟨b, hb, hb', bound⟩ : ∃ b : Hy ℝ, b ≲ a ∧ b ≲ 1 ∧
      Ev (∀ p ∈ w.S, ‖u p - u' p‖ ≤ b) := by
    rcases bound_total a 1 with r|r
    · obtain ⟨b, hb, hg⟩ := h.cap hw hk; exact ⟨b,hb,hb.trans r,hg⟩
    · obtain ⟨b, hb, hg⟩ := hu.sub hu'; exact ⟨b,hb.trans r,hb,hg⟩
  have hg : Big w k u (1 + |a|) :=
    ((h.pay (by ugrow [])).add (g.pay (by ugrow []))).congr
      (Ev.of_forall (sub_add_cancel u u'))
  obtain ⟨C, -, hC⟩ := RM.dNorm_comp_sub (k := k) hK fun _ _ =>
    hH.contDiffAt.of_le (by
      rw [← Nat.cast_add_one, ← WithTop.coe_natCast]
      exact WithTop.coe_le_coe.mpr le_top)
  refine ⟨(hg.sm.comp hH).sub (g.sm.comp hH), Bound.trans
    (y := C * (w.fee k (u-u') + b * (w.fee k u + w.fee k u'))) ?_ ?_⟩
  · refine .of_le (w.nn _ _) ?_
    filter_upwards [hw, hg.sm, g.sm, maps, bound] with i hw hs gs m bu
    exact hC hw (onBox hs) (onBox gs) m.1 m.2 bu
  · ugrow [hb,hb',hg.ample,h.ample,g.ample]

lemma Cost.comp (h : Big w k u a) (hw : w.Wide) (hk : 3 ≤ k) (ha : a ≲ 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) (hz : H 0 = 0) :
    Big w k (H ∘ u) a := by
  apply ((h.sub zero).comp_sub hw hk ((h.pay ha).cap hw hk) zero hH).congr
  apply Ev.of_forall; intro; ext; simp [hz]

end

/-! ## Interpolation -/

lemma bound_pow (h : a ≲ b) (ha : Ev (0 ≤ a)) {θ : ℝ} (hθ : 0 ≤ θ) :
    a ^ θ ≲ |b| ^ θ := by aprice [h,ha,hθ]

lemma little_pow (h : a ≺₀ b) (ha : Ev (0 ≤ a)) {θ : ℝ} (hθ : 0 < θ) :
    a ^ θ ≺₀ |b| ^ θ := by aprice [h,ha,hθ]

lemma split_pow (a : Hy ℝ) {θ : ℝ} (g : 0 < 1 - θ) :
    |a| ^ (1 - θ) * |a| ^ θ ≲ a := by ugrow [g]

private lemma ratio (hj : j < k) : 0 ≤ (j:ℝ)/k ∧ 0 < 1 - (j:ℝ)/k := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  exact ⟨by positivity, sub_pos.mpr ((div_lt_one hk).mpr (by exact_mod_cast hj))⟩

section
variable [FiniteDimensional ℝ E] [RM.LocalPWAPI]

lemma Smooth.interp (h : Smooth u) (hw : w.Wide) (hj : j ≤ k) :
    w.fee j u ≲ w.fee 0 u ^ (1 - (j:ℝ) / k) * w.fee k u ^ ((j:ℝ)/k) := by
  obtain ⟨C, -, hC⟩ := RM.slabEstimates E k 0
  refine Bound.trans (y := C * w.fee 0 u ^ (1 - (j:ℝ) / k) * w.fee k u ^ ((j:ℝ)/k))
    (.of_le (w.nn _ _) ?_) ?_
  · filter_upwards [hw, h] with i hw hu
    simp only [Box.fee, dNorm_zero]
    exact (hC hw).1.interp (onBox hu) hj
  · simp only [mul_assoc]
    ugrow []

variable {q : Hy ℝ}

lemma Cost.interp (h : Big w k u (a * q^k)) (g : Big w 0 u a) (hw : w.Wide)
    (hq : Ev (0 < q)) (hj : j ≤ k) :
    Big w j u (a * q^j) := by
  obtain lt|rfl := lt_or_eq_of_le hj
  · refine ⟨h.sm, (h.sm.interp hw hj).trans ?_⟩
    obtain ⟨p,l⟩ := ratio lt
    have aux : Ev (|a * q^k| ^ ((j:ℝ)/k) = |a| ^ ((j:ℝ)/k) * q^j) := by
      filter_upwards [hq] with i hi
      have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt lt
      rw [abs_mul, abs_of_pos (pow_pos hi k), Real.mul_rpow (abs_nonneg _) (by positivity),
        ← Real.rpow_natCast_mul hi.le, mul_div_cancel₀ _ hk.ne', Real.rpow_natCast]
    exact ((bound_pow g.ample (w.nn _ _) l.le).mul
      ((bound_pow h.ample (w.nn _ _) p).trans (.of_ev_eq aux))).trans
      (by simp only [← mul_assoc]; exact (split_pow _ l).mul .rfl)
  · exact h

lemma Cost.compact (h : Big w k u a) (g : Tiny w 0 u a) (hw : w.Wide)
    (hj : j < k) : Tiny w j u a := by
  refine ⟨h.sm, (h.sm.interp hw hj.le).trans_little ?_⟩
  obtain ⟨p,l⟩ := ratio hj
  exact ((little_pow g.small (w.nn _ _) l).mul_bound
    (bound_pow h.ample (w.nn _ _) p)).trans_bound (split_pow _ l)

end

/-! ## Grading

`Grid` stores scale parameters. On a wide box:

* `Soft` (on perturbations) holds for the state perturbation, and all
  the algebraic expressions in it, up to appropriate factors.
* `Tag` holds for the raw curvature perturbation and source (less error).
  Can lose one derivative. Unlike `Soft` we need no pointwise bound; the
  quantity is tested instead by products with arbitrary `Soft` fields.

Crucially the grade of a product with a `Tag` is still just the product of
grades. For instance two `Soft` fields of grade 1 give a `Tag` of grade
`q` by multiplying one by a first derivative of the other; this follows
by a tame estimate.
-/

structure Grid where
  /-- Estimate order k on curvature; d=k+1 on the state. -/
  k : ℕ
  hk : 12 ≤ k
  /-- Frequency. -/
  q : Hy ℝ
  /-- Grade of state perturbation. -/
  A : Hy ℝ
  /-- Grade of connection perturbation. -/
  α : Hy ℝ
  /-- H^d allowance on state perturbation. May be zero. -/
  n : Hy ℝ
  freq : Ev (1 ≤ q)
  pos : Ev (0 < α ∧ 0 < A)
  range : α ≲ A ∧ A ≲ α * q ∧ α ≲ 1

namespace Grid

variable (e : Grid)

abbrev top := e.k + 1

/-- Sobolev price at grade 1. -/
def rate (j : ℕ) : Hy ℝ := e.n / (e.A * e.q^e.top) * e.q^j

lemma qp : Ev (0 < e.q) := by ugrow [e.freq]

lemma step (j) : e.rate (j+1) ≐ e.rate j * e.q := by
  unfold rate; simp only [pow_succ, ← mul_assoc]; exact ⟨.rfl, .rfl⟩

lemma finish : e.A * e.rate e.top ≐ e.n := by
  have h : Ev (0 < e.q ^ e.top) := e.qp.mono fun h => pow_pos h _
  unfold rate; ugrow [h,e.pos]

end Grid

structure Soft (e : Grid) (w : Box) (u : Hy (ESU → E)) (a : Hy ℝ) : Prop where
  cap : Cap w u a
  high (j : ℕ) : 6 ≤ j → j ≤ e.top → Big w j u (a * e.rate j)

/-- A soft difference, with controlled background field. -/
structure Pair (e : Grid) (w : Box) (u u' : Hy (ESU → E)) (a : Hy ℝ) : Prop where
  bg : Big w e.top u' a
  delta : Soft e w (u - u') a

structure Tag (e : Grid) (w : Box) (u : Hy (ESU → E)) (a : Hy ℝ) : Prop where
  high (j : ℕ) : 6 ≤ j → j ≤ e.k → Big w j u (a * e.rate j)
  prod (j : ℕ) (hj : 6 ≤ j) (hk : j ≤ e.k) {F G : Type}
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
      {f : Hy (ESU → F)} {b : Hy ℝ} (g : Soft e w f b) (L : NL F (NL E G)) :
    Big w j (fun p => L (f p) (u p)) (b * a * e.rate j)

variable {e : Grid}

namespace Soft

lemma pay (h : Soft e w u a) (g : a ≲ b) : Soft e w u b :=
  ⟨h.cap.pay g, fun j hj hk => (h.high j hj hk).pay (g.mul .rfl)⟩

lemma zero : Soft (E := E) e w 0 a := ⟨.zero, fun _ _ _ => .zero⟩

lemma add (h : Soft e w u a) (g : Soft e w u' a) : Soft e w (u+u') a :=
  ⟨h.cap.add g.cap, fun j hj hk => (h.high j hj hk).add (g.high j hj hk)⟩

lemma sub (h : Soft e w u a) (g : Soft e w u' a) : Soft e w (u-u') a :=
  ⟨h.cap.sub g.cap, fun j hj hk => (h.high j hj hk).sub (g.high j hj hk)⟩

lemma clm (h : Soft e w u a) (L : NL E F) : Soft e w (L ∘ u) a :=
  ⟨h.cap.clm L, fun j hj hk => (h.high j hj hk).clm L⟩

lemma congr (h : Soft e w u a) (g : Ev (u = u')) : Soft e w u' a :=
  ⟨h.cap.congr g, fun j hj hk => (h.high j hj hk).congr g⟩

lemma sum {ι : Type} (s : Finset ι) {u : Hy (ι → ESU → E)}
    (h : ∀ i, Soft e w (u i) a) : Soft e w (fun p => ∑ i ∈ s, u i p) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih => simp only [Finset.sum_insert hs]; exact (h i).add ih

lemma top (h : Soft e w u a) : Big w e.top u (a * e.rate e.top) :=
  h.high _ (by unfold Grid.top; have := e.hk; omega) le_rfl

variable [RM.LocalPWAPI] [FiniteDimensional ℝ E]

lemma of_ends (hw : w.Wide) (hc : Cap w u a)
    (hl : Big w 0 u (a * e.rate 0)) (hh : Big w e.top u (a * e.rate e.top)) :
    Soft e w u a := by
  refine ⟨hc, fun j hj hk => ?_⟩
  simp only [Grid.rate, pow_zero, mul_one, ← mul_assoc] at hl hh ⊢
  exact hh.interp hl hw e.qp hk

variable [FiniteDimensional ℝ F]

lemma bilin (h : Soft e w u a) (g : Soft e w f b) (hw : w.Wide)
    (L : NL E (NL F G)) :
    Soft e w (fun p => L (u p) (f p)) (a * b) :=
  ⟨h.cap.bilin g.cap L, fun j hj hk =>
    ((h.high j hj hk).tame (g.high j hj hk) hw h.cap g.cap L).pay (by ugrow [])⟩

variable [System] [API] [FiniteDimensional ℝ G]

lemma left (g : Soft e w f b) (h : Big w e.top u a) (hw : w.Wide)
    (L : NL E (NL F G)) :
    Soft e w (fun p => L (u p) (f p)) (a * b) := by
  have hk : 6 ≤ e.top := by unfold Grid.top; have := e.hk; omega
  exact ⟨(h.cap hw (by omega)).bilin g.cap L, fun j hj hg =>
    (h.mult (g.high j hj hg) hw hk hg L).pay (by ugrow [])⟩

lemma right (h : Soft e w u a) (g : Big w e.top f b) (hw : w.Wide)
    (L : NL E (NL F G)) :
    Soft e w (fun p => L (u p) (f p)) (a * b) :=
  (h.left g hw L.flip).pay (by ugrow [])

end Soft

namespace Pair

variable {v' v'' : Hy (ESU → E)}

lemma pay (h : Pair e w u u' a) (g : a ≲ b) : Pair e w u u' b :=
  ⟨h.bg.pay g, h.delta.pay g⟩

lemma diag (h : Big w e.top u a) : Pair e w u u a :=
  ⟨h, Soft.zero.congr (Ev.of_forall (sub_self u).symm)⟩

lemma add (h : Pair e w u u' a) (g : Pair e w v' v'' a) :
    Pair e w (u + v') (u' + v'') a :=
  ⟨h.bg.add g.bg, (h.delta.add g.delta).congr
    (Ev.of_forall (by intro; abel))⟩

lemma sub (h : Pair e w u u' a) (g : Pair e w v' v'' a) :
    Pair e w (u - v') (u' - v'') a :=
  ⟨h.bg.sub g.bg, (h.delta.sub g.delta).congr
    (Ev.of_forall (by intro; abel))⟩

lemma clm (h : Pair e w u u' a) (L : NL E F) : Pair e w (L ∘ u) (L ∘ u') a :=
  ⟨h.bg.clm L, (h.delta.clm L).congr (Ev.of_forall <| funext fun _ => map_sub ..)⟩

lemma congr (h : Pair e w u u' a) (g : Ev (u = v')) (g' : Ev (u' = v'')) :
    Pair e w v' v'' a :=
  ⟨h.bg.congr g', h.delta.congr (by
    filter_upwards [g,g'] with i h h'; rw [h,h'])⟩

variable [RM.LocalPWAPI] [FiniteDimensional ℝ E]

variable [FiniteDimensional ℝ F]

lemma comp (h : Pair e w u u' a) (hw : w.Wide) (ha : a ≲ 1)
    {H : E → F} (hH : ContDiff ℝ ∞ H) (hz : H 0 = 0) :
    Pair e w (H ∘ u) (H ∘ u') a := by
  have hk : 3 ≤ e.top := by unfold Grid.top; have := e.hk; omega
  have cu' := (h.bg.pay ha).cap hw hk
  have cu : Cap w u 1 :=
    ((h.delta.cap.pay ha).add cu').congr (.of_forall (sub_add_cancel u u'))
  exact ⟨h.bg.comp hw hk ha hH hz, h.delta.cap.comp_sub cu cu' hH, fun j hj hj' =>
    (h.delta.high j hj hj').comp_sub hw (by omega) cu ((h.bg.pay ha).down hj') hH⟩

variable [System] [API] [FiniteDimensional ℝ G]

lemma bilin (h : Pair e w u u' a) (g : Pair e w f f' b) (hw : w.Wide)
    (L : NL E (NL F G)) :
    Pair e w (fun p => L (u p) (f p)) (fun p => L (u' p) (f' p)) (a * b) := by
  have hk : 6 ≤ e.top := by unfold Grid.top; have := e.hk; omega
  refine ⟨h.bg.mult g.bg hw hk le_rfl L, ?_⟩
  apply (((h.delta.bilin g.delta hw L).add
    (h.delta.right g.bg hw L)).add (g.delta.left h.bg hw L)).congr
  apply Ev.of_forall; intro; funext p
  simp only [Pi.sub_apply, Pi.add_apply, map_sub, sub_apply]
  abel

end Pair

lemma Soft.tag [RM.LocalPWAPI] [FiniteDimensional ℝ E]
    (h : Soft e w u a) (hw : w.Wide) : Tag e w u a :=
  ⟨fun j hj hk => h.high j hj (Nat.le_succ_of_le hk),
    fun j hj hk => fun g L => (g.bilin h hw L).high j hj (Nat.le_succ_of_le hk)⟩

lemma Soft.deriv [RM.LocalPWAPI] [FiniteDimensional ℝ E]
    (h : Soft e w u a) (hw : w.Wide) (i : Fin 4) :
    Tag e w (Ederiv i u) (a * e.q) :=
  ⟨fun j hj hk =>
    ((h.high (j+1) (by omega) (Nat.succ_le_succ hk)).deriv i).pay (by ugrow [e.step j]),
    fun j hj hk => fun g L => by
      have h₁ : 6 ≤ j+1 := by omega
      have h₂ := Nat.succ_le_succ hk
      exact ((g.high _ h₁ h₂).tame_eds (h.high _ h₁ h₂) hw g.cap h.cap L [] [i] le_rfl).pay
        (by ugrow [e.step j])⟩

namespace Tag

lemma pay (h : Tag e w u a) (g : a ≲ b) : Tag e w u b :=
  ⟨fun j hj hk => (h.high j hj hk).pay (g.mul .rfl),
    fun j hj hk => fun t L => (h.prod j hj hk t L).pay (by ugrow [g])⟩

lemma add (h : Tag e w u a) (g : Tag e w u' a) : Tag e w (u+u') a :=
  ⟨fun j hj hk => (h.high j hj hk).add (g.high j hj hk),
    fun j hj hk => fun t L => ((h.prod j hj hk t L).add (g.prod j hj hk t L)).congr
      (Ev.of_forall <| funext fun _ => (map_add ..).symm)⟩

lemma sub (h : Tag e w u a) (g : Tag e w u' a) : Tag e w (u-u') a :=
  ⟨fun j hj hk => (h.high j hj hk).sub (g.high j hj hk),
    fun j hj hk => fun t L => ((h.prod j hj hk t L).sub (g.prod j hj hk t L)).congr
      (Ev.of_forall <| funext fun _ => (map_sub ..).symm)⟩

lemma congr (h : Tag e w u a) (g : Ev (u = u')) : Tag e w u' a :=
  ⟨fun j hj hk => (h.high j hj hk).congr g,
    fun j hj hk => fun t L => (h.prod j hj hk t L).congr (g.mono fun h => by rw [h])⟩

lemma zero : Tag (E := E) e w 0 a :=
  ⟨fun _ _ _ => .zero,
    fun _ _ _ => fun _ _ => Cost.zero.congr
      (.of_forall <| funext fun _ => (map_zero _).symm)⟩

lemma sum {ι : Type} (s : Finset ι) {u : Hy (ι → ESU → E)}
    (h : ∀ i, Tag e w (u i) a) : Tag e w (fun p => ∑ i ∈ s, u i p) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih => simp only [Finset.sum_insert hs]; exact (h i).add ih

open ContinuousLinearMap (compL)

lemma clm (h : Tag e w u a) (L : NL E F) : Tag e w (L ∘ u) a :=
  ⟨fun j hj hk => (h.high j hj hk).clm L,
    @fun j hj hk _ Y _ _ _ _ _ _ _ _ g M => h.prod j hj hk g (((compL ℝ E F Y).flip L).comp M)⟩

variable [RM.LocalPWAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ G]

lemma soft (h : Tag e w u a) (g : Soft e w f b) (hw : w.Wide)
    (L : NL F (NL E G)) :
    Tag e w (fun p => L (f p) (u p)) (b * a) := by
  refine ⟨fun j hj hk => h.prod j hj hk g L, ?_⟩
  intro j hj hk X Y _ _ _ _ _ _ _ _ t M
  have m := (t.clm M).bilin (g.clm L) hw (compL ℝ E G Y)
  exact (h.prod j hj hk m (ContinuousLinearMap.id ℝ (NL E Y))).pay (by ugrow [])

lemma mult [System] [API] (h : Tag e w u a) (g : Big w e.top f b) (hw : w.Wide)
    (L : NL F (NL E G)) :
    Tag e w (fun p => L (f p) (u p)) (b * a) := by
  constructor
  · intro j hj hk
    have jk : j ≤ e.top := Nat.le_succ_of_le hk
    exact (g.mult (h.high j hj hk) hw (hj.trans jk) jk L).pay (by ugrow [])
  · intro j hj hk X Y _ _ _ _ _ _ _ _ t M
    have m := (t.clm M).right (g.clm L) hw (compL ℝ E G Y)
    exact (h.prod j hj hk m (ContinuousLinearMap.id ℝ (NL E Y))).pay (by ugrow [])

end Tag

/-! ## Slab calculus -/

lemma vol_box (x y : ℝ) :
    (iSlabVol (Icc x y)).real univ = max (y-x) 0 * area3.real north := by
  rw [Measure.real_def, iSlabVol, Measure.restrict_apply_univ]
  change ((volume.prod area3) (Icc x y ×ˢ north)).toReal = _
  rw [Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal']
  rfl

open SlabLaw

lemma ae_box (x y : ℝ) : ∀ᵐ p ∂iSlabVol (Icc x y), p ∈ iSlab (Icc x y) :=
  ae_restrict_mem (ms_half measurableSet_Icc)

lemma dNorm_box_congr {x y : ℝ} {u v : ESU → E}
    (h : EqOn u v (iSlab (Icc x y))) :
    dNorm k (iSlabVol (Icc x y)) u = dNorm k (iSlabVol (Icc x y)) v := by
  have hn (z : ℝ) : ∀ᵐ p ∂iSlabVol (Icc x y), p.1 ≠ z := by
    apply ae_restrict_of_ae
    rw [ae_iff, volESU]
    simp only [not_not, ne_eq]
    rw [show {p : ESU | p.1 = z} = {z} ×ˢ univ from Set.ext fun _ =>
      ⟨fun g => ⟨g,trivial⟩,fun g => g.1⟩, Measure.prod_prod]
    simp
  apply dNorm_congr
  filter_upwards [ae_box x y, ae_pos measurableSet_Icc, hn x, hn y] with p hp hz hx hy
  have g : p.1 ∈ Icc x y := hp.1
  filter_upwards [continuous_fst.continuousAt.eventually (Icc_mem_nhds
    (g.1.lt_of_ne hx.symm) (g.2.lt_of_ne hy)),
    continuous_z.continuousAt.eventually (le_mem_nhds hz)] with a ga za
  exact h ⟨ga,za⟩

namespace Cost

lemma eqOn (h : Cost σ w k u a) (g : Smooth u') (he : Ev (EqOn u u' w.S)) :
    Cost σ w k u' a :=
  h.of_le g (he.mono fun e => (dNorm_box_congr e).ge)

lemma join (h : Cost σ w k u a) (g : Cost σ v k u a)
    {z : Box} (hz : Ev (z.I ⊆ w.I ∪ v.I)) :
    Cost σ z k u a := by
  refine ⟨h.sm, (h.fee.add g.fee).pre (.of_le (z.nn _ _) ?_)⟩
  filter_upwards [h.sm.good w k, g.sm.good v k, hz] with i h g hz
  apply le_trans _ (h.dNorm_add_measure g)
  apply (h.add_measure g).dNorm_mono_measure
  apply le_trans _ (Measure.restrict_union_le w.S v.S)
  refine Measure.restrict_mono ?_ le_rfl
  exact fun _ hx => (hz hx.1).imp (fun g => ⟨g,hx.2⟩) (fun g => ⟨g,hx.2⟩)

lemma glue (h : Cost σ ⟨r,s⟩ k u a) (g : Cost σ ⟨s,t⟩ k u a) :
    Cost σ ⟨r,t⟩ k u a :=
  h.join g (.of_forall fun hx => Icc_subset_Icc_union_Icc hx)

end Cost

lemma Strength.rel.sum {ι : Type} (s : Finset ι) {v : Hy (ι → ℝ)}
    (h : ∀ i ∈ s, σ.rel (v i) a) : σ.rel (∑ i ∈ s, v i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Cost.of_eds (hu : Smooth u)
    (h : ∀ is : List (Fin 4), is.length ≤ k → Cost σ w 0 (Ederivs is u) a) :
    Cost σ w k u a := by
  refine ⟨hu, ?_⟩
  unfold Box.fee dNorm
  refine Strength.rel.sum _ (v := fun is => lpNorm (Ederivs is u) 2 w.vol) fun is hi => ?_
  simpa only [Box.fee, dNorm_zero] using (h is (mem_frameWords.mp hi)).fee

lemma Cost.of_deriv (h : Cost σ w 0 u a) (g : ∀ i, Cost σ w k (Ederiv i u) a) :
    Cost σ w (k+1) u a := by
  refine of_eds h.sm fun is hi => ?_
  induction is using List.reverseRecOn with
  | nil => exact h
  | append_singleton is i =>
    simp only [Ederivs, frDs_append]
    exact (g i).eds is (by simpa using hi)

lemma Cap.ltwo (h : Cap w u a) (hu : Smooth u) :
    Big w 0 u (a * Real.sqrt (w.r - w.l)) := by
  obtain ⟨b, hb, h⟩ := h
  let C := Real.sqrt (area3.real north)
  refine ⟨hu, Bound.trans (y := |b| * (Real.sqrt (w.r - w.l) * C))
    (.of_le (w.nn _ _) ?_) (by ugrow [hb])⟩
  filter_upwards [h] with i h
  have : IsFiniteMeasure w.vol :=
    ⟨by rw [Box.vol, iSlabVol, Measure.restrict_apply_univ]
        exact (compact_half isCompact_Icc).measure_lt_top⟩
  rw [Box.fee, dNorm_zero]
  calc
    _ ≤ lpNorm (fun _ => b) 2 w.vol := ltwo_mono (memLp_const _) ((ae_box _ _).mono
      fun p hp => (h p hp).trans (le_abs_self _))
    _ = _ := by
      rw [lpNorm_const' (by norm_num) (by simp), Box.vol, vol_box, ENNReal.toReal_ofNat,
        ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul (le_max_right ..), Real.sqrt_monotone.map_max,
        Real.sqrt_zero, max_eq_left (Real.sqrt_nonneg _)]
      rfl

abbrev Box.Short (w : Box) : Prop := w.r - w.l ≲ 1

lemma Cost.of_cap (hw : w.Short) (hu : Smooth u)
    (h : ∀ is : List (Fin 4), is.length ≤ k → Cap w (Ederivs is u) a) :
    Big w k u a :=
  of_eds hu fun is hi => ((h is hi).ltwo (hu.eds is)).pay (by unfold Box.Short at hw; ugrow [hw])

lemma Cost.stationary (hw : w.Short) (k : ℕ) {u : ESU → E} (hu : Cm ESU ∞ u)
    (hs : ∀ a x, u (ESU.shift a x) = u x) : Big w k u 1 := by
  obtain ⟨C, -, hC⟩ := ESU.isCylFrame.frNorm_bound_stationary (k := k) isCompact_univ
    (fun _ _ => onBox hu _ (mem_univ _)) hs
  exact of_cap hw (.of_forall hu) fun _ hi =>
    ⟨C, .const C, .of_forall fun p _ => (norm_frDs_le_frNorm hi).trans (hC p trivial)⟩

lemma Cost.const (hw : w.Short) (k : ℕ) (x : E) : Big w k (fun _ => x) 1 :=
  stationary hw k cm_const fun _ _ => rfl

/-! ## Mixed interpolation -/

lemma Cost.mixed [RM.LocalPWAPI] [FiniteDimensional ℝ E]
    (h : Big w k u a) (hw : w.Wide)
    (g : ∀ j ≤ k, Tiny w 0 (Ederivs (List.replicate j 0) u) a)
    (is : List (Fin 4)) (hi : is.length ≤ k) (hp : 0 < is.count 0) :
    Tiny w 0 (Ederivs is u) a := by
  let θ : ℝ := (is.count 0 : ℝ) / k
  have gc : is.count 0 ≤ k := List.count_le_length.trans hi
  have hk := hp.trans_le gc
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr <|
    (div_le_one (by positivity)).mpr (by exact_mod_cast gc)
  let s : Hy ℝ := ∑ j ∈ Finset.range (k+1), w.fee 0 (Ederivs (List.replicate j 0) u)
  have hs : s ≺₀ a :=
    Strength.rel.sum (σ := .little) _
      (v := fun j => w.fee 0 (Ederivs (List.replicate j 0) u))
      fun j hj => (g j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).fee
  obtain ⟨C, -, hC⟩ := RM.slabEstimates E k 0
  refine ⟨h.sm.eds is, Bound.trans_little (y := w.fee k u ^ (1-θ) * s ^ θ) ?_ ?_⟩
  · refine Bound.trans (y := C * (w.fee k u ^ (1-θ) * s ^ θ))
      (.of_le (w.nn _ _) ?_) (by ugrow [])
    filter_upwards [hw, h.sm] with i hw hu
    simpa only [Box.fee, dNorm_zero, s, mul_assoc] using (hC hw).1.mixed (onBox hu) hi
  · have nn : Ev (0 ≤ s) := .of_forall <| Finset.sum_nonneg fun _ _ => dNorm_nonneg
    exact ((bound_pow h.ample (w.nn _ _) hθ').mul_little
      (little_pow hs nn hθ)).trans_bound (by ugrow [hθ,hθ'])

end

/-! ## Fields of the geometric equation

Local estimates, on wide but bounded slabs. No equation hypotheses.
-/

open Adapter (Reduced HighPair)

abbrev History := ESU → Phase
abbrev Pot := Frm LorAlg
abbrev Curv := Two LorAlg

/-! ## Linear operations -/

def linear [FiniteDimensional ℝ E] (L : E → F) (h : IsLinearMap ℝ L) : NL E F :=
  (h.mk' L).toContinuousLinearMap

def av : NL Phase Gap := linear Phase.a ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def dual : NL Phase (Two TAlg) := linear Phase.b ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def pot : NL Phase Pot := linear Phase.c ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def curv : NL Phase Curv := linear Phase.F ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def pair : NL Phase HighPair := pot.prod curv
def red : NL Phase Reduced := av.prod pair
def vals : NL State Phase := linear State.vals ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def a (f : History) := av ∘ f
def V (f g : History) := graph (f - g)

/-- Read the derivative off the graph. -/
def slope (i : Fin 4) : NL State Gap :=
  linear (fun v j => v.grad i j - (ESU.A₀ i).br (v.vals.a j) +
    sum4 fun k => ESU.gamma i j k • v.vals.a k) (by poly_fam)

lemma deriv_a (f : History) (i : Fin 4) :
    Ederiv i (a f) = slope i ∘ graph f := by
  funext p j
  let b := (ESU.A₀ i).br (a f p j)
  let s := sum4 fun k => ESU.gamma i j k • a f p k
  change _ = Ederiv i (a f) p j - s + b - b + s
  rw [add_sub_cancel_right, sub_add_cancel]

/-- Form the graph from the value and derivative. -/
def scribe : NL (Phase × Frm Gap) State :=
  linear (fun x => (x.1, fun i j => (x.2 i j -
    sum4 fun k => ESU.gamma i j k • x.1.a k) + (ESU.A₀ i).br (x.1.a j))) (by poly_fam)

/-- Constant-coefficient operation giving the high exterior derivative. -/
def highOp : NL (Pot × Frm Pot) Curv :=
  linear (fun x => d₁ (fun i j =>
    x.2 i j - sum4 fun k => ESU.gamma i j k • x.1 k) +
      w11 TAlg.op ESU.A₀ x.1) (by poly_fam)

lemma graph_eq (f : History) :
    graph f = scribe ∘ (fun p => (f p, Ed (a f) p)) :=
  rfl

lemma high_eq (u : ESU → Pot) :
    highDiff u = highOp ∘ (fun p => (u p, Ed u p)) :=
  rfl

variable {e : Grid} {w : Box} {b : Hy ℝ}
  {u : Hy (ESU → E)} {f g : Hy History}

namespace Cost

variable {σ : Strength} {k : ℕ}

lemma grad (h : Cost σ w (k+1) u b) : Cost σ w k (Ed u) b := by
  have hg := sum Finset.univ (fun i =>
    (h.deriv i).clm (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) i))
  exact hg.congr (Ev.of_forall <| funext fun p => Finset.univ_sum_single (Ed u p))

lemma high {u : Hy (ESU → Pot)} (h : Cost σ w (k+1) u b) :
    Cost σ w k (highDiff u) b :=
  (((h.down (Nat.le_succ _)).prod h.grad).clm highOp).congr (.of_forall (high_eq _).symm)

lemma graph (h : Cost σ w k f b) (g : Cost σ w (k+1) (a f) b) :
    Cost σ w k (Action.graph f) b :=
  ((h.prod g.grad).clm scribe).congr (.of_forall (graph_eq _).symm)

lemma vals' (h : Cost σ w k (Action.graph f) b) : Cost σ w k f b :=
  h.clm vals

lemma conn (h : Cost σ w k (Action.graph f) b) : Cost σ w (k+1) (a f) b :=
  ((h.vals'.clm av).down (Nat.zero_le _)).of_deriv (fun i =>
    (h.clm (slope i)).congr (Ev.of_forall (deriv_a _ _).symm))

end Cost

lemma Tag.prodMk {v : Hy (ESU → F)} (h : Tag e w u b) (g : Tag e w v b) :
    Tag e w (fun p => (u p, v p)) b := by
  apply ((h.clm (ContinuousLinearMap.inl ℝ E F)).add (g.clm (ContinuousLinearMap.inr ℝ E F))).congr
  apply Ev.of_forall; intro; ext <;> simp

lemma Soft.grad [FiniteDimensional ℝ E] [RM.LocalPWAPI]
    (h : Soft e w u b) (hw : w.Wide) : Tag e w (Ed u) (b * e.q) := by
  have hg := Tag.sum Finset.univ (fun i =>
    (h.deriv hw i).clm (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) i))
  exact hg.congr (Ev.of_forall <| funext fun p => Finset.univ_sum_single (Ed u p))

lemma Soft.dhigh [RM.LocalPWAPI] {u : Hy (ESU → Pot)}
    (h : Soft e w u b) (hw : w.Wide) :
    Tag e w (highDiff u) (b * e.q) :=
  ((((h.tag hw).pay (by ugrow [e.freq])).prodMk (h.grad hw)).clm highOp).congr
    (.of_forall (high_eq _).symm)

lemma Smooth.eds_clm (h : Smooth u) (is : List (Fin 4)) (L : NL E F) :
    Ev (Ederivs is (L ∘ u) = L ∘ Ederivs is u) :=
  h.mono fun hu => funext fun _ => ESU.isDFrame.frDs_clm is (onBox hu _ (mem_univ _)) L

lemma Smooth.eds_sub {u' : Hy (ESU → E)} (h : Smooth u) (g : Smooth u') (is : List (Fin 4)) :
    Ev (Ederivs is (u - u') = Ederivs is u - Ederivs is u') :=
  (h.and g).mono fun hu => funext fun _ =>
    ESU.isDFrame.frDs_sub is (onBox hu.1 _ (mem_univ _)) (onBox hu.2 _ (mem_univ _))

lemma Cost.project_grad {σ : Strength} (hu : Smooth u) (is : List (Fin 4))
    (h : Cost σ w 0 (Ederivs is u) b)
    (g : ∀ i, Cost σ w 0 (Ederivs (is ++ [i]) u) b) :
    Cost σ w 0 (Ederivs is (fun p => (u p, Ed u p))) b := by
  have hs : Smooth (fun p => (u p, Ed u p)) := hu.mono fun h => h.prodMk (Ed_cm h)
  let X : Hy (ESU → E × Frm E) := Ederivs is (fun p => (u p, Ed u p))
  have hf : Cost σ w 0 (fun p => (X p).1) b :=
    h.congr (hs.eds_clm is (ContinuousLinearMap.fst ℝ E (Frm E)))
  have hg (i) : Cost σ w 0 (fun p => (X p).2 i) b := by
    let L : NL (E × Frm E) E :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ E (Frm E))
    have gi := g i
    simp only [Ederivs, frDs_append] at gi
    exact gi.congr (hs.eds_clm is L)
  have hsnd := Cost.sum Finset.univ (fun i =>
    (hg i).clm (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => E) i))
  have hsnd' : Cost σ w 0 (fun p => (X p).2) b :=
    hsnd.congr (Ev.of_forall <| funext fun p => Finset.univ_sum_single (X p).2)
  exact hf.prod hsnd'

abbrev dt (j : ℕ) := List.replicate j (0 : Fin 4)

lemma Cost.temporal_high [RM.LocalPWAPI] {u : Hy (ESU → Pot)} {k : ℕ}
    (h : Big w (k+1) u b) (hw : w.Wide) (hk : 0 < k)
    (g : ∀ j ≤ k+1, Tiny w 0 (Ederivs (dt j) u) b) :
    Tiny w 0 (Ederivs (dt k) (highDiff u)) b := by
  have hm (i : Fin 4) := h.mixed hw g (dt k ++ [i]) (by simp [dt]) (by
    simp only [List.count_append, dt, List.count_replicate_self]
    omega)
  have hp := Cost.project_grad h.sm (dt k) (g k (by omega)) hm
  have hs : Smooth (fun p => (u p, Ed u p)) := h.sm.mono fun h => h.prodMk (Ed_cm h)
  simp only [high_eq]
  exact (hp.clm highOp).congr ((hs.eds_clm _ highOp).mono fun h => h.symm)

abbrev app (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  ContinuousLinearMap.id ℝ (NL X Y)

section
variable [System] [API] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {L M : Hy (ESU → NL E F)} {v : Hy (ESU → E)} {c : Hy ℝ}

lemma Pair.act [RM.LocalPWAPI] (h : Pair e w L M b) (g : Pair e w u v c) (hw : w.Wide) :
    Pair e w (fun p => L p (u p)) (fun p => M p (v p)) (b*c) :=
  h.bilin g hw (app E F)

lemma Cost.act {σ : Strength} {j k : ℕ}
    (h : Big w k L b) (g : Cost σ w j u c) (hw : w.Wide) (hk : 6 ≤ k) (hj : j ≤ k) :
    Cost σ w j (fun p => L p (u p)) (b*c) :=
  h.mult g hw hk hj (app E F)

end

lemma coeff (hw : w.Short) (k : ℕ) {H : Tcr → E} (h : ContDiff ℝ ∞ H) :
    Big w k (H ∘ ESU.I₀) 1 :=
  Cost.stationary hw _ (I₀_cm.postcomp h) (fun _ _ => rfl)

def rawConn (I : Tcr) : NL Phase Gap :=
  linear (fun v => v.a + insertJ₁ I v.c) (by poly_fam)

lemma rawConn_smooth : ContDiff ℝ ∞ rawConn := by
  refine contDiff_clm_apply_iff.mpr fun v => ?_
  change ContDiff ℝ ∞ (fun I => v.a + insertJ₁ I v.c); poly_fam

def gap (f : History) (p : ESU) := rawConn (ESU.I₀ p) (f p)

lemma raw_A (f : History) (p) : (toRaw f p).A = ESU.A₀ + gap f p :=
  add_assoc ..

/-! ## The three algebraic steps of recovery -/

section
variable [Adapter.SplitAPI]

def grade : Adapter.Grading := Classical.choice Adapter.grading

def bend (f : History) (p : ESU) :=
  grade.B₀ (ESU.I₀ p) (red (f p)) (pair (f p))

lemma W_eq (f : History) : W f = high f + bend f := by
  funext p
  have h := Adapter.splitHigh_toRaw f p
  rw [Adapter.splitHigh, Adapter.splitConn_toRaw] at h
  exact (sub_eq_iff_eq_add.mp h).trans (congrArg (_ + ·) (grade.shift _ (red (f p))))

def knot (f : History) (p : ESU) :=
  let I := ESU.I₀ p
  let x := red (f p)
  grade.B₁ I x x.2 + grade.T₁ I x.1 x x.2

lemma exterior_high {f : History} (hf : Cm ESU ∞ f) (p) :
    highDiff₂ (high f) p =
      (residual f p).G + (grade.L₁ (ESU.I₀ p) (pair (f p)) + knot f p) := by
  apply (Adapter.highDiff₂_eq ((hf p).of_le (by decide))).trans
  apply (grade.high (ESU.I₀ p) (red (f p)) (residual f p)).trans
  rw [add_assoc (grade.L₁ _ _)]
  rfl

def cross (f : History) (p : ESU) :=
  grade.B₂ (ESU.I₀ p) (a f p) (red (f p))

lemma connection {f : History} (hf : Cm ESU ∞ f) {p} (h : (f p).Good p) :
    (connDiff (a f) p, (f p).b) =
      ((residual f p).F,0) + (grade.L₂ (ESU.I₀ p) (pair (f p)) + cross f p) := by
  have he : connDiff (a f) p = Adapter.recConn (toSplit f p) (residual f p) :=
    Adapter.connDiff_eq ((hf p).of_le (by decide))
  rw [h.dual, he]
  exact grade.conn _ (red (f p)) _

end

/-! ## Boot bounds -/

/-- The gridded estimates start with these boot, low and background bounds
on a single window. -/
structure Ambient (e : Grid) (w : Box) (f g : Hy History) : Prop where
  wide : w.Wide
  short : w.Short
  bg : Big w (e.top + 2) g e.α
  boot : Big w e.top (V f g) e.n
  low : Big w 0 (V f g) (e.α * e.rate 0)
  cap : Cap w (V f g) e.A
  cap_a : Cap w (a f - a g) e.α

lemma Grid.hk' (e : Grid) : 6 ≤ e.k := le_trans (by decide) e.hk

lemma Grid.hd (e : Grid) : 6 ≤ e.top := Nat.le_succ_of_le e.hk'

namespace Ambient

variable (h : Ambient e w f g)
include h

lemma shrink {v : Box} (s : v.Sub w) (hw : v.Wide) : Ambient e v f g := by
  have hs : v.Short := by
    refine Bound.trans ?_ h.short
    unfold Box.Wide at hw; unfold Box.Sub at s
    aprice [s,hw]
  exact ⟨hw, hs, h.bg.shrink s, h.boot.shrink s, h.low.shrink s,
    h.cap.shrink s, h.cap_a.shrink s⟩

lemma smf : Smooth f :=
  by simpa using h.boot.vals'.sm.add h.bg.sm

variable [RM.LocalPWAPI]

lemma state : Soft e w (V f g) e.A :=
  .of_ends h.wide h.cap (h.low.pay (e.range.1.mul .rfl)) (h.boot.pay e.finish.2)

lemma fields : Pair e w f g e.A :=
  ⟨(h.bg.down (by omega)).pay e.range.1, h.state.clm vals⟩

lemma a_charge : Big w e.top (a f - a g) (e.n / e.q) :=
  (h.state.high _ e.hk' (Nat.le_succ _)).conn.pay (by
    have fin : e.A * e.rate (e.k + 1) ≐ e.n := e.finish
    ugrow [fin,e.step e.k,e.freq])

lemma avPair : Pair e w (a f) (a g) e.α := by
  refine ⟨(h.bg.down (by omega)).clm av, .of_ends h.wide h.cap_a ?_ ?_⟩
  · exact h.low.vals'.clm av
  · exact h.a_charge.pay (by ugrow [e.range.2.1,e.finish,e.freq])

lemma derivPair (i : Fin 4) : Pair e w (Ederiv i (a f)) (Ederiv i (a g)) e.A := by
  refine ⟨((h.bg.down (by omega)).clm av).deriv i |>.pay e.range.1, ?_⟩
  apply (h.state.clm (slope i)).congr
  exact ((h.smf.comp av.contDiff).eds_sub (h.bg.sm.comp av.contDiff) [i]).mono
    fun eq => (deriv_a (f - g) i).symm.trans eq

/-! ### Coefficients of the first order system -/

lemma variablePart [FiniteDimensional ℝ E] {H : Gap → E}
    (hs : ContDiff ℝ ∞ H) :
    Pair e w (fun p => H (a f p) - H 0) (fun p => H (a g p) - H 0) e.α :=
  h.avPair.comp h.wide e.range.2.2 (hs.sub contDiff_const) (sub_self _)

lemma change [FiniteDimensional ℝ E] {H : Gap → E} (hs : ContDiff ℝ ∞ H) :
    Soft e w (H ∘ a f - H ∘ a g) e.α := by
  apply (h.variablePart hs).delta.congr
  apply Ev.of_forall; intro; funext; exact sub_sub_sub_cancel_right ..

lemma full [FiniteDimensional ℝ E] {H : Gap → E} (hs : ContDiff ℝ ∞ H) :
    Pair e w (H ∘ a f) (H ∘ a g) 1 := by
  apply (((h.variablePart hs).pay e.range.2.2).add
    (Pair.diag (Cost.const h.short _ (H 0)))).congr <;>
    exact .of_forall (funext fun _ => sub_add_cancel ..)

lemma full_bg [FiniteDimensional ℝ E] {H : Gap → E} (hs : ContDiff ℝ ∞ H) :
    Big w (e.top+2) (H ∘ a g) 1 := by
  have r := (h.bg.clm av).comp h.wide (by have := e.hd; omega) e.range.2.2
    (hs.sub contDiff_const) (sub_self _)
  apply ((r.pay e.range.2.2).add (Cost.const h.short _ (H 0))).congr
  exact .of_forall (funext fun _ => sub_add_cancel ..)

variable [System] [API]

lemma changeDeriv [FiniteDimensional ℝ E] {H : Gap → E}
    (hs : ContDiff ℝ ∞ H) (i : Fin 4) :
    Soft e w (Ederiv i (H ∘ a f - H ∘ a g)) e.A := by
  have r := ((h.full (hs.fderiv_right le_rfl)).act (h.derivPair i)
    h.wide).pay (show 1 * e.A ≲ e.A by ugrow [])
  apply r.delta.congr
  filter_upwards [h.smf.comp av.contDiff, h.bg.sm.comp av.contDiff] with _ hf hg
  funext p
  have hd := hs.differentiable (by simp)
  have hfg := frD_sub ESU.frame (((hf.postcomp hs) p).of_le (by decide))
    (((hg.postcomp hs) p).of_le (by decide)) i
  exact (hfg.trans (congrArg₂ (· - ·)
    (frD_postcomp _ ((hf p).of_le (by decide)) (hd _) i)
    (frD_postcomp _ ((hg p).of_le (by decide)) (hd _) i))).symm

lemma gapPair : Pair e w (gap f) (gap g) e.A :=
  ((Pair.diag (coeff h.short _ rawConn_smooth)).act h.fields h.wide).pay (by ugrow [])

lemma low_pair : Pair e w (fun p => B f p - B₀) (fun p => B g p - B₀) e.A := by
  have h₁ := (h.full API.smooth_low).act h.gapPair h.wide
  have h₂ := (h.variablePart API.smooth_low).act
    (Pair.diag (Cost.const h.short _ ESU.A₀)) h.wide
  have eq (f : History) (p) :
      Height.low (a f p) (gap f p) + (Height.low (a f p) ESU.A₀ - B₀) = B f p - B₀ := by
    rw [B, raw_A, map_add, ← add_sub_assoc, add_comm]; rfl
  exact ((h₁.pay (by ugrow [])).add (h₂.pay (by ugrow [e.range.1]))).congr
    (.of_forall (funext (eq _))) (.of_forall (funext (eq _)))

/-! ### Quadratic and cubic terms -/

variable [Adapter.SplitAPI]

lemma bendPair : Pair e w (bend f) (bend g) (e.A * e.A) := by
  have h₁ := (Pair.diag (coeff h.short _ grade.smooth_B₀)).act (h.fields.clm red)
    h.wide
  exact (h₁.act (h.fields.clm pair) h.wide).pay (by ugrow [])

lemma knotPair : Pair e w (knot f) (knot g) (e.A * e.A) := by
  have hx := h.fields.clm red
  have hy := h.fields.clm pair
  have hb := Pair.diag (coeff h.short e.top grade.smooth_B₁)
  have ht := (Pair.diag (coeff h.short _ grade.smooth_T₁)).act h.avPair
    h.wide
  have h₁ := (hb.act hx h.wide).act hy h.wide
  have h₂ := (ht.act hx h.wide).act hy h.wide
  exact (h₁.pay (by ugrow [])).add (h₂.pay (by ugrow [e.range.2.2]))

/-! ### Curvature -/

omit [RM.LocalPWAPI] in
lemma bg_W : Big w (e.top+1) (W g) e.α := by
  have hk : 6 ≤ e.top + 1 := Nat.le_succ_of_le e.hd
  have hp := h.bg.down (Nat.le_succ _)
  have hd := ((h.bg.clm pot).high).add (hp.clm curv)
  have h₁ := (coeff h.short _ grade.smooth_B₀).act (hp.clm red) h.wide hk le_rfl
  have h₂ := h₁.act (hp.clm pair) h.wide hk le_rfl
  exact (hd.add (h₂.pay (by ugrow [e.range.2.2]))).congr (.of_forall (W_eq _).symm)

lemma bg_Z : Big w (e.top+1) (Z g) e.α := by
  have hk : 6 ≤ e.top + 2 := by have := e.hd; omega
  exact ((h.full_bg API.smooth_encode).act h.bg_W h.wide hk (Nat.le_succ _)).pay (by ugrow [])

lemma tag_W : Tag e w (W f - W g) (e.A * e.q) := by
  have hd := (h.fields.delta.clm pot).dhigh h.wide
  have hf := (h.fields.delta.clm curv).tag h.wide
  have hb := h.bendPair.delta.tag h.wide
  apply ((hd.add (hf.pay (by ugrow [e.freq]))).add (hb.pay (by ugrow [e.range]))).congr
  filter_upwards [h.smf, h.bg.sm] with i hf hg
  rw [W_eq, W_eq, add_sub_add_comm, ← high_sub hf hg]; rfl

end Ambient

lemma Tag.front [RM.LocalPWAPI] [System] [API]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L M : Hy (ESU → NL E F)} {c : Hy ℝ}
    (h : Tag e w u b) (g : Pair e w L M c) (hw : w.Wide) :
    Tag e w (fun p => L p (u p)) (c * b) := by
  apply ((h.soft g.delta hw (app E F)).add (h.mult g.bg hw (app E F))).congr
  exact .of_forall (funext fun _ => sub_add_cancel ..)

lemma app_split {L M : NL E F} {x y : E} :
    L (x-y) + (L-M) y = L x - M y := by
  rw [map_sub, sub_apply]
  abel

namespace Ambient
variable [RM.LocalPWAPI] [System] [API] [Adapter.SplitAPI] (h : Ambient e w f g)
include h

lemma tag_Z : Tag e w (Z f - Z g) (e.A * e.q) := by
  have h₁ := h.tag_W.front (h.full API.smooth_encode) h.wide
  have h₂ := (h.change API.smooth_encode).right (h.bg_W.down (Nat.le_succ _))
    h.wide (app Curv Signal)
  exact ((h₁.pay (by ugrow [])).add ((h₂.tag h.wide).pay (by ugrow [e.range,e.freq]))).congr
    (.of_forall (funext fun _ => app_split))

end Ambient

lemma Cost.lift_eds {σ : Strength} {u' : Hy (ESU → E)} {is : List (Fin 4)}
    (h : Cost σ w is.length (u - u') b)
    (hu : Smooth u) (hu' : Smooth u') (g : Cost σ w 0 (Ederivs is u') b) :
    Cost σ w 0 (Ederivs is u) b :=
  ((h.eds is (zero_add _).le).add g).congr
    ((hu.eds_sub hu' is).mono fun h => by rw [h, sub_add_cancel])

lemma Tag.top (h : Tag e w u b) :
    Big w e.k u (b * e.n / (e.A * e.q)) :=
  (h.high _ e.hk' le_rfl).pay (by
    have fin : e.A * e.rate (e.k + 1) ≐ e.n := e.finish
    ugrow [fin,e.step e.k,e.pos,e.freq])

lemma Tag.low (h : Tag e w u b) :
    Big w (e.k-1) u (b * e.n / (e.A * e.q) / e.q) := by
  have hk := e.hk
  have fin : e.A * e.rate (e.k + 1) ≐ e.n := e.finish
  have s := e.step (e.k-1); rw [Nat.sub_add_cancel (by omega)] at s
  exact (h.high _ (by omega) (Nat.sub_le ..)).pay (by ugrow [fin,e.step e.k,s,e.pos,e.freq])

namespace Ambient
variable [RM.LocalPWAPI] [System] [API] [Adapter.SplitAPI] (h : Ambient e w f g)
include h

lemma estimate_Z : Big w e.k (Z f - Z g) e.n :=
  h.tag_Z.top.pay (by ugrow [])

lemma estimate_W : Big w e.k (W f - W g) e.n :=
  h.tag_W.top.pay (by ugrow [])

/-- For the early phase the temporal energy is already small,
by sharp mixed derivative control of the potential and
`e.α` gain on the leading encoding error. -/
lemma temporal (ha : e.α ≺ 1) (hq : 1 ≺ e.q)
    (ht : ∀ j ≤ e.top, Tiny w 0 (Ederivs (dt j) (V f g)) e.n) :
    Tiny w 0 (Z f - Z g) e.n ∧ Tiny w 0 (Ederivs (dt e.k) (Z f - Z g)) e.n := by
  refine ⟨(h.tag_Z.low.down (Nat.zero_le _)).save (by ugrow [hq]), ?_⟩
  -- Remove the encoding coefficient.
  have h₁ := h.tag_W.front (h.variablePart API.smooth_encode) h.wide
  have h₂ := (h.change API.smooth_encode).right (h.bg_W.down (Nat.le_succ _))
    h.wide (app Curv Signal)
  have err : Tiny w e.k ((Z f - Z g) - (encode 0) ∘ (W f - W g)) e.n := by
    apply ((h₁.top.save (by ugrow [ha])).add
      ((h₂.tag h.wide).top.save (by ugrow [ha,e.range.1,hq]))).congr
    apply Ev.of_forall; intro; funext p
    change (encode (a f p) (W f p - W g p) - encode 0 _) +
      (encode (a f p) - encode (a g p)) (W g p) = _
    rw [sub_add_eq_add_sub,app_split]; rfl
  apply (err.down (by simp [dt])).lift_eds h.estimate_Z.sm
    (h.estimate_W.sm.comp (encode 0).contDiff)
  suffices H : Tiny w 0 (Ederivs (dt e.k) (W f - W g)) e.n from
    (H.clm (encode 0)).congr ((h.estimate_W.sm.eds_clm _ (encode 0)).mono fun eq => eq.symm)
  -- Remove lower terms in the curvature expression.
  have err' : Tiny w e.k ((W f - W g) - highDiff (pot ∘ (f-g))) e.n := by
    have hb := (h.bendPair.delta.tag h.wide).top
    have hc := ((h.fields.delta.clm curv).tag h.wide).top
    apply ((hc.save (by ugrow [hq])).add (hb.save (by ugrow [e.range.2.1,ha]))).congr
    filter_upwards [h.smf,h.bg.sm] with i hf hg
    rw [W_eq,W_eq,add_sub_add_comm,← high_sub hf hg]
    change _ = highDiff (pot ∘ (f-g)) + (curv ∘ (f-g)) + _ - _
    abel
  have hp := h.boot.vals'.clm pot
  apply (err'.down (by simp [dt])).lift_eds h.estimate_W.sm hp.high.sm
  apply hp.temporal_high h.wide (lt_of_lt_of_le (by decide) e.hk)
  intro j hj
  exact ((ht j hj).clm (pot.comp vals)).congr
    ((h.boot.sm.eds_clm _ (pot.comp vals)).mono fun eq => eq.symm)

end Ambient

/-! ### Dirac equation and coefficient switching -/

lemma deriv_sub {u v : ESU → E} (hu : Cm ESU ∞ u) (hv : Cm ESU ∞ v) (i) :
    Ederiv i (u-v) = Ederiv i u - Ederiv i v :=
  funext fun p => frD_sub _ ((hu p).of_le (by decide)) ((hv p).of_le (by decide)) i

variable [System]

def symb (i : Fin 4) (x : Gap) := sym x i

lemma symb_smooth [API] (i) : ContDiff ℝ ∞ (symb i) :=
  contDiff_pi.mp API.smooth_sym i

/-- Coefficient difference. -/
def switch (f g : History) (u : ESU → Signal) := Height.dir (a f) u - Height.dir (a g) u

lemma switch_eq (f g u p) :
    switch f g u p = ∑ i, (sym (a f p) i - sym (a g p) i) (Ederiv i u p) := by
  simp only [switch, Pi.sub_apply, Height.dir, sub_apply, Finset.sum_sub_distrib]

variable [API]

lemma source_eq {f g : History} (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (p) :
    force (a f) (Z f - Z g) p - (dirError f p - dirError g p) =
      ((B f p - B₀) (Z f p - Z g p) + (B f p - B g p) (Z g p)) -
        switch f g (Z g) p := by
  have hd : Height.dir (a f) (Z f - Z g) p = Height.dir (a f) (Z f) p - Height.dir (a f) (Z g) p := by
    simp only [Height.dir, deriv_sub (API.cm_Z hf) (API.cm_Z hg), Pi.sub_apply, map_sub,
      Finset.sum_sub_distrib]
  rw [force, hd, dirError, dirError, switch, Pi.sub_apply, Pi.sub_apply]
  simp only [map_sub, sub_apply]
  -- align a
  change (_ - _ - _) - ((Height.dir (a f) _ p - _) - (Height.dir (a g) _ p - _)) = _
  abel

namespace Ambient

variable [RM.LocalPWAPI] [Adapter.SplitAPI] (h : Ambient e w f g)
include h

/-- Perturbation source, modulo direct equation error. -/
lemma source :
    Tag e w (force (a f) (Z f - Z g) - (dirError f - dirError g))
      (e.A * (e.A * e.q)) := by
  have h₁ := h.tag_Z.front h.low_pair h.wide
  have hb : Soft e w (B f - B g) e.A :=
    h.low_pair.delta.congr (.of_forall (funext fun _ => sub_sub_sub_cancel_right ..))
  have h₂ := hb.right (h.bg_Z.down (Nat.le_succ _)) h.wide (app Signal Signal)
  have hs : Soft e w (switch f g (Z g)) (e.α * e.α) :=
    (Soft.sum Finset.univ fun i =>
      (h.change (symb_smooth i)).right (h.bg_Z.deriv i) h.wide (app Signal Signal)).congr
      (.of_forall (funext fun _ => (switch_eq ..).symm))
  apply ((h₁.add ((h₂.tag h.wide).pay (by ugrow [e.range.1,e.freq]))).sub
    ((hs.tag h.wide).pay (by ugrow [e.range.1,e.freq]))).congr
  filter_upwards [h.smf,h.bg.sm] with i hf hg
  exact funext fun p => (source_eq hf hg p).symm

/-- To switch principal coefficient in spatial recovery, a derivative
places the curvature one order lower. Leibniz moves this derivative to
after multiplication (or to the coefficient) so we stay within `Tag`. -/
lemma switch_cost (ha : e.α ≺ 1) :
    Tiny w (e.k-1) (switch f g (Z f - Z g)) e.n := by
  suffices hs : ∀ i, Tiny w (e.k-1)
      (fun p => (sym (a f p) i - sym (a g p) i) (Ederiv i (Z f - Z g) p)) e.n from
    (Cost.sum Finset.univ hs).congr (.of_forall (funext fun _ => (switch_eq ..).symm))
  intro i
  have hs := h.change (symb_smooth i)
  have hd := h.changeDeriv (symb_smooth i) i
  have h₁ := (h.tag_Z.soft hs h.wide (app Signal Signal)).top
  have h₂ := (h.tag_Z.soft hd h.wide (app Signal Signal)).low
  have hk : e.k-1 + 1 ≤ e.k := by have := e.hk; omega
  apply ((((h₁.down hk).deriv i).save (by ugrow [ha])).sub
    (h₂.save (by ugrow [ha,e.range.2.1]))).congr
  filter_upwards [hs.top.sm,h.estimate_Z.sm] with j hl hz
  funext p
  exact sub_eq_of_eq_add' (frD_clm_apply _ ((hl p).of_le (by decide))
    ((hz p).of_le (by decide)) _)

end Ambient

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Energy
