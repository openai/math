module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Round
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Away
import OAI.NumberTheory.RankCircuits.Cash

/-! # Guard fences for momentum cells, and the improved tap bill -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum
open scoped Classical RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open Spectrum
open scoped Pointwise

namespace Fence
variable (f : Fence E)

abbrev side := half f.u f.b

lemma zero_mem : 0 ∈ f.side ↔ 0 < f.b := by simp [side]

@[simps] def flip : Fence E := ⟨-f.u,-f.b, neg_ne_zero.mpr f.ne⟩

omit [InnerProductSpace ℝ E] in
@[simp] lemma flip_flip : f.flip.flip = f := by ext <;> simp

lemma disjoint : Disjoint f.side f.flip.side :=
  Set.disjoint_left.mpr (by simp [side]; exact fun _ h => h.le)

@[simps] def stretch (c : ℝ) : Fence E := ⟨f.u,c*f.b,f.ne⟩

end Fence

def Gates.stretch (s : Gates E) (c : ℝ) : Gates E :=
  s.image (·.stretch c)

namespace Plan

variable {U V : Set E} {s t : Gates E}

lemma cell (h : Plan U s) : IsCell U := by
  cases h with
  | start => exact .univ
  | cut _ _ ok => exact ok.left

lemma mem_iff (h : Plan U s) (q) : q ∈ U ↔ ∀ f ∈ s, q ∈ f.side := by
  induction h with
  | start => simp
  | cut _ _ _ ih => simp [ih,Fence.side,and_comm]

lemma away (h : Plan U s) (g : 0 ∉ U) : ∃ f ∈ s, f.b < 0 := by
  induction h with
  | start => simp at g
  | @cut U s _ f ok ih =>
    by_cases e : 0 ∈ U
    · exact ⟨f, Finset.mem_insert_self .., lt_of_le_of_ne
        (not_lt.mp fun h => g ⟨e, f.zero_mem.mpr h⟩) (ok.allowed e)⟩
    obtain ⟨_,hm,k⟩ := ih e; exact ⟨_, Finset.mem_insert_of_mem hm,k⟩

lemma stretch (h : Plan U s) {c : ℝ} (hc : 0 < c) :
    Plan (c • U) (s.stretch c) := by
  induction h with
  | start =>
    rw [Set.smul_set_univ₀ hc.ne', Gates.stretch, Finset.image_empty]
    exact .start
  | cut _ f ok ih =>
    rw [Set.smul_set_inter₀ hc.ne', half_smul _ _ hc, Gates.stretch, Finset.image_insert]
    exact ih.cut (f.stretch c) (ok.smul hc)

lemma inter (h : Plan U s) (g : Plan V t) :
    Plan (U ∩ V) (s ∪ t) := by
  induction g with
  | start => simpa
  | cut _ f ok ih =>
    rw [← Set.inter_assoc, Finset.union_insert]
    exact ih.cut f ⟨ih.cell, f.ne, fun e => ok.allowed e.2⟩

lemma single (f : Fence E) (hf : f.b ≠ 0) : Plan f.side {f} := by
  simpa using start.cut f ⟨.univ, f.ne, fun _ => hf⟩

end Plan


lemma exists_plan [Nontrivial E] {U : Set E} (h : IsCell U) : ∃ s, Plan U s := by
  induction h with
  | univ => exact ⟨_, .start⟩
  | empty =>
    obtain ⟨x,hx⟩ := exists_ne (0:E)
    let f : Fence E := ⟨x,1,hx⟩
    have h := (Plan.single f one_ne_zero).inter
      (Plan.single f.flip (neg_ne_zero.mpr one_ne_zero))
    rw [f.disjoint.inter_eq] at h
    exact ⟨_, h⟩
  | cut h x b hx hok ih =>
    obtain ⟨_,g⟩ := ih; exact ⟨_, g.cut ⟨x,b,hx⟩ ⟨h,hx,hok⟩⟩

/-- Guard taps: each fence may use some anchor o for its steep tap. -/
def Guard (c : E → S.Site) (r : Asset S p A) (s : Gates E) (x : A) :=
  ∀ f ∈ s, ∃ o h, Free (tap p ((f.atLine o h).map c) x) r

lemma at_zero (f : Fence E) (c : E → S.Site) (h : ℝ) :
    (f.atLine 0 h).map c = f.line c h := by simp [Fence.atLine]; rfl

lemma HasFences.guard {c : E → S.Site} {r : Asset S p A} {s x}
    (h : HasFences r c s x) : Guard c r s x := by
  intro f hf
  obtain ⟨a,h⟩ := h f hf
  refine ⟨0,a,?_⟩
  rwa [at_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


private lemma fee_bill {w : Web E} {m : Pair E} {g : E → ℝ} {M : ℝ}
    (gn : ∀ q, 0 ≤ g q) (gi : Integrable g (Λ E))
    (bound : ∀ᶠ n in atTop, ∀ q, tapFee (w n) m q ≤ M)
    {V : Set E} (hV : V ∈ 𝓝 (0:E))
    (zero : ∀ᶠ n in atTop, ∀ q ∈ V, tapFee (w n) m q ≤ 0)
    (ae : ∀ᵐ q ∂Λ E, ∀ b, g q < b → ∀ᶠ n in atTop, tapFee (w n) m q < b) :
    Bill (fun n => tapFee (w n) m) (∫ q, g q ∂Λ E) := by
  refine ⟨bound.mono fun n h => ⟨_, h⟩, ?_⟩
  obtain ⟨V,hsub,hV,h0⟩ := mem_nhds_iff.mp hV
  let B := Vᶜ.indicator (fun _ => max M 0) + g
  have bi : Integrable B (Λ E) :=
    ((integrable_indicator_iff hV.measurableSet.compl).mpr
      (integrableOn_const (finite_away_zero (by rw [compl_compl]; exact hV.mem_nhds h0)).ne)).add gi

  let F n q := max (tapFee (w n) m q) (g q)
  have fm n : AEStronglyMeasurable (F n) (Λ E) := by
    have c : Continuous (tapFee (w n) m) := by
      unfold tapFee Book.profile Pair.profile
      fun_prop
    exact (c.aemeasurable.max gi.aemeasurable).aestronglyMeasurable
  have fB : ∀ᶠ n in atTop, ∀ᵐ q ∂Λ E, ‖F n q‖ ≤ B q := by
    filter_upwards [bound, zero] with n hn hz
    refine .of_forall fun q => ?_
    rw [Real.norm_of_nonneg ((gn q).trans (le_max_right _ _))]
    simp only [B,Pi.add_apply]
    by_cases h : q ∈ V
    · rw [Set.indicator_of_notMem (not_not_intro h)]
      cash [hz q (hsub h), gn q]
    · rw [Set.indicator_of_mem (Set.mem_compl h)]
      cash [hn q, gn q]
  have t : ∀ᵐ q ∂Λ E, Tendsto (fun n => F n q) atTop (𝓝 (g q)) := by
    filter_upwards [ae] with q h
    exact tendsto_order.mpr ⟨fun _ hb => .of_forall fun _ => hb.trans_le (le_max_right ..),
      fun b hb => (h b hb).mono fun _ h => max_lt h hb⟩
  have t := tendsto_integral_filter_of_dominated_convergence B (.of_forall fm) fB bi t
  intro b hb
  filter_upwards [t.eventually_lt_const hb, fB] with n hn h
  exact lt_of_le_of_lt (integral_mono_of_nonneg (.of_forall fun _ => le_max_left ..)
    (bi.mono' (fm n) h) (.of_forall fun _ => le_max_left ..)) hn


namespace Guard
variable {c : E → S.Site} {r : Asset S p A} {s : Gates E} {x : A} {U : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma capture (g : Guard c r s x) :
    ∃ L : Finset (Line E), (∀ l ∈ L, Free (tap p (l.map c) x) r) ∧
      ∀ f ∈ s, ∃ o h, f.atLine o h ∈ L := by
  choose! o h fr using g
  refine ⟨s.image fun f => f.atLine (o f) (h f), ?_,
    fun f hf => ⟨_,_,Finset.mem_image_of_mem _ hf⟩⟩
  intro l hl
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hl
  exact fr f hf

/-- Improve target tap on a guarded piece. Requires some old tap at
target site. Can compare source and target at two sites. On central
cell use strict intercept gap and the zero-cost case. -/
lemma pay (g : Guard c r s x) (hc : IsChart c) (plan : Plan U s)
    {o z : E} {a b d : ℝ}
    (src : Free (tap p (flat (c o) a) x) r)
    (old : ∃ h, Free (tap p (flat (c z) h) x) r)
    (hd : 0 ≤ d) (dom : ∀ q ∈ U, b + ⟪z-o,q⟫ ≤ a + d)
    (gap : 0 ∈ U → b < a ∧ d = 0) :
    r + tap p (flat (c z) b) x ≤ r + cash ((Λ E).real U * d) := by
  obtain ⟨k,hk⟩ := old
  obtain ⟨L,free,cap⟩ := g.capture
  let P := insert (flat o a) (insert (flat z k) L)
  have so : flat o a ∈ P := by simp [P]
  have sz : flat z k ∈ P := by simp [P]
  let m : Pair E := ⟨z,b⟩
  let e (n : ℕ) := (- (1/(n+1 : ℝ)))
  obtain ⟨w,hw⟩ := Round.down_web P ⟨_,so⟩ (fun n => 1 / (n+1 : ℝ)) (fun _ => by positivity)
  have fw : Free (bank p (w.map c) x) r := by
    refine Round.free_down hw ?_
    simp only [P, Finset.mem_insert, forall_eq_or_imp]
    exact ⟨src,hk,free⟩
  have te : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
  have cover (l) (hl : l ∈ P) (n) (q) : (l n).profile q + e n ≤ (w n).profile q :=
    (hw n).profile (Finset.mem_image_of_mem _ hl) q
  -- Strict dominance outside a fence, locally uniformly.
  let domAt (nq : ℕ × E) := m.profile nq.2 < (w nq.1).profile nq.2
  have fence (f) (hf : f ∈ s) (q) (hq : f.b < ⟪f.u,q⟫) :
      ∀ᶠ nq in atTop ×ˢ 𝓝 q, domAt nq := by
    obtain ⟨o,h,hl⟩ := cap f hf
    have hp : f.atLine o h ∈ P := by simp [P,hl]
    have te' := te.comp (tendsto_fst (g:=𝓝 q))
    have ti (x : E) := (tendsto_const_nhds (x:=x)).inner
      (tendsto_snd (f:=atTop (α:=ℕ)) (g:=𝓝 q)) (𝕜:=ℝ)
    have t := (tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_pos
      (sub_pos.mpr hq) ((ti f.u).sub_const _)
    have t' := ((((ti o).const_add h).add te').sub ((ti z).const_add b))
    filter_upwards [(t.atTop_add t').eventually (eventually_gt_atTop 0)] with ⟨n,q⟩ hn
    refine lt_of_lt_of_le ?_ (cover _ hp n q)
    rw [Fence.at_profile]
    change b + ⟪z,q⟫ < _
    simp only [Function.comp_apply] at hn
    linarith
  have at_zero : ∀ᶠ nq in atTop ×ˢ 𝓝 0, domAt nq := by
    by_cases h : 0 ∈ U
    · have ti (x : E) := (tendsto_const_nhds (x:=x)).inner
        (tendsto_snd (f:=atTop (α:=ℕ)) (g:=𝓝 (0:E))) (𝕜:=ℝ)
      have t := ((ti z).const_add b).eventually_lt
        (((ti o).const_add a).add (te.comp tendsto_fst)) (by simpa using (gap h).1)
      exact t.mono fun nq hn => lt_of_lt_of_le hn (cover _ so _ _)
    obtain ⟨f,hf,hb⟩ := plan.away h
    exact fence _ hf 0 (by simpa)

  obtain ⟨_,hn,Q,hQ,gap0⟩ := eventually_prod_iff.mp at_zero
  have low : ∀ᶠ n in atTop, m.score < (w n).row.score := by
    filter_upwards [hn] with n hn
    have h : m.profile 0 < (w n).profile 0 := gap0 hn (mem_of_mem_nhds hQ)
    rw [Pair.profile, inner_zero_right, add_zero] at h
    refine h.trans_le (Finset.sup'_le _ _ fun l hl => ?_)
    simpa [Pair.profile] using Round.row_score hl
  have gi : Integrable (U.indicator fun _ => d) (Λ E) := by
    by_cases h : 0 ∈ U
    · rw [(gap h).2]; simp
    exact Away.int ⟨plan.cell,h⟩ d
  rw [← smul_eq_mul, ← integral_indicator_const _ plan.cell.isOpen.measurableSet]
  refine le_trans (add_le_add_right (tap_bill hc w x (fun _ => m) low ?_) _)
    (by rw [← add_assoc, fw.eq])

  refine fee_bill (m:=m) (M:=max 0 (b-k+1))
    (fun _ => Set.indicator_nonneg (fun _ _ => hd) _) gi ?_ hQ ?_ ?_
  · filter_upwards [te.eventually_const_le (show (-1:ℝ) < 0 by norm_num)] with n he q
    have h : k + ⟪z,q⟫ + e n ≤ _ := cover _ sz n q
    unfold tapFee; change max 0 (b + ⟪z,q⟫ - _) ≤ _
    cash
  · filter_upwards [hn] with n hn q hq
    exact max_le le_rfl (sub_nonpos.mpr (gap0 hn hq).le)
  filter_upwards [(eventually_all_finset s).mpr (fun f _ => ae_inner_ne f.ne f.b)]
    with q hq c hc
  by_cases h : q ∈ U
  · rw [Set.indicator_of_mem h] at hc
    have h := dom q h
    rw [inner_sub_left] at h
    filter_upwards [te.eventually_const_lt (sub_neg.mpr hc)] with n he
    have h' : a + ⟪o,q⟫ + e n ≤ _ := cover _ so n q
    change max 0 (b + ⟪z,q⟫ - _) < c
    cash
  rw [Set.indicator_of_notMem h] at hc
  rw [plan.mem_iff] at h
  push Not at h
  obtain ⟨f,hf,h⟩ := h
  have ht := fence f hf q (lt_of_le_of_ne (not_lt.mp h) (hq _ hf).symm)
  filter_upwards [(tendsto_id.prodMk tendsto_const_nhds).eventually ht] with n hn
  exact lt_of_le_of_lt (max_le le_rfl (sub_nonpos.mpr hn.le)) hc


lemma move (g : Guard c r s x) (hc : IsChart c) (plan : Plan U s)
    {o z : E} {a b : ℝ}
    (src : Free (tap p (flat (c o) a) x) r)
    (old : ∃ h, Free (tap p (flat (c z) h) x) r)
    (dom : ∀ q ∈ U, b + ⟪z-o,q⟫ ≤ a)
    (gap : 0 ∈ U → b < a) :
    Free (tap p (flat (c z) b) x) r := by
  simpa [Free] using g.pay (d:=0) (b:=b) hc plan src old le_rfl
    (by simpa) (by simpa)

lemma raise (g : Guard c r s x) (hc : IsChart c) (plan : Plan U s) (away : 0 ∉ U)
    {o : E} {a : ℝ}
    (src : Free (tap p (flat (c o) a) x) r) (b : ℝ) :
    r + tap p (flat (c o) b) x ≤ r + cash ((Λ E).real U * max 0 (b-a)) :=
  g.pay hc plan src ⟨_,src⟩ (le_max_left ..)
    (fun _ _ => by simp; cash) (by simp [away])

end Guard
