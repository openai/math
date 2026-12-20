module

public import OAI.NumberTheory.BSD.C09.Relax.Weak
public import OAI.NumberTheory.BSD.Prob.Degree.Law
public import OAI.NumberTheory.BSD.Prob.Law.Limits

/-!
# `Degree.LawLim`

For degrees upper semicontinuous at regular cuts, weak convergence can
equivalently be expressed by convergence of laws. Also UI relates to Tails.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open Filter HeckeWeil.AR
open scoped Topology

variable {I : Type*} {U : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
  {D : ∀ i, Degree (L i)} {E : Degree M}
  {q : (∀ i, L i) → M} {a b : ∀ i, L i}
  (hd : ∀ᶠ i in (U : Filter I), (D i).RegularUSC)

private lemma usc_pen (h : E.RegularUSC) (p : Penalty M) : (E.penalize p).RegularUSC :=
  h.addRegular p.continuous_cost.neg

namespace WeakLim

variable (h : WeakLim U k D E q)
include hd h

lemma lawBetween (ha : Recovers U k D E a (q a)) (hb : Recovers U k D E b (q b))
    (hab : ∀ᶠ i in (U : Filter I), a i ≤ b i) :
    Tendsto (fun i => ((D i).lawBetween (a i) (b i)).amp (k i)) U (𝓝 (E.lawBetween (q a) (q b))) := by
  have hl := h.lim_mono hab
  rw [Law.tendsto_iff, h.closed.mass_lawBetween ha.reg hl hb.reg,
    h.closed.mean_lawBetween ha.reg hl hb.reg, h.closed.call_lawBetween ha.reg hl hb.reg]
  refine ⟨((h.tendsto_len b).sub (h.tendsto_len a)).congr' ?_, (hb.tendsto.sub ha.tendsto).congr' ?_,
    fun t => (h.callBetween ha hb hab t).congr' ?_⟩
  all_goals filter_upwards [hd, h.nonneg, ha.eventually_reg, hab, hb.eventually_reg] with i hi hk ai abi bi
  · rw [Law.mass_amp _ hk, hi.mass_lawBetween ai abi bi, mul_sub]
  · rw [Law.mean_amp _ hk, hi.mean_lawBetween ai abi bi, mul_sub]
  · rw [Law.call_amp _ hk, hi.call_lawBetween ai abi bi]

lemma law : Tendsto (fun i => (D i).law.amp (k i)) U (𝓝 E.law) := by
  have hx := h.lawBetween hd h.rec_bot h.rec_top (.of_forall fun _ => bot_le)
  rw [h.lim_bot, h.lim_top] at hx
  exact hx

lemma lawLim : LawLim U k D E q :=
  fun p => (h.penalize p).law (hd.mono fun _ hi => usc_pen hi _)

end WeakLim

include hd

lemma LawLim.weakLim (h : LawLim U k D E q) (he : E.Closed) (hr : RankCompat U k q) :
    WeakLim U k D E q where
  toRankCompat := hr
  closed := he
  tendsto_top := by
    rw [← he.mean_law]
    refine h.law.law_mean.congr' ?_
    filter_upwards [hd, hr.nonneg] with i hi hk
    rw [Law.mean_amp _ hk, hi.mean_law]
  pressure t p := by
    have ht := (h p).law_call (-t)
    rw [(he.penalize _).call_law] at ht
    refine ht.congr' ?_
    filter_upwards [hd, hr.nonneg] with i hi hk
    rw [Law.call_amp _ hk, (usc_pen hi _).call_law]
    rfl

lemma weakLim_iff_lawLim (he : E.Closed) (hr : RankCompat U k q) :
    WeakLim U k D E q ↔ LawLim U k D E q :=
  ⟨fun h => h.lawLim hd, fun h => h.weakLim hd he hr⟩

lemma tailsBetween_of_ui
    (hk : ∀ᶠ i in (U : Filter I), 0 ≤ k i)
    (hab : ∀ᶠ i in (U : Filter I), (D i).reg (a i) ∧ a i ≤ b i ∧ (D i).reg (b i))
    (hu : Law.UI U (fun i => ((D i).lawBetween (a i) (b i)).amp (k i))) :
    TailsBetween U k D a b := by
  intro ε hε
  obtain ⟨T,hT⟩ := hu.2 ε hε
  refine ⟨T,?_⟩
  filter_upwards [hd, hk, hab, hT] with i hi hk hi' hT
  obtain ⟨ha,hl,hb⟩ := hi'
  rw [Law.call_amp _ hk, Law.put_amp _ hk, hi.call_lawBetween ha hl hb,
    hi.put_lawBetween ha hl hb, ← mul_add] at hT
  exact hT

lemma tails_of_ui (hk : ∀ᶠ i in (U : Filter I), 0 ≤ k i)
    (hu : Law.UI U (fun i => (D i).law.amp (k i))) :
    Tails U k D :=
  tailsBetween_of_ui hd hk (.of_forall fun _ => ⟨reg_bot _, bot_le, reg_top _⟩) hu

lemma tailsBetween_iff_ui (hr : RankCompat U k q)
    (hab : ∀ᶠ i in (U : Filter I), (D i).reg (a i) ∧ a i ≤ b i ∧ (D i).reg (b i)) :
    TailsBetween U k D a b ↔ Law.UI U (fun i => ((D i).lawBetween (a i) (b i)).amp (k i)) := by
  refine ⟨fun ht => ⟨?_,?_⟩, tailsBetween_of_ui hd hr.nonneg hab⟩
  · obtain ⟨s,hs⟩ := exists_gt (len (q b) - len (q a))
    refine ⟨s,?_⟩
    have hb := ((hr.tendsto_len b).sub (hr.tendsto_len a)).eventually (ge_mem_nhds hs)
    filter_upwards [hd, hr.nonneg, hab, hb] with i hi hk hi' hx
    obtain ⟨ha,hl,hb⟩ := hi'
    rw [Law.mass_amp _ hk, hi.mass_lawBetween ha hl hb, mul_sub]
    exact hx
  · intro ε hε
    obtain ⟨T,hT⟩ := ht ε hε
    refine ⟨T,?_⟩
    filter_upwards [hd, hr.nonneg, hab, hT] with i hi hk hi' hx
    obtain ⟨ha,hl,hb⟩ := hi'
    rw [Law.call_amp _ hk, Law.put_amp _ hk, hi.call_lawBetween ha hl hb,
      hi.put_lawBetween ha hl hb, ← mul_add]
    exact hx

lemma tails_iff_ui (hr : RankCompat U k q) :
    Tails U k D ↔ Law.UI U (fun i => (D i).law.amp (k i)) :=
  tailsBetween_iff_ui hd hr (.of_forall fun _ => ⟨reg_bot _, bot_le, reg_top _⟩)

lemma WeakLim.rec_iff_ui (h : WeakLim U k D E q) (ha : ∀ᶠ i in (U : Filter I), (D i).reg (a i)) :
    Recovers U k D E a (q a) ↔
    Law.UI U (fun i => ((D i).lawOn (a i)).amp (k i)) ∧
    Law.UI U (fun i => ((D i).lawBetween (a i) ⊤).amp (k i)) := by
  rw [h.rec_iff_tails ha]
  exact and_congr
    (tailsBetween_iff_ui hd h.toRankCompat (ha.mono fun _ hi => ⟨reg_bot _, bot_le, hi⟩))
    (tailsBetween_iff_ui hd h.toRankCompat (ha.mono fun _ hi => ⟨hi, le_top, reg_top _⟩))

end OAI.NumberTheory.BSD.Degree
