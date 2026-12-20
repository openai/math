module

public import OAI.NumberTheory.BSD.C09.Relax.Construct
public import OAI.NumberTheory.BSD.C09.Relax.WeakDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.RankCircuits.Cash

/-! Convergence of pressures and equivalence with relaxation. -/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Filter HeckeWeil.AR
open scoped Topology

variable {I : Type*} {U : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
  {D : ∀ i, Degree (L i)} {E : Degree M}
  {q : (∀ i, L i) → M} {x : ∀ i, L i} {s t : ℝ}
  {r : RLim U k L M} {p : Penalty (∀ i, L i)}

namespace Degree

lemma Pays.of_lower (hp : ∀ᶠ i in (U : Filter I), (D i).reg (x i))
    {f : I → ℝ} (hf : Tendsto f U (𝓝 t))
    (hb : ∀ᶠ i in (U : Filter I), f i ≤ k i * (D i).d (x i)) :
    Pays U k D x t := by
  intro s hs
  filter_upwards [hp, hf.eventually (le_mem_nhds hs), hb] with i hi hfi hbi
  exact ⟨hi, le_trans hfi hbi⟩

private lemma uniform {c : (i : I) → L i → Prop}
    (h : ∀ x : ∀ i, L i, ∀ᶠ i in (U : Filter I), c i (x i)) :
    ∀ᶠ i in (U : Filter I), ∀ y, c i y := by
  filter_upwards [h (fun i => Classical.epsilon (fun y => ¬ c i y))] with i hi
  by_contra! he
  exact Classical.epsilon_spec he hi

lemma UpperLim.pressure_upper (h : UpperLim U k D E q)
    (hs : E.pressure t (p.push q) < s) :
    ∀ᶠ i in (U : Filter I), k i * (D i).pressure t (p.push (· i)) < s := by
  obtain ⟨a,ha,has⟩ := exists_between hs
  have hb : ∀ᶠ i in (U : Filter I), ∀ y, (D i).reg y →
      k i * ((D i).d y + t * len y - (p.push (· i)).cost y) ≤ a := by
    apply uniform
    intro x
    by_contra! he
    have hp : Pays U k D x (a - t * len (q x) + (p.push q).cost (q x)) := by
      refine Pays.of_lower (he.mono fun _ => And.left)
        ((tendsto_const_nhds.sub ((h.tendsto_len x).const_mul t)).add (h.tendsto_cost p x)) ?_
      filter_upwards [he] with i hi
      cash [hi.2]
    cash [h.le_d hp, E.le_pressure (h.reg hp) t (p.push q)]
  filter_upwards [hb, h.nonneg] with i hi hk
  rcases hk.eq_or_lt with hz|hk
  · rw [← hz, zero_mul]
    exact lt_of_le_of_lt (E.pressure_nonneg ..) hs
  refine lt_of_le_of_lt ((le_div_iff₀' hk).mp ?_) has
  exact (D i).pressure_le fun y hy => (le_div_iff₀' hk).mpr (hi y hy)

end Degree

lemma RLim.Relax.weakLim (h : r.Relax D E) : Degree.WeakLim U k D E r.lim where
  toRankCompat := r.rankCompat
  closed := h.closed
  tendsto_top := by simpa only [r.lim_top] using h.rec_top.tendsto
  pressure t p := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun _ => h.upperLim.pressure_upper⟩
    by_contra! he
    apply ha.not_ge
    refine E.pressure_le fun z hz => ?_
    obtain ⟨x,rfl,hx⟩ := h.recover hz
    apply le_of_tendsto
      ((hx.tendsto.add ((r.tendsto_len x).const_mul t)).sub (r.rankCompat.tendsto_cost p x))
    filter_upwards [he, r.nonneg, hx.eventually_reg] with i hi hk hxi
    cash [(D i).le_pressure hxi t (p.push (· i))]

namespace Degree

lemma Closed.anchor (h : E.Closed) (z : M) :
    ↑s ≤ E.extd z ↔
    ∀ a > 0, s + a * len z ≤ E.pressure a (.one (2 * a) z) := by
  constructor
  · intro hz a _
    obtain ⟨hr,hs⟩ := E.coe_le_extd.mp hz
    refine (add_le_add_left hs _).trans ?_
    simpa using E.le_pressure hr a (.one (2 * a) z)
  · intro hp
    by_contra! hz
    obtain ⟨_|b,hb,hbs⟩ := exists_between hz
    · exact not_lt_bot hb
    obtain ⟨a,ha,hle⟩ := E.exists_cone (h.usc _) hb
    have hu : E.pressure a (.one (2 * a) z) ≤ b + a * len z := by
      apply E.pressure_le
      intro y hy
      have h1 := hle y hy
      rw [dist_eq_d1, d1, gap_eq, gap_eq, inf_comm z] at h1
      rw [Penalty.one_cost, max_eq_left (by positivity), gap_eq]
      cash
    cash [WithBot.coe_lt_coe.mp hbs, hp a ha]

namespace WeakLim

variable (h : WeakLim U k D E q)
include h

lemma put (t : ℝ) : Tendsto (fun i => k i * (D i).put t) U (𝓝 (E.put t)) := by
  simp only [Degree.put_eq, mul_add, mul_sub, mul_left_comm _ t]
  exact ((h.call t).sub h.tendsto_top).add (h.tendsto_total.const_mul t)

lemma tails : Tails U k D :=
  tails_of_tendsto h.closed h.call h.put

lemma pressure_one (t c : ℝ) (x : ∀ i, L i) :
    Tendsto (fun i => k i * (D i).pressure t (.one c (x i))) U
      (𝓝 (E.pressure t (.one c (q x)))) := by
  simpa using h.pressure t (.one c x)

lemma upperLim : UpperLim U k D E q where
  toRankCompat := h.toRankCompat
  upper {x s} hp := by
    rw [h.closed.anchor]
    intro a _
    rw [← le_sub_iff_add_le]
    apply hp.le_of_bound ((h.pressure_one ..).sub ((h.tendsto_len x).const_mul a))
    filter_upwards [h.nonneg] with i hi hr
    have hh := (D i).le_pressure hr a (.one (2 * a) (x i))
    rw [Penalty.one_cost, gap_self] at hh
    cash

lemma agree {N : Type*} [RankLat N] {E' : Degree N} {q' : (∀ i, L i) → N}
    (h' : WeakLim U k D E' q') (x : ∀ i, L i) :
    E.extd (q x) = E'.extd (q' x) := by
  have hp (t c) := tendsto_nhds_unique (h.pressure_one t c x) (h'.pressure_one t c x)
  apply eq_of_forall_le_iff
  rw [WithBot.forall]
  constructor
  · simp
  · intro s
    simp only [h.closed.anchor, h'.closed.anchor, hp,
      tendsto_nhds_unique (h.tendsto_len x) (h'.tendsto_len x)]

end WeakLim
end Degree

namespace RLim

lemma Relax.tails (h : r.Relax D E) : Degree.Tails U k D := h.weakLim.tails

lemma relax_iff_weakLim [UFree U] :
    r.Relax D E ↔ Degree.WeakLim U k D E r.lim := by
  refine ⟨Relax.weakLim, fun h => ?_⟩
  have hr := r.relax_spec h.tails
  have he : E = r.relax D := by
    refine E.extd_ext _ fun z => ?_
    obtain ⟨x,rfl⟩ := r.surj z
    exact h.agree hr.weakLim x
  rwa [he]

end RLim

lemma Degree.Recovers.penalize (hx : Degree.Recovers U k D E x (q x)) (h : RankCompat U k q)
    (p : Penalty (∀ i, L i)) :
    Degree.Recovers U k (fun i => (D i).penalize (p.push (· i))) (E.penalize (p.push q)) x (q x)
    where
  eventually_reg := hx.eventually_reg
  reg := hx.reg
  tendsto := by
    rw [Degree.d_penalize _ hx.reg]
    refine (hx.tendsto.sub (h.tendsto_cost p x)).congr' ?_
    filter_upwards [hx.eventually_reg] with i hi
    rw [Degree.d_penalize _ hi, mul_sub]

lemma RLim.Relax.penalize (h : r.Relax D E) (p : Penalty (∀ i, L i)) :
    r.Relax (fun i => (D i).penalize (p.push (· i))) (E.penalize (p.push r.lim)) where
  closed := h.closed.penalize _
  rec_top := h.rec_top.penalize r.rankCompat p
  upper := (h.weakLim.penalize p).upperLim.upper
  recover hy := by
    obtain ⟨x,rfl,hx⟩ := h.recover hy
    exact ⟨x,rfl,hx.penalize r.rankCompat p⟩


namespace Degree.WeakLim

variable (h : WeakLim U k D E q)
  {a b : ∀ i, L i}
  (ha : Recovers U k D E a (q a))
  (hb : Recovers U k D E b (q b))
  (hab : ∀ᶠ i in (U : Filter I), a i ≤ b i)
include h

lemma cap_cost (x : ∀ i, L i) (s t : ℝ) :
    Tendsto (fun i => k i * capCost len (D i).pressure (x i) s t) U
      (𝓝 (capCost len E.pressure (q x) s t)) := by
  simp only [capCost, mul_sub, mul_left_comm _ s]
  exact ((h.tendsto_len x).const_mul s).sub (h.pressure_one ..)

include ha

lemma blur (s : ℝ) :
    Tendsto (fun i => k i * (D i).blur (a i) s) U (𝓝 (E.blur (q a) s)) := by
  simp only [Degree.blur, mul_sub, mul_neg]
  exact (h.cap_cost a s s).neg.sub ha.tendsto

lemma nudge (b : ∀ i, L i) (t : ℝ) (p : Penalty (∀ i, L i)) (R : ℝ) :
    Tendsto (fun i => k i * (D i).nudge (a i) (b i) t (p.push (· i)) R) U
      (𝓝 (E.nudge (q a) (q b) t (p.push q) R)) := by
  have hl := h.tendsto_len a
  have hp := h.pressure (t+R) (pairPen p a b R)
  simp only [push_pairPen] at hp
  simp only [Degree.nudge, mul_sub, mul_add, mul_left_comm _ R, mul_left_comm _ t]
  exact (hp.sub (hl.const_mul R)).sub ((ha.tendsto.add (hl.const_mul t)).sub (h.tendsto_cost p a))

include hb hab

lemma pressureBetween (t : ℝ) (p : Penalty (∀ i, L i)) :
    Tendsto (fun i => k i * (D i).pressureBetween (a i) (b i) t (p.push (· i))) U
      (𝓝 (E.pressureBetween (q a) (q b) t (p.push q))) := by
  have ua := h.closed.regularUSC (q a) ha.reg
  have ub := h.closed.regularUSC (q b) hb.reg
  have hn := E.tendsto_nudge ha.reg (h.lim_mono hab) hb.reg ua ub t (p.push q)
  rw [tendsto_order]
  constructor
  · intro s hs
    let f (r : ℝ) := r + |t| + p.mass
    have hf : Tendsto f atTop atTop :=
      tendsto_atTop_mono (f := id) (fun r => by dsimp [id, f]; cash [abs_nonneg t, p.mass_nonneg]) tendsto_id
    have hlow := ((hn.comp hf).sub (E.tendsto_blur ha.reg ua)).sub (E.tendsto_blur hb.reg ub)
    rw [sub_zero, sub_zero] at hlow
    obtain ⟨r,hr,hx⟩ := ((eventually_ge_atTop 0).and (hlow.eventually (lt_mem_nhds hs))).exists
    have hc := ((h.nudge ha b t p (f r)).sub (h.blur ha r)).sub (h.blur hb r)
    filter_upwards [hc.eventually (lt_mem_nhds hx), h.nonneg, ha.eventually_reg, hb.eventually_reg, hab]
      with i hi hk ai bi abi
    refine lt_of_lt_of_le hi ?_
    rw [← mul_sub, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hk
    rw [sub_right_comm, sub_le_iff_le_add, sub_le_iff_le_add]
    exact (D i).nudge_le ai abi bi hr (by simp [f])
  · intro s hs
    obtain ⟨R,hR,hx⟩ := ((eventually_ge_atTop 0).and (hn.eventually (gt_mem_nhds hs))).exists
    filter_upwards [(h.nudge ha b t p R).eventually (gt_mem_nhds hx), h.nonneg, ha.eventually_reg, hab]
      with i hi hk ai abi
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((D i).pressureBetween_le_nudge ai abi _ _ hR) hk) hi

lemma callBetween (t : ℝ) :
    Tendsto (fun i => k i * (D i).callBetween (a i) (b i) t) U
      (𝓝 (E.callBetween (q a) (q b) t)) := by
  simpa only [Penalty.zero_push, pressureBetween_zero, neg_neg] using h.pressureBetween ha hb hab (-t) 0

lemma putBetween (t : ℝ) :
    Tendsto (fun i => k i * (D i).putBetween (a i) (b i) t) U
      (𝓝 (E.putBetween (q a) (q b) t)) := by
  have hl := ((h.tendsto_len b).sub (h.tendsto_len a)).const_mul t
  refine (((h.callBetween ha hb hab t).sub (hb.tendsto.sub ha.tendsto)).add hl).congr fun i => ?_
  unfold Degree.putBetween
  ring

lemma tailsBetween : TailsBetween U k D a b := by
  intro ε hε
  have hl := h.lim_mono hab
  have hc := h.closed.tendsto_callBetween ha.reg hl
  have hp := h.closed.tendsto_putBetween ha.reg hl hb.reg
  have ht := hc.add (hp.comp tendsto_neg_atTop_atBot)
  rw [add_zero] at ht
  obtain ⟨t,hx⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨t,?_⟩
  simp only [mul_add]
  exact ((h.callBetween ha hb hab t).add (h.putBetween ha hb hab (-t))).eventually (ge_mem_nhds hx)

omit ha hb hab

lemma rec_iff_blur (hx : ∀ᶠ i in (U : Filter I), (D i).reg (x i)) :
    Recovers U k D E x (q x) ↔
    ∀ ε : ℝ, 0 < ε → ∃ s, ∀ᶠ i in (U : Filter I), k i * (D i).blur (x i) s ≤ ε := by
  constructor
  · intro hr ε hε
    obtain ⟨s,hs⟩ := ((E.tendsto_blur hr.reg (h.closed.regularUSC _ hr.reg)).eventually
      (gt_mem_nhds hε)).exists
    exact ⟨s,(h.blur hr s).eventually (ge_mem_nhds hs)⟩
  · intro hb
    have hp {ε : ℝ} (he : 0 < ε) : Pays U k D x (E.d (q x) - ε) := by
      obtain ⟨s,hs⟩ := hb ε he
      have pp : Pays U k D x (-capCost len E.pressure (q x) s s - ε) := by
        refine Pays.of_lower hx ((h.cap_cost x s s).neg.sub_const _) ?_
        filter_upwards [hs] with i hi
        unfold Degree.blur at hi
        cash
      exact pp.weaken (by cash only [E.capCost_le_neg (h.upperLim.reg pp) s s])
    apply h.upperLim.rec_of_pays
    intro t ht
    exact hp (show 0 < (E.d (q x) - t) / 2 by cash only [ht]) t (by cash only [ht])

lemma rec_iff_tails (hx : ∀ᶠ i in (U : Filter I), (D i).reg (x i)) :
    Recovers U k D E x (q x) ↔
    TailsBetween U k D (fun _ => ⊥) x ∧ TailsBetween U k D x (fun _ => ⊤) := by
  refine ⟨fun hr => ⟨h.tailsBetween h.rec_bot hr (.of_forall fun _ => bot_le),
      h.tailsBetween hr h.rec_top (.of_forall fun _ => le_top)⟩, ?_⟩
  rw [h.rec_iff_blur hx]
  rintro ⟨ha,hb⟩ ε hε
  obtain ⟨s,hs⟩ := ha _ (half_pos hε)
  obtain ⟨t,ht⟩ := hb _ (half_pos hε)
  let u := max (max s t) 0
  have su : s ≤ u := le_sup_of_le_left le_sup_left
  have tu : t ≤ u := le_sup_of_le_left le_sup_right
  refine ⟨u,?_⟩
  filter_upwards [hx, h.nonneg, hs, ht] with i hi hk si ti
  have hu : (D i).blur (x i) u ≤
      (D i).putBetween ⊥ (x i) (-u) + (D i).callBetween (x i) ⊤ u := by
    refine (D i).blur_le le_sup_right fun y hy => ?_
    have he := (D i).le_cone hi hy u
    unfold putOn at he
    cash only [he]
  cash only [hk, si, ti, hu,
    (D i).monotone_putBetween (D i).reg_bot (bot_le (a := x i)) (neg_le_neg su),
    (D i).antitone_callBetween hi le_top tu,
    (D i).callBetween_nonneg (D i).reg_bot (bot_le (a := x i)) s,
    (D i).putBetween_nonneg (le_top (a := x i)) (D i).reg_top (-t)]

end Degree.WeakLim

end OAI.NumberTheory.BSD
