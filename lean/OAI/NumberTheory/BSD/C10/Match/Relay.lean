module
public import OAI.NumberTheory.BSD.C10.Match.Marginal
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD

open Filter Penalty
open scoped Topology
variable {L : Type*}

namespace PressureAx

variable [Min L] [Max L] [Bot L] [Top L]
variable {r : L → ℝ} {W : ℝ → Penalty L → ℝ} (h : PressureAx r W) (a b : L)
include h

private theorem swap' (t p q s) :
    W t (p + (q + s)) = W t (q + (p + s)) := by
  rw [← add_assoc, h.swap, add_assoc]

theorem pairPen_shift (t p R) :
    W t (pairPen p a b R) = W t (one R a + (one R b + p)) := by
  rw [pairPen, h.comm, add_assoc]


private theorem split_head (t : ℝ) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R)
    (q v : Penalty L) :
    W t (one d a + (q + (one R a + v))) = W t (one (d + R) a + (q + v)) := by
  rw [h.swap', h.comm _ q, add_assoc, add_assoc, h.merge _ hd hR, h.comm _ (one (d+R) a)]
  rw [h.swap _ v q, h.comm]

theorem pairPen_add (t p) {d R : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) :
    W t (pairPen p a b (d + R)) =
      W t (one d b + (one d a + pairPen p a b R)) := by
  rw [pairPen, pairPen, h.swap' _ (one d b), ← add_assoc (one d b), h.split_head _ _ hd hR]
  rw [add_assoc (one d b), h.swap' _ (one (d+R) a), ← add_assoc (one (d+R) a)]
  have hh := h.split_head b t hd hR (one (d+R) a + p) 0
  rw [add_zero, add_zero] at hh
  rw [hh, h.swap' _ (one (d+R) b), h.comm _ p, add_assoc]

theorem pairLimit_swap (t p q s) :
    pairLimit W a b t (p + q + s) = pairLimit W a b t (q + p + s) := by
  unfold pairLimit
  congr 1
  funext R
  unfold pairApprox pairPen
  simp only [add_assoc, h.swap' _ p q]

theorem pairLimit_merge (t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (x p) :
    pairLimit W a b t (one u x + (one v x + p)) = pairLimit W a b t (one (u+v) x + p) := by
  unfold pairLimit
  congr 1
  funext R
  simp only [pairApprox, pairPen, add_assoc, h.merge _ hu hv]

theorem pairLimit_zero_charge (t x p) :
    pairLimit W a b t (one 0 x + p) = pairLimit W a b t p := by
  unfold pairLimit
  congr 1
  funext R
  simp only [pairApprox, pairPen, add_assoc, h.zero_charge]

end PressureAx

namespace C10

/-- Upper approximant to interval pressure. -/
def relay (r : L → ℝ) (W : ℝ → Penalty L → ℝ) (a b : L)
    (c t : ℝ) (p : Penalty L) (R : ℝ) : ℝ :=
  W (t + R) (pairPen p a b R) - (t + R) * r a + c

theorem pairApprox_eq_relay_sub (r : L → ℝ) (W : ℝ → Penalty L → ℝ) (a b : L) (c t p R) :
    pairApprox W a b t p R = relay r W a b c t p R - relay r W a a c t p R := by
  unfold pairApprox relay
  cash

variable [Lattice L] [BoundedOrder L]
variable {r : L → ℝ} {W : ℝ → Penalty L → ℝ}

theorem relay_anti (h : PressureOK r W) (a b : L) (c t p)
    {R R' : ℝ} (hR : 0 ≤ R) (hR' : R ≤ R') :
    relay r W a b c t p R' ≤ relay r W a b c t p R := by
  set d := R' - R
  have hd : 0 ≤ d := sub_nonneg.mpr hR'
  rw [relay, relay, ← sub_add_cancel R' R, h.pairPen_add _ _ _ _ hd hR]
  have h1 := h.width (t+(d+R)) hd a (pairPen p a b R)
  rw [show t+(d+R)-d = t+R by cash] at h1
  cash only [h1, h.cons_le (t+(d+R)) hd b (one d a + pairPen p a b R)]

namespace CapEnds
variable {a b : L} {c s : ℝ}
variable (e : CapEnds r W a b c s) (h : PressureOK r W) (hab : a ≤ b)
variable {p : Penalty L}

include e h

private theorem relay_nonneg' {x : L} (hx : a ≤ x)
    (hp : ∀ y ∈ p, a ≤ y) (t R) :
    0 ≤ relay r W a x c t p R := by
  have hp' : ∀ y ∈ pairPen p a x R, a ≤ y := by
    intro y hy
    rcases (mem_pairPen ..).mp hy with hy|rfl|rfl
    exacts [hp y hy, le_rfl, hx]
  rw [relay]
  cash only [(e.w_lower h (mass_nonneg _)).trans (h.w_const_le hp' (t+R))]

theorem pairApprox_le_relay (hp : ∀ y ∈ p, a ≤ y) (t R) :
    pairApprox W a b t p R ≤ relay r W a b c t p R := by
  rw [pairApprox_eq_relay_sub r W a b c]
  exact sub_le_self _ (e.relay_nonneg' h le_rfl hp t R)

theorem tendsto_relay_diag (hp : ∀ y ∈ p, a ≤ y) (t) :
    Tendsto (relay r W a a c t p) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · exact fun _ hz => Eventually.of_forall fun R =>
      hz.trans_le (e.relay_nonneg' h le_rfl hp t R)
  intro z hz
  obtain ⟨u,hu,huz⟩ := ((eventually_ge_atTop 0).and
    (e.lo.eventually (lt_mem_nhds (sub_lt_self c hz)))).exists
  filter_upwards [eventually_ge_atTop (u + |t|)] with R hR
  have R0 : 0 ≤ R := (add_nonneg hu (abs_nonneg t)).trans hR
  have h0 := huz.trans_le (h.capCost_mono a (add_nonneg hu hu)
    (show u ≤ t + R by cash) (show u ≤ R - t by cash))
  rw [capCost, show t + R + (R - t) = R + R by cash] at h0
  rw [relay, h.pairPen_shift, h.merge _ R0 R0, h.comm]
  cash only [h0, h.add_le (t+R) p (one (R+R) a)]

include hab

private theorem relay_limit (hp : ∀ y ∈ p, a ≤ y) (t) :
    ∃ v, Tendsto (relay r W a b c t p) atTop (𝓝 v) := by
  let S := (relay r W a b c t p) '' Set.Ici 0
  have hb : BddBelow S := by
    exact ⟨0, by rintro _ ⟨R,-,rfl⟩; exact e.relay_nonneg' h hab hp t R⟩
  have hn : S.Nonempty := ⟨_, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  refine ⟨sInf S, tendsto_order.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 0] with R hR
    exact hz.trans_le (csInf_le hb ⟨R,hR,rfl⟩)
  · obtain ⟨_,⟨R,hR,rfl⟩,hzR⟩ := exists_lt_of_csInf_lt hn hz
    filter_upwards [eventually_ge_atTop R] with R' hR'
    exact (relay_anti h a b c t p hR hR').trans_lt hzR

omit hab in
private theorem tendsto_pairApprox_of (hp : ∀ y ∈ p, a ≤ y)
    {t v} (hv : Tendsto (relay r W a b c t p) atTop (𝓝 v)) :
    Tendsto (pairApprox W a b t p) atTop (𝓝 v) := by
  rw [← sub_zero v]
  exact (hv.sub (e.tendsto_relay_diag h hp t)).congr fun R => (pairApprox_eq_relay_sub ..).symm

theorem tendsto_relay (hp : ∀ y ∈ p, a ≤ y) (t) :
    Tendsto (relay r W a b c t p) atTop (𝓝 (pairLimit W a b t p)) := by
  obtain ⟨v,hv⟩ := e.relay_limit h hab hp t
  rw [pairLimit, (e.tendsto_pairApprox_of h hp hv).limUnder_eq]
  exact hv

theorem tendsto_pairApprox (hp : ∀ y ∈ p, a ≤ y) (t) :
    Tendsto (pairApprox W a b t p) atTop (𝓝 (pairLimit W a b t p)) :=
  e.tendsto_pairApprox_of h hp (e.tendsto_relay h hab hp t)

omit e in
private theorem add_gain (p : Penalty L) (t R : ℝ) {d} (hd : 0 ≤ d) :
    pairApprox W a b t p R ≤
      W (t+(d+R)) (one d a + pairPen p a b R) -
      W (t+(d+R)) (one d a + pairPen p a a R) := by
  let q := pairPen (p.push fun x => (x,x)) (a,a) (a,b) R
  have hq : ∀ i ∈ q, i.fst ≤ i.snd := by
    intro i hi
    rcases (mem_pairPen ..).mp hi with hi|rfl|rfl
    · obtain ⟨x,-,rfl⟩ := (mem_push ..).mp hi
      exact le_refl x
    · exact le_refl a
    · exact hab
  have hm := h.move_mono_push q hq (t+(d+R)) d (bot_le (a := a))
  simp only [q, push_pairPen, push_push, show p.push (fun x => x) = p from p.push_id,
    h.bot _ hd, show t+(d+R)-d=t+R by cash] at hm
  rw [pairApprox]
  cash only [hm]

private theorem pairApprox_le_add (hp : ∀ y ∈ p, y ≤ b)
    {t R d : ℝ} (hR : 0 ≤ R) (ht : t ≤ p.mass + R) (hd : 0 ≤ d) :
    pairApprox W a b t p R ≤ pairApprox W a b t p (d+R) := by
  apply (add_gain h hab p t R hd).trans
  rw [pairApprox, h.pairPen_add a b _ _ hd hR, h.pairPen_add a a _ _ hd hR]
  apply sub_le_sub _ (h.cons_le _ hd a _)
  refine (e.add_upper h _ ?_ ?_ hd).ge
  · simp only [mem_add, mem_one, mem_pairPen]
    rintro _ (rfl|hy|rfl|rfl)
    exacts [hab, hp _ hy, hab, le_rfl]
  · simp only [pairPen, mass_add, mass_one, max_eq_left hd, max_eq_left hR]
    cash only [ht]

theorem pairApprox_mono (hp : ∀ y ∈ p, y ≤ b)
    {t R R' : ℝ} (hR : 0 ≤ R) (ht : t ≤ p.mass + R) (hR' : R ≤ R') :
    pairApprox W a b t p R ≤ pairApprox W a b t p R' := by
  rw [← sub_add_cancel R' R]
  exact e.pairApprox_le_add h hab hp hR ht (sub_nonneg.mpr hR')

theorem pairLimit_le (hp : ∀ y ∈ p, a ≤ y) (t) {R} (hR : 0 ≤ R) :
    pairLimit W a b t p ≤ relay r W a b c t p R :=
  le_of_tendsto (e.tendsto_relay h hab hp t)
    ((eventually_ge_atTop R).mono fun _ => relay_anti h a b c t p hR)

theorem le_pairLimit (hlo : ∀ y ∈ p, a ≤ y) (hhi : ∀ y ∈ p, y ≤ b)
    {t R} (hR : 0 ≤ R) (ht : t ≤ p.mass + R) :
    pairApprox W a b t p R ≤ pairLimit W a b t p :=
  ge_of_tendsto (e.tendsto_pairApprox h hab hlo t)
    ((eventually_ge_atTop R).mono fun _ => e.pairApprox_mono h hab hhi hR ht)

/-- A width Lipschitz bound before and after any step. -/
theorem delta_width (hp : ∀ y ∈ p, a ≤ y) {q : Penalty L} (hq : ∀ y ∈ q, a ≤ y) (t u) :
    |(pairLimit W a b t p - pairLimit W a b t q) -
      (pairLimit W a b u p - pairLimit W a b u q)| ≤ |t-u| * r ⊤ := by
  wlog hu : u ≤ t generalizing t u
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this u t (le_of_not_ge hu)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  have ht := (e.tendsto_relay h hab hp t).sub (e.tendsto_relay h hab hq t)
  have hu' := (e.tendsto_relay h hab hp u).sub (e.tendsto_relay h hab hq u)
  apply le_of_tendsto (ht.sub hu').abs
  refine Eventually.of_forall fun R => ?_
  have h₀ : u + R ≤ t + R := by gcongr
  simp only [relay]
  rw [abs_sub_le_iff]
  constructor
  · cash only [h.width_le (pairPen p a b R) h₀, h.mono (pairPen q a b R) h₀]
  · cash only [h.width_le (pairPen q a b R) h₀, h.mono (pairPen p a b R) h₀]

omit hab in
private theorem lower_free (hp : ∀ y ∈ p, y = a)
    {t d} (ht : 0 < t) (hm : t + s ≤ p.mass) (hd : 0 ≤ d) :
    W t (one d a + p) = W t p := by
  have hp' : ∀ y ∈ one d a + p, y = a := by
    simp only [mem_add, mem_one]
    exact fun _ => Or.rec id (hp _)
  rw [h.w_const hp', h.w_const hp, mass_add, mass_one, max_eq_left hd]
  have h0 := e.sat ht (show s ≤ p.mass - t by cash)
    (show p.mass - t ≤ d + p.mass - t by cash)
  rwa [capCost, capCost, add_sub_cancel, add_sub_cancel, sub_right_inj, eq_comm] at h0

theorem pairLimit_lower (hp : ∀ y ∈ p, y = a) {t} (ht : t + s ≤ p.mass) :
    pairLimit W a b t p = 0 := by
  refine tendsto_nhds_unique (e.tendsto_pairApprox h hab
    (fun y hy => (hp y hy).ge) t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop (-t)] with R hR hRt
  let q := one R a + p
  have hq : ∀ y ∈ q, y = a := by
    simp only [q, mem_add, mem_one]
    exact fun _ => Or.rec id (hp _)
  have hm : (t+R) + s ≤ q.mass := by
    rw [mass_add, mass_one, max_eq_left hR]
    cash only [ht]
  have hf := e.lower_free h hq (by cash) hm hR
  rw [pairApprox, h.pairPen_shift, h.pairPen_shift, h.swap']
  symm
  apply sub_eq_zero.mpr
  refine le_antisymm ((h.cons_le _ hR b q).trans hf.ge) ?_
  have h0 := h.move (t+R) hR a b q
  rwa [inf_eq_left.mpr hab, sub_self, mul_zero, sub_nonpos] at h0

omit hab in
private theorem w_all (hp : ∀ y ∈ p, y = b) {t} (ht : 0 ≤ t) (hm : t ≤ p.mass) :
    W t p = t * r b := by
  rw [h.w_const hp, e.w_upper h ht hm]

theorem relay_upper (hp : ∀ y ∈ p, y = b)
    {t R} (ht : 0 ≤ t) (hR : 0 ≤ R) (hm : t ≤ R + p.mass) :
    relay r W a b c t p R = t * (r b - r a) + c := by
  let q := one R b + p
  have hq : ∀ y ∈ q, y = b := by
    simp only [q, mem_add, mem_one]
    exact fun _ => Or.rec id (hp _)
  have hq' : ∀ y ∈ one R b + q, y = b := by
    simp only [mem_add, mem_one]
    exact fun _ => Or.rec id (hq _)
  have h₁ := h.width (t+R) hR a q
  have h₂ := h.move (t+R) hR b a q
  have hm₁ : t ≤ q.mass := by simpa [q, max_eq_left hR] using hm
  have hm₂ : t + R ≤ (one R b + q).mass := by
    rw [mass_add, mass_one, max_eq_left hR]
    cash only [hm₁]
  rw [add_sub_cancel_right, e.w_all h hq ht hm₁] at h₁
  rw [e.w_all h hq' (add_nonneg ht hR) hm₂, inf_eq_right.mpr hab] at h₂
  rw [relay, h.pairPen_shift]
  cash only [h₁,h₂]

theorem pairLimit_upper (hp : ∀ y ∈ p, y = b) {t} (ht : 0 ≤ t) :
    pairLimit W a b t p = t * (r b - r a) + c := by
  refine tendsto_nhds_unique (e.tendsto_relay h hab
    (fun y hy => hab.trans (hp y hy).ge) t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with R hR
  exact (e.relay_upper h hab hp ht (ht.trans hR) (hR.trans (le_add_of_nonneg_right p.mass_nonneg))).symm

/-- Stability of interval pressure, and joint convergence of both
approximants. -/
theorem tendsto_joint
    (hlo : ∀ y ∈ p, a ≤ y) (hhi : ∀ y ∈ p, y ≤ b)
    {ι : Type*} {l : Filter ι}
    {r' : ι → L → ℝ} {W' : ι → ℝ → Penalty L → ℝ} {c' t' : ι → ℝ}
    (he : ∀ᶠ i in l, PressureOK (r' i) (W' i) ∧ ∃ s', CapEnds (r' i) (W' i) a b (c' i) s')
    (hr : Tendsto (fun i => r' i a) l (𝓝 (r a)))
    (hc : Tendsto c' l (𝓝 c))
    {t} (ht : Tendsto t' l (𝓝 t))
    (hW : ∀ R q, Tendsto (fun i => W' i (t' i + R) q) l (𝓝 (W (t+R) q))) :
    Tendsto (fun i => pairLimit (W' i) a b (t' i) p) l (𝓝 (pairLimit W a b t p)) ∧
    ∀ R : ι → ℝ, Tendsto R l atTop →
      Tendsto (fun i => relay (r' i) (W' i) a b (c' i) (t' i) p (R i)) l (𝓝 (pairLimit W a b t p)) ∧
      Tendsto (fun i => pairApprox (W' i) a b (t' i) p (R i)) l (𝓝 (pairLimit W a b t p)) := by
  have criterion (f : ι → ℝ)
      (hf : ∀ᶠ R in atTop, ∀ᶠ i in l,
        f i ∈ Set.Icc (pairApprox (W' i) a b (t' i) p R)
          (relay (r' i) (W' i) a b (c' i) (t' i) p R)) :
      Tendsto f l (𝓝 (pairLimit W a b t p)) := by
    refine tendsto_order.mpr ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨R,hfR,hzR⟩ := (hf.and ((e.tendsto_pairApprox h hab hlo t).eventually
        (lt_mem_nhds hz))).exists
      have conv : Tendsto (fun i => pairApprox (W' i) a b (t' i) p R)
          l (𝓝 (pairApprox W a b t p R)) := (hW ..).sub (hW ..)
      filter_upwards [hfR, conv.eventually (lt_mem_nhds hzR)] with i hi hz'
      exact hz'.trans_le hi.1
    · obtain ⟨R,hfR,hzR⟩ := (hf.and ((e.tendsto_relay h hab hlo t).eventually
        (gt_mem_nhds hz))).exists
      have conv : Tendsto (fun i => relay (r' i) (W' i) a b (c' i) (t' i) p R)
          l (𝓝 (relay r W a b c t p R)) :=
        ((hW ..).sub ((ht.add_const R).mul hr)).add hc
      filter_upwards [hfR, conv.eventually (gt_mem_nhds hzR)] with i hi hz'
      exact lt_of_le_of_lt hi.2 hz'
  have hR : ∀ᶠ R in atTop, 0 ≤ R ∧ (∀ᶠ i in l, t' i ≤ p.mass + R) := by
    filter_upwards [eventually_ge_atTop 0, eventually_gt_atTop (t - p.mass)] with R hR hRt
    exact ⟨hR,ht.eventually (ge_mem_nhds (show t < p.mass + R by cash))⟩

  constructor
  · apply criterion
    filter_upwards [hR] with R ⟨hR₀,hRt⟩
    filter_upwards [he,hRt] with i ⟨h',_,e'⟩ ht'
    exact ⟨e'.le_pairLimit h' hab hlo hhi hR₀ ht',e'.pairLimit_le h' hab hlo _ hR₀⟩
  · intro u hu
    constructor
    · apply criterion
      filter_upwards [hR] with R ⟨hR₀,hRt⟩
      filter_upwards [he,hRt,hu.eventually (eventually_ge_atTop R)] with i ⟨h',_,e'⟩ ht' hu'
      exact ⟨(e'.pairApprox_mono h' hab hhi hR₀ ht' hu').trans (e'.pairApprox_le_relay h' hlo ..),
        relay_anti h' a b _ _ p hR₀ hu'⟩
    · apply criterion
      filter_upwards [hR] with R ⟨hR₀,hRt⟩
      filter_upwards [he,hRt,hu.eventually (eventually_ge_atTop R)] with i ⟨h',_,e'⟩ ht' hu'
      exact ⟨e'.pairApprox_mono h' hab hhi hR₀ ht' hu',
        (e'.pairApprox_le_relay h' hlo ..).trans (relay_anti h' a b _ _ p hR₀ hu')⟩

end CapEnds
end C10
end OAI.NumberTheory.BSD
