module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.WP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyQuad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff

-- internal

/-!
# Foundations of the retarded solve

Compactness gives estimates and uniqueness even if the wave is not exactly compact or
infinitely smooth. We use boxes within the external print slab, and the usual
cutoff argument. Also proves properties of the screen geometry,
and collects integration lemmas used in the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret

set_option autoImplicit false
set_option synthInstance.maxSize 512

noncomputable section

open scoped Dominance Price

open Wave
open ShortWave (P)
open Ep (K l)
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

variable [Epoch]
variable {a b c d : ℝ}

public section

/-! ## Interpolation and close neighbors -/

lemma lp : 0 < l := Epoch.tiny_pos _

lemma flight_mag : K.Mag (-l) flight := K.pow_mag _

lemma flight_pos [Cur] : 0 < flight := Real.rpow_pos_of_pos K.pos _

section
variable {E F α : Type} [NormedAddCommGroup E]

omit [Epoch] in
lemma nearby {x y : ℋ E} (hx : K.Bd a x) (hy : K.Bd b (y - x)) (h : b ≤ a) :
    K.Bd a y :=
  ((hy.mono h).add hx).congr (.all (sub_add_cancel ..))

lemma Small.bd {x : ℋ E} (hx : Small x) : K.Bd (-0.8*l) x := hx

lemma Small.near {x y : ℋ E} (hx : Small x) (hc : l ≤ c)
    (hy : K.Bd (-c) (y - x)) :
    Small y := nearby hx.bd hy (by price [lp])

lemma Slab.near {x y : ℋ (X 4)} (hx : Slab x) (hc : l ≤ c)
    (hy : K.Bd (-c) (y - x)) :
    Slab y :=
  ⟨hx.1.near hc hy, nearby hx.2 (hy.coord 0) (neg_le_neg hc)⟩

abbrev OnDisk (c : ℝ) (x : ℋ E) (P : (ℋ E) → Prop) :=
  ∀ y : ℋ E, K.Bd (-c) (y-x) → P y

omit [Epoch] in
lemma OnDisk.center {x : ℋ E} {P : (ℋ E) → Prop} (h : OnDisk c x P) : P x :=
  h x (by simp only [sub_self]; exact .zero)

variable [NormedSpace ℝ E] [Axes E α] [Fintype α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (E → F)} {x : ℋ E}

omit [Epoch] in
/-- Renew a rough bound cheaply via values in a neighborhood. -/
lemma renew
    (h : ∀ y : ℋ E, K.Bd (-c) (y - x) → K.Sym c b f y)
    (hb : ∀ y : ℋ E, K.Bd (-c) (y - x) → K.Bd a (f y)) :
    K.Sym c a f x := /-impl-/
  K.renew_ball fun y hy => ⟨h y hy, hb y hy⟩

omit [Epoch] in
lemma renew_sub {g : ℋ (E → F)} {r : ℝ}
    (hf : OnDisk c x (K.Sym c a f))
    (hg : OnDisk c x (K.Sym c b g))
    (he : OnDisk c x (fun y => K.Bd r (f y - g y))) :
    K.Sym c r (f-g) x :=
  renew (fun y hy =>
    ((hf y hy).kmono (le_max_left ..)).sub ((hg y hy).kmono (le_max_right ..))) he

omit [Epoch] in
lemma same_pd {g : ℋ (E → F)}
    (h : OnDisk c x (fun y => K.Sym c a f y ∧ K.Sym c b g y ∧ K.Negl (f y - g y)))
    (i : α) : K.Negl (pd i f x - pd i g x) := by
  intro r
  have s := renew_sub (fun y hy => (h y hy).1) (fun y hy => (h y hy).2.1)
    (fun y hy => (h y hy).2.2 (r-c))
  refine ((s.kpd i).kval.mono (by price)).congr ?_
  evt [h.center.1.uc.diff le_top, h.center.2.1.uc.diff le_top] with hf hg
  exact pd_sub i hf hg

omit [Epoch] in
/-- Upgrade a rough symbol estimate using approximants of arbitrary accuracy
on values, with the same derivative cap on the disk and the desired fine
estimate at the center. -/
lemma sym_of_approx (hf : OnDisk c x (K.Sym c b f))
    (h : ∀ r : ℝ, ∃ (g : ℋ (E → F)) (b' : ℝ), K.Sym d a g x ∧
      OnDisk c x (fun y => K.Sym c b' g y ∧ K.Bd r (f y - g y))) :
    K.Sym d a f x := by
  refine .kmk hf.center.uc (fun w => ?_)
  obtain ⟨g, _, hv, he⟩ := h (a + (d-c)*w.length)
  have s := renew_sub hf (fun y hy => (he y hy).1) (fun y hy => (he y hy).2)
  refine (((s.kword w).mono (by price)).add (hv.kword w)).congr ?_
  evt [hf.center.uc w.length le_top, hv.uc w.length le_top] with hf hv
  exact eq_sub_iff_add_eq.mp (pds_sub w hf hv)

omit [Epoch] [Fintype α] in
/-- Convenient symbol summation, in growth units. -/
lemma ksum {β : Type} [Fintype β] {f : ℋ (β → E → F)}
    (h : ∀ i : β, K.Sym c b (f i) x) :
    K.Sym c b (fun y => ∑ i, f i y) x :=
  .sum _ fun i _ => h i

omit [Fintype α] in
lemma Gentle.wander (h : Gentle f x) (hc : l ≤ c) :
    K.Wander c (-c) f x :=
  .kof_pd h.1.uc fun i => ((h.2 i).kcost hc).kmono (by price)

end

variable {ι : Type} [Fintype ι] {p : ℋ (LinearEq ι)}
  {u v : ℋ (WaveField ι)} {x : ℋ (X 4)}

section
omit [Epoch]

/-! ## Action of the wave operator on symbols -/

lemma acc_sym (hp : K.Sym c a p x) (hu : K.Sym c b u x) (hc : 0 ≤ c) :
    K.Sym c (a + (b+c+c)) (fun y => (p y).acc u y) x := /-impl-/ by
  simp only [Coeff.acc_slots]
  refine ksum fun s => hp.kbilinear ((hu.kpds s.part).kmono ?_) s.form
  have hl : (s.part.length : ℝ) ≤ 2 := by exact_mod_cast s.length_part
  price only [mul_le_mul_of_nonneg_left hl hc]

lemma P_sym (hp : K.Sym c 0 p x) (hu : K.Sym c b u x) (hc : 0 ≤ c) :
    K.Sym c (b + 2*c) (P p u) x :=
  .sub (((hu.kpd 0).kpd 0).kmono (by price)) ((acc_sym hp hu hc).kmono (by price))

lemma P_sub (p : ℋ (LinearEq ι)) (hu : UCAt ⊤ u x) (hv : UCAt ⊤ v x) :
    Ev (P p (fun y => u y - v y) x = P p u x - P p v x) := /-impl-/ by
  evt [hu 2 le_top, hv 2 le_top] with hu hv
  exact (p x).lhs_sub hu hv

lemma P_sum {κ : Type} (p : LinearEq ι) (x : X 4) (s : Finset κ)
    (z : κ → ℂ) (u : κ → WaveField ι) (h : ∀ i ∈ s, CAt 2 (u i) x) :
    P p (∑ i ∈ s, z i • u i) x = ∑ i ∈ s, z i • P p (u i) x := /-impl-/ by
  have h' (i) (hi : i ∈ s) : CAt 2 (z i • u i) x :=
    (show CAt 2 (fun _ => z i) x from contDiffAt_const).smul (h i hi)
  exact (map_field_sum h' (p x).lhs (p x).lhs_add).trans
    (Finset.sum_congr rfl fun i hi => (p x).lhs_smul _ (h i hi))

end

lemma Priced.renew (hu : Priced c b u) (hc : l ≤ c)
    (h : ∀ x : ℋ (X 4), Slab x → K.Bd a (u x)) :
    Priced c a u :=
  fun _ hx => Ret.renew (fun _ hy => hu _ (hx.near hc hy)) fun _ hy => h _ (hx.near hc hy)

lemma Good.priceP (hp : Good p) (hu : Priced c b u) (hc : l ≤ c) :
    Priced c (b + 2*c) (P p u) :=
  fun _ hx => P_sym ((hp.sym _ hx.1).kcost hc) (hu _ hx) (lp.le.trans hc)

lemma Priced.sub (hu : Priced c a u) (hv : Priced c b v) :
    Priced c (max a b) (fun y => u y - v y) :=
  fun _ hx => .sub ((hu _ hx).kmono (le_max_left ..)) ((hv _ hx).kmono (le_max_right ..))

end

variable {ι : Type} [Fintype ι] {p : ℋ (LinearEq ι)}
  {u v : ℋ (WaveField ι)} {x : ℋ (X 4)}

-- begin internal

/-! ## A compact representative

Trim in radius to have exact spatial cutoff, and in time at the initial slice
(`-5 * flight`) to impose exact zero data. On the print slab, no change in
powers; renew to transfer bounds for the operator.
-/

namespace Cut

def radius [Cur] : ℝ := K.val ^ (-0.9*l)

lemma rpos [Cur] : 0 < radius := Real.rpow_pos_of_pos K.pos _

lemma rmag : K.Mag (-0.9*l) radius := K.pow_mag _

def bump (F : Type) [NormedAddCommGroup F] : ContDiffBump (0 : F) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [Epoch] in
lemma bump_sym {f : ℋ (X 4 → F)} (hf : K.Wander c 0 f x) :
    K.Sym c 0 (fun y => bump F (f y)) x :=
  hf.kcutoff (bump F).hasCompactSupport (bump F).contDiff

end

def mask [Cur] (x : X 4) : ℝ :=
  bump (X 4) (radius⁻¹ • x) * (1 - bump ℝ (flight⁻¹ * x 0 + 5))

lemma mask_sym : K.Sym l 0 mask x := by
  have iid : K.Wander l (-l) (fun y => y) x := .kid _
  unfold mask
  refine (bump_sym ?_).kmul₀ ((Gauge.Sym.kfixed 1).sub (bump_sym ?_))
  · have hr : K.Bd l radius⁻¹ := by dominance only [rmag, lp]
    exact (iid.ksmul hr).kmono (by price)
  · have hf : K.Bd l flight⁻¹ := by dominance only [flight_mag]
    exact .add (((iid.apply 0).ksmul hf).kmono (by price)) (.const 5)

lemma mask_one (hx : K.Bd (-l) x) (ht : Ev (-2 * flight < x 0)) :
    Ev (mask x = 1) := by
  have hn : Ev (‖radius⁻¹ • x‖ ≤ 1/4) := by dominance only [rmag, lp, hx]
  evt [hn, ht]
  rw [mask, (bump _).one_of_mem_closedBall,
    (bump _).zero_of_le_dist, sub_zero, one_mul]
  · change 1/2 ≤ _
    rw [dist_zero_right, Real.norm_eq_abs]
    have : -2 < flight⁻¹ * x 0 := by
      rw [← div_eq_inv_mul, lt_div_iff₀ flight_pos]
      exact ht
    apply le_trans _ (le_abs_self _)
    linarith only [this]
  · rwa [Metric.mem_closedBall, dist_zero_right]

def trim [Cur] (u : WaveField ι) : WaveField ι :=
  fun x => mask x • u x

omit [Fintype ι] in
lemma trim_far [Cur] (u : WaveField ι) (x : X 4)
    (hx : radius/2 ≤ ‖x‖) :
    trim u x = 0 := by
  rw [trim, mask, (bump _).zero_of_le_dist, zero_mul, zero_smul]
  rw [dist_zero_right, norm_smul]
  change 1/2 ≤ _
  price only [hx, rpos]

omit [Fintype ι] in
lemma trim_start [Cur] (u : WaveField ι) (x : X 4)
    (hx : x 0 = -5 * flight) :
    trim u =ᶠ[𝓝 x] 0 := by
  have hc : ContinuousAt (fun y : X 4 => |flight⁻¹ * y 0 + 5|) x :=
    ((continuous_const.mul (continuous_apply _)).add continuous_const).abs.continuousAt
  have hl : |flight⁻¹ * x 0 + 5| < 1/4 := by price only [flight_pos, hx]
  filter_upwards [hc.eventually (ge_mem_nhds hl)] with y hy
  rw [trim, mask, (bump ℝ).one_of_mem_closedBall, sub_self, mul_zero, zero_smul]
  · rfl
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hy

lemma trim_reg (hu : Priced c b u) (hc : l ≤ c) :
    Priced c b (trim u) :=
  fun _ hx => (mask_sym.kcost hc).ksmul₀ (hu _ hx)

lemma trim_close (comp : Compact u) (hx : Slab x) :
    K.Negl (trim u x - u x) := by
  unfold trim
  by_cases hn : K.Negl (u x)
  · dominance only [hn, (mask_sym (x := x)).kval]
  · obtain ⟨hx', ht⟩ := comp _ hx hn
    have : Ev (mask x • u x - u x = 0) := by
      evt [mask_one hx' ht] with h
      rw [h, one_smul, sub_self]
    dominance only [this]

lemma trim_res (hp : Good p) (comp : Compact u) (hu : Priced c b u) (hc : l ≤ c)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd a (P p u x)) :
    Priced c a (P p (trim u)) := by
  have ht := trim_reg hu hc
  apply (hp.priceP ht hc).renew hc
  have hdiff : Priced c (a-2*c) (fun y => trim u y - u y) :=
    (ht.sub hu).renew hc fun _ hx => trim_close comp hx _
  intro x hx
  have h := (hp.priceP hdiff hc _ hx).kval.congr
    (P_sub p (ht _ hx).uc (hu _ hx).uc)
  exact nearby (res _ hx) h (by price)

/-! ## Short boxes -/

variable {t : ℋ ℝ}

def box [Cur] (t : ℝ) : ShortWave.Box :=
  ⟨-5*flight, |t|, 0, radius⟩

lemma zone (ht : K.Bd (-l) t) (hx : Ev (x ∈ (box t).zone)) : Slab x := by
  have h0 : Ev (|x 0| ≤ |t| + 5*flight) := by
    evt [hx]
    have h₀ : -5*flight ≤ x 0 := hx.1.1
    have h₁ : x 0 ≤ |t| := hx.1.2
    price only [h₀, h₁, flight_pos]
  have hsp : Ev (‖X.tail x‖ ≤ radius) := by
    evt [hx]
    rw [← dist_zero_right]
    exact hx.2
  have hx0 : K.Bd (-l) (x 0) := by dominance only [h0, ht, flight_mag]
  refine ⟨?_, hx0⟩
  have htail : K.Bd (-0.8*l) (X.tail x) := by dominance only [hsp, rmag, lp]
  exact ((hx0.mono (by price [lp])).cons htail).congr (.all (X.cons_tail ..))

lemma ellipticity (hp : Good p) (hx : Patch x) {M : ℋ ℝ}
    (hl : ¬K.g.Dom M 1) (hn : Ev (0 ≤ M)) (ξ : ℋ (X 3)) :
    Ev (‖ξ‖ ^ 2 ≤ M * (p x).p.quad ξ) := by
  by_cases hz : Ev (ξ = 0)
  · evt [hz]
    simp [hz, WP.quad_zero]
  have he : Ev (ξ ≠ 0) := Ev.not_iff.mpr hz
  have hq := hp.lower _ hx (‖ξ‖⁻¹ • ξ) (by dominance only [he])
  simp only [WP.quad_smul] at hq
  have hq0 : Ev (0 < (p x).p.quad ξ) := by
    evt [hp.hyp _ hx, he] with hg he
    exact hg.2 _ he
  dominance only [hq, hl, hn, hq0, he]

/-- Gross bounds for `ShortWave.Good` on the box, with constant `M`.
Obtained for some subpower `M` by underspill. -/
def limits [Cur] (p : LinearEq ι) (t M : ℝ) : Prop :=
  10 ≤ M ∧ ∀ x ∈ (box t).zone, (p x).p.Good ∧
    (∀ ξ, ‖ξ‖ ^ 2 ≤ M * (p x).p.quad ξ) ∧ ‖p x‖ ≤ M ∧
    ∀ i : Fin 4, ‖pd i p.prin x‖ ≤ M

lemma limits_ex (hp : Good p) (ht : K.Bd (-l) t) :
    ∃ M : ℋ ℝ, K.g.Dom M 1 ∧ Ev (1 ≤ M ∧ limits p t M) := by
  apply Gauge.Dom.underspill
  intro M hl hM
  have hn : Ev (0 ≤ M) := hM.mono fun h => zero_le_one.trans h
  apply Ev.and (by dominance only [hl, hn])
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have hx := (zone ht hx).1
  refine (hp.hyp _ hx).and (.and (Ev.forall_iff.mpr (ellipticity hp hx hl hn))
    (.and ?_ (Filter.eventually_all.mpr ?_)))
  · dominance only [hl, hn, (hp.sym _ hx).kval]
  · intro i
    change Ev (‖pd i p.prin x‖ ≤ M)
    dominance only [hl, hn, ((hp.principal _ hx).2 i).kval]

lemma time_short (ht : K.Bd (-l) t) {M : ℋ ℝ} (hM : K.Bd 0 M) :
    K.Bd (-l) ((box t).dt * M ^ (1000 : ℕ)) := by
  have ht' : K.Bd (-l) (|t| - -5 * flight) := by dominance only [flight_mag, ht]
  exact (ht'.mul (hM.pow 1000)).mono (by simp)

lemma box_length [Cur] (t : ℝ) : (box t).lo < (box t).hi := by
  change -5*flight < |t|
  price only [flight_pos]

lemma power_box (hp : Good p) (ht : K.Bd (-l) t) : ShortWave.PowerBox K l (box t) p 0 := by
  obtain ⟨M, hM, hm⟩ := limits_ex hp ht
  have hband : (View.of K (box t).zone).Band 0 l 0 p :=
    (View.band_zero_of lp.le).mpr fun _ hx => hp.sym _ (zone ht hx).1
  have hprincipal : (View.of K (box t).zone).Band 1 l 0 p.prin := by
    apply (View.band_one_bare (d := View.of K (box t).zone) lp.le).mpr
    intro x hx
    have h := hp.principal _ (zone ht hx).1
    rw [zero_sub]
    exact ⟨h.1.kval, h.wander le_rfl⟩
  have hM : K.Bd 0 M := by dominance only [hM]
  refine ⟨lp.le, ⟨M, hM, ?_, ?_⟩, hprincipal, hband⟩
  · intro r hr
    dominance only [time_short ht hM, hr, lp]
  have hj : Ev (∀ y ∈ (box t).zone, CAt 0 p y) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hy => hband.uc _ hy 0 le_top
  have hs : Ev (radius ≤ 1) := by dominance only [rmag, lp]
  have hshort : Ev ((box t).dt * M ^ (1000 : ℕ) ≤ radius) := by
    have hp : Ev (0 < radius) := .all rpos
    dominance only [time_short ht hM, lp, rmag, hp]
  evt [hm, hj, hs, hshort]
  obtain ⟨hm, h⟩ := hm.2
  refine ⟨box_length _, rpos, hs, hm, hshort, ?_, fun _ hy => (h _ hy).1,
    fun _ hy => (h _ hy).2.1, fun _ hy => (h _ hy).2.2.1,
    fun _ hy => (h _ hy).2.2.2⟩
  exact ⟨{y | CAt 0 p y}, isOpen_iff_mem_nhds.mpr
    (fun _ hy => (show CAt 0 p _ from hy).eventually (by simp)),
    fun _ hy => hj _ hy, fun _ hy => hy⟩

lemma trim_smooth (hu : Priced c b u) (hc : l ≤ c) (ht : K.Bd (-l) t)
    (x : ℋ (X 4)) (hx : Ev (x ∈ (box t).slab)) :
    UCAt ⊤ (trim u) x := by
  by_cases hz : Ev (x ∈ (box t).zone)
  · exact (trim_reg hu hc _ (zone ht hz)).uc
  · refine UCAt.congr (f := fun _ => 0) (UCAt.const _) ?_
    evt [Ev.not_iff.mpr hz, hx] with hz hx
    have hn : radius < ‖X.tail x‖ := lt_of_not_ge (fun h => hz ⟨hx, by simpa [box]⟩)
    have hn := hn.trans_le (X.norm_tail_le x)
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with y hy
    exact trim_far _ _ (le_trans (half_le_self rpos.le) hy.le)

omit [Fintype ι] in
lemma trim_tight [Cur] (u : WaveField ι) (t : ℝ) :
    ShortWave.Tight (box t) (9 * (box t).r / 10) (trim u) := by
  intro y _ hy
  change 9 * radius / 10 < dist _ 0 at hy
  rw [dist_zero_right] at hy
  exact trim_far _ _ (by price only [hy, rpos, X.norm_tail_le y])

lemma estimate_trim (hp : Good p) (comp : Compact u)
    (hu : Priced c b u) (hc : l ≤ c)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd a (P p u x))
    (ht : K.Bd (-l) t) :
    (View.of K (box t).slab).Band 0 c (a + 10*c) (trim u) := by
  have hc0 : 0 ≤ c := lp.le.trans hc
  have hf : (View.of K (box t).zone).Band 0 c a (P p (trim u)) :=
    (View.band_zero_of hc0).mpr fun _ hx => trim_res hp comp hu hc res _ (zone ht hx)
  rw [show a + 10*c = a + ((0 : ℕ) : ℝ) * l + 10*c by simp]
  refine (power_box hp ht).raw_estimate (t := (box t).lo) (g := fun _ => 0) hc
    (.all ⟨le_rfl, (box_length _).le⟩) (trim_smooth hu hc ht) (.all (trim_tight u t))
    ?_ (.all (fun _ => rfl)) ((View.band_zero_all hc0).mpr (fun _ => .zero)) hf
  evt []
  funext z
  have hz := trim_start u (X.cons (box t).lo z) (by rw [X.cons_zero]; rfl)
  exact Prod.ext hz.eq_of_nhds ((pd_congr 0 hz).trans (pd_const _ _))

end Cut

open Cut

-- end internal

/-! ## Energy -/

public theorem Good.energy_impl (hp : Good p)
    (hc : l ≤ c)
    (comp : Compact u)
    (reg : ∃ b₀, Priced c b₀ u)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd b (P p u x)) :
    Priced c (b + 10 * c) u := /-impl-/ by
  obtain ⟨_, hu⟩ := reg
  apply hu.renew hc
  intro x hx
  by_cases hn : K.Negl (u x)
  · exact hn _
  obtain ⟨hx', ht⟩ := comp _ hx hn
  have hbox : Ev (x ∈ (box (x 0)).slab) := by
    evt [ht]
    exact ⟨show -5 * flight ≤ x 0 by linarith only [ht, flight_pos], le_abs_self _⟩
  have h := estimate_trim hp comp hu hc res hx.2
  apply (h.bd.of_val x hbox).congr
  evt [mask_one hx' ht] with hm
  rw [trim, hm, one_smul]

public theorem Good.price_impl (hp : Good p) (hc : l ≤ c)
    {f : ℋ (WaveField ι)} (hu : Sol c p f u)
    (res : ∀ x : ℋ (X 4), Slab x → K.Bd b (f x)) :
    Priced c (b + 10 * c) u :=
  hp.energy_impl hc hu.comp hu.reg (fun _ hx => nearby (res _ hx) (hu.wave _ hx _) le_rfl)

public theorem Compact.sub (hu : Compact u) (hv : Compact v) :
    Compact (fun x => u x - v x) := by
  intro x hx hn
  by_cases h : K.Negl (u x)
  · exact hv _ hx fun h' => hn (by dominance only [h, h'])
  · exact hu _ hx h

public theorem Good.unique_impl (hp : Good p) (hc : l ≤ c)
    {f : ℋ (WaveField ι)} (hu : Sol c p f u) (hv : Sol c p f v)
    (x : ℋ (X 4)) (hx : Slab x) :
    K.Negl (u x - v x) := by
  intro b
  obtain ⟨_, hur⟩ := hu.reg
  obtain ⟨_, hvr⟩ := hv.reg
  rw [← sub_add_cancel b (10 * c)]
  refine (hp.energy_impl hc (hu.comp.sub hv.comp) ⟨_, hur.sub hvr⟩ ?_ x hx).kval
  intro y hy
  apply ((hu.wave y hy _).sub (hv.wave y hy _)).congr
  evt [P_sub p (hur y hy).uc (hvr y hy).uc] with e
  rw [e, sub_sub_sub_cancel_right]

@[expose] public section

/-! ## Differences at nearby points -/

section
omit [Epoch]

variable {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] [Fintype α]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℋ (E → F)} {x y : ℋ E}

lemma move_negl
    (hf : ∀ z : ℋ E, K.Negl (z-x) → K.Sym c b f z)
    (h : K.Negl (y-x)) : K.Negl (f y - f x) := /-impl-/ by
  intro d
  exact ((h (d-b-c)).wander_segment fun z hz =>
    (hf z (fun _ => (h _).segment_left hz)).drift).mono (by price)

lemma move_sym
    (hf : ∀ z : ℋ E, K.Negl (z-x) → K.Sym c b f z)
    (hx : K.Sym d a f x)
    (h : K.Negl (y-x)) : K.Sym d a f y :=
  .kmk (hf _ h).uc (fun w => nearby (hx.kword w)
    (move_negl (fun _ hz => (hf _ hz).kpds w) h _) le_rfl)

end

lemma small_zero : Small (0 : ℋ ℝ) := by
  unfold Small
  dominance

lemma small_flight : Small flight := flight_mag.bd.mono (by price [lp])

lemma Out.slab (hx : Out x) : Slab x := ⟨hx.1, hx.2.mono (by price only [lp])⟩

lemma Out.near {y : ℋ (X 4)} (hx : Out x) (hc : 2*l ≤ c)
    (hy : K.Bd (-c) (y - x)) : Out y :=
  ⟨hx.1.near (by price [lp]) hy, nearby hx.2 (hy.coord 0) (by price)⟩

section
omit [Epoch]
variable {η μ : ℋ ℝ}

lemma freq_zero : Freq 0 :=
  ⟨0, by norm_num, .all (by simp)⟩

lemma Freq.le (h : Freq η) : Ev (|η| ≤ 10) := by
  obtain ⟨b, hb, hη⟩ := h
  exact hη.mono (fun h => h.trans (by price))

lemma Freq.bd (h : Freq η) : K.Bd 0 η := by dominance only [h.le]

lemma Freq.near (h : Freq η) (hc : 0 < c) (h' : K.Bd (-c) (μ - η)) : Freq μ := by
  obtain ⟨b, hb, hη⟩ := h
  obtain ⟨b', hb', hb9⟩ := exists_between hb
  refine ⟨b', hb9, ?_⟩
  have hs : Ev (|μ-η| ≤ b'-b) := by
    let s := b'-b
    have hs : 0 < s := sub_pos.mpr hb'
    change Ev (|μ-η| ≤ s)
    dominance only [h', hc, hs]
  evt [hη, hs]
  price only [hη, hs]

end

lemma Small.between {s t v : ℋ ℝ} (hs : Small s) (ht : Small t)
    (hv : Ev (v ∈ Set.uIcc s t)) : Small v := by
  have h : Ev (|v - s| ≤ |t - s|) := hv.mono fun hv => Set.abs_sub_left_of_mem_uIcc hv
  exact nearby hs.bd (by dominance only [h, hs.bd, ht.bd]) le_rfl

/-! ## Geometry of the screen -/

/-- Close to the spot. -/
def Spot (g : ℋ Front) (x : ℋ (X 4)) : Prop :=
  K.Bd (-2*l) (x-g.center)

variable {e : ℝ} {g : ℋ Front}

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma ld : l ≤ d := by price only [hs.slow, lp]

lemma dp : 0 < d := lp.trans_le hs.ld

lemma de : d ≤ e := by price only [hs.fast, hs.dp]

lemma le_fq : l ≤ e := hs.ld.trans hs.de

lemma center_patch : Patch g.center :=
  hs.center.mono (by price only [lp])

lemma spot_bd (hx : Spot g x) : K.Bd (-l) x :=
  nearby hs.center hx (by price only [lp])

lemma spot_patch (hx : Spot g x) : Patch x :=
  (hs.spot_bd hx).mono (by price only [lp])

omit hs in
private lemma tiny {r : ℋ ℝ} (h : K.Bd (-2*l) r) : Ev (|r| < flight / 100) := by
  dominance only [h, lp, flight_mag, show Ev (0 < flight) from .all flight_pos]

lemma spot_time (hx : Spot g x) :
    Ev (-1.6 * flight < x 0 ∧ x 0 < -0.09 * flight) := by
  have he : K.Bd (-2*l) (x 0 - g.center 0) :=
    (show K.Bd _ _ from hx).coord 0
  evt [tiny he, hs.time] with he ht
  price only [he, ht.1, ht.2]

lemma s_bd (hx : Patch x) (ha : -2*l ≤ a) (h : K.Bd a (x-g.center)) :
    K.Bd a (g.s x) := /-impl-/ by
  have hz := hs.center_patch
  exact nearby (hs.screen.mono ha) (h.wander_segment fun _ hy =>
    (hs.sreg _ (nearby hz.bd ((hx.bd.sub hz.bd).segment_left hy) le_rfl)).wander le_rfl)
    (by price)

lemma spot_s (hx : Spot g x) : K.Bd (-2*l) (g.s x) :=
  hs.s_bd (hs.spot_patch hx) le_rfl hx

lemma small_s (hx : Patch x) : Small (g.s x) :=
  hs.s_bd hx (by price [lp]) (hx.bd.sub hs.center_patch.bd)

lemma patch_ray (hx : Patch x) {t : ℋ ℝ} (ht : Small t) : Patch (g.ray (x, t)) :=
  (hs.ray _ hx _ ht).1

lemma patch_screen (hx : Patch x) : Patch (g.screen x) :=
  hs.patch_ray hx small_zero

variable {t s : ℋ ℝ}

lemma ray_deriv (hx : Patch x) (ht : Small t) :
    Ev (HasDerivAt (fun t => g.ray (x, t)) (pd (Sum.inr ()) g.ray (x, t)) t) := by
  evt [(hs.ray _ hx _ ht).2.1.uc 1 le_top] with h
  exact (h.diff (by simp)).hasFDerivAt.comp_hasDerivAt t
    (((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt)

/-- Ray parameter increases to the future, quantitatively. -/
lemma ray_time (hx : Patch x) (ht : Small t) (hs' : Small s) :
    ∃ m : ℋ ℝ, K.Lo 0 m ∧ Ev (0 < m) ∧
      Ev (g.ray (x, s) 0 - g.ray (x, t) 0 = m * (s-t)) := /-impl-/ by
  let m : ℋ (ℝ → ℝ) := fun v => pd (Sum.inr ()) g.ray (x, v) 0
  have hd : Ev (∀ v ∈ Set.uIcc t s,
      HasDerivAt (fun v => g.ray (x, v) 0) (m v) v) :=
    Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => by
      evt [hs.ray_deriv hx (ht.between hs' hv)] with h
      let C := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
      exact C.hasFDerivAt.comp_hasDerivAt v h
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (hd.mono fun h => mvt_uIcc h)
  obtain ⟨hv, he⟩ := Ev.and_iff.mp hv
  have hv := ht.between hs' hv
  obtain ⟨hp, hl⟩ := hs.velocity _ (hs.patch_ray hx hv)
  have hn : K.Negl (m v - g.velocity (g.ray (x, v)) 0) :=
    fun _ => (hs.ray_vel _ hx _ hv _).coord 0
  refine ⟨m v, by dominance only [hn, hl], ?_, he⟩
  have hk : Ev (|m v - g.velocity (g.ray (x, v)) 0| < g.velocity (g.ray (x, v)) 0) := by
    dominance only [hn, hp, hl]
  evt [hk]
  price only [hk]

lemma spot_ray_tiny (hx : Patch x) (ht : Small t) (h : Spot g (g.ray (x, t))) :
    K.Bd (-2*l) t := by
  dominance only [hs.ray_s _ hx _ ht, hs.spot_s h]

lemma spot_ray_short (hx : Patch x) (ht : Small t) (h : Spot g (g.ray (x, t))) :
    Ev (|t| < flight) :=
  (tiny (hs.spot_ray_tiny hx ht h)).mono fun h => by price only [h, flight_pos]

lemma ray_self_proj (hx : Patch x) :
    K.Negl (g.ray (x, g.s x) 0 - x 0) :=
  fun _ => (hs.ray_self _ hx _).coord 0

lemma ray_self_diff (hx : Patch x) :
    Ev (|g.ray (x, g.s x) 0 - x 0| < flight / 100) :=
  tiny (hs.ray_self_proj hx _)

lemma spot_out (hx : Out x) : ¬Spot g x := by
  intro h
  apply Ev.const_iff.mp
  evt [hs.spot_time h, tiny (r := x 0) hx.2] with hv ht
  price only [hv.2, ht]

/-- On an outgoing ray, passing from endpoint parameter to `flight` cannot
encounter a spot: forward motion is too late, and the reversed interval
would be too far from parameter zero. -/
lemma spot_ray_out (hx : Out x) (ht : Small t)
    (hv : Ev (t ∈ Set.uIcc (g.s x) flight)) :
    ¬Spot g (g.ray (x, t)) := by
  intro h
  have hle : Ev (g.s x ≤ t) := by
    evt [hs.spot_ray_short hx.1 ht h, hv] with hs hv
    rcases Set.mem_uIcc.mp hv with hv | hv
    · exact hv.1
    · price only [hs, hv.1]
  obtain ⟨m, -, hp, he⟩ := hs.ray_time hx.1 (hs.small_s hx.1) ht
  apply Ev.const_iff.mp
  evt [hp, he, hle, hs.spot_time h, hs.ray_self_diff hx.1, tiny (r := x 0) hx.2] with
    hp he hle hv hr ho
  have hne := mul_nonneg hp.le (sub_nonneg.mpr hle)
  price only [he, hne, hv.2, hr, ho]

lemma ray_diff (hx : Patch x) (ht : Small t) (hs' : Small s) (h : K.Bd b (s-t)) :
    K.Bd b (g.ray (x, s) - g.ray (x, t)) := /-impl-/ by
  refine (h.mvt_gap (f := fun t => g.ray (x, t)) ?_).mono (add_zero b).le
  intro v hv
  have hv := ht.between hs' hv
  exact ⟨_, hs.ray_deriv hx hv, ((hs.ray _ hx _ hv).2.2 _).kval⟩

/-- An encounter within the Volterra integration range forces a retarded
endpoint. Moreover, if endpoint is in the slab, the journey has duration
of growth `-l`, hence also that radius bound on the endpoint. -/
lemma retarded_spot (hx : Slab x) (ht : Small t) (h : Spot g (g.ray (x, t)))
    (hv : Ev (t ∈ Set.uIcc (-flight) (g.s x))) :
    K.Bd (-l) x ∧ Ev (-2*flight < x 0) := by
  have hle : Ev (t ≤ g.s x) := by
    evt [hs.spot_ray_short hx.1 ht h, hv] with hs hv
    rcases Set.mem_uIcc.mp hv with hv | hv
    · exact hv.2
    · price only [hs, hv.2]
  have hs' := hs.small_s hx.1
  obtain ⟨m, hl, hp, he⟩ := hs.ray_time hx.1 ht hs'
  constructor
  · have h0 : K.Bd (-l) (g.ray (x, t) 0) := (hs.spot_bd h).coord 0
    have h1 := nearby hx.2 (hs.ray_self_proj hx.1 _) le_rfl
    have hst : K.Bd (-l) (g.s x - t) := by
      dominance only [hl, (h1.sub h0).congr he]
    have hb := nearby (hs.spot_bd h) (hs.ray_diff hx.1 ht hs' hst) le_rfl
    dominance only [hb, hs.ray_self _ hx.1]
  · evt [hp, he, hle, hs.spot_time h, hs.ray_self_diff hx.1] with hp he hle hv hr
    price only [he, hv.1, hr, mul_nonneg hp.le (sub_nonneg.mpr hle)]

end Setup

/-! ## Coefficient estimates on the patch -/

section
omit [Epoch]

variable {E α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
  {x : ℋ E} {f : ℋ (E → WP)}

lemma kinv {F : Type} [NormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
    {f : ℋ (E → F)} (hf : K.Sym d 0 f x) (hn : K.Lo 0 (f x)) :
    K.Sym d 0 (fun y => (f y)⁻¹) x :=
  (hf.inv (by dominance only [hn]) (by dominance only [hn])).mono (by dominance only)

lemma varied_sub (p q : WP) : p.ell - q.ell = varied (p-q) := by
  change _ = WP.ellL (p-q)
  rw [← WP.ellL_eq p, ← WP.ellL_eq q, add_sub_add_right_eq_sub, map_sub]

lemma varied_sym (hf : K.Sym d c f x) :
    K.Sym d c (fun y => varied (f y)) x := hf.clm WP.ellL

lemma ell_sym (hf : K.Sym d 0 f x) :
    K.Sym d 0 (fun y => (f y).ell) x := by
  simpa only [WP.ellL_eq] using (hf.clm WP.ellL).add (.kfixed (0 : WP).ell)

variable {A : ℋ (E → Mat 4)} {v w : ℋ (E → X 4)}

lemma bil_sym (hf : K.Sym d c A x) (hv : K.Sym d 0 v x) (hw : K.Sym d 0 w x) :
    K.Sym d c (fun y => (A y).bil (v y) (w y)) x :=
  (hf.bil hv hw).mono (by dominance only)

lemma mv_sym (hf : K.Sym d c A x) (hv : K.Sym d 0 v x) :
    K.Sym d c (fun y => (A y).mv (v y)) x :=
  (hf.mv hv).mono (by dominance only)

end

namespace Setup

variable (hs : Setup e d p g)
include hs

lemma ds (hx : Patch x) : K.Sym d 0 (grad g.s) x :=
  .pi fun i => ((hs.sreg _ hx).2 i).kcost hs.ld

lemma dφ (hx : Patch x) : K.Sym d 0 (grad g.phase) x :=
  (hs.phase _ hx).2.1.kcost hs.ld

lemma p_sym (hx : Patch x) : K.Sym d 0 p x :=
  (hs.sym _ hx).kcost hs.ld

lemma ell_p (hx : Patch x) : K.Sym d 0 (fun y => (p y).p.ell) x :=
  ell_sym (hs.p_sym hx).fst

lemma ell_q (hx : Patch x) : K.Sym d 0 (fun y => (g.q y).ell) x :=
  ell_sym ((hs.qreg _ hx).1.kcost hs.ld)

lemma ell_diff (hx : Patch x) :
    K.Sym d (-0.1) (fun y => (p y).p.ell - (g.q y).ell) x := by
  simp only [varied_sub]
  apply varied_sym
  refine renew (b := 0) (fun y hy => ?_) fun y hy => hs.close _ (hx.near hs.ld hy)
  have hz := hx.near hs.ld hy
  exact (hs.p_sym hz).fst.sub ((hs.qreg _ hz).1.kcost hs.ld)

lemma b_sym (hx : Patch x) : K.Sym d 0 g.b x :=
  (Gauge.Sym.kfixed (2 : ℝ)).kmul₀ (bil_sym (hs.ell_q hx) (hs.dφ hx) (hs.ds hx))

lemma b_lo (hx : Patch x) : K.Lo 0 (g.b x) := by
  simpa only [Front.divisor, zero_mul, add_zero] using hs.root _ hx _ freq_zero.le

lemma b_inv (hx : Patch x) : K.Sym d 0 (fun y => (g.b y)⁻¹) x :=
  kinv (hs.b_sym hx) (hs.b_lo hx)

lemma vel_sym (hx : Patch x) : K.Sym d 0 g.velocity x := by
  unfold Front.velocity
  simp only [div_eq_mul_inv]
  exact ((Gauge.Sym.kfixed (2 : ℝ)).kmul₀ (hs.b_inv hx)).ksmul₀
    (mv_sym (hs.ell_q hx) (hs.dφ hx))

lemma eik_p (hx : Patch x) :
    K.Sym d (-0.1) (fun y => (p y).p.ell.bil (grad g.phase y) (grad g.phase y)) x := by
  refine renew (b := 0) (fun y hy => ?_) (fun y hy => ?_)
  · have hz := hx.near hs.ld hy
    exact bil_sym (hs.ell_p hz) (hs.dφ hz) (hs.dφ hz)
  · have hz := hx.near hs.ld hy
    apply ((bil_sym (hs.ell_diff hz) (hs.dφ hz) (hs.dφ hz)).kval.add (hs.eik _ hz _)).congr
    evt []
    rw [Mat.sub_bil, sub_add_cancel]

lemma div_sym (hx : Patch x) {η : ℋ ℝ} (hη : Freq η) :
    K.Sym d 0 (fun z => g.divisor z.1 z.2) (x, η) := by
  have iid : K.Wander d (-d) (fun z => z) (x, η) := .kid _
  unfold Front.divisor
  exact .add (iid.fst.kthen (hs.b_sym hx))
    (((iid.snd.kmono (by price [hs.dp])).ksym hη.bd).kmul₀
      (iid.fst.kthen (bil_sym (hs.ell_q hx) (hs.ds hx) (hs.ds hx))))

lemma div_inv (hx : Patch x) {η : ℋ ℝ} (hη : Freq η) :
    K.Sym d 0 (fun z => (g.divisor z.1 z.2)⁻¹) (x, η) :=
  kinv (hs.div_sym hx hη) (hs.root _ hx _ hη.le)

end Setup

/-! ## Interval integral rules -/

section
omit [Epoch]
open MeasureTheory

variable {E F α : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : ℋ ℝ}

lemma int_bd {f : ℋ (ℝ → F)}
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → K.Bd c (f v))
    (h : K.Bd a (t - s)) :
    K.Bd (c+a) (∫ v in s..t, f v) := /-impl-/
  (h.intervalIntegral hf).mono (add_comm ..).le

lemma int_negl {f : ℋ (ℝ → F)}
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → K.Negl (f v))
    (h : K.Bd a (t - s)) :
    K.Negl (∫ v in s..t, f v) := /-impl-/
  .intervalIntegral ⟨_, h⟩ hf

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α] [Fintype α]
  [CompleteSpace F] {x : ℋ E} {f : ℋ (E × ℝ → F)}

lemma int_sym
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → K.Sym d c f (x, v))
    (h : K.Bd 0 (t - s)) :
    K.Sym d c (fun y => ∫ v in s..t, f (y, v)) x := /-impl-/
  Gauge.sym_integral_end (d := 0) (.const t) .zero
    (by simp only [mul_zero]; exact .zero) (Scale.Bd.zero_iff.mp h) hf

/-- Symbol estimate with moving endpoints. Rescale to fixed range. Gain
from smallness of the interval, with cap-threshold `-d`; we need joint
regularity to differentiate the integral but the rescaled integrand's
symbol estimate need only hold slice-by-slice. -/
lemma int_sym_var {s t : ℋ (E → ℝ)}
    (hs : K.Wander d (-d) s x) (ht : K.Wander d (-d) t x)
    (hf : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc (s x) (t x)) → K.Sym d c f (x, v))
    (ha : -d ≤ a) (h : K.Bd a (t x - s x)) :
    K.Sym d (a+c) (fun y => ∫ v in s y..t y, f (y, v)) x := /-impl-/
  (Gauge.sym_integral_var (C := fun _ => K.val ^ d) hs ht (by dominance only [ha])
    (by dominance only) h.dom hf).mono (by dominance only)

omit [Fintype α] [CompleteSpace F] in
lemma pd_graph {f : E × ℝ → F} {s : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (x, s x)) (hs : DifferentiableAt ℝ s x) (i : α) :
    pd i (fun y => f (y, s y)) x =
      pd (.inl i) f (x, s x) + pd i s x • pd (.inr ()) f (x, s x) := by
  refine (pd_of i (hf.hasFDerivAt.comp x ((hasFDerivAt_id _).prodMk hs.hasFDerivAt))).trans ?_
  change fderiv ℝ f _ (axis E i, pd i s x) = _
  have he : (axis E i, pd i s x) = (axis E i, 0) + pd i s x • ((0 : E), (1 : ℝ)) := by simp
  rw [he, map_add, map_smul]
  rfl

lemma int_deriv {s t : ℝ} {f : ℝ → F} (hf : ∀ v ∈ Set.uIcc s t, CAt 1 f v) :
    HasDerivAt (fun z => ∫ v in s..z, f v) (f t) t := /-impl-/
  integral_hasDerivAt hf

lemma pd_int {s t : ℝ} {x : E} {f : E × ℝ → F}
    (hf : ∀ v ∈ Set.uIcc s t, CAt 1 f (x, v)) (i : α) :
    pd i (fun y => ∫ v in s..t, f (y, v)) x = ∫ v in s..t, pd (.inl i) f (x, v) := /-impl-/
  (pds_intervalIntegral (f := fun y v => f (y, v)) hf [i] le_rfl).trans <|
    intervalIntegral.integral_congr fun _ hv => (pd_inl i ((hf _ hv).diff le_rfl)).symm

lemma pd_int_upper {s : ℝ} {t : E → ℝ} {x : E} {f : E × ℝ → F}
    (hf : ∀ v ∈ Set.uIcc s (t x), CAt 1 f (x, v)) (ht : DifferentiableAt ℝ t x) (i : α) :
    pd i (fun y => ∫ v in s..t y, f (y, v)) x =
      (∫ v in s..t x, pd (.inl i) f (x, v)) + pd i t x • f (x, t x) := /-impl-/ by
  let J (z : E × ℝ) := ∫ v in s..z.2, f (z.1, v)
  have hj : CAt 1 J (x, t x) :=
    contDiffAt_intervalIntegral' (c := fun w => f (w.1.1, w.2))
      contDiffAt_const contDiffAt_snd (fun v hv =>
        (hf v hv).comp ((x, t x), v) (f := fun w => (w.1.1, w.2))
          (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have hd := hj.diff le_rfl
  have hv : pd () (fun v => J (x, v)) (t x) = f (x, t x) :=
    (int_deriv (f := fun v => f (x, v)) (fun v hv =>
      (hf v hv).comp v (contDiffAt_const.prodMk contDiffAt_id))).deriv
  refine (pd_graph hd ht i).trans ?_
  rw [pd_inl i hd, pd_inr () hd, hv]
  exact congrArg (· + _) (pd_int hf i)

end

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret
