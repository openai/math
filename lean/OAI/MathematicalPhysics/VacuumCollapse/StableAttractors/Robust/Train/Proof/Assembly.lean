module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Burst
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Smooth

/-!
# Summing tube corrections

Estimates for a single packet in local weighted norms imply a
global estimate, regardless of the size of the train.

* Combine the data of the two applications in `Desk`. The flag
  `shore` controls support and initial/final time conditions.
* Input: disjoint tubes; a low-cost trial wave v; its smoothing m.
  Residual e is the potential discrepancy on v in the tubes, tiny
  elsewhere. Want `Fixed`: a correction y killing this residual on
  the region D (to small error).
* Charge the **local** cost (`Local`) to m and its discrepancy from
  v (`fee`), integrated over the whole tube within the `floor`
  (cylinder for the trial wave), potentially bigger than D.
* `Desk.ListOK.fixed`: sum; L² orthogonality.
* Last part: setup (`Ticket`) for producing the local estimates in
  the nonstandard framework; also extract the hypotheses for smoothing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

/-! ## Disjoint summation -/

namespace Weight
variable {S : Set (X 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X 4 → E} {ι : Type} {C : ι → Set (X 4)} {p : Finset ι}
  (w : Weight)

private theorem union_sq
    (hs : IsCompact S) (hf : ContinuousOn f S)
    (hC : ∀ i ∈ p, IsCompact (C i))
    (hd : PairwiseDisjoint (p : Set ι) C) :
    w.N (S ∩ ⋃ i ∈ p, C i) f ^ 2 = ∑ i ∈ p, w.N (S ∩ C i) f ^ 2 := by
  have h : IntegrableOn (fun x => (w.val x * ‖f x‖)^2) S volume :=
    ((w.continuous.continuousOn.mul hf.norm).pow _).integrableOn_compact hs
  simp only [sq, inter_iUnion]
  rw [integral_biUnion_finset _ (fun i hi => (hs.inter (hC i hi)).measurableSet)
    (hd.mono (fun _ => inter_subset_right)) (fun _ _ => h.mono_set inter_subset_left)]

/-- Transfer estimates region-wise, even between different domains. -/
private theorem partition_bound {T : Set (X 4)} {g : X 4 → E}
    (hs : IsCompact S) (hf : ContinuousOn f S) (ht : IsCompact T) (hg : ContinuousOn g T)
    (hC : ∀ i ∈ p, IsCompact (C i))
    (hd : PairwiseDisjoint (p : Set ι) C)
    {r} (hr : 0 ≤ r)
    (hz : ∀ x ∈ S, (∀ i ∈ p, x ∉ C i) → f x = 0)
    (h : ∀ i ∈ p, w.N (S ∩ C i) f ≤ r * w.N (T ∩ C i) g) :
    w.N S f ≤ r * w.N T g := by
  let U := ⋃ i ∈ p, C i
  have e : w.N (S ∩ U) f = w.N S f :=
    w.shrink hs.measurableSet inter_subset_left fun x hx hn =>
      hz x hx fun i hi hx' => hn ⟨hx, mem_iUnion₂.mpr ⟨i, hi, hx'⟩⟩
  have d : w.N (T ∩ U) g ≤ w.N T g := w.subdomain ht hg inter_subset_left
  rw [← e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d hr)
  refine le_of_sq_le_sq ?_ (mul_nonneg hr (w.nonneg ..))
  unfold U
  rw [mul_pow, w.union_sq hs hf hC hd, w.union_sq ht hg hC hd, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_pow]
  exact pow_le_pow_left₀ (w.nonneg ..) (h i hi) _

end Weight

def gain (k : ℝ) := k ^ (-(1/100 : ℝ))

theorem gain_pos {k : ℝ} (h : 0 < k) : 0 < gain k := Real.rpow_pos_of_pos h _
theorem gainMag (K : Scale) : K.Mag (-(1/100)) (gain K.val) := by
  unfold gain
  dominance

/-- Common data for both settings. The surgery case doesn't require
a model for g outside D or any support at cylinder sides.
Within this proof we call the other setting "shore": there we
preserve support up to the spatial rim. -/
structure Desk extends Scene where
  w : Weight
  D : Set (X 4)
  b : TenF
  g : TenF
  r : Frozen
  s : Frozen
  H : ℝ
  shore : Prop
  e : TenF

namespace Desk
variable (d : Desk)

structure Entry (k : ℝ) : Prop where
  kpos : 0 < k
  overhead : 1 ≤ d.H
  rate : d.w.d ∈ Icc (-d.H⁻¹) d.H
  input : d.Input k
  shore : d.shore → d.support
  compact : IsCompact d.D
  area : d.D ⊆ d.floor
  ref : ∀ x ∈ d.D, Jets 2 d.b x d.H ∧ Safe (d.b x) d.H
  small : ∀ x ∈ d.D, ‖d.r.data x‖ ≤ d.H ∧ ‖d.s.data x - d.r.data x‖ ≤ size k
  well : Well d.g d.s d.D
  safe : ∀ x ∈ d.D, Safe (d.g x) d.H
  residual : ContinuousOn d.e d.D
  trial : d.w.N (d.hall k) (first d.v) ≤ d.H
  main : d.w.N (d.hall k) (fun x => principal (d.A x) d.v x) ≤ d.H

structure Line (k : ℝ) (p : Packet) : Prop where
  models : p.Models k d.H d.b d.g d.s d.D
  enters : d.shore → p.Enters d.H d.R
  surgery : ¬d.shore → (p.begins k d.a d.D ∧ d.t < p.hi 0 ∧ p.image ⊆ Cyl.tube d.R)
  error : ∀ x ∈ d.D ∩ p.image,
    d.e x = pot d.r d.b d.v x - pot d.s d.g d.v x

/-- Combined cost. Clip residual by a small pointwise allowance. This
makes the cost zero where we use the zero correction because no large
coefficient is present. -/
def debt (k : ℝ) (y : TenF) (x : X 4) :=
  max (‖d.s.linF d.g y x + d.e x‖ - gain k * ‖first d.v x‖) (k⁻¹ * ‖first y x‖)

def share (k : ℝ) (m : TenF) (p : Packet) :=
  d.w.N (d.floor ∩ p.image) (d.fee k m)

structure Payee (k : ℝ) (y : TenF) : Prop where
  reg : COn 2 y d.D
  early : ∀ x, x 0 ≤ d.t → x 0 < d.a + k⁻¹ → y =ᶠ[𝓝 x] 0
  rim : d.shore → ∀ x, x 0 ≤ d.t → d.R ≤ Cyl.rad x → y =ᶠ[𝓝 x] 0

/-- Single-tube specification. -/
def Local (k : ℝ) (m : TenF) (p : Packet) :=
  ∃ y, d.Payee k y ∧
    (∀ x, x ∉ p.image → y =ᶠ[𝓝 x] 0) ∧
    d.w.N (d.D ∩ p.image) (d.debt k y) ≤ gain k * d.share k m p

structure ListOK (k : ℝ) (ps : Finset Packet) : Prop extends d.Entry k where
  line : ∀ p ∈ ps, d.Line k p
  disjoint : PairwiseDisjoint (ps : Set Packet) (fun p => p.image)
  outside : ∀ x ∈ d.D, (∀ p ∈ ps, x ∉ p.image) → ‖d.e x‖ ≤ gain k * ‖d.v x‖

def located (ps : Finset Packet) (y : TenF) :=
  ∀ x ∈ d.D, y x ≠ 0 → ∃ p ∈ ps, x ∈ p.image

def Fixed (k : ℝ) (ps : Finset Packet) :=
  ∃ y, d.Payee k y ∧ d.located ps y ∧
    d.w.N d.D (first y) ≤ k/2 ∧ d.w.N d.D (d.s.linF d.g y + d.e) ≤ 1/10

variable {d} {k : ℝ} {m y : TenF}

namespace Entry
variable (h : d.Entry k)
include h

theorem pos : 0 < d.H := zero_lt_one.trans_le h.overhead

theorem area' : d.D ⊆ d.hall k := h.area.trans (d.inclusion h.kpos)

theorem first_cts : ContinuousOn (first d.v) (d.hall k) :=
  first_continuousOn (h.input.wave.lower (by decide))

theorem first_bound : d.w.N d.D (first d.v) ≤ d.H :=
  (d.w.subdomain (room_compact ..) h.first_cts h.area').trans h.trial

theorem fee_cts (hc : d.Clear k m) : ContinuousOn (d.fee k m) d.floor :=
  (charge_cts (h.input.reg.continuousOn.mono (d.inclusion h.kpos))
    (hc.reg.lower (by decide))).add
    (continuousOn_const.mul (hc.reg.continuousOn.sub
      (h.input.wave.continuousOn.mono (d.inclusion h.kpos))).norm)

theorem debt_cts (hr : COn 2 y d.D) : ContinuousOn (d.debt k y) d.D :=
  (((h.well.lin_cts hr).add h.residual).norm.sub
    (continuousOn_const.mul (h.first_cts.mono h.area').norm)).sup
    (continuousOn_const.mul (first_continuousOn (hr.lower (by decide))).norm)

end Entry

theorem Line.compact {p} (h : d.Line k p) : IsCompact p.image :=
  (Rect.of_maps h.models.optical.toMaps).compact

theorem debt_congr {u v : TenF} {x} (h : u =ᶠ[𝓝 x] v) :
    d.debt k u x = d.debt k v x := by
  rw [debt, debt, Frozen.linF_congr_at .rfl rfl h, first_congr h]

theorem debt_zero {x} (hk : 0 < k) (h : y =ᶠ[𝓝 x] 0) (he : ‖d.e x‖ ≤ gain k * ‖d.v x‖) :
    d.debt k y x = 0 := by
  rw [debt_congr h, debt, Frozen.linF_zero, Pi.zero_apply, zero_add, first_zero, norm_zero, mul_zero]
  exact max_eq_right <| sub_nonpos.mpr <| he.trans <|
    mul_le_mul_of_nonneg_left (norm_le_pi_norm (first d.v x) none) (gain_pos hk).le

variable {ps : Finset Packet}

private theorem sum_paid (h : d.ListOK k ps) (hc : d.Clear k m)
    (hl : ∀ p ∈ ps, d.Local k m p) :
    ∃ y, d.Payee k y ∧ d.located ps y ∧
      d.w.N d.D (d.debt k y) ≤ gain k * d.w.N d.floor (d.fee k m) := by
  unfold Local at hl
  choose! u hu hs hb using hl
  let y x := ∑ p ∈ ps, u p x
  have sum_zero {x} (he : ∀ p ∈ ps, u p =ᶠ[𝓝 x] 0) : y =ᶠ[𝓝 x] 0 := by
    filter_upwards [(eventually_all_finset _).mpr he] with x hx
    exact Finset.sum_eq_zero hx
  have hy : d.Payee k y := {
    reg := fun x hx => ContDiffAt.sum fun p hp => (hu p hp).reg x hx
    early := fun x ht ha => sum_zero fun p hp => (hu p hp).early x ht ha
    rim := fun h x ht hr => sum_zero fun p hp => (hu p hp).rim h x ht hr }
  have loc {x} (he : ∀ p ∈ ps, x ∉ p.image) :=
    sum_zero fun p hp => hs p hp x (he p hp)
  refine ⟨y, hy, ?_, d.w.partition_bound h.compact (h.debt_cts hy.reg)
    (room_compact ..) (h.fee_cts hc) (fun p hp => (h.line p hp).compact)
    h.disjoint (gain_pos h.kpos).le ?_ ?_⟩
  · intro x _ hy
    by_contra! he
    exact hy (loc he).eq_of_nhds
  · exact fun x hx he => debt_zero h.kpos (loc he) (h.outside x hx he)
  · intro p hp
    refine (d.w.congr (h.compact.inter (h.line p hp).compact) ?_).trans_le (hb p hp)
    intro x hx
    apply debt_congr
    have hz (q) (hq : q ∈ ps) (hne : q ≠ p) : u q =ᶠ[𝓝 x] 0 :=
      hs q hq x (disjoint_left.mp (h.disjoint hp hq hne.symm) hx.2)
    filter_upwards [(eventually_all_finset _).mpr
      (fun q hq => eventually_imp_distrib_left.mpr (hz q hq))] with z hz
    exact Finset.sum_eq_single_of_mem p hp hz

theorem ListOK.fixed (h : d.ListOK k ps) (hc : d.Clear k m)
    (hl : ∀ p ∈ ps, d.Local k m p)
    (tiny : gain k * d.w.N d.floor (d.fee k m) + gain k * d.H ≤ 1/10) :
    d.Fixed k ps := by
  obtain ⟨y, hy, ht, hb⟩ := sum_paid h hc hl
  have cg := h.debt_cts hy.reg
  have hr := (gain_pos h.kpos).le
  refine ⟨y, hy, ht, ?_, ?_⟩
  · have hn : d.w.N d.D (d.debt k y) ≤ 1/2 :=
      hb.trans <| (le_add_of_nonneg_right (mul_nonneg hr h.pos.le)).trans
        (tiny.trans (by norm_num))
    rw [div_eq_mul_one_div]
    refine (d.w.scale h.compact cg h.kpos.le ?_).trans (mul_le_mul_of_nonneg_left hn h.kpos.le)
    exact fun _ _ => (inv_mul_le_iff₀ h.kpos).mp
      ((le_max_right ..).trans (le_abs_self _))
  · let r x := gain k • ‖first d.v x‖
    have cr : ContinuousOn r d.D := continuousOn_const.mul (h.first_cts.mono h.area').norm
    rw [← one_mul (1/10 : ℝ)]
    refine (d.w.scale h.compact (cg.add cr) zero_le_one ?_).trans (mul_le_mul_of_nonneg_left
      ((d.w.add_le h.compact cg cr).trans ((add_le_add hb ?_).trans tiny)) zero_le_one)
    · intro x _
      rw [one_mul]
      exact (sub_le_iff_le_add.mp (le_max_left ..)).trans (le_abs_self _)
    · rw [d.w.smul, abs_of_nonneg hr, d.w.norm]
      exact mul_le_mul_of_nonneg_left h.first_bound hr

end Desk

/-! ## Nonstandard statement -/

/-- Include compatibility of the two ambient principal symbols. -/
structure Ticket (K : Scale) (d : ℋ Desk) (p : ℋ Packet) : Prop where
  valid : Ev (d.Entry K.val)
  overhead : K.g.Dom d.H 1
  line : Ev (d.Line K.val p)
  compat (x : ℋ (X 4)) : Ev (x ∈ d.floor ∩ p.image) →
    K.g.Dom (cone p x - d.A x) K.val⁻¹

variable {d : ℋ Desk} {p : ℋ Packet} {x : ℋ (X 4)}

theorem Ticket.scale (h : Ticket K d p) : Overhead K d.H :=
  ⟨h.valid.mono (·.overhead), h.overhead⟩

theorem Ticket.back (h : Ticket K d p) (hx : Ev (x ∈ d.D)) :
    Backdrop K d.H d.b d.g d.r d.s x where
  toOverhead := h.scale
  refJets := by evt [h.valid, hx] with h hx; exact (h.ref x hx).1
  refSafe := by evt [h.valid, hx] with h hx; exact (h.ref x hx).2
  small := by evt [h.valid, hx] with h hx; exact h.small x hx
  safe := by evt [h.valid, hx] with h hx; exact h.safe x hx

section
variable {H : ℋ ℝ} {b g : ℋ TenF} {r s : ℋ Frozen} {D : ℋ (Set (X 4))}

theorem of_models (h : Overhead K H) (hp : Ev (p.Models K.val H b g s D)) :
    Optics K H p b :=
  ⟨h, hp.mono (·.optical), hp.mono (·.slow), hp.mono (·.phase)⟩

theorem flash_models (h : Backdrop K H b g r s x)
    (hp : Ev (p.Models K.val H b g s D)) (hx : Ev (x ∈ D ∩ p.image)) :
    Flash K H b g r s p x where
  toBackdrop := h
  optics := of_models h.toOverhead hp
  here := hx.mono (·.2)
  wave := by evt [hp, hx] with hp hx; exact hp.small x hx _
  eik := by evt [hp, hx] with hp hx; exact hp.eik x hx
  agree := by evt [hp, hx] with hp hx; exact hp.exact x hx
  resid := by evt [hp, hx] with hp hx; exact hp.resid x hx
end

theorem Ticket.optics (h : Ticket K d p) : Optics K d.H p d.b :=
  of_models h.scale (h.line.mono (·.models))

theorem Ticket.flash (h : Ticket K d p) (hx : Ev (x ∈ d.D ∩ p.image)) :
    Flash K d.H d.b d.g d.r d.s p x :=
  flash_models (h.back (hx.mono (·.1))) (h.line.mono (·.models)) hx

/-- From a Dom estimate based on `size`, get a hard bound based on `gain`. -/
theorem saved {E : Type} [NormedAddCommGroup E] {r : ℋ ℝ} {u : ℋ E}
    (hr : Ev (0 ≤ r)) (h : K.g.Dom u (size K.val * r)) :
    Ev (‖u‖ ≤ gain K.val * r) := by
  have hg : Ev (0 ≤ gain K.val) := Ev.all (gain_pos K.pos).le
  dominance only [sizeMag K, gainMag K, h, hr, hg]

theorem fee_dom {s : ℋ Scene} {m : ℋ TenF} {r : ℋ ℝ} (h : K.g.Dom (s.fee K.val m x) r) :
    Charged K (s.A x) m x r ∧ K.g.Dom (s.v x) r ∧ K.g.Dom (m x - s.v x) (K.val⁻¹*r) := by
  unfold Scene.fee charge at h
  have hm : Charged K (s.A x) m x r := by
    apply Charged.of_total
    unfold charge
    dominance only [h]
  have hh : K.g.Dom (m x - s.v x) (K.val⁻¹*r) := by dominance only [h]
  exact ⟨hm, by simpa using hm.val.sub (hh.trans (by dominance)), hh⟩

/-- Combining the ambient wave estimates. -/
private theorem scene_budget {s : ℋ Scene} {w : ℋ Weight} (h : Ev (s.Input K.val))
    (h₁ : Budget K w (s.hall K.val) (first s.v) 1)
    (h₂ : Budget K w (s.hall K.val) (fun x => principal (s.A x) s.v x) 1) :
    Budget K w (s.hall K.val) s.cost 1 :=
  ((h₁.test (h.mono fun h => h.wave.continuousOn)
      (fun _ _ => (first_dom (by dominance)).1)).norm.add
    (h₁.test (h.mono fun h => grad_cts (h.wave.lower (by decide)))
      (fun _ _ => (first_dom (by dominance)).2)).norm).add h₂.norm

private theorem budget_of_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)}
    (hH : K.g.Dom d.H 1)
    (hf : Ev (ContinuousOn f (d.hall K.val)))
    (h : Ev (d.w.N (d.hall K.val) f ≤ d.H)) :
    Budget K d.w (d.hall K.val) f 1 := by
  refine ⟨by evt []; exact room_compact .., hf, (dom_abs_le ?_).trans hH⟩
  evt [h]
  rwa [abs_of_nonneg (Weight.nonneg ..)]

theorem scene_good (he : Ev (d.Entry K.val)) (hH : K.g.Dom d.H 1)
    (ha : ∀ x : ℋ (X 4), Ev (x ∈ d.hall K.val) → K.g.Sym 1 d.A x 1 1) :
    Scene.Good K d.w d.toScene := by
  have h := he.mono (·.input)
  refine ⟨h, (dom_abs_le ?_).trans hH, ?_, scene_budget h
    (budget_of_le hH (he.mono (·.first_cts)) (he.mono (·.trial)))
    (budget_of_le hH (h.mono (fun h => principal_cts h.reg.continuousOn h.wave))
      (he.mono (·.main)))⟩
  · evt [he]
    refine abs_le.mpr ⟨le_trans (neg_le_neg ?_) he.rate.1, he.rate.2⟩
    exact (inv_le_one_of_one_le₀ he.overhead).trans he.overhead
  · intro x hx
    exact ⟨(ha x hx).val, (grad_sym (n := 0) (ha x hx).drift).val⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
