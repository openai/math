module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Transport.Feedback
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped ContDiff

namespace VorticityPreparation.LocalizedVorticity.Track

open Chamber (ViscousTheory)
open Transport
open scoped FastVector FastVorticity FastNormed

section

/-! ## Passive response to cuts

Treating velocity as given, we can compare the entire track to the
cut-free passive evolution by a telescoping sum. The sup cost is
bounded by gain times total sup jump size; the Hölder cost at most
polynomial (using total rough jump cost too). No dependence on number
or spacing of cuts.
-/

variable {L a b t E R : ℝ} {ν : ℝ → ℂ} {v : ℝ → VF}
variable {f g : VF} {J : Track}

/-- To estimate any visible point we can make it the output. -/
theorem Chopped.truncate (h : Chopped L ν v a b f g J E R) (ht : t ∈ Icc a b) :
    ∃ K, Chopped L ν v a t f (J t) K E R := by
  induction h with
  | segment _ adv _ err rough =>
    refine ⟨_, .segment ht.1 (adv.restrict le_rfl ht.2) (adv.slice ht) ?_ ?_⟩
    · rw [sub_self]
      exact SupLe.zero.mono err.nonneg
    · rw [sub_self]
      exact (JetBoundOn.sup_le (fun _ _ => JetBoundAt.zero) univ_nonempty).trans
        ((jetSupNorm_nonneg ..).trans rough)
  | @join _ c _ _ _ _ _ _ _ _ _ _ l r hl hr =>
    rcases lt_or_ge t c with h | h
    · obtain ⟨_, hs⟩ := hl ⟨ht.1, h.le⟩
      rw [splice, ite_eq_left h]
      exact ⟨_, hs.mono (le_add_of_nonneg_right r.nonneg.1) (le_add_of_nonneg_right r.nonneg.2)⟩
    · obtain ⟨_, hs⟩ := hr ⟨h, ht.2⟩
      rw [splice, ite_eq_right h.not_gt]
      exact ⟨_, l.join hs⟩
  | mono _ e r ih =>
    obtain ⟨_, hs⟩ := ih ht
    exact ⟨_, hs.mono e r⟩

structure Cost (K G : ℝ) (x y : VF) (E R : ℝ) : Prop where
  bound : SupLe (x - y) (G * E)
  holder : HolderJetOn 0 (9 / 10) 1 (x - y) univ (K ^ 20 * (G * E + R))

variable {K G : ℝ}

theorem Cost.trans {x y z : VF} {E' R' : ℝ}
    (h : Cost K G x y E R) (h' : Cost K G y z E' R') :
    Cost K G x z (E + E') (R + R') where
  bound := by rw [mul_add]; exact h.bound.trans h'.bound
  holder := by
    rw [mul_add G, add_add_add_comm, mul_add, ← sub_add_sub_cancel x y z]
    exact h.holder.add h'.holder

theorem Cost.mono {x y : VF} {E' R' : ℝ} (h : Cost K G x y E R)
    (hG : 0 ≤ G) (he : E ≤ E') (hr : R ≤ R') : Cost K G x y E' R' :=
  have hle := mul_le_mul_of_nonneg_left he hG
  ⟨h.bound.mono hle, h.holder.weaken (mul_le_mul_of_nonneg_left (add_le_add hle hr)
    ((by decide : Even 20).pow_nonneg _))⟩

variable [Chamber.ViscousTheory]

/-- For each piece, evaluate its input and output by transporting to
a common target time t (at or beyond the end of that piece). -/
theorem Chopped.cost {s V : ℝ} (hc : Course L ν v s t)
    (hg : Gain L ν v s t G)
    (hk : Flux.HolderLaw K)
    (hV : 1 ≤ V) (hv : V ≤ K) (hz : ∀ u, ‖(V : ℂ) ^ 2 * ν u - 1‖ ≤ 1 / 2)
    (hs : ∀ u ∈ Icc s t, SupLe (v u) K)
    (h : Chopped L ν v a b f g J E R) (ha : s ≤ a) (hb : b ≤ t) :
    Cost K G (move L ν v a f t) (move L ν v b g t) E R := by
  induction h with
  | join l r hl hr => exact (hl ha (r.le.trans hb)).trans (hr (ha.trans l.le) hb)
  | mono _ e r ih => exact (ih ha hb).mono (zero_le_one.trans hg.one_le) e r
  | @segment a b g J E R le adv out err rough =>
    let A := move L ν v a (J a)
    let B := move L ν v b g
    have ca := hc.mono ha (le.trans hb) le_rfl
    have cb := hc.mono (ha.trans le) hb le_rfl
    have input := ca.ride (adv.slice ⟨le_rfl, le⟩)
    -- Therefore B − A is the transport of just the jump:
    have agree : J b = A b :=
      have r : Ride L ν v a b (J a) J := ⟨adv, hc.mono ha le hb, rfl⟩
      r.eq_move ⟨le, le_rfl⟩
    have diff : Ride L ν v b t (g - J b) (B - A) :=
      agree ▸ (cb.ride out).sub (input.mono le hb le_rfl)
    have bound {u} (hu : u ∈ Icc b t) := diff.bound (hg.restrict (ha.trans le) le_rfl) err hu
    have holder := (hk hc.pos hV hv hc.visc.cont hz hb cb.reg
      (fun _ hu => hs _ ⟨(ha.trans le).trans hu.1, hu.2⟩)
      diff.toAdvects (fun _ => bound)).early
    rw [diff.start] at holder
    constructor
    · rw [← neg_sub]; exact (bound cb.right).neg
    · rw [← neg_sub]; exact holder.neg.weaken (mul_le_mul_of_nonneg_left
        (add_le_add_right rough _) ((by decide : Even 20).pow_nonneg _))

end

/-! ## Family of tracks and large parameter -/

structure Large (K : ℝ) : Prop where
  floor : 16 ≤ K
  shell : shellC 3 * newtonC ≤ K
  singular : singularC 3 newtonC ≤ K
  holder : Flux.HolderLaw (K ^ 4)

theorem large [KernelTheory] [Chamber.ExistCore] : ∀ᶠ K in atTop, Large K := by
  filter_upwards [eventually_ge_atTop _, eventually_ge_atTop _, eventually_ge_atTop _,
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually Flux.eventually_holder]
  exact fun _ a b c d => ⟨a, b, c, d⟩

variable (D : ℕ) (K : ℝ) (r : Room) (S : MotionSchedule) (e : Env) (p : Budget) (J : Env → Track)
  (f : VF) (g : Env → VF)

structure Setup : Prop extends UncutSize D K r S e p, UncutData K r S e p J f g where
  exponent : 101 ≤ D
  big : Large K

namespace Setup

variable {D K r S e p J f g} (c : Setup D K r S e p J f g) {d : Env} {t : ℝ}

local notation:max "v " d:max => r.velocity S d (J d)

include c

theorem one : 1 ≤ K := c.V_ge.trans c.V_le
theorem pos : 0 < K := zero_lt_one.trans_le c.one
theorem inv : 0 ≤ K⁻¹ := inv_nonneg.mpr c.pos.le

theorem center : e.Nudge r S.I K⁻¹ e := c.regular.self c.inv
theorem datum : WellField r.L f := (c.good _ c.center).chopped.start
theorem amp : p.amp ≤ K := c.budget.1
theorem gain : p.gain ≤ K := c.budget.2.2.1

theorem near : Chamber.Near e.ν univ (r.V ^ 2)⁻¹ (1 / 2) :=
  near_of_ζ c.regular.ν c.visc (zero_lt_one.trans_le c.V_ge) le_rfl

variable [KernelTheory]

theorem course (hd : e.Nudge r S.I K⁻¹ d) : Course r.L d.ν (v d) S.a S.b :=
  have h := c.good _ hd
  ⟨c.L_pos, h.le, hd.ν ▸ c.near.visc,
    (S.drift_regular c.L_pos c.motionSchedule_reg hd.regular).induced (h.reg c.L_pos) c.L_pos⟩

theorem speed (hd : e.Nudge r S.I K⁻¹ d) (ht : t ∈ S.I) : SupLe (v d t) (K ^ 4) := by
  have hH : SupLe (fun x => ofRealVec ℂ (S.H t x)) K :=
    fun x => (norm_ofRealVec _).trans_le (c.H_le t ht x)
  have hw := (hd.speed t ht).add (c.w_le t ht)
  rw [Pi.sub_apply, sub_add_cancel] at hw
  have hJ := ((c.good _ hd).bound t ht).mono c.amp
  refine ((hH.add hw).add (hJ.bs_chamber c.L_pos)).mono ?_
  pay [c.big.floor, c.big.shell, c.L_pos, c.L_le]

/-! ## Correction is tiny -/

variable [Chamber.ViscousTheory]

/-- Full-interval start, any prefix. The charge for all the cuts
is tiny in sup norm, also affordable in Hölder. -/
theorem tiny (hd : e.Nudge r S.I K⁻¹ d) (ht : t ∈ S.I)
    {x : VF} (hx : ∃ P, Chopped r.L d.ν (v d) S.a t f x P p.err p.rough) :
    let z := move r.L d.ν (v d) S.a f t - x
    SupLe z (K ^ 100)⁻¹ ∧ HolderJetOn 0 (9 / 10) 1 z univ (K ^ 1000 * (K ^ 100)⁻¹) := by
  have cert := c.good _ hd
  obtain ⟨_, h⟩ := hx
  have cost := h.cost ((c.course hd).mono le_rfl ht.1 ht.2)
    (cert.gain.restrict le_rfl ht.2) c.big.holder
    c.V_ge (c.V_le.trans (le_self_pow₀ c.one (by decide))) (hd.ν ▸ c.visc)
    (fun _ hu => c.speed hd ⟨hu.1, hu.2.trans ht.2⟩) le_rfl le_rfl
  rw [show move r.L d.ν (v d) t x t = x from vorts_initial] at cost
  have he : p.err ≤ (K ^ 101)⁻¹ := c.budget.2.2.2.trans
    (inv_anti₀ (pow_pos c.pos _) (pow_le_pow_right₀ c.one c.exponent))
  have hr : p.rough ≤ K := c.budget.2.1
  have hb : p.gain * p.err ≤ (K ^ 100)⁻¹ := by pay [cert.gain.one_le, c.gain, he]
  exact ⟨cost.bound.mono hb, cost.holder.weaken (by pay [hb, hr, c.big.floor])⟩

theorem feedback : Feedback r S e ∅ K⁻¹ K⁻¹ J f p.gain (K ^ 20)⁻¹ where
  pos := c.L_pos
  le := (c.good _ c.center).le
  score := c.motionSchedule_reg
  base := c.regular
  visc := ⟨_, _, c.near⟩
  speed := c.inv
  grad := c.inv
  datum := c.datum
  reg hd := (c.good _ hd).reg c.L_pos
  bound := ⟨_, fun _ hd => (c.good _ hd).bound⟩
  gain hd := (c.good _ hd).gain
  hol hm := c.hol _ (fun _ hz => hm hz)
  tiny := inv_pos.mpr (pow_pos c.pos _)
  small := by pay [c.big.floor]
  charge {d} hd := by
    let b t := biotSavart r.L (move r.L d.ν (v d) S.a f t - J d t)
    have hb {t} (ht : t ∈ S.I) := c.tiny hd ht ((c.good _ hd).chopped.truncate ht)
    have grad {s t} (ht : t ∈ S.I) (hst : s < t) (x) :
        ‖fderiv ℝ (b t) x‖ ≤ ((K ^ 20)⁻¹ * K⁻¹) * linger (t - s) := by
      refine (gradient_discount c.one c.big.singular c.one c.L_pos c.L_le
        (fun y _ => (hb ht).1 y) (hb ht).2).trans ?_
      pay [c.big.floor, Real.log_nonneg c.one, Real.log_le_self c.pos.le,
        linger_one_le (sub_pos.mpr hst)]
    refine ⟨fun _ ht => ((hb ht).1.bs_chamber c.L_pos).mono ?_,
      fun _ ht => grad ht, fun _ ht hst x _ => grad ht hst x⟩
    pay [c.big.floor, c.big.shell, c.L_pos, c.L_le]

/-! ## Remove cuts -/

theorem conclude : Uncut K r S e p.gain (J e) f (g e) := by
  have cert := c.good _ c.center
  obtain ⟨hw, gain⟩ := c.feedback.arrive
  -- Compare on f. This gives the active solution itself versus
  -- the track (or output) plus the passive correction.
  have close {t} (ht : t ∈ S.I) {x}
      (hx : ∃ P, Chopped r.L e.ν (v e) S.a t f x P p.err p.rough) :
      SupLe (run r S e f t - x) (K ^ 10)⁻¹ := by
    rw [hw.eq_move ht]
    have h₁ := c.feedback.compare c.datum (cert.start_le.mono c.amp) ht
    have h₂ := (c.tiny c.center ht hx).1
    exact (h₁.trans h₂).mono (by pay [c.big.floor, c.gain])
  exact {
    plays := hw.toAdvects
    gain := gain
    near := fun _ ht => close ht (cert.chopped.truncate ht)
    exit := close hw.course.right ⟨_, cert.chopped⟩
    probe_near := by
      intro u A hu hb
      have r := (c.course c.center).ride hu
      exact ⟨_, r.toAdvects, r.start,
        fun _ ht => (c.feedback.compare hu hb ht).mono
          (by pay [c.big.floor, c.gain, hb.nonneg])⟩
  }

end Setup

public theorem uncutAPI [KernelTheory] [Chamber.ViscousTheory] :
    UncutAPI where
  uncut := by
    obtain ⟨x, hx⟩ := eventually_atTop.1 large
    obtain ⟨D, hD⟩ := exists_nat_gt (max x 101)
    obtain ⟨hxD, hD'⟩ := max_le_iff.mp hD.le
    refine ⟨D, ?_⟩
    intro K r S e p J f g h data
    exact Setup.conclude ⟨h, data, by exact_mod_cast hD', hx _ (hxD.trans h.large)⟩

end VorticityPreparation.LocalizedVorticity.Track

end

end OAI.MathematicalPhysics.NavierStokes
