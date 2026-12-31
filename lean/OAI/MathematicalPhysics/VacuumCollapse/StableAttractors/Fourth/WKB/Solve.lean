module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Pack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Transport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcTighten -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# WKB solves

Given normalized plane phases and exact wave coefficients
(`Pilot`), solve unconstrained amplitude equations with prescribed
displacement data. The leading transport has exact solution (`solve_T`).
The full conjugated operator is solved up to negligible (`solve_Q`).
Both preserve support within the tube over the labels.

For physical waves including a coupling, see `solve_twin`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB

open scoped Accelerate FastAdditive

set_option autoImplicit false

open scoped Price

open Wave Filter Topology

variable {ι : Type} [Fintype ι] {R K : Scale} {l : ℋ Lot} {σ c m : ℝ} {M : ℋ ℝ}

theorem Lot.Ret.germ {l : Lot} {a : X 4 → ι → ℂ} (ha : l.Ret a)
    (ho : IsOpen l.all) {x : X 4} (hx : x ∈ l.all) (ht : x 0 < l.s) :
    a =ᶠ[𝓝 x] 0 := /-impl-/ by
  filter_upwards [ho.eventually_mem hx,
    (continuous_apply (0 : Fin 4)).continuousAt.eventually (gt_mem_nhds ht)] with y hy hy'
  exact ha y hy hy'

theorem Good.null_congr (h : Good R K l σ) {u v : ℋ (X 4 → ι → ℂ)}
    (hu : (slab K l).Null u)
    (he : Ev (Set.EqOn u v l.all)) : (slab K l).Null v := /-impl-/ by
  refine hu.germ (fun x hx => ?_)
  change Ev (x ∈ l.all) at hx
  evt [hx, he, h.open_all] with hx he ho
  exact (ho.eventually_mem hx).mono fun _ hy => he hy

namespace Pilot
open scoped Sat.Tactic
variable {P : ℋ (LinearEq ι)} (h : Pilot R K l σ P)
include h

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {g : ℋ (X 3 → ι → F)} {f : ℋ (X 4 → ι → F)}

/-- Solve the leading amplitude equation exactly. -/
theorem solve_T (hg : Seed K l σ c g) (hf : Amp K l σ c f) :
    ∃ a : ℋ (X 4 → ι → F),
      Amp K l σ c a ∧ Ev (slice a l.s = g) ∧
      Ev (Set.EqOn (T P l.φ a) f l.all) := /-impl-/ by
  obtain ⟨a, ha, hg, he, _⟩ := h.rise hg hf
  exact ⟨a, ha, hg, he⟩

end

variable {g : ℋ (X 3 → ι → ℂ)} {f : ℋ (X 4 → ι → ℂ)}

/-- Solve the full amplitude equation modulo negligible. -/
theorem solve_Q (hm : K.Mag m M) (gap : 2*σ < m)
    (hg : Seed K l σ c g) (hf : Amp K l σ c f) :
    ∃ a : ℋ (X 4 → ι → ℂ),
      Amp K l σ c a ∧ Ev (slice a l.s = g) ∧
      (slab K l).Null (Q P l.φ M a - f) ∧
      Ev (g = 0 → l.Ret f → l.Ret a) := /-impl-/ by
  let C (e : ℝ) (a : ℋ (X 4 → ι → ℂ)) :=
    Amp K l σ c a ∧ Ev (slice a l.s = g) ∧
    Amp K l σ e (Q P l.φ M a - f) ∧
    Ev (g = 0 → l.Ret f → l.Ret a)
  suffices ∃ a, ∀ e, C e a by
    obtain ⟨a, ha⟩ := this
    exact ⟨a, (ha 0).1, (ha 0).2.1, Pack.null (fun e => (ha e).2.2.1), (ha 0).2.2.2⟩
  refine Sat.tighten C (b := c) (sub_pos.mpr gap) ?_ ?_ ?_ ?_
  · intro e
    have satA (k : ℝ) : Sat (fun a : ℋ (X 4 → ι → ℂ) => Amp K l σ k a) :=
      Pack.sat (fun _ => l.all) (fun _ => l.tube) id
    unfold C
    sati
  · exact fun h le => ⟨h.1, h.2.1, h.2.2.1.weaken le, h.2.2.2⟩
  · obtain ⟨a, ha, hg, he, hr⟩ := h.rise hg hf
    have hu := h.q_sub_t ha hm
    refine ⟨a, ha, hg, (hu.weaken ?_).congr h.open_all ?_, hr⟩
    · price
    · evt [he]
      intro x hx
      rw [Pi.sub_apply, Pi.sub_apply, he hx]
  · rintro e a hl ⟨ha, ga, ea, ra⟩
    -- Cancel the defect by solving leading transport.
    obtain ⟨b, hb, gb, eb, rb⟩ := h.rise Pack.zero ea.neg
    have hu := h.q_sub_t hb hm
    refine ⟨a+b, ha.add (hb.weaken hl), ?_, (hu.weaken ?_).congr h.open_all ?_, ?_⟩
    · evt [ga, gb]
      change slice a l.s + slice b l.s = _
      rw [ga, gb, add_zero]
    · price
    · evt [ha.smooth, hb.smooth, eb] with ha hb eb
      intro x hx
      rw [Pi.sub_apply, Pi.sub_apply, eb hx, Pi.neg_apply, Pi.sub_apply,
        Q_add _ _ _ (CAt.lower (ha x hx) le_top) (CAt.lower (hb x hx) le_top)]
      abel
    · evt [ra, rb, h.open_all] with ra rb ho
      intro hg hf
      have ra := ra hg hf
      have rz : l.Ret (-(Q P l.φ M a - f)) := by
        intro x hx ht
        rw [Pi.neg_apply, Pi.sub_apply, Q_vanish (ra.germ ho hx ht), hf x hx ht,
          sub_zero, neg_zero]
      intro x hx ht
      rw [Pi.add_apply, ra x hx ht, rb rfl rz x hx ht, add_zero]

/-- Correct a leading transport solution. -/
theorem correct (hm : K.Mag m M) (gap : 2*σ < m)
    {a : ℋ (X 4 → ι → ℂ)} (ha : Amp K l σ c a)
    (he : Ev (Set.EqOn (T P l.φ a) 0 l.all)) :
    ∃ b : ℋ (X 4 → ι → ℂ),
      Amp K l σ c b ∧ Ev (slice b l.s = slice a l.s) ∧
      Amp K l σ (c+2*σ-m) (b-a) ∧
      (slab K l).Null (Q P l.φ M b) := /-impl-/ by
  have hf := h.q_sub_t ha hm
  obtain ⟨b, hb, hg, hu, _⟩ := h.solve_Q hm gap Pack.zero hf.neg
  refine ⟨a+b, ha.add (hb.weaken (by price)), ?_, ?_, h.null_congr hu ?_⟩
  · evt [hg]
    change slice a l.s + slice b l.s = _
    rw [hg, add_zero]
  · simp only [add_sub_cancel_left]
    exact hb
  · evt [ha.smooth, hb.smooth, he] with ha hb he
    intro x hx
    rw [Q_add _ _ _ ((ha x hx).lower le_top) ((hb x hx).lower le_top),
      Pi.sub_apply, Pi.neg_apply, Pi.sub_apply, he hx, Pi.zero_apply]
    abel

/-- Physical wave solve, one copy. -/
theorem solve_single (hm : K.Mag m M) (gap : 2*σ < m)
    (hg : Seed K l σ c g) (hf : Amp K l σ (c+m) f) :
    ∃ a : ℋ (X 4 → ι → ℂ),
      Amp K l σ c a ∧ Ev (slice a l.s = g) ∧
      (slab K l).Null (Twin.single P (wave l.φ M a) - wave l.φ M f) ∧
      Ev (g = 0 → l.Ret f → l.Ret a) := /-impl-/ by
  have hp := h.nonneg
  have hσ : σ ≤ m := by price
  have hf' := (hf.const_smul (imag_mag hm).lo.inv).weaken (k := c) (by price)
  obtain ⟨a, ha, hg, he, hr⟩ := h.solve_Q hm gap hg hf'
  refine ⟨a, ha, hg, ?_, ?_⟩
  · refine h.emit hm hσ ((h.q_amp ha hm hσ).sub (hf'.weaken (by price))) he ?_
    evt [h.single_wave ha hm.lo.ne_zero, (imag_mag hm).lo.ne_zero] with hw hn
    intro x hx
    rw [Pi.sub_apply, hw _ hx, wave, Pi.sub_apply, smul_sub, Pi.smul_apply]
    simp only [mul_smul _ (Complex.I * _), smul_inv_smul₀ hn]
  · evt [hr]
    intro hg hf
    apply hr hg
    intro x hx ht
    rw [Pi.smul_apply, hf x hx ht, smul_zero]

end Pilot

theorem Good.expand_wave (h : Good R K l σ) {a : ℋ (X 4 → ι → ℂ)}
    (ha : Amp K l σ c a) (τ : ℋ ℝ) (P : ℋ (LinearEq ι)) (hm : Ev (M ≠ 0)) :
    Ev (∀ x ∈ l.all, op τ P (WKB.wave l.φ M a) x =
      (WKB.carrier l.φ M x * (Complex.I * M)) • expand τ P l.φ M a x) := /-impl-/ by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  by_cases ht : Ev (x ∈ l.tube)
  · evt [hm, h.valid (h.core_tube ht), (ha.tame x hx).smooth] with hm hv ha
    exact op_wave _ _ (hv.smooth.lower le_top) (ha.lower le_top) hm
  · evt [ha.localize x hx (Ev.not_iff.mpr ht)] with ha
    rw [op_vanish _ _ (wave_vanish ha), expand_vanish ha, smul_zero]

theorem Pack.twinJoin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d t : ℋ (Set (X 4))} {a b : ℋ (X 4 → ι → F)}
    (ha : Pack K d t σ c a) (hb : Pack K d t σ c b) :
    Pack K d t σ c (Twin.join a b) := /-impl-/ by
  refine ⟨fun x hx => (ha.tame x hx).twinJoin (hb.tame x hx), fun x hx ht => ?_⟩
  evt [ha.localize x hx ht, hb.localize x hx ht] with ha hb
  filter_upwards [ha, hb] with y ha hb
  exact Twin.pack_ext ha hb

section
variable {P : ℋ (Twin ι)} {k : ℝ}
  (h : Pilot R K l σ P.diag)
  (hoff : ∀ x : ℋ (X 4), Ev (x ∈ l.tube) → K.Tame x σ k P.off)
  (hm : K.Mag m M) (gap : 2*σ < m)
include h hoff hm gap

/-- Fill in a second copy to absorb the coupling. First copy not
required to solve the wave equation. -/
theorem solve_second
    {a f : ℋ (X 4 → ι → ℂ)} (ha : Amp K l σ c a)
    {g : ℋ (X 3 → ι → ℂ)} (hg : Seed K l σ (c+m+k) g)
    (hf : Amp K l σ (c+2*m+k) f) :
    ∃ b : ℋ (X 4 → ι → ℂ),
      Amp K l σ (c+m+k) b ∧ Ev (slice b l.s = g) ∧
      (slab K l).Null
        (Twin.row true (P.act (wave l.φ M (Twin.join a b))) - wave l.φ M f) ∧
      Ev (g = 0 → l.Ret a → l.Ret f → l.Ret b) := /-impl-/ by
  -- The off-diagonal term after conjugation is still at amplitude cap σ.
  have he := h.expand_zero hoff ha hm (by price only [gap, h.nonneg])
  have hf' := (hf.sub ((he.const_smul (imag_mag hm).bd).weaken (by price))).weaken
    (k := c+m+k+m) (by price)
  obtain ⟨b, hb, hg, hn, hr⟩ := h.solve_single hm gap hg hf'
  refine ⟨b, hb, hg, h.null_congr hn ?_, ?_⟩
  · evt [h.expand_wave ha 0 P.off hm.lo.ne_zero] with he
    intro x hx
    have he' := he x hx
    rw [op, zero_smul, zero_sub] at he'
    rw [Pi.sub_apply, wave, Pi.sub_apply, smul_sub, Pi.smul_apply,
      smul_smul, ← he', Pi.sub_apply, Twin.row_true_act, Pi.sub_apply]
    change Twin.single P.diag (wave l.φ M b) x -
      (wave l.φ M f x - - (P.off x).acc (wave l.φ M a) x) =
      Twin.single P.diag (wave l.φ M b) x -
        (P.off x).acc (wave l.φ M a) x - wave l.φ M f x
    abel
  · evt [hr, h.open_all] with hr ho
    intro hg ha hf
    apply hr hg
    intro x hx ht
    rw [Pi.sub_apply, Pi.smul_apply, expand_vanish (ha.germ ho hx ht), smul_zero,
      sub_zero, hf _ hx ht]

/-- Physical wave solve with two copies. -/
theorem solve_twin (hk : 0 ≤ k)
    {g : ℋ (X 3 → Twin.Idx ι → ℂ)} (hg : Seed K l σ c g)
    {f : ℋ (Twin.Field ι ℂ)} (hf : Amp K l σ (c+m) f) :
    ∃ a : ℋ (Twin.Field ι ℂ),
      Amp K l σ (c+m+k) a ∧ Ev (slice a l.s = g) ∧
      (slab K l).Null (P.act (wave l.φ M a) - wave l.φ M f) ∧
      Ev (g = 0 → l.Ret f → l.Ret a) := /-impl-/ by
  let L (w : Bool) : (Twin.Idx ι → ℂ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.pi fun i => .proj (w, i)
  have hm0 : 0 ≤ m := by price only [gap, h.nonneg]
  obtain ⟨a, ha, ga, na, ra⟩ :=
    h.solve_single hm gap (hg.clm (L false)) (hf.clm (L false))
  obtain ⟨b, hb, gb, nb, rb⟩ := solve_second h hoff hm gap ha
    ((hg.clm (L true)).weaken (by price)) ((hf.clm (L true)).weaken (by price))
  refine ⟨Twin.join a b, (ha.weaken (by price)).twinJoin hb, ?_, ?_, ?_⟩
  · evt [ga, gb]
    exact funext fun y => Twin.pack_ext (congrFun ga y) (congrFun gb y)
  · refine (na.twinJoin nb).congr (Ev.all ?_)
    intro
    exact funext fun _ => Twin.pack_ext rfl rfl
  · evt [ra, rb]
    intro hg hf
    have gz (w : Bool) : (fun y => L w (g y)) = 0 := by rw [hg]; rfl
    have rf (w : Bool) : l.Ret (fun y => L w (f y)) :=
      fun x hx ht => (congrArg _ (hf x hx ht)).trans (map_zero _)
    have ha := ra (gz false) (rf false)
    have hb := rb (gz true) ha (rf true)
    exact fun x hx ht => Twin.pack_ext (ha x hx ht) (hb x hx ht)

end

/-! ## Commuting a physical wave -/

/-- The commutator with a cutoff still demodulates to a low-cap amplitude.
Here we need only the rough expansion, overestimating even the diagonal
operator by two full carrier frequencies. -/
theorem tame_demodComm (h : Good R K l σ)
    {x : ℋ (X 4)} (hx : Seam.Core l.b x) (hm : K.Mag m M) (gap : σ ≤ m)
    {k : ℝ} (hk : 0 ≤ k)
    {P : ℋ (Twin ι)} (hp : K.Tame x σ k P)
    {χ : ℋ (X 4 → ℝ)} (hχ : K.Tame x σ 0 χ)
    {a : ℋ (Twin.Field ι ℂ)} (ha : K.Tame x σ c a) :
    K.Tame x σ (c + 2*m + k)
      (fun y => (carrier l.φ M y)⁻¹ • P.comm χ (wave l.φ M a) y) := /-impl-/ by
  have raw (τ : ℝ) {A : ℋ (LinearEq ι)} (hA : K.Tame x σ k A)
      {b : ℋ (X 4 → ι → ℂ)} (hb : K.Tame x σ c b) :
      K.Tame x σ (c + 2*m + k) (fun y => (carrier l.φ M y)⁻¹ • op τ A (wave l.φ M b) y) := by
    have he := h.tame_expand hx hA ((K.const_bd τ).mono hk) hb hm gap
    refine (((Scale.Tame.const (imag_mag hm).bd).smul he).mono (by price)).congr ?_
    evt [h.valid hx, hb.smooth, hm.lo.ne_zero] with v s p
    have f : CAt 2 l.φ x := v.smooth.lower le_top
    filter_upwards [f.eventually (by decide), (s.lower (l := 2) le_top).eventually (by decide)]
      with y f s
    rw [op_wave _ _ f s p, smul_smul, carrier, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

  have act {a : ℋ (Twin.Field ι ℂ)} (ha : K.Tame x σ c a) :
      K.Tame x σ (c + 2*m + k) (fun y => (carrier l.φ M y)⁻¹ • P.act (wave l.φ M a) y) := by
    have di i := raw 1 hp.diag (ha.row i)
    refine ((di false).twinJoin ((di true).add (raw 0 hp.off (ha.row false)))).congr ?_
    evt []
    filter_upwards with y
    unfold Twin.join
    simp only [op, zero_smul, one_smul, zero_sub, ← smul_add, ← sub_eq_add_neg]
    exact Twin.pack_ext rfl rfl

  refine ((act ((hχ.smul ha).mono (by price))).sub
    ((hχ.smul (act ha)).mono (by price))).congr ?_
  evt []
  have e : wave l.φ M (fun y => χ y • a y) = fun y => χ y • wave l.φ M a y :=
    funext fun _ => smul_comm _ _ _
  filter_upwards with y
  rw [e, smul_comm (χ y), Twin.comm, smul_sub]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB
