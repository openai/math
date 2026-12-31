module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Deck.MacroPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroWeather
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroBoxCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Coordinate estimates on macro decks

* Jacobian tame in each direction: via `Envelope.sym`, we get cap `coarse`
  for the act box; for host we have `soft`. Also for inverse Jacobian
  (as function on patch), by symbol control on inverse maps.
* Lipschitz estimates on act box, forward on deck domain and back on
  common covered ball; S-subpower costs.
  (For host cf. the versions for sections in `Fourth.Section.API`.)
* Closeness of actual and host coordinate maps, by integrating Jacobian difference.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

public section
noncomputable section
open scoped Dominance

section
namespace Opt.Fast
open Ep (K)
variable [Epoch] {d : ℋ Deck} (h : Fast d)
include h

/-- Waist scale is much smaller than the host cost width. -/
theorem waist :
    K.Bd (-0.8 * Ep.a) d.ℓ ∧ K.Lo (-0.98 * Ep.a) d.ℓ := by
  rcases Ev.or_iff.mp h.light with small | small <;>
    constructor <;> dominance only [small, Ep.a_pos]

/-- `coarse` covers both anisotropic cap and phase frequency times soft loss. -/
theorem coarse_bounds (R : Region) {r : ℋ ℝ} (t : Table K d (K.val ^ R.soft) r) :
    (∀ i, K.g.Dom (cap (K.val ^ R.soft) d.ℓ i) (K.val ^ coarse)) ∧
    K.g.Dom (K.val ^ R.soft * d.Ω) (K.val ^ coarse) := by
  constructor
  · intro i
    unfold cap
    by_cases hi : i.val < 2
    · simp only [ite_eq_left hi]
      dominance only [R.base_le, Ep.a_pos]
    · simp only [ite_eq_right hi]
      dominance only [R.base_le, Ep.a_pos, h.waist.2]
  · dominance only [R.base_le, Ep.a_pos, h.waist.2, t.phase]

end Opt.Fast
end

namespace Deck.Stage
open Ep (K)

variable [Epoch] {R : Region} {δ : ℋ ℝ} {S : Scale} {free : ℋ Bool}
  {d : ℋ Deck} (h : Deck.Stage R δ S free d)
include h
variable {x y : ℋ (X 4)}

open Gauge

theorem host_dom (hx : Ev (x ∈ d.dom)) : Ev (x ∈ d.host.dom) := by
  evt [h.valid, hx] with v hx
  rwa [v.same]

theorem jac_host (hx : Ev (x ∈ d.dom)) :
    K.Tame x R.soft 0 d.host.J := by
  constructor
  · evt [h.valid, h.host_dom hx] with v hx
    exact v.host.smooth_jac hx
  · simpa only [Real.rpow_zero] using h.bounds.jac.slow x hx

section Small
open scoped Price
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℋ (X 4 → E)}

/-- Difference estimate for fields rated `.d`. -/
theorem d_sym_sub (hf : Opt.Rated K d (K.val ^ R.soft) .d f g)
    (hx : Ev (x ∈ d.dom)) :
    K.g.Sym ⊤ (g-f) x (fun _ => K.val ^ coarse) (K.val ^ (-0.7 * Ep.a)) := by
  obtain ⟨c, p⟩ := h.coarse_bounds R h.toTable
  apply (hf.env.sym (h.valid.mono fun v => v.act.open_dom) hx _ c p).mono
  change K.g.Dom (_ * d.ℓ) _
  dominance only [h.waist.1, R.base_le, Ep.a_pos]

theorem d_sym (hf : Opt.Rated K d (K.val ^ R.soft) .d f g)
    (hx : Ev (x ∈ d.dom)) :
    K.g.Sym ⊤ g x (fun _ => K.val ^ coarse) (K.val ^ (0 : ℝ)) := by
  have hg := (h.d_sym_sub hf hx).kmono (by price only [Ep.a_pos] : -0.7 * Ep.a ≤ 0)
  have hh : K.Sym R.soft 0 f x := by
    simpa only [Scale.Sym, Real.rpow_zero] using hf.slow x hx
  have le : R.soft ≤ coarse := by price only [Ep.a_pos, R.base_le]
  simpa only [Pi.sub_apply, sub_add_cancel] using hg.add (hh.kcost le)

theorem d_low (hf : Opt.Rated K d (K.val ^ R.soft) .d f g)
    (hx : Ev (x ∈ d.dom)) (hs : S.Bd 0 (f x)) : S.Bd 0 (g x) := by
  have hdiff : K.Bd (-0.7 * Ep.a) (g x - f x) := (h.d_sym_sub hf hx).kval
  have he : S.Bd 0 (g x - f x) := by
    apply Scale.Bd.of_le
    simp only [Real.rpow_zero]
    dominance only [hdiff, Ep.a_pos]
  simpa only [sub_add_cancel] using he.add hs

end Small

theorem jac_low (hx : Ev (x ∈ d.dom)) :
    S.Bd 0 (d.act.J x) :=
  h.d_low h.bounds.jac hx (h.easy.jac x hx)

theorem inv_low (hx : Ev (x ∈ d.dom)) :
    S.Bd 0 (d.act.J x).inv :=
  h.d_low h.bounds.jac_inv hx (h.easy.inv x hx)

theorem jac_act (hx : Ev (x ∈ d.dom)) :
    K.Tame x coarse 0 d.act.J := by
  refine ⟨?_, h.d_sym h.bounds.jac hx⟩
  evt [h.valid, hx] with v hx
  exact v.act.smooth_jac hx

omit h [Epoch] in
private theorem rev {a : ℝ} {b : ℋ Box} (hb : Ev b.Valid) (hx : Ev (x ∈ b.patch))
    (tame : K.Tame (b.inv x) a 0 b.J) (low : K.Bd 0 (b.J (b.inv x)).inv) :
    K.Tame x a 0 (jac b.inv) := by
  have hy : K.Wander a (-a) b.y (b.inv x) := by
    apply tame.sym.kwander₀
    refine .of_ev ?_
    evt [hb, hx]
    exact hb.smooth_y _ (hb.land hx).1
  have hi : Ev (CAt ⊤ b.inv x) := by
    evt [hb, hx]
    exact hb.smooth_inv _ hx
  have hf : K.Wander a (-a) b.inv x := by
    refine hy.kinverse (.of_ev hi) ?_ low ?_
    · evt [hb, hx]
      exact Filter.eventually_of_mem (hb.open_patch.mem_nhds hx) fun _ hp => (hb.land hp).2
    · evt [hb, hx]
      exact hb.det_J _ (hb.land hx).1
  refine ⟨?_, hf.kjac.kmono (neg_add_cancel a).le⟩
  evt [hi]
  exact jac_reg (by simpa only [top_add] using hi)

private theorem act_mem (hx : Ev (x ∈ d.act.patch)) : Ev (d.act.inv x ∈ d.dom) := by
  evt [h.valid, hx] with v hx
  exact (v.act.land hx).1

theorem inv_act (hx : Ev (x ∈ d.act.patch)) :
    K.Tame x coarse 0 (jac d.act.inv) :=
  rev (h.valid.mono (·.act)) hx (h.jac_act (h.act_mem hx))
    (h.d_sym h.bounds.jac_inv (h.act_mem hx)).kval

theorem inv_host (hx : Ev (x ∈ d.host.patch)) :
    K.Tame x R.soft 0 (jac d.host.inv) := by
  have mem : Ev (d.host.inv x ∈ d.dom) := by
    evt [h.valid, hx] with v hx
    rw [← v.same]
    exact (v.host.land hx).1
  exact rev (h.valid.mono (·.host)) hx (h.jac_host mem)
    (Scale.Bd.zero_iff.mpr (h.bounds.jac_inv.slow _ mem).val)

theorem y_lip (hx : Ev (x ∈ d.dom)) (hy : Ev (y ∈ d.dom)) :
    S.g.Dom (d.act.y x - d.act.y y) ‖x - y‖ := by
  refine (segment_jac (s := 1) ?_).congr_right (.all (one_mul _))
  intro z hz
  have ht : Ev (z ∈ d.dom) := by
    evt [h.valid, hx, hy, hz] with v hx hy hz
    exact v.convex.segment_subset hy hx hz
  refine ⟨?_, Scale.Bd.zero_iff.mp (h.jac_low ht)⟩
  evt [h.valid, ht] with v ht
  exact (v.act.smooth_y z ht).diff le_top

theorem inv_lip (hx : Ev (x ∈ Metric.closedBall (d.host.y 0) S.val⁻¹))
    (hy : Ev (y ∈ Metric.closedBall (d.host.y 0) S.val⁻¹)) :
    S.g.Dom (d.act.inv x - d.act.inv y) ‖x - y‖ := by
  refine (segment_jac (s := 1) ?_).congr_right (.all (one_mul _))
  intro z hz
  have ht : Ev (z ∈ d.act.patch) := by
    evt [h.cover, hx, hy, hz] with hc hx hy hz
    exact (hc ((convex_closedBall _ _).segment_subset hy hx hz)).2
  constructor
  · evt [h.valid, ht] with v ht
    exact (v.act.smooth_inv z ht).diff le_top
  · apply (Scale.Bd.zero_iff.mp (h.inv_low (h.act_mem ht))).congr
    evt [h.valid, ht] with v ht
    exact (v.act.jac_inv ht).symm

private theorem differ (hx : Ev (x ∈ d.dom)) (hy : Ev (y ∈ d.dom)) :
    K.g.Dom ((d.act.y x - d.host.y x) - (d.act.y y - d.host.y y))
      (K.val ^ (-0.7 * Ep.a) * ‖x-y‖) := by
  apply segment_jac (f := fun z => d.act.y z - d.host.y z)
  intro z hz
  have ht : Ev (z ∈ d.dom) := by
    evt [h.valid, hx, hy, hz] with v hx hy hz
    exact v.convex.segment_subset hy hx hz
  have hf : Ev (DifferentiableAt ℝ d.act.y z ∧ DifferentiableAt ℝ d.host.y z) := by
    evt [h.valid, ht, h.host_dom ht] with v ht ht'
    exact ⟨(v.act.smooth_y _ ht).diff le_top, (v.host.smooth_y _ ht').diff le_top⟩
  refine ⟨hf.mono (fun hd => hd.1.sub hd.2), ?_⟩
  apply (h.d_sym_sub h.bounds.jac ht).val.congr
  evt [hf]
  ext i j
  rw [jac_apply, pd_sub j hf.1 hf.2]
  rfl

/-- Closeness even inside the shutter: use `differ` from an exterior anchor. -/
theorem diff (hx : Ev (x ∈ d.dom)) (hs : K.Bd 0 S.val) :
    K.Bd (-0.7 * Ep.a) (d.act.y x - d.host.y x) := by
  let y : ℋ (X 4) := fun _ => S.val⁻¹
  have hy : Ev (y ∈ d.dom) := by
    evt [h.room] with room
    apply room
    rw [Metric.mem_closedBall, dist_zero_right]
    have hp := (inv_pos.mpr S.pos).le
    exact (pi_norm_le_iff_of_nonneg hp).mpr fun _ => (Real.norm_of_nonneg hp).le
  have hw : Ev (d.w < |y 0|) := by
    change Ev (d.w < |S.val⁻¹|)
    have hp : Ev (0 < S.val) := Ev.all S.pos
    dominance only [h.width, hp, hs, toll_pos]
  have hh := h.differ hx hy
  have hh' : K.g.Dom (d.act.y x - d.host.y x) (K.val ^ (-0.7 * Ep.a) * ‖x-y‖) := by
    apply hh.congr
    evt [h.valid, hy, hw] with v hy hw
    rw [(v.off y hy hw).1, sub_self, sub_zero]
  dominance only [hh', h.radius x hx, h.radius y hy]

end Deck.Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
