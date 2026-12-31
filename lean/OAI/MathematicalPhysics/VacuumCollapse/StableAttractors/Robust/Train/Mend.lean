module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.MendDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Carriage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Tube correction theorem (surgery)

Apply the general parametrix theorem (`Proof.fix`). Here no shore,
and compatibility of principal symbols is an explicit input.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Wave Set MeasureTheory

-- begin internal

namespace Surgery
open scoped Dominance
open Proof

structure Bounds (k : ℝ) (d : Desk) (ps : Finset Packet) (q : X 4 → WP) : Prop
    extends d.ListOK k ps where
  wp : d.A = fun x => (q x).ell
  cost : ∀ x ∈ d.hall k, Jets 1 q x d.H
  close : ∀ p ∈ ps, ∀ x ∈ d.floor ∩ p.image, ‖p.opt x - q x‖ ≤ d.H / k

def Repairable (k H : ℝ) :=
  ∀ d ps q, d.H = H → Bounds k d ps q → d.Fixed k ps

theorem repairable {K : Scale} {H : ℋ ℝ} (h : Overhead K H) :
    Ev (Repairable K.val H) := by
  refine Ev.forall_iff.mpr fun d => Ev.forall_iff.mpr fun ps => Ev.forall_iff.mpr fun q =>
    Ev.imp_iff.mpr fun he => Ev.imp_iff.mpr fun hb => ?_
  have hH := h.dom.congr (he.mono (·.symm))
  have hq (x : ℋ (X 4)) (hx : Ev (x ∈ d.hall K.val)) :=
    jet_sym ((hb.and hx).mono fun h => h.1.cost x h.2) hH
  refine Proof.fix (hb.mono (·.toListOK)) hH ?_ ?_
  · intro x hx
    refine (twin_ell (hq x hx).twin).left.congr ?_
    evt [hb] with h; rw [h.wp]
  · intro p hp x hx
    have hcl := dom_norm_le (K := K)
      (((hb.and hp).and hx).mono fun h => h.1.1.close p h.1.2 x h.2)
    have hq := hq x (hx.mono fun hx => d.inclusion K.pos hx.1)
    refine ((twin_ell (compare_of_sub hq.val hcl (by dominance))).diff.trans
      (by dominance)).congr ?_
    evt [hb] with h; rw [h.wp]; rfl

theorem nwt_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (S) (f : X 4 → E) : nwt d S f = (Weight.mk d 0).N S f := by
  simp [nwt, Weight.N, Retarded.wn, Weight.val]

theorem finish {k H : ℝ} (hk : 100 ≤ k) (hH : 1 ≤ H) (hr : Repairable k H) :
    CanMend k H := by
  intro a t d D b g r s ps q v e h hd hv hl h₁ h₂ he ht ho
  let o : Desk := ⟨⟨a, t, 1, fun x => (q x).ell, v⟩, ⟨d, 0⟩, D, b, g, r, s, H, False, e⟩
  have kp : 0 < k := by linarith only [hk]
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hh : o.hall k ⊆ room a t 2 := by
    rintro x ⟨hx, hx'⟩
    have hr : 100 / k ≤ 1 := (div_le_one kp).mpr hk
    exact ⟨hx, (show Cyl.rad x ≤ 1 + 100/k from hx').trans (by linarith only [hr])⟩
  have hA : COn 1 o.A (room a t 2) :=
    fun x hx => ((WP.cAt_ell _).lower le_top).comp _ (h.ambient x hx).smooth
  rw [nwt_eq] at h₁ h₂
  have hc := room_compact a t 2
  have hb : Bounds k o ps q := by
    refine {
      kpos := kp
      overhead := hH
      rate := ⟨(neg_nonpos.mpr (inv_nonneg.mpr hp.le)).trans hd.1, hd.2⟩
      input := ⟨h.duration, ⟨le_rfl, by norm_num [o]⟩, fun x hx => hA x (hh hx),
        fun x hx => hv x (hh hx), ?_⟩
      shore := fun h => False.elim h
      compact := h.compact
      area := h.area
      ref := h.ref
      small := h.small
      well := ⟨h.reg, fun x hx => (h.safe x hx).temporal, h.settings.2⟩
      safe := h.safe
      residual := he
      line := fun p hp =>
        ⟨h.models p hp, fun h => False.elim h,
          fun _ => ⟨(h.times p hp).1, (h.times p hp).2, h.radius p hp⟩,
          ht p hp⟩
      disjoint := h.disjoint
      outside := ho
      wp := rfl
      cost := fun x hx => h.ambient x (hh hx)
      close := fun p hp x hx => h.opt p hp x ⟨hh (o.inclusion kp hx.1), hx.2⟩
      trial := (o.w.subdomain hc (first_continuousOn (hv.lower (by decide))) hh).trans h₁
      main := (o.w.subdomain hc (principal_cts hA.continuousOn hv) hh).trans ?_ }
    · obtain ⟨a', ha, he⟩ := hl
      exact ⟨a', ha, fun x hx => he x (hh hx)⟩
    · exact (o.w.congr hc (show EqOn _ (princWP q v) _ from
        fun x hx => (acc_principal _ (hv x hx)).symm)).le.trans h₂
  obtain ⟨y, hy, hl, hf, hc⟩ := hr _ _ _ rfl hb
  simp only [nwt_eq]
  refine ⟨y, hy.reg, ?_, hl, hf.trans (half_le_self kp.le), hc⟩
  obtain ⟨a', h₁, h₂⟩ := exists_between (lt_add_of_pos_right a (inv_pos.mpr kp))
  exact ⟨a', h₁, fun x hx h => (hy.early x (hb.area hx).1.2 (h.trans_lt h₂)).eq_of_nhds⟩

end Surgery

-- end internal

/-- Uniformity in the bounded geometry constants up to some power of k. -/
public theorem mend :
    ∃ δ > (0 : ℝ), ∃ k₀ : ℝ, ∀ k ≥ k₀, ∀ H ∈ Icc 2 (k ^ δ),
      CanMend k H := /-impl-/ by
  apply Proof.uniform
  intro K H h
  evt [K.large 100, h.one, Surgery.repairable h] with hk hH hr
  exact Surgery.finish hk hH hr

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train
