module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid.GapArc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Interpolating neighboring station grids by a controlled analytic arc
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid

set_option autoImplicit false

open ZoomCalc

variable [Request] [Design] [Block] [Loom]
variable {g h : Grid} {k r s : ℝ}

public theorem Reg.u_eq_zero_iff (hg : g.Reg k) (hh : h.Reg k)
    (hr : k < r) (hu : Price r (g.u - h.u)) (i : Site) :
    g.u i = 0 ↔ h.u i = 0 := by
  have := hu.apply i
  rw [Pi.sub_apply] at this
  constructor <;> intro e <;> zprice [this, hg.lower i, hh.lower i, e, hr]

private lemma gap (hq : Price r (h.q - g.q)) (i j : Site) :
    Price r ((h.q i - h.q j) - (g.q i - g.q j)) := by
  rw [sub_sub_sub_comm]
  exact (hq.apply i).sub (hq.apply j)

public theorem Reg.transport (hg : g.Reg k) (hk : 10 * Jj ≤ k) (hr : k < r)
    (hq : Price r (h.q - g.q)) (hu : Price r (h.u - g.u))
    (lq : Lifts h.q) (lu : Lifts h.u)
    (z : ∀ i, g.u i = 0 → h.u i = 0) :
    h.Reg k where
  lifts_q := lq
  lifts_u := lu
  q_price := by rw [← sub_add_cancel h.q g.q]; exact (hq.mono (by zprice [hr, hk])).add hg.q_price
  small := by rw [← sub_add_cancel h.u g.u]; exact (hu.mono (by zprice [hr, hk])).add hg.small
  nonneg i := by
    by_cases hi : g.u i = 0
    · rw [z i hi]
    · zprice +sign [hr, hg.nonneg i, hi, hg.lower i, show Price r (h.u i - g.u i) from hu.apply i]
  lower i := by
    by_cases hi : g.u i = 0
    · rw [z i hi]
      simp
    · zprice [hr, hi, hg.lower i, show Price r (h.u i - g.u i) from hu.apply i]
  apart {i j} hi hj hij := by
    obtain ⟨a, b⟩ := hg.apart (mt (z i) hi) (mt (z j) hj) hij
    zprice [a, b, hr, hk, (gap hq i j).sin_sub]

public theorem gapArc_of_near {G : K → Grid} (ha : Arc G)
    (h : ∀ t ∈ delta, (G t).Reg k) (hk : 10 * Jj ≤ k) (hs : 2 * k ≤ s)
    (hq : ∀ t ∈ delta, Price s ((G t).q - (G 0).q))
    (hu : ∀ t ∈ delta, Price s ((G t).u - (G 0).u)) : GapArc G := by
  have h0 := h 0 zero_mem_delta
  refine ⟨ha, fun ht => (h _ ht).u_eq_zero_iff h0 (by zprice [hk, hs]) (hu _ ht), ?_, ?_⟩
  · intro t ht i
    have := (hu _ ht).apply i
    rw [Pi.sub_apply] at this
    zprice [this, hk, hs, h0.lower i]
  · intro t ht i j hi hj
    by_cases e : i = j
    · subst i
      simp
    zprice [hk, hs, (h0.apart hi hj e).2, gap (hq _ ht) i j]

public theorem Reg.exists_gapArc (hg : g.Reg k) (hh : h.Reg k)
    (hk : 10 * Jj ≤ k) (hs : 2 * k ≤ s) (hr : s < r)
    (hq : Price r (g.q - h.q)) (hu : Price r (g.u - h.u)) :
    ∃ G : K → Grid, G 0 = g ∧ G (mon (r-s)) = h ∧ GapArc G ∧
      ∀ t ∈ delta, (G t).Reg k ∧ Price s ((G t).q - g.q) ∧ Price s ((G t).u - g.u) ∧
        ∀ i, g.q i = h.q i → (G t).q i = g.q i := by
  let a := fun t => t * (mon (r-s))⁻¹
  let G := fun t => Grid.mk (g.q + a t • (h.q - g.q)) (g.u + a t • (h.u - g.u))
  have ha : Arc a := Arc.id.mul (.const _)
  have A (t) (ht : t ∈ delta) : Price (s-r) (a t) := by
    unfold a
    zprice [mem_delta.mp ht]
  have Q (t) (ht : t ∈ delta) : Price s ((G t).q - g.q) := by
    simpa [G] using (A _ ht).smul hq.sub_symm
  have U (t) (ht : t ∈ delta) : Price s ((G t).u - g.u) := by
    simpa [G] using (A _ ht).smul hu.sub_symm
  have hks : k < s := by zprice [hk, hs]
  have H (t) (ht : t ∈ delta) : (G t).Reg k := by
    refine hg.transport hk hks (Q _ ht) (U _ ht)
      (hg.lifts_q.add (LiftsOn.smul (.const (a t)) (hh.lifts_q.sub hg.lifts_q)))
      (hg.lifts_u.add (LiftsOn.smul (.const (a t)) (hh.lifts_u.sub hg.lifts_u))) ?_
    intro i hi
    simp [G, hi, (hg.u_eq_zero_iff hh (hks.trans hr) hu i).mp hi]
  have e : G 0 = g := by simp [G, a]
  refine ⟨G, e, by simp [G, a, (mon_pos _).ne'], ?_,
    fun t ht => ⟨H t ht, Q t ht, U t ht, fun i hi => by simp [G, hi]⟩⟩
  refine gapArc_of_near ?_ H hk hs (by rwa [e]) (by rwa [e])
  exact ⟨fun _ => Arc.add (.const _) (ha.smul (.const _)),
    fun _ => Arc.add (.const _) (ha.smul (.const _))⟩

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Grid
