module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert.Parade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Hypothesis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Level

/-!
# Adding nearby poles
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
open BSD.Common Set Filter
open scoped Topology

open Complex Metric

private theorem gap (T : Target) : ∃ b : ℝ, 0 < b ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ < b → z ∉ T.poles := by
  let s := (closedBall (0:ℂ) 1 ∩ T.poles) \ {0}
  have h : IsClosed s := ((T.spectrum.finite 1).sdiff).isClosed
  obtain ⟨b,hb,he⟩ := Metric.isOpen_iff.mp h.isOpen_compl 0 (by simp [s])
  refine ⟨_,lt_min hb one_pos,fun z hz hn hp => ?_⟩
  rw [lt_min_iff] at hn
  exact he (mem_ball_zero_iff.mpr hn.1) ⟨⟨mem_closedBall_zero_iff.mpr hn.2.le,hp⟩,hz⟩

variable [EC.HalfPlane]

private theorem read_m (E : EC ℚ) (t : ℝ) :
    (read E).m (I*t) = E.page.m t := by
  have hm := (read E).marks
  rw [read_A] at hm
  obtain ⟨k,e,h⟩ := BSD.Sonar.order_line E.spec_isAV (BSD.Sonar.completion_page E)
    hm (show (I*t).re = 0 by simp)
  rw [(E.page_G_entire _).meromorphicOrderAt_eq,E.page_multiplicity,
    ENat.map_natCast, WithTop.coe_inj] at e
  rw [h, ← e, Int.cast_natCast]

private theorem read_m_nonneg (E : EC ℚ) (z : ℂ) (hz : z.re = 0) :
    0 ≤ (read E).m z := by
  rw [show z = I * z.im by apply Complex.ext <;> simp [hz], read_m]
  positivity

omit [EC.HalfPlane] in
private theorem pole_iff (T : Target) (z : ℂ) : z ∈ T.poles ↔ T.m z ≠ 0 := by
  rw [Target.poles, T.spectrum.support]
  rfl

theorem Parades.poleAmbiguity (h : Parades) : PoleAmbiguity := by
  intro T B n ε hε
  obtain ⟨b,hb,hT⟩ := gap T
  obtain ⟨E,F,H,hF⟩ := h.silent B 0 (by decide)
  induction n with
  | zero =>
    exact ⟨T,fun _ _ => rfl,rfl,rfl, Fin.elim0, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨U,p,r,d,z,inj,hz⟩ := ih
    obtain ⟨c,hc,hU⟩ := gap U
    obtain ⟨N,hN⟩ := EC.first_small _ (lt_min (lt_min hε hb) hc)
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := (infinite_range_of_injective H.conductors).exists_gt N
    let t := (F i).page.first
    have ht : 0 < t := (F i).page_first_pos
    let w := I * t
    have im : 0 < w.im := by simpa [w] using ht
    have ne : w ≠ 0 := fun e => im.ne' (by rw [e]; rfl)
    have hw : ‖w‖ < min (min ε b) c := by
      rw [norm_mul, norm_I, norm_real, Real.norm_of_nonneg ht.le, one_mul]
      exact hN _ hi.le
    rw [lt_min_iff,lt_min_iff] at hw
    have avoids := hU w ne hw.2
    obtain ⟨V,hP,hg,hr,hm,-⟩ := combine U (read (F i))
    rw [r, H.rank, Nat.add_zero] at hr
    rw [d, read_g] at hg
    refine ⟨V, ?_, hr, hg, Fin.cons w z, Fin.cons_injective_iff.mpr ⟨?_,inj⟩, ?_⟩
    · intro q hq; rw [p q hq,hP,Pi.mul_apply,hF i q hq,mul_one]
    · rintro ⟨j,e⟩
      exact avoids (e ▸ (hz j).2.2.2.2.1)
    · intro j
      rw [pole_iff V, hm, Pi.add_apply]
      cases j using Fin.cases with
      | zero =>
        rw [pole_iff, not_not] at avoids
        rw [Fin.cons_zero, avoids, zero_add, read_m]
        have h0 : 0 < ((F i).page.m t : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (F i).page_first.1.2)
        exact ⟨hw.1.1, by simp [w], im,hT w ne hw.1.2,h0.ne',h0⟩
      | succ j =>
        rw [Fin.cons_succ]
        obtain ⟨a,b,c,d,-,e⟩ := hz j
        have hpos := add_pos_of_pos_of_nonneg e (read_m_nonneg (F i) _ b)
        exact ⟨a,b,c,d,hpos.ne',hpos⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.NoCert
