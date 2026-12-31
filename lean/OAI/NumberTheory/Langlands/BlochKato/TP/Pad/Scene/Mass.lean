module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scene.Lift
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PoolLength
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Kit.Tail
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy

/-!
# Mass and compactness; rigidity on positives
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]

namespace Scene
variable {A : Chart P} {w : Widths} {l : Script P} (S : Scene A w l)
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {I : Band} {s d : Cost P}

theorem compact_lift {ε : ℝ} : S.E.Compact (S.lift I s d ε : Set S.R) :=
  S.compact (fun i => (S.X i).pool_stable S.K)

theorem compact_ribbon : S.E.Compact (S.B.ribbon I s d : Set S.R) := by
  have : S.B.ribbon I s d = ⨅ (ε : ℝ) (_ : 0 < ε), S.lift I s d ε := by
    ext
    simp only [mem_ribbon, AddSubgroup.mem_iInf]
  rw [this]
  exact S.stone.compact_iInf_add fun _ => S.stone.compact_iInf_add fun _ => S.compact_lift

theorem tendsto_lift (hi : I.Pos) (s d : Cost P) (ε : ℝ) :
    Tendsto (fun i => ENNReal.ofReal (I.integral (S.K.rate (S.n i) s d ε))) S.u
      (𝓝 (S.E.size (S.lift I s d ε))) := by
  unfold lift
  exact (S.size_tendsto (fun i => (S.X i).pool_stable S.K)).congr
    (fun i => (S.X i).pool_mass S.K hi)

theorem lift_size (hi : I.Pos) (s d : Cost P) :
    S.E.size (S.lift I s d 0) = ENNReal.ofReal (I.integral (A.density w s d)) := by
  apply tendsto_nhds_unique (S.tendsto_lift hi s d 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.tends.eventually (eventually_supported s),
    S.tends.eventually (eventually_supported d)] with i hs hd
  rw [S.K.integral_zero hs hd hi]

theorem ribbon_size (hi : I.Pos) (s d : Cost P) :
    S.E.size (S.B.ribbon I s d) = ENNReal.ofReal (I.integral (A.density w s d)) := by
  apply le_antisymm
  · refine ge_of_tendsto (ENNReal.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi (I.integral (A.density w s d)))) ?_
    refine eventually_nhdsWithin_of_forall fun a ha => ?_
    obtain ⟨ε, hε, h⟩ := S.K.integral_pad_upper hi ha
    exact (S.E.size_mono (S.ribbon_le_lift hε)).trans
      (le_of_tendsto (S.tendsto_lift hi s d ε)
        ((S.tends.eventually h).mono fun _ => ENNReal.ofReal_le_ofReal))
  · rw [← S.lift_size hi]
    exact S.E.size_mono S.lift_zero_le

theorem mass (hi : I.Pos) (s d : Cost P) :
    S.E.dime (S.B.ribbon I s d) = I.integral (A.density w s d) := by
  rw [Point.dime, S.ribbon_size hi, ENNReal.toReal_ofReal]
  obtain ⟨m, hs, hd⟩ := ((eventually_supported s).and (eventually_supported d)).exists
  rw [← S.K.integral_zero hs hd hi]
  exact Band.integral_nonneg fun _ hr => S.K.rate_nonneg _ _ _ (hi.pos hr)

theorem tidy (hi : I.Pos) : S.E.Tidy (S.B.ribbon I s d) :=
  ⟨S.stone, S.compact_ribbon, by rw [S.ribbon_size hi]; exact ENNReal.ofReal_ne_top⟩

theorem ribbon_positive (hi : I.Pos) :
    S.B.ribbon I s d = S.lift I s d 0 :=
  (((S.tidy hi).of_le S.lift_zero_le S.compact_lift).eq_of_le (S.tidy hi)
    S.lift_zero_le (by rw [Point.dime, Point.dime, S.ribbon_size hi, S.lift_size hi])).symm

theorem wire : S.B.wire I d = S.B.ribbon I 0 d := by
  unfold Budget.ribbon Layer.ribbon
  simp only [smul_zero, zero_add, Layer.family_const]
  rfl

instance : S.B.FiniteLength S.E where
  stone := S.stone
  wire_compact I d := by rw [S.wire]; exact S.compact_ribbon
  wire_finite hi d := by rw [S.wire]; exact (S.tidy hi).finite

theorem negative {i : Axis} (h : ∀ r ∈ I.range, A.breadth w s d i r < 0) :
    S.B.ribbon I s d = ⊥ := by
  obtain ⟨ε, hε, hw⟩ := S.K.exists_negative h
  apply le_bot_iff.mp
  intro x hx
  apply AddSubgroup.mem_bot.mpr
  apply S.eq
  filter_upwards [S.mem_lift.mp (S.ribbon_le_lift hε hx),
    S.eventually (eventually_display i), S.zero] with ω hx hi e
  rw [(S.src ω).pool_negative S.K hw hi] at hx
  exact (AddSubgroup.mem_bot.mp hx).trans e.symm

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
