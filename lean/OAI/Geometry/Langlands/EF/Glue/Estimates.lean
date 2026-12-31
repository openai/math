module

public import OAI.Geometry.Langlands.EF.Glue.Finish
public import OAI.Geometry.Langlands.EF.UniversalAPI
import OAI.Geometry.Langlands.EF.XorOps
import OAI.Geometry.Langlands.EF.DSLOps
import OAI.Tactic.Langlands.Grows
import OAI.Tactic.Langlands.Evas
import OAI.Geometry.Langlands.EF.Glue.Combine

/-!
# Size estimates and auxiliary tensor
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Glue

open Filter
variable {L : ℕ}

private theorem divisible (hL : 100 ≤ L) : ∀ᶠ n in atTop,
    let s : Scale := ⟨L,n⟩
    s.T ^ 20 ∣ width (Payload s) := by
  evas n =>
    intro s
    have h : 1 + s.h^2 ≤ s.tiny 4 / s.H := by evprove => grows [hL]
    simp only [Payload, DLane, PLane, QLane, ALane, SLane, Assembly.Setting, Scale.Cost,
      width_prod, width_bool, width_bitVec]
    rw [← Nat.add_assoc, Nat.sub_add_cancel h]
    exact dvd_add (by evprove => grows [hL]) (dvd_add
      (by evprove => grows [hL]) (by evprove => grows [hL]))

theorem bounds (hL : 100 ≤ L) (k c m : ℕ) :
    ∀ᶠ n in atTop, Bounds ⟨L,n⟩ k c m := by
  evas n =>
    constructor
    case divides => evuse divisible hL
    all_goals
      try simp only [compileVol, ruleVol, inputVol, TripleIndex, DoubleIndex, State, Query,
        Dial, Label, ALane, DLane, Assembly.Setting, Exterior, Assembly.Rail, Payload, PLane,
        QLane, SLane, Scale.Cost, Page.Desc, Page.Row, Page.Node, Page.Key, Page.Port, Page.Edge,
        Face, width_prod, width_fun, width_bitVec, width_zmodTwo, width_bool, Scale.card_lane,
        Nat.card_fin, Nat.card_prod]
      evprove => grows unfold [Page.pages, Page.ports, Page.edges, shyness] [hL]

theorem board (hu : UniversalTheorem) (hL : 100 ≤ L) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      ∃ u : Board s, BoardGood u := by
  evas n =>
    intro s
    let b := s.tiny 5 / s.H
    have p : 0 < b := by evprove => grows [hL]
    have w : width (ULane s) ≤ b := by
      simp only [ULane, QLane, PLane, ALane, SLane, Assembly.Setting, Scale.Cost,
        width_prod, width_bool, width_bitVec]
      evprove => grows [hL]
    have v : universalVolume (s.n^6) b ≤ width (DLane s) := by
      simp only [universalVolume, DLane, width_bitVec]
      evprove => grows [hL]
    have bound : universalVolume (s.n^6) b ≤ s.e / s.H := by
      evprove => grows unfold [universalVolume] [hL]
    have tv : s.tiny 6 ≤ b * 2^s.n^6 := by evprove => grows [hL]
    have double (x : s.Lane) : x + x = 0 :=
      funext fun i => (by decide : ∀ z : ZMod 2, z + z = 0) (x i)
    obtain ⟨u, xv, h⟩ := hu s.Lane _ _ _ b double (s.card_lane.trans s.H_eq) p w v
    exact ⟨u, xv.mono bound, fun T ht => h T (ht.mono tv)⟩

theorem more (hL : 100 ≤ L) (a : ℕ) :
    ∀ᶠ n in atTop, let s : Scale := ⟨L,n⟩
      a ≤ s.e ∧ (∃ b : ℕ, s.e = 2 ^ b) ∧ Nat.card (AxWord s) = 2^s.e ∧
        (Nonempty (Combine s) ∧ ∃ z : s.Cost, s.exp z = 0) := by
  evas n =>
    intro s
    refine ⟨?_, ⟨(s.h + s.n^3 - s.n) + s.n^10, ?_⟩, ?_, combine s ?_ ?_⟩
    · evprove => grows [hL]
    · rw [Scale.e_eq, Scale.r_eq, Scale.T_eq, Scale.Q_eq, Scale.t_eq, ← pow_add]
      rw [pow_add _ (_ - _), Nat.pow_div ?_ (by decide)]
      evprove => grows [hL]
    · rw [Bits.card]
      simp only [AxWord, width_fun, width_bitVec, s.card_lane]
      exact congrArg (2^·) (Nat.mul_div_cancel' (by evprove => grows [hL]))
    · evprove => grows [hL]
    · evprove => grows [hL]

end OAI.Geometry.Langlands.EF.Glue
