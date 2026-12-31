module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Balcony
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Chorus

/-!
# Availability of ordinary replies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Light Slot Filter Pad ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {w : Widths} {z : ℕ}
variable {d : Type} [Fintype d] {χ : Chime K d} {M : ℕ}
variable [Division] [TorsionData] [Quartic] [Package] [Code.Phases] [ActorLaws]
variable {W : World (Chart.little K) w χ.weight}

namespace Scene
variable [NeZero M] (h : Scene R W) (s : Seat R w z) (car : Carol W M z)
include h

omit [NeZero M] in
theorem base_reply (l) : s.Reply car 0 l (car.base l) := by
  refine ⟨Budget.slot_mono W.excellent.radial.closed s.box_nn (car.floor.mem _),?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht k
  apply Submodule.mem_sup_right
  have he : 0 ≤ s.back t := add_nonneg s.box_nn (smul_nonneg ht s.air_nn)
  have sound := h.note_wall_sound (g := s.turn car 0) car.paint k
  apply sound.toRegular.slot_mono he (le_refl 1)
  change _ ∈ (ch2 W z car.p M s.x s.y 0 0 k).slot W.E _ _ _
  rw [ch2_root,ch1_zero]
  exact car.floor.sector _ _

omit [NeZero M] in
theorem root_reply (p l) :
    s.Reply car (p,0) l (car.verse s.x p s.v s.h l) := by
  have voc := car.vocal s.hx p s.v s.hh
  have hc := W.excellent.radial.closed
  refine ⟨Budget.slot_mono hc s.roll.root (voc.mem l),?_⟩
  filter_upwards [eventually_ge_atTop 0,voc.sector l] with t ht sector k
  have le : t • wing K s.x s.v ≤ s.back t :=
    le_add_of_nonneg_of_le s.box_nn (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (wing_nonneg ..)) ht)

  refine SetLike.le_def.mp (sup_le_sup ?_ ?_) (sector k)
  · refine LE.le.trans ?_ le_sup_right
    change _ ≤ queue W M (_ - poi s.x s.peg)
    rw [Seat.peg,poi_badge]
    exact Budget.slot_mono hc (sub_le_sub le le_rfl)
  · have sound := h.note_wall_sound (g := s.turn car (p,0)) car.paint k
    rw [← ch2_root W z car.p M s.x s.y p]
    exact sound.toRegular.slot_mono le le_rfl

theorem leaf_reply (p l) :
    s.Reply car (0,p) l (car.verse s.y p s.v s.k l) := by
  have voc := car.vocal s.hy p s.v s.hk
  have hc := W.excellent.radial.closed
  refine ⟨Budget.slot_mono hc s.roll.leaf (voc.mem l),?_⟩
  filter_upwards [eventually_ge_atTop 0,voc.sector l] with t ht sector k
  have le : t • wing K s.y s.v ≤ s.back t :=
    le_add_of_nonneg_of_le s.box_nn (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_left (wing_nonneg ..)) ht)

  refine SetLike.le_def.mp (sup_le_sup ?_ ?_) (sector k)
  · have wide : OpenXY w s.x s.y s.τ (s.back t - poi s.x s.peg) :=
      s.peg_wide.mono (sub_le_sub (le_add_of_nonneg_right (smul_nonneg ht s.air_nn)) le_rfl)
    rw [← poi_badge]
    refine (Budget.slot_mono hc (sub_le_sub le le_rfl)).trans ?_
    exact (h.flick_marks (M := M) s.xy).cover s.fair.1 s.slip.nonneg
      (badge_nonneg _ _ s.k₀) s.cover (d := s.back t) wide
  · have sound := h.note_wall_sound (g := s.turn car (0,p)) car.paint k
    rw [← h.yard.ch2_leaf W s.xy s.hx.1 s.hy.1]
    exact sound.toRegular.slot_mono le le_rfl

theorem global_reply {p l a}
    (chi : Chorus R W (s.turn car p) s.e s.D (fun k => offer W.B W.E k l.val) a) :
    s.Reply car p l a := by
  refine ⟨Budget.slot_mono W.excellent.radial.closed s.roll.start chi.1,?_⟩
  filter_upwards [chi.2 s.v] with t ht k
  have le : s.D + t • s.air ≤ s.back t := add_le_add s.roll.start le_rfl
  have sub : net R W (s.turn car p) M s.e (s.back t) k ≤
      s.kernel W M (s.back t) ⊔ noteWall W (s.turn car p) M (s.back t) k :=
    sup_le_sup_right le_sup_left _
  exact sub (h.net_mono (g := s.turn car p) car.paint s.gently le k (ht k))

end Scene

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
