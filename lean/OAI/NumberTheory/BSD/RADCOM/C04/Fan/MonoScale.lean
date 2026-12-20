module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Rank
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.MonoScale

/-!
# Specialization of packet splittings

Abstract specialization maps, with fans on source and target. Then
specialization carries stable cuts to stable cuts. It is exact for
packet intersections and rectangles at stable base cuts.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.MonoScaleOn
open Set

variable {L M Λ : Type*} [Lattice L] [Lattice M] [Infinite Λ]
  {lo hi u : L} {lo' hi' : M} {r : L → ℝ} {r' : M → ℝ} {f : L → M} {k : ℝ}
  (hf : MonoScaleOn lo hi r lo' hi' r' f k)
  (hr : IsValOn lo hi r) (hr' : IsStrictOn lo' hi' r')

include hf hr hr'

section
variable {a : ℝ} {P : Λ → ℝ → L} {P' : Λ → ℝ → M}
  (h : IsFan lo hi a P) (h' : IsFan lo' hi' a P')
  (hp : ∀ g t, f (P g t) = P' g t)
include h h' hp

theorem fanStable (hu : FanStable lo hi a P u) :
    FanStable lo' hi' a P' (f u) := by
  apply h'.stable_of_gap hr' (hf.mem hu.mem)
  intro i t ht
  rw [← hp, hf.scale hu.mem, mul_assoc]
  simpa only [h.gap hr hu, max_eq_left ht.1, min_eq_left ht.2] using
    hf.gap_le hr'.toIsValOn hu.mem (h.mem i t)

theorem map_packetMeet (s d) :
    f (packetMeet hi P s d) = packetMeet hi' P' s d := by
  have m := h.packetMeet_mem s d
  apply hr'.eq_of_le (hf.mem m) (h'.packetMeet_mem s d)
  · exact le_packetMeet (hf.mem m).2 fun i hi =>
      (hf.mono m (h.mem ..) (packetMeet_le _ _ _ hi)).trans_eq (hp ..)
  · rw [← sub_le_sub_iff_left (r' hi'), h'.rank_packetMeet hr'.toIsValOn, hf.coscale m,
      h.rank_packetMeet hr, ← mul_assoc, ← hf.scale (right_mem_Icc.mpr hr.le), hf.hi]

theorem sup_packetMeet (hu : FanStable lo hi a P u) (s d) :
    f (u ⊔ packetMeet hi P s d) = f u ⊔ packetMeet hi' P' s d := by
  have hu' := hf.fanStable hr hr' h h' hp hu
  have m := sup_mem_Icc hu.mem (h.packetMeet_mem s d)
  symm
  apply hr'.eq_of_le (sup_mem_Icc hu'.mem (h'.packetMeet_mem s d)) (hf.mem m)
  · rw [← hf.map_packetMeet hr hr' h h' hp]
    exact hf.le_sup hu.mem (h.packetMeet_mem ..)
  · rw [← sub_le_sub_iff_left (r' hi'), h'.rank_sup_packetMeet hr'.toIsValOn hu', hf.coscale m,
      h.rank_sup_packetMeet hr hu, hf.coscale hu.mem, mul_assoc]

theorem inf_packetMeet (hu : FanStable lo hi a P u) (s d) :
    f (u ⊓ packetMeet hi P s d) = f u ⊓ packetMeet hi' P' s d := by
  rw [← hf.map_packetMeet hr hr' h h' hp]
  apply hf.inf_of_sup hr hr' hu.mem (h.packetMeet_mem ..)
  rw [hf.sup_packetMeet hr hr' h h' hp hu, hf.map_packetMeet hr hr' h h' hp]

theorem sup_packet (hu : FanStable lo hi a P u) (i t) :
    f (u ⊔ P i t) = f u ⊔ P' i t := by
  simpa only [h.packetMeet_singleton, h'.packetMeet_singleton] using
    hf.sup_packetMeet hr hr' h h' hp hu {i} (fun _ => t)

theorem inf_packet (hu : FanStable lo hi a P u) (i t) :
    f (u ⊓ P i t) = f u ⊓ P' i t := by
  simpa only [h.packetMeet_singleton, h'.packetMeet_singleton] using
    hf.inf_packetMeet hr hr' h h' hp hu {i} (fun _ => t)

end

section
variable {ι : Type*} {C : Set ι} {a : ι → ℝ} {P : ι → Λ → ℝ → L} {P' : ι → Λ → ℝ → M}
  (h : IsFanFam lo hi C a P)
  (fan : ∀ i ∈ C, IsFan lo' hi' (a i) (P' i))
  (hp : ∀ i ∈ C, ∀ g t, f (P i g t) = P' i g t)
include h fan hp

theorem isFanFam :
    IsFanFam lo' hi' C a P' where
  le := hr'.le
  fan hi := fan _ hi
  stable hi hj ne g t := by
    rw [← hp _ hj]
    exact hf.fanStable hr hr' (h.fan hi) (fan _ hi) (hp _ hi) (h.stable hi hj ne g t)

theorem famStable (hu : FamStable lo hi C a P u) :
    FamStable lo' hi' C a P' (f u) :=
  ⟨hf.mem hu.mem, fun hi =>
    hf.fanStable hr hr' (h.fan hi) (fan _ hi) (hp _ hi) (hu.stable hi)⟩

theorem map_packetRect (hu : FamStable lo hi C a P u) {S : Finset ι} (hs : ↑S ⊆ C) (g d) :
    f (packetRect u P S g d) = packetRect (f u) P' S g d := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hs
    have e := h.packetRect_stable hs.1 (hu.stable hs.1) hs.2 hi g d
    rw [packetRect_insert, packetRect_insert, sup_comm, hf.sup_packet hr hr'
      (h.fan hs.1) (fan _ hs.1) (hp _ hs.1) e, ih hs.2, sup_comm]

end
end OAI.NumberTheory.BSD.RADCOM.MonoScaleOn
