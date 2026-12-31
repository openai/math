module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendAlbum -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Combine screened album programs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped EvRW
open Ep

variable [Epoch]

-- begin internal

lemma slot {a : ℋ Aim} {s : ℋ Song} {t : ℋ Spot} (h : Ev (t ∈ a.album s)) :
    ∃ k : Fin 3, Ev (a.spot s k = t) :=
  Ev.exists_finite.mp (h.mono fun h =>
    let ⟨k, _, he⟩ := Multiset.mem_map.mp h
    ⟨k, he⟩)

-- end internal

/-- Combine finitely many valid programs for different aims, given separation
and dedication between the aims. Also guarantee that the resulting album
stays within a palette. -/
public theorem ScreenKit.spread [ScreenKit] {ι : Type} [Fintype ι]
    {a : ℋ (ι → Aim)} {s : ℋ (ι → Song)} {c : ι → Tint}
    (ha : ∀ i : ι, Aim.Valid (a i) (c i))
    (hs : ∀ i : ι, Song.Valid (s i) (a i) (c i))
    (apart : ∀ i j : ι, i ≠ j → ∀ k l : Fin 3,
      K.Lo 0 ((a i).u k - (a j).u l) ∧
        Ev (((a i).loom k).sender = true → (a i).loom k ≠ (a j).loom l))
    (p : Tint → Prop) (hp : ∀ i, p (c i)) :
    Album.Valid (∑ i, (a i).album (s i)) ∧
      Ev (∀ t ∈ ∑ i, (a i).album (s i), p t.tint) := /-impl-/ by
  refine ⟨Album.Valid.sum (K.const_bd _) ?_ ?_, Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr ?_⟩
  · intro i _
    obtain ⟨i, hi⟩ := Ev.exists_const i
    evrw [hi]
    exact (ScreenKit.report (ha i)).album (hs i)
  · intro i j _ _
    obtain ⟨i, hi⟩ := Ev.exists_const i
    obtain ⟨j, hj⟩ := Ev.exists_const j
    evrw [hi, hj]
    intro h t t' ht ht'
    obtain ⟨k, hk⟩ := slot ht
    obtain ⟨l, hl⟩ := slot ht'
    evrw [← hk, ← hl]
    have h := apart i j (Ev.const_iff.mp h) k l
    exact ⟨fun _ => h.1, h.2⟩
  · intro ht
    obtain ⟨i, _, hm⟩ := Album.mem_sum ht
    obtain ⟨i, hi⟩ := Ev.exists_const i
    evrw [hi] at hm
    exact ((ScreenKit.report (ha i)).ready (hs i) t hm).tint.mono fun e => e.symm ▸ hp i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
