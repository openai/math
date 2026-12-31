module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild

/-!
# Combining admissible printing programs

Sum and pairwise APIs. The palette helpers (`Spot.Ready.apart`,
`Album.Valid.add_of_tint`) use that distinct tints at one sender
are early tints with distinct windows. So one can e.g. combine a
P program with a Q program without further checks.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open scoped EvRW Price

open Ep

derive_ev Loom.GoodDir, FlashAtom.Valid, Spot.Ready, Spot.Apart, Album.Apart, Album.Valid

variable {s t : ℋ Spot} {α β : ℋ Album}

namespace Spot.Apart

theorem symm (h : Spot.Apart s t) : Spot.Apart t s where
  time he := by
    have hlo := h.time (he.mono Eq.symm)
    exact hlo.neg.congr (by evt []; simp)
  dedicated := by
    evt [h.dedicated] with hd
    intro hl he
    rw [he] at hl
    exact hd hl he.symm

theorem ne (h : Spot.Apart s t) : Ev (s ≠ t) := by
  apply Ev.not_iff.mpr
  intro he
  have hlo := h.time (by evt [he]; rw [he])
  exact Ev.not_iff.mp hlo.ne_zero (by evt [he]; rw [he, sub_self])

end Spot.Apart

namespace Album

theorem Apart.symm (h : Album.Apart α β) : Album.Apart β α :=
  fun _ _ hs ht => (h _ _ ht hs).symm

theorem Apart.disjoint (h : Album.Apart α β) : Ev (Disjoint α β) := by
  have : Ev (∀ s ∈ α, s ∉ β) := by
    rw [Ev.forall_iff]
    intro s
    rw [Ev.imp_iff, Ev.not_iff]
    intro hs ht
    exact Ev.not_iff.mp (h s s hs ht).ne (by evt []; rfl)
  evt [this]
  exact Multiset.disjoint_left.mpr fun {_} hs => this _ hs

theorem Apart.singleton (h : Spot.Apart s t) : Album.Apart {s} {t} := by
  intro s' t' hs ht
  have h₁ : Ev (s' = s) := hs.mono Multiset.mem_singleton.mp
  have h₂ : Ev (t' = t) := ht.mono Multiset.mem_singleton.mp
  evrw [h₁, h₂]
  exact h

variable {ι : Type*} {ids : ℋ (Finset ι)} {f : ℋ (ι → Album)}

theorem mem_sum (hs : Ev (s ∈ ∑ i ∈ ids, f i)) :
    ∃ i : ℋ ι, Ev (i ∈ ids) ∧ Ev (s ∈ f i) := by
  have : Ev (∃ i ∈ ids, s ∈ f i) := hs.mono Multiset.mem_sum.mp
  obtain ⟨i, h⟩ := Ev.exists_iff.mp this
  exact ⟨i, Ev.and_iff.mp h⟩

theorem Apart.sum (h : ∀ i : ℋ ι, Ev (i ∈ ids) → Album.Apart (f i) β) :
    Album.Apart (∑ i ∈ ids, f i) β := by
  intro _ _ hs ht
  obtain ⟨i, hi, hs⟩ := mem_sum hs
  exact h i hi _ _ hs ht

namespace Valid

variable [Epoch]

theorem congr (h : Album.Valid α) (he : Ev (α = β)) : Album.Valid β := by
  evrw [← he]
  exact h

theorem singleton {c : Tint} (h : Spot.Ready c s) : Album.Valid {s} where
  card := (K.const_bd (1 : ℝ)).congr (by evt []; simp)
  nodup := by evt []; simp
  spot s' hs := by
    have he : Ev (s' = s) := hs.mono Multiset.mem_singleton.mp
    refine ⟨c, ?_⟩
    evrw [he]
    exact h
  apart _ _ hs ht hn := (Ev.not_iff.mp hn (by
    evt [hs, ht]
    exact (Multiset.mem_singleton.mp hs).trans (Multiset.mem_singleton.mp ht).symm)).elim

theorem sum
    (hn : K.Bd 0 (Nat.cast (R := ℝ) ids.card))
    (hv : ∀ i : ℋ ι, Ev (i ∈ ids) → Album.Valid (f i))
    (hp : ∀ i j : ℋ ι, Ev (i ∈ ids) → Ev (j ∈ ids) → Ev (i ≠ j) → Album.Apart (f i) (f j)) :
    Album.Valid (∑ i ∈ ids, f i) where
  card := by
    have h := Small.sum (f := fun i => (f i).card) hn (fun i hi => (hv i hi).card)
    exact Small.congr h (by evt []; rw [Multiset.card_sum])
  nodup := by
    have h : Ev (∀ i ∈ ids, (f i).Nodup) :=
      Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (hv i hi).nodup
    have h' : Ev (∀ i j, i ∈ ids → j ∈ ids → i ≠ j → Disjoint (f i) (f j)) :=
      Ev.forall_iff.mpr fun i => Ev.forall_iff.mpr fun j =>
        Ev.imp_iff.mpr fun hi => Ev.imp_iff.mpr fun hj =>
          Ev.imp_iff.mpr fun hij => (hp i j hi hj hij).disjoint
    evt [h, h']
    refine Multiset.nodup_bind.mpr ⟨h, ids.2.pairwise ?_⟩
    intro i hi j hj hij
    exact h' i j hi hj hij
  spot s hs := by
    obtain ⟨i, hi, hs⟩ := mem_sum hs
    exact (hv i hi).spot s hs
  apart s t hs ht hst := by
    obtain ⟨i, hi, hs⟩ := mem_sum hs
    obtain ⟨j, hj, ht⟩ := mem_sum ht
    by_cases h : Ev (i = j)
    · exact (hv i hi).apart s t hs (by evt [ht, h]; rwa [h]) hst
    · exact hp i j hi hj (Ev.not_iff.mpr h) s t hs ht

theorem add (ha : Album.Valid α) (hb : Album.Valid β) (hp : Album.Apart α β) :
    Album.Valid (α + β) where
  card := (ha.card.add hb.card).congr (by evt []; simp)
  nodup := by
    evt [ha.nodup, hb.nodup, hp.disjoint] with a b p
    exact Multiset.nodup_add.mpr ⟨a, b, p⟩
  spot s hs := by
    rcases Ev.or_iff.mp (hs.mono Multiset.mem_add.mp) with hs | hs
    · exact ha.spot s hs
    · exact hb.spot s hs
  apart s t hs ht hst := by
    rcases Ev.or_iff.mp (hs.mono Multiset.mem_add.mp) with hs | hs <;>
      rcases Ev.or_iff.mp (ht.mono Multiset.mem_add.mp) with ht | ht
    · exact ha.apart s t hs ht hst
    · exact hp s t hs ht
    · exact hp.symm s t hs ht
    · exact hb.apart s t hs ht hst

theorem zero : Album.Valid 0 where
  card := (K.const_bd (0 : ℝ)).congr (by evt []; simp)
  nodup := by evt []; simp
  spot _ hs := (Ev.const_iff.mp (show Ev False from hs.mono (Multiset.notMem_zero _))).elim
  apart _ _ hs := (Ev.const_iff.mp (show Ev False from hs.mono (Multiset.notMem_zero _))).elim

theorem map {g : ℋ (ι → Spot)}
    (hn : K.Bd 0 (Nat.cast (R := ℝ) ids.card))
    (hv : ∀ i : ℋ ι, Ev (i ∈ ids) → ∃ c, Spot.Ready c (g i))
    (hp : ∀ i j : ℋ ι, Ev (i ∈ ids) → Ev (j ∈ ids) → Ev (i ≠ j) → Spot.Apart (g i) (g j)) :
    Album.Valid (ids.val.map g) := by
  refine (sum (f := fun i => {g i}) hn ?_ ?_).congr ?_
  · intro i hi
    obtain ⟨c, h⟩ := hv i hi
    exact singleton h
  · exact fun i j hi hj hij => Apart.singleton (hp i j hi hj hij)
  · evt []
    exact Multiset.bind_singleton _ _

end Valid
end Album

/-! ## Color windows and spatial bounds -/

variable [Epoch]

theorem Spot.Ready.time_range {c : Tint} (h : Spot.Ready c s) :
    Ev (s.center 0 ∈ Set.Icc (-(K.val ^ (-l))) (-0.2 * K.val ^ (-l))) := by
  evt [h.time] with ht
  have hp : 0 < K.val ^ (-l) := Real.rpow_pos_of_pos K.pos _
  rw [ht.2]
  have ht := ht.1
  cases c <;> dsimp only [Tint.ValidTime] at ht <;> price only [hp, ht]

theorem Spot.Ready.center_bd {c : Tint} (h : Spot.Ready c s) : K.Bd (-l) s.center := by
  have tm : K.Bd (-l) (s.center 0) := by
    refine (K.pow_mag _).bd.mono_left ?_
    evt [h.time_range] with ht
    simp only [Real.norm_eq_abs]
    price only [ht]
  have hp : 0 < l := Epoch.tiny_pos _
  exact (tm.cons (h.space.mono (by price only [hp]))).congr (.all (X.cons_tail _))

theorem Spot.Ready.sender {c : Tint} (h : Spot.Ready c s) : Ev (s.loom.sender = c.sender) := by
  evt [h.tint] with ht
  exact s.sender_tint.symm.trans (congrArg _ ht)

omit [Epoch] in
private theorem times {c d : Tint} {u v : ℝ}
    (hu : c.ValidTime u) (hv : d.ValidTime v) (hne : c ≠ d) (he : c.sender = d.sender) :
    0.1 ≤ |u - v| := by
  cases c <;> cases d <;> try contradiction
  all_goals
    dsimp only [Tint.ValidTime] at hu hv
    price only [hu, hv]

theorem Spot.Ready.apart {c d : Tint} (hs : Spot.Ready c s) (ht : Spot.Ready d t)
    (hne : c ≠ d) : Spot.Apart s t where
  time he := by
    refine (K.const_mag (x := (0.1 : ℝ)) (by norm_num)).2.mono_left ?_
    evt [he, hs.sender, ht.sender, hs.time, ht.time] with he hse hte hs ht
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1), Real.norm_eq_abs]
    exact times hs.1 ht.1 hne (hse.symm.trans (he.trans hte))
  dedicated := by
    evt [hs.sender, ht.sender] with hs ht
    intro hl he
    have hl' : t.loom.sender = true := by rwa [← he]
    have act {i : Tint} : i.sender = true → i = .act := by cases i <;> decide
    exact hne ((act (hs.symm.trans hl)).trans (act (ht.symm.trans hl')).symm)

/-- Combine albums of disjoint palettes. -/
theorem Album.Valid.add_of_tint (ha : Album.Valid α) (hb : Album.Valid β)
    (h : Ev (∀ s ∈ α, ∀ t ∈ β, s.tint ≠ t.tint)) : Album.Valid (α + β) := by
  apply ha.add hb
  intro s t hs ht
  obtain ⟨_, us⟩ := ha.spot s hs
  obtain ⟨_, ut⟩ := hb.spot t ht
  refine us.apart ut (Ev.const_iff.mp ?_)
  evt [h, hs, ht, us.tint, ut.tint] with h hs ht ds dt
  rw [← ds, ← dt]
  exact h s hs t ht

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
