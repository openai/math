module

public import OAI.NumberTheory.Langlands.BlochKato.Price.DualityAPI
public import OAI.NumberTheory.Langlands.BlochKato.Price.HomeAPI
import OAI.NumberTheory.Langlands.BlochKato.Price.Compact
import OAI.NumberTheory.Langlands.BlochKato.Price.ProfileProof
import OAI.NumberTheory.Langlands.BlochKato.Price.CounterMain
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Ratios
import OAI.NumberTheory.Langlands.BlochKato.Price.Room.Packing
import OAI.NumberTheory.Langlands.BlochKato.Price.Wire

/-!
# Home: simultaneous domination on one finite patch

Via compactness and packing: for moving tests home (using absolute
duality), for finite conflict (using relative duality). Also the common
argument applies when repatriating a profile.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {p : Finset I}

attribute [local instance] profileAPI dualityAPI

namespace Room

variable {C : Room k (p : Set I)} {D : Room k s}

lemma slide (C : Room k s) (x y : Plain k I) :
    C.Deal x.pencil (C.draw y) y.pencil (C.draw x) := by
  have ink (x : Plain k I) (j) : C.ink x.pencil j = if j = 0 then C.draw x else 0 := by
    by_cases h : j = 0 <;>
      simp [Pre.ink_eq, h, Pre.draw_apply, Finsupp.sum]
  have col (x y : Plain k I) :
      C.note (C.column x.pencil (C.draw y)) =
        C.note (C.ink x.pencil) * C.note (C.ink y.pencil) := by
    rw [← C.note_t]
    congr 1
    ext j
    rw [C.column_ink]
    by_cases h : j = 0 <;> simp [ink, h]
  rw [C.deal_iff, col, col, mul_comm]

lemma agree (hp : Active s p) (honors : C.Honors D)
    {x : Plain k I} (hx : x.On p) :
    C.h (C.draw x) = D.h (D.draw x) := by
  by_cases ne : x = 0
  · simp [ne]
  have hy : x.On s := fun m h => (hx m h).mono hp.2
  have l := honors _ hx.test _ _ (slide C Plain.spot x)
  have r := honors _ (Plain.on_spot.versus hx ne) _ _ (slide C x Plain.spot)
  rw [D.profile_plain hy, Pre.draw_spot, C.h_u, mul_one] at l
  rw [D.profile_inverse hy ne, Pre.draw_spot, C.h_u, inv_mul_le_one₀ (D.plain_pos hy ne)] at r
  exact r.antisymm l

lemma width_agree (hp : Active s p) (honors : C.Honors D) :
    C.width p = D.width p := by
  unfold width
  rw [← price_two, ← price_two, agree hp honors (Plain.on_two le_rfl)]

structure Goalpost (D : Room k s) (p : Finset I) where
  t : Test k I
  on : t.On p
  r : ℝ
  pos : 0 < r
  met : r < D.profile t

lemma combine (hp : Active s p) (pos : 0 < D.width p)
    {S : Finset (Goalpost D p)} (ne : S.Nonempty) :
    ∃ a : Goalpost D p, ∀ E : Room k (p : Set I), E.width p = D.width p →
      a.r < E.profile a.t → ∀ b ∈ S, b.r < E.profile b.t := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp⟩
  | cons a S _ _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨t, on, good, use⟩ :=
      D.packing hp pos a.on b.on a.pos b.pos a.met b.met
    refine ⟨⟨t, on, 1, zero_lt_one, good⟩, fun E w h => ?_⟩
    obtain ⟨l, r⟩ := use E ⟨hp.1, le_rfl⟩ w h
    rw [Finset.cons_eq_insert, Finset.forall_mem_insert]
    exact ⟨l, hb E w r⟩

/-- To dominate the profile, it's enough to approximate each complete
price separately, at the right width. Also allows requiring extension of
given rooms and closed profile restrictions. -/
public theorem pack (hp : Active s p) (R : Set (Room k (p : Set I)))
    {S : Set (Profile k I)} (cl : IsClosed S)
    (ask : ∀ {t : Test k I}, t.On p → ∀ r : ℝ, 0 < r → r < D.profile t →
      ∃ E : Room k (p : Set I), E.width p = D.width p ∧
        (∀ A ∈ R, Nonempty (A.Hom E)) ∧ E.profile ∈ S ∧ r < E.profile t) :
    ∃ E : Room k (p : Set I), (∀ A ∈ R, Nonempty (A.Hom E)) ∧
      E.profile ∈ S ∧ D.profile.cut p ≤ E.profile := by
  let K := scene {D.width p} R ∩ S
  have comp : IsCompact K := (scene_compact hp.1 isCompact_singleton R).inter_right cl
  -- One positive test to initialize
  let u : Test k I := Plain.spot.test
  have hu : u.On p := Plain.on_spot.test
  have pu : 0 < D.profile u := by
    rw [D.profile_plain Plain.on_spot, Pre.draw_spot, D.h_u]
    exact zero_lt_one
  obtain ⟨r₀, pos, lt⟩ := exists_between pu
  obtain ⟨C, w, extC, m, -⟩ := ask hu _ pos lt
  have base : C.profile ∈ K := ⟨⟨C, w, extC, rfl⟩, m⟩
  have fin (F : Finset (Goalpost D p)) : ∃ φ ∈ K, ∀ a ∈ F, a.r < φ a.t := by
    rcases F.eq_empty_or_nonempty with rfl | ne
    · exact ⟨_, base, by simp⟩
    rcases (D.width_nonneg hp).eq_or_lt with zero | pos
    · refine ⟨_, base, fun a _ => ?_⟩
      rw [DualityAPI.zero C D ⟨hp.1, le_rfl⟩ hp (w.trans zero.symm) zero.symm a.on]
      exact a.met
    · obtain ⟨a, h⟩ := combine hp pos ne
      obtain ⟨E, v, e, m, lt⟩ := ask a.on a.r a.pos a.met
      exact ⟨_, ⟨⟨E, v, e, rfl⟩, m⟩, h E v lt⟩
  obtain ⟨_, ⟨⟨E, _, e, rfl⟩, m⟩, g⟩ := comp.inter_iInter_nonempty
    (fun a : Goalpost D p => {φ | a.r ≤ φ a.t})
    (fun a => isClosed_le continuous_const (continuous_apply _)) (by
      intro F
      obtain ⟨φ, f, h⟩ := fin F
      exact ⟨φ, f, Set.mem_iInter₂.mpr (fun i hi => (h i hi).le)⟩)
  refine ⟨E, e, m, fun t => ?_⟩
  by_cases ht : t.On p
  swap
  · rw [Profile.cut_missing ht]; exact E.profile_nn t
  rw [Profile.cut_of ht]
  by_contra! bad
  obtain ⟨r, hr, lt⟩ := exists_between bad
  exact hr.not_ge (Set.mem_iInter.mp g ⟨t, ht, r, (E.profile_nn t).trans_lt hr, lt⟩)

/-- One phase on the overlap dominating both profiles. -/
public theorem Honors.common (hp : Active s p) (honors : C.Honors D) :
    ∃ φ : Profile k I, φ.Phase p ∧ C.profile ≤ φ ∧ D.profile.cut p ≤ φ := by
  obtain ⟨E, emb, -, le⟩ := pack (D := D) hp {C} isClosed_univ (by
    intro t ht r _ lt
    obtain ⟨F, ⟨f⟩, -, opt⟩ := DualityAPI.relative hp.1 C ht
    exact ⟨F, (f.width subset_rfl).trans (width_agree hp honors),
      by simpa using (show Nonempty (C.Hom F) from ⟨f⟩), Set.mem_univ _,
      lt.trans_le (opt D hp.2 honors)⟩)
  obtain ⟨φ, l, phase⟩ := E.hasPhase hp.1
  exact ⟨φ, phase, (ProfileAPI.hom (emb C rfl).some).trans l, le.trans l⟩

end Room

/-- Moving tests home (`price:thm:home`). -/
public theorem homeAPI : HomeAPI where
  home C p hp := by
    have zero (h : p.card = 1) : C.width p = 0 := by
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
      exact C.width_singleton (hp.2 (by simp))
    obtain ⟨E, -, -, le⟩ := Room.pack (D := C) hp ∅ isClosed_univ (by
      intro t ht r _ lt
      obtain ⟨F, w, -, opt⟩ := DualityAPI.absolute hp.1 (C.width_nonneg hp) zero ht
      exact ⟨F, w, by simp, Set.mem_univ _, lt.trans_le (opt C hp.2 rfl)⟩)
    obtain ⟨φ, l, phase⟩ := E.hasPhase hp.1
    exact ⟨φ, phase, le.trans l⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
