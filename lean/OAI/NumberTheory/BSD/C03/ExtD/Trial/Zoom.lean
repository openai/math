module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage
import OAI.NumberTheory.RankCircuits.Cash.Field

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open HeckeWeil.AR

variable {L M N : Type*} [RankLat L] [RankLat M] [RankLat N]

/-- An order isomorphism with an interval, scaling rank distances by `m`. -/
structure Zoom (m : ℝ) (u : L → M) : Prop where
  pos : 0 < m
  len_diff (a b) : len (u b) - len (u a) = m * (len b - len a)
  le_iff {a b} : u a ≤ u b ↔ a ≤ b
  full {c} : u ⊥ ≤ c → c ≤ u ⊤ → ∃ a, u a = c

namespace Zoom

open Function

variable {m n : ℝ} {u : L → M} {v : M → N}
variable (p : Zoom m u)
include p

theorem mono : Monotone u := fun _ _ => p.le_iff.mpr

theorem injective : Injective u :=
  fun _ _ e => le_antisymm (p.le_iff.mp e.le) (p.le_iff.mp e.ge)

theorem map_inf (a b) : u (a ⊓ b) = u a ⊓ u b := by
  refine le_antisymm (le_inf (p.mono inf_le_left) (p.mono inf_le_right)) ?_
  have h : u ⊥ ≤ u a ⊓ u b := le_inf (p.mono bot_le) (p.mono bot_le)
  obtain ⟨c,hc⟩ := p.full h (inf_le_left.trans (p.mono le_top))
  rw [← hc, p.le_iff, le_inf_iff]
  exact ⟨p.le_iff.mp (hc.le.trans inf_le_left), p.le_iff.mp (hc.le.trans inf_le_right)⟩

theorem map_sup (a b) : u (a ⊔ b) = u a ⊔ u b := by
  refine le_antisymm ?_ (sup_le (p.mono le_sup_left) (p.mono le_sup_right))
  have h : u a ⊔ u b ≤ u ⊤ := sup_le (p.mono le_top) (p.mono le_top)
  obtain ⟨c,hc⟩ := p.full ((p.mono bot_le).trans le_sup_left) h
  rw [← hc, p.le_iff, sup_le_iff]
  exact ⟨p.le_iff.mp (le_sup_left.trans hc.ge), p.le_iff.mp (le_sup_right.trans hc.ge)⟩

theorem len_apply (a) : len (u a) = len (u ⊥) + m * len a := by
  cash only [p.len_diff ⊥ a, len_bot (L := L)]

theorem dist_apply (a b) : dist (u a) (u b) = m * dist a b := by
  rw [dist_eq_d1, dist_eq_d1]
  unfold d1 gap
  rw [← p.map_inf, ← p.map_inf, p.len_diff, p.len_diff, mul_add]

theorem continuous : Continuous u := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨m,p.pos.le⟩) ?_).continuous
  exact fun a b => (p.dist_apply a b).le

theorem then_slice (q : Zoom n v) : Zoom (n * m) (fun a => v (u a)) where
  pos := mul_pos q.pos p.pos
  len_diff a b := by rw [q.len_diff, p.len_diff, mul_assoc]
  le_iff := q.le_iff.trans p.le_iff
  full h k := by
    obtain ⟨y,rfl⟩ := q.full ((q.mono bot_le).trans h) (k.trans (q.mono le_top))
    obtain ⟨x,rfl⟩ := p.full (q.le_iff.mp h) (q.le_iff.mp k)
    exact ⟨x,rfl⟩

theorem then_one (q : Zoom 1 v) : Zoom m (fun a => v (u a)) := by
  simpa only [one_mul] using p.then_slice q

private theorem exists_down (c : M) : ∃ a, u a = u ⊥ ⊔ (u ⊤ ⊓ c) :=
  p.full le_sup_left (sup_le (p.mono bot_le) inf_le_left)

/-- Grade of a cut in the slice. -/
def down (p : Zoom m u) (c : M) : L := (p.exists_down c).choose

theorem apply_down (c : M) : u (p.down c) = u ⊥ ⊔ (u ⊤ ⊓ c) :=
  (p.exists_down c).choose_spec

theorem mono_down : Monotone p.down := by
  intro a b hab
  rw [← p.le_iff, p.apply_down, p.apply_down]
  exact sup_le_sup_left (inf_le_inf_left _ hab) _

theorem len_down (c : M) :
    m * len (p.down c) = len (u ⊤ ⊓ c) - len (u ⊥ ⊓ c) := by
  have h := len_val (u ⊥) (u ⊤ ⊓ c)
  rw [← p.apply_down, p.len_apply, ← inf_assoc, inf_eq_left.mpr (p.mono bot_le)] at h
  cash only [h]

omit p
open ShaFiniteness Stage Obj

variable {C : Stage} [C.Full] {X Y : C.Obj} {f : X ⟶ₒ Y}

theorem map (hf : Injective f) : Zoom 1 f.map where
  pos := one_pos
  len_diff a b := by rw [Hom.len_map_of_injective hf, Hom.len_map_of_injective hf, one_mul]
  le_iff := by intro a b; rw [f.gc, Hom.comap_map_of_injective hf]
  full {_} _ h := ⟨_, (f.map_comap _).trans (inf_eq_right.mpr h)⟩

theorem iso (e : X ≅ₒ Y) : Zoom 1 e.hom.map := map e.bijective.1

theorem comap (hf : Surjective f) : Zoom 1 f.comap where
  pos := one_pos
  len_diff a b := by
    have aux (c) := f.rank (f.comap c)
    have h (c) : f.ker ≤ f.comap c := f.comap_mono bot_le
    simp_rw [Hom.map_comap_of_surjective hf, inf_eq_right.mpr (h _)] at aux
    cash only [aux a, aux b]
  le_iff := by intro a b; rw [← f.gc, Hom.map_comap_of_surjective hf]
  full {_} h _ := ⟨_, (f.comap_map _).trans (sup_eq_right.mpr h)⟩

end Zoom
end OAI.NumberTheory.BSD.C03.ExtD.Trial
