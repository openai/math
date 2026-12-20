module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Ensemble

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Rect

open Frost Real NumberField Module DeskTheory Usher

variable {K L J : Type} [Field K] [NumberField K] {S : Scene}
  {P : Setup K S} {α : Type}

local notation "D" => (finrank ℚ K : ℝ)
local notation "C" => (D * Nat.card L)
local notation "ΣK" => Gal(K/ℚ)

variable [Fintype L] [Fintype J] [PrismAPI] [IsGalois ℚ K]

variable {n : ℕ} {s : Stamp} {A : Cols K L J} {d : 𝓞 K} {x : Desk P α}
  {f : α → Letter K L J} {k : Kit K} {b : ℝ}
  {u : J → ℝ} {v : ℝ}

theorem rightward (hd : d ≠ 0) (h : (mark P n s A d).check x f)
    (e : x.Vanish (Prod.fst ∘ f)) (σ : ΣK) (i : L) :
    x.Tagged (entry n s σ) (fun a => (f a).2 i) := by
  let m := hue P n s σ
  have mark : m.check x (fun a => form A d σ (f a) i) := h σ i
  have gone : m.check x (fun a => columns A d σ (f a).1 i) :=
    m.vanish (e.comp (fun a => columns A d σ a i))
  apply (m.mul hd (f := fun a => (f a).2 i)).mp
  convert m.add mark gone using 1
  funext a
  simp [form]

def utility (n : ℕ) (s : Stamp) (b : ℝ) (u : J → ℝ) (v over : ℝ) :=
  (∑ j, u j) + Nat.card J * 2 +
    (max 0 (v - n * (s.t * s.ell)) + slush n b 1 v over)

variable [Grading P] [Harvest P]

theorem guest_inj (hd : d ≠ 0) (hu : ∀ j, 0 ≤ u j) (hv : 0 ≤ v) (hb : s.t ≤ b)
    (bd : ∀ a, bound k u v (f a))
    (tag : (mark P n s A d).check x f) (inj : Function.Injective f) :
    x.e ≤ C * utility n s b u v k.surcharge := by
  let r := x.reveal (Prod.fst ∘ f)
  have tag' := (mark P n s A d).carry tag (r.kernel.carry.comp f)
  have tagged := rightward hd tag' r.kernel.vanish
  have l : r.k.e ≤ r.k.H (Prod.snd ∘ f) := by
    rw [← r.k.H_inj inj, ← zero_add (r.k.H (Prod.snd ∘ f)), ← r.kernel.trivial]
    exact r.k.ctx.ent_pair_le _ _
  rw [utility,mul_add,show x.e = x.H (Prod.fst ∘ f) + r.k.e by rw [r.kernel.e]; ring]
  refine add_le_add ?_ (l.trans ?_)
  · rw [← show (∑ j, (u j + 2)) = (∑ j, u j) + Nat.card J * 2 by
      simp [Finset.sum_add_distrib], Finset.mul_sum]
    exact (subarray ..).trans (Finset.sum_le_sum fun j _ =>
      trim_cap (k := k) (fun a => (bd a).1 j) (hu j) x)
  · simpa using ceiling (k := k) (f := Prod.snd ∘ f) (fun _ : Unit => s) n r.k
      (fun _ _ ne => (ne rfl).elim) (fun _ => hb) hv (fun a => (bd a).2) (fun _ => tagged)

theorem guest (hd : d ≠ 0) (hu : ∀ j, 0 ≤ u j) (hv : 0 ≤ v) (hb : s.t ≤ b)
    (bd : ∀ a, bound k u v (f a))
    (tag : (mark P n s A d).check x f) :
    x.H f ≤ C * utility n s b u v k.surcharge := by
  obtain ⟨y,h⟩ := Grading.image x f
  rw [← h.e]
  exact guest_inj hd hu hv hb (by rintro ⟨_,a,rfl⟩; exact bd a)
    ((mark ..).carry tag h.carry) Subtype.val_injective

/-- Ceiling on letter entropy per block of any batch,
using nominal log widths `u,v`. -/
theorem guest_batch (hd : d ≠ 0) (hu : ∀ j, 0 ≤ u j) (hv : 0 ≤ v) (hb : s.t ≤ b)
    {u' : J → ℝ} {v'} (l : ∀ j, u' j ≤ u j) (l' : v' ≤ v)
    (B : Batch P k n s A d u' v') :
    B.floor ≤ C * utility n s b u v k.surcharge := by
  rw [Load.floor, div_le_iff₀' (Nat.cast_pos.mpr Nat.card_pos)]
  apply (subarray ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    guest hd hu hv hb (fun a => bound_mono (B.bound i a) l l') (B.tag i))

end Rect
end OAI.NumberTheory.EllipticRank.Casting
