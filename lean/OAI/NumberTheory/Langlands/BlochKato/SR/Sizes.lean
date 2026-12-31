module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Positive
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rates
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rays
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Bounds on rendered tones
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Brush

variable {Y : T.I → ALab finiteKit}

/-- Strength and positivity. -/
def Fresh (t : Brush T Y) (M : ℝ) : Prop :=
  ∀ i g, Piping (T.E i).X (Y i) (t i g) M

theorem Fresh.strength {t : Brush T Y} {M} (h : t.Fresh M) : t.Strength M where
  good i g := (h i g).good
  norm i g := (h i g).norm
  nonneg := by
    obtain ⟨i⟩ := T.U.nonempty
    rw [← (h i 1).norm]
    exact sq_nonneg _

end Brush

namespace Venue

variable {A : Venue T} (h : A.Good)
include h

theorem Good.stake_fresh (b) : (A.stake b a).Fresh (A.s.d ^ 2) := by
  intro i g
  let f : (T.plus i a) →+ (T.tile i) :=
    combine (fun x => x.2 + A.stripe b i g x.1.1)
      (fun x y => by
        change (x.2+y.2) + A.stripe _ _ _ (x.1.1+y.1.1) = _
        rw [A.stripe_add, add_add_add_comm])
  change Piping _ (T.plus i a) (Tone.single f A.s.d) _
  rw [← mul_one (A.s.d ^ 2), ← h.toRunning.rate_block i]
  apply Piping.single _ A.s.dpos.le
  intro z
  refine ⟨(0, z-A.stripe b i g 0), ?_⟩
  exact sub_add_cancel ..

theorem Good.stake_limited (b) : (A.stake b a).Limited A.s.d := by
  simpa [Real.sqrt_sq A.s.dpos.le] using
    (h.stake_fresh (a := a) b).strength.limited

end Venue

namespace Render

variable (r : Render a)

abbrev pours (j : Option r.q.Id) : Brush T r.full := fun i => r.leg i j
abbrev plays (b : Bool) (k : r.A.s.Ticket r.N) : Brush T r.full := fun i => r.axis i b k

theorem limited_spread {t : Brush T (T.reg · a)} {C} (ht : t.Limited C) :
    Brush.Limited (Y := r.full) (fun i => r.spread i (t i)) C where
  good i g := (product_measure (T.E i).X (ht.good i g) _).1
  speed i g := (product_measure (T.E i).X (ht.good i g) _).2.trans_le (ht.speed i g)

def takeHom (i) (d : r.Tag) : (r.full i) →+ (T.plus i a) :=
  combine (r.take i d) (fun _ _ => rfl)

theorem onto (i d) : Function.Surjective (r.takeHom i d) :=
  fun z => ⟨(z.1, fun j => z.2 j.2), rfl⟩

theorem limited_tint {t : Brush T (T.plus · a)} {C} (ht : t.Limited C)
    (hn : ∀ i g, 0 ≤ t i g) (d) :
    Brush.Limited (Y := r.full) (fun i => r.tint i d (t i)) C where
  good i g := (pull_measure (T.E i).X _ (r.onto i d) (ht.good i g) (hn i g)).1
  speed i g := (pull_measure (T.E i).X _ (r.onto i d)
    (ht.good i g) (hn i g)).2.trans_le (ht.speed i g)

variable {r}

theorem pours_limited (hq : r.q.Valid) (j) : ∃ C, (r.pours j).Limited C := by
  cases j with
  | none =>
      obtain ⟨_,h⟩ := hq.rel
      exact ⟨_, r.limited_spread h⟩
  | some j => exact ⟨_, r.limited_tint (hq.priv j) (hq.gentle j) (r.priv j)⟩

theorem plays_limited (h : r.A.Good) (hq : r.q.Valid) (b k) :
    ∃ C, (r.plays b k).Limited C := by
  rcases k with j|(_|_)
  · exact ⟨_, r.limited_tint (h.stake_limited _) (fun i g => (h.stake_fresh _ i g).nonneg)
      (r.stake b j)⟩
  · exact ⟨0, Brush.limited_zero⟩
  cases b
  · obtain ⟨_,ha⟩ := hq.axis
    exact ⟨_, r.limited_spread ha⟩
  · exact ⟨0, Brush.limited_zero⟩

end Render
end OAI.NumberTheory.Langlands.BlochKato.SR
