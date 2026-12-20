module
public import OAI.NumberTheory.EllipticRank.Oscillator.Aura.Twist

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

variable {d : ℕˢ} {k l : Keys E} {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C}

abbrev Stroke (E : EC.Env) := IPred (Packet E ×ᵢ Packet E)

namespace Quarry
variable (q : Quarry E V)

/-- Recipe for beam (from a partition on Packet). -/
@[internal] def glint (x : Stroke E) : SongChip E :=
  q.red ★(fun z => x (z.1.1.1,z.2.1.1))

/-- Recipe for back (not to be confused with Pot's mask point). -/
@[internal] def shade (x : Stroke E) : SongChip E :=
  q.blue ★(fun z => (x (z.1.1.1,z.2.1.1) ∧ z.1.1.2 = z.2.1.2) ∧ z.1.2 = z.2.2)

theorem glint_eq (x : WideArrow X) :
    q.chip (q.glint (kernelOf X)) = q.beam X := by
  rw [beam, ← q.gold.flash (pure_wide x) (by trop [pure_small X])]
  congr 1; standardize; rfl

theorem shade_eq (x : WideArrow X) :
    q.chip (q.shade (kernelOf X)) = q.back X := by
  rw [back, ← q.gold.smoke (halo_wide x) (by trop [halo_gap X,info_packet_bound E])]
  unfold Gourd.absorb shade
  congr 2
  standardize
  simp

theorem glint_nil :
    q.glint (kernelOf (nilRead (Packet E))) = opack (fun _ => blank E) := by
  rw [← q.gold.blank]; standardize; rfl

/-- Chip table for one sample of a channel. -/
@[internal] def roll (K : PipeKey E) (j : ℕˢ) : SongChip E :=
  q.emit (primary (coupons (pen leftPen K) j))

theorem chip_roll {K : PipeKey E} (t : Tuneful K) {j} (h : j < 2^spool) :
    q.chip (q.roll K j) = q.note (coupons (pen leftPen K) j) :=
  q.gold.flash (primary_wide (coupon_wide ((default_pen t).mono normal_wide) h)) (by
    rw [primary_h, coupon_h _ h]
    have a : hH (pen leftPen K) ≤ info (HChannel.out K) := by standardize; exact H_le_log_card _
    trop [t.gentle])

@[internal] def band (d : ℕˢ) (k : Keys E) : Tune E :=
  opack fun j => q.roll (k (lo d j)) (hi d j)

theorem band_eq (k : Keys E) (j : ℕˢ) :
    q.band d k j = q.roll (k (lo d j)) (hi d j) := by standardize; rfl

end Quarry

namespace Console

variable (c : Console E V)

@[internal] def bar (d : ℕˢ) (k : Keys E) :=
  tagSheet c.score c.n (d + spool) (c.band d k)

variable [Oven V]

theorem word_bar (w : Works d k) :
    c.coat (c.bar d k) = c.word d k := by
  have a : d+spool ≤ full := by
    have p : (d:ℝˢ) ≤ short := by exact_mod_cast w.size
    exact_mod_cast (show (d:ℝˢ)+spool ≤ full by trop)
  let v i j := c.note (coupons (pen leftPen (k i)) j)
  have l : Legal v := by unfold v; legal
  refine (bake_stamp _ _ c.last a _ (fun j => v (lo d j) (hi d j))
    (by legal) ?_).trans ?_
  · intro j h; rw [c.band_eq]
    exact c.chip_roll (w.ok _ (lo_lt ..)) (hi_lt h)
  · exact bake_zip a (fun i j => c.center + v i j) (by legal)
