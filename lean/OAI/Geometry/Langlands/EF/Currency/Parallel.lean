module

public import OAI.Geometry.Langlands.EF.Currency.Batch
import OAI.Geometry.Langlands.EF.FS.FastSum

/-!
# Batch parallel wiring

Scale n = r*m. Parallel gate construction (identity in `Collection`).
Raw: r rows with demand legs and supplies. Metadata are row ticket
labels (m bits each). Group terms by annotated supply totals.
To carry out the sum within a group by local gates, run the
metadata on every supply wire. Beside the metadata, each supply
wire also has to carry r slots of variable length, but the data
fit in aggregate by the totals annotation.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Currency

open Template

/-- Metadata for a parallel batch. -/
abbrev MetaRows (r m : ℕ) := Fin r → BitVec m

/-- Metadata and payload slots, for one supply wire. -/
abbrev Contents (r m k : ℕ) := MetaRows r m × (Fin r → Slot k)

/-- Packing interface: need left inverse only if the contents fit. -/
structure Codec {m : ℕ} (len : BitVec m → ℕ) (r k w : ℕ) where
  pack : Contents r m k → Slot w
  unpack : Slot w → Contents r m k
  inverse (μ y) : r*m + (∑ᶠ i, len (μ i)) ≤ w →
    (∀ i, Padded (len (μ i)) (y i)) →
    unpack (pack (μ, y)) = (μ, y)

namespace Pattern.Batch

variable {V D J : Type} {p : Pattern V D J} {U m : ℕ} {ε : ℝ}
    (a : p.Batch U ε m) {r d : ℕ}

def totalShift (μ : MetaRows r m) : Obar.Pair :=
  ∑ᶠ i, (a.ticket (μ i)).shift

def total (μ : MetaRows r m) (e : Links V J) : ℕ :=
  ∑ᶠ i, (a.ticket (μ i)).load e

lemma fits [Finite V] [Finite J] (μ : MetaRows r m) :
    p.Fit U ε (r*m) (a.totalShift μ) (a.total μ) :=
  Fit.sum fun _ => (a.ticket _).fit

def Check (b : p.Bin U) (s : Shift d) (μ : MetaRows r m) : Prop :=
  a.totalShift μ = offset s ∧ ∀ e, b.widths e = a.total μ e / (r*m) + 2

structure Rig (r : ℕ) (x : D → ℕ) where
  cut (i : D) : Slot (x i) → Fin r → Slot (scale m p.want i)
  inj i : Function.Injective (cut i)
  rewire i : Rewire (cut i)
  codec (b : p.Bin U) (e : Links V J) :
    Codec (fun t => (a.ticket t).load e) r (m*U) (scale (r*m) b.widths e)

namespace Rig

variable {a} {x : D → ℕ} (g : Rig a r x) (c : p.Bin U)

def slice (u : Pegs x) (i : Fin r) : Pegs (scale m p.want) :=
  fun e b => g.cut e (u e b) i

/-- Decoded supply pegs. -/
abbrev Box (V J : Type) (r m U : ℕ) :=
  Links V J → Bool → Contents r m (m*U)

def decode (z : Pegs (scale (r*m) c.widths)) : Box V J r m U :=
  fun e b => (g.codec c e).unpack (z e b)

def slots (t : Box V J r m U) (i : Fin r) :
    Pegs (fun _ : Links V J => m*U) :=
  fun e b => (t e b).2 i

def metadata (v : V) (t : Box V J r m U) : MetaRows r m :=
  (t (.inr (v,v)) false).1

def Valid (s : Shift d) (v : V) (z : Pegs (scale (r*m) c.widths)) (t : Box V J r m U) :
    Prop :=
  a.Check c s (metadata v t) ∧
  ∀ e b, p.supply e b = v →
    (t e b).1 = metadata v t ∧
    (g.codec c e).pack (t e b) = z e b

def localEntry (s : Shift d) (v : V)
    (u : Pegs x) (z : Pegs (scale (r*m) c.widths)) (t : Box V J r m U) : ℤ :=
  iv (g.Valid c s v z t) *
    ∏ᶠ i, (a.ticket (metadata v t i)).gates.table v (g.slice u i) (slots t i)

def gates (s : Shift d) : Gates p.demand p.supply x (scale (r*m) c.widths) where
  table v u z := g.localEntry c s v u z (g.decode c z)
  bound v u z := by
    unfold localEntry iv
    split
    · rw [one_mul, FS.abs_prod]
      exact (FS.prod_le (fun _ => abs_nonneg _) fun _ => Gates.bound ..).trans (by simp)
    · simp
  agree := by
    intro v u u' z z' hu hz
    have e i b (hv : p.supply i b = v) : g.decode c z i b = g.decode c z' i b :=
      congrArg _ (hz i b hv)
    have me : metadata v (g.decode c z) = metadata v (g.decode c z') :=
      congrArg Prod.fst (e (.inr (v,v)) false rfl)
    unfold localEntry Valid
    rw [me]
    refine congrArg₂ _ (congrArg iv (propext (and_congr_right (fun _ => ?_)))) (finprod_congr ?_)
    · refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun hv => ?_
      rw [e i b hv, hz i b hv]
    · intro i
      apply Gates.agree
      · intro j b hv
        unfold slice
        rw [hu j b hv]
      · intro j b hv
        unfold slots
        rw [e j b hv]

lemma valid_of_ne {s : Shift d} {v u z} (h : (g.gates c s).table v u z ≠ 0) :
    g.Valid c s v z (g.decode c z) := by
  by_contra hn
  exact h (by simp [gates, localEntry, hn])

lemma charge [Finite V] [Finite J] {s : Shift d} {v u z}
    (h : (g.gates c s).table v u z ≠ 0) :
    p.charge (scale (r*m) c.widths) ≤ (r*m : ℕ) * p.fund + ε * level (offset s) := by
  have ⟨eq, widths⟩ := (g.valid_of_ne c h).1
  rw [← eq]
  exact (a.fits _).rounded_charge c widths

end Rig

end Pattern.Batch

end OAI.Geometry.Langlands.EF.Currency
