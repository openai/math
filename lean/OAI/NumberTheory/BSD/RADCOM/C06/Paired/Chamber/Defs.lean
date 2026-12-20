module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Paired
open Filter Topology

/-- Geometry parameters on one side. -/
structure Chamber where
  B : Box
  ry : ℚ
  rz : ℚ
  e : ℝ

namespace Chamber

variable (k : Chamber)

/-- Vertical scale. -/
def s : ℚ := k.ry ^ 2

/-- Horizontal scale. -/
def c : ℚ := k.rz ^ 2

/-- Conditions at a finite stage. -/
structure Good : Prop where
  mass_pos : 0 < k.B.mass
  mass_le : k.B.mass ≤ 1
  ry_pos : 0 < k.ry
  rz_pos : 0 < k.rz
  scale : k.c ≤ k.B.nuLo * k.s
  level : k.e < k.c
  quarter : k.B.nuHi * (k.s / 4 : ℝ) + (k.c / 4 : ℝ) ≤ k.e - k.B.nuHi * k.B.h

/-- Alignment for a crossing, doubling the thickness. -/
structure Double (upper : Chamber) (p : Nat.Primes) : Prop where
  root : upper.ry = k.ry
  band : k.B.band.translate (logPrime p) = upper.B.band
  thick : upper.B.h = 2 * k.B.h

/-- Shrinking conditions.

Rates:
* s,c → 0;
* `νLo * (h / ℓ + s A)` → 0 for any fixed `A` (packet bound);
* `νHi*s/c` → 1 (thus ratio at νLo too);
* `(e - νHi*h)/c` → 1.
-/
structure Shrinks (L : Filter ℕ) (K : ℕ → Chamber) : Prop where
  good : ∀ᶠ i in L, (K i).Good
  s : Tendsto (fun i => ((K i).s : ℝ)) L (𝓝 0)
  c : Tendsto (fun i => ((K i).c : ℝ)) L (𝓝 0)
  packet (A : ℝ) :
    Tendsto (fun i => (K i).B.nuLo * ((K i).B.h / (K i).B.ell + (K i).s * A)) L (𝓝 0)
  ratio :
    Tendsto (fun i => (K i).B.nuHi * (K i).s / (K i).c) L (𝓝 1)
  low :
    Tendsto (fun i => ((K i).e - (K i).B.nuHi * (K i).B.h) / (K i).c) L (𝓝 1)

variable {k}

lemma Good.s_pos (g : k.Good) : 0 < k.s := pow_pos g.ry_pos _

lemma Good.c_pos (g : k.Good) : 0 < k.c := pow_pos g.rz_pos _

lemma Good.s_pos' (g : k.Good) : 0 < (k.s : ℝ) := Rat.cast_pos.mpr g.s_pos

lemma Good.c_pos' (g : k.Good) : 0 < (k.c : ℝ) := Rat.cast_pos.mpr g.c_pos

lemma Good.low_pos (g : k.Good) : 0 < k.e - k.B.nuHi * k.B.h := by
  have := g.s_pos'
  have := g.c_pos'
  apply lt_of_lt_of_le _ g.quarter
  positivity

lemma Good.level_pos (g : k.Good) : 0 < k.e :=
  g.low_pos.trans_le (sub_le_self _ (by positivity))

namespace Double
variable {k' : Chamber} {p : Nat.Primes}

lemma scale (d : k.Double k' p) : k'.s = k.s := by
  rw [s, s, d.root]

lemma band_one (d : k.Double k' p) :
    k.B.band.translate (↑(1 : ℤ) * logPrime p) = k'.B.band := by
  simpa using d.band

lemma mass (d : k.Double k' p) : k'.B.mass = 2 * k.B.mass := by
  rw [Box.mass, Box.mass, d.thick, ← d.band, Band.ell_translate, mul_assoc]

lemma duration (d : k.Double k' p) (g : k.Good) :
    ∃ t, 0 < t ∧ Box.Aligned p t k'.B k.B := by
  have h : k.B.h < k'.B.h := by
    rw [d.thick]
    linarith [k.B.mass_pos.mp g.mass_pos]
  refine ⟨_, ?_, ⟨⟨1, d.band_one⟩, h.le, le_rfl⟩⟩
  have := logPrime_pos p
  have := sub_pos.mpr h
  positivity

end Double
end Chamber
end OAI.NumberTheory.BSD.RADCOM.Paired
