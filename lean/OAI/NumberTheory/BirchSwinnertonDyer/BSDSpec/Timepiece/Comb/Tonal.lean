module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Same


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I : Type}

namespace Chime

/-- The four designated axes. -/
abbrev Quartet (I : Type) := Fin 4 ↪ I

namespace Quartet

variable (q : Quartet I)

def i := q 0
def j := q 1
def k := q 2
def z := q 3

lemma ne_ij : q.i ≠ q.j := q.injective.ne (by decide)
abbrev ij : Edge I := ⟨_, _, q.ne_ij⟩

lemma ne_ik : q.i ≠ q.k := q.injective.ne (by decide)
abbrev ik : Edge I := ⟨_, _, q.ne_ik⟩

lemma ne_iz : q.i ≠ q.z := q.injective.ne (by decide)
abbrev iz : Edge I := ⟨_, _, q.ne_iz⟩

lemma ne_jz : q.j ≠ q.z := q.injective.ne (by decide)
abbrev jz : Edge I := ⟨_, _, q.ne_jz⟩

lemma ne_kz : q.k ≠ q.z := q.injective.ne (by decide)
abbrev kz : Edge I := ⟨_, _, q.ne_kz⟩

lemma ne_jk : q.j ≠ q.k := q.injective.ne (by decide)

lemma through_ij : Spans q.iz q.jz.rev q.ij := ⟨rfl, rfl, rfl⟩
lemma through_ik : Spans q.iz q.kz.rev q.ik := ⟨rfl, rfl, rfl⟩
lemma through_iz : Spans q.ij q.jz q.iz := ⟨rfl, rfl, rfl⟩

end Quartet

variable [Fintype I] (N : Net I X) (q : Quartet I)

/-- Three spokes, width 1 except H for the defect side. -/
def spokes (H K : ℝ) : LM I (End X) :=
  N.wr q.iz 1 0 * N.wr q.jz 1 0 * N.wr q.kz H K

def SmallInput (u : Series I X) : Prop :=
  ∀ᶠ v in N.supp u, ∀ a, v a ∈ Set.Ico (0 : ℝ) 1

/-- Read label values on the second edge by one sample.
Only need the label identity on small inputs; also no requirement
that the sampler be internal (unlike the masks). -/
structure Hear (Y : Bool → LM I (End X)) (H R : ℝ) (m n : ℕ)
    (S : Series I X →+ Series I X) : Prop where
  filtered {u t} : N.Depth u t → N.Depth (S u) t
  band {u} : (∀ᶠ v in N.supp u, v q.i ∈ Set.Ico (-R) R) → S u = u
  viaSlot (u) : S ((N.wr q.ik (1+H) 0).act u) = S u
  left {u} : SmallInput N u → S ((Y false).act u) = m • S u
  right {u} : SmallInput N u → S ((Y true).act u) = n • S u

def MasksAt (e : Edge I) (x : Bool → LM I (End X)) : Prop :=
  ∀ b i, e.Away i → N.Level (x b) (ax i)

structure Sound (x y z : Bool → LM I (End X)) (H R : ℝ) : Prop where
  xy : MasksAt N q.ij x
  yy : MasksAt N q.ik y
  zi (b) : N.Level (z b) (ax q.i)
  cocycle (b K) : spokes N q H K * (x b - y b) = spokes N q H K * z b
  none : ∃ S, Hear N q y H R 0 0 S
  first : ∃ S, Hear N q y H R 1 0 S
  second : ∃ S, Hear N q y H R 0 1 S

end Chime

open Chime

/-- Two masks on the first edge extend to a sounding triangle
for arbitrarily high resolution of the labels. -/
def Net.Chimes [Fintype I] (N : Net I X) (q : Quartet I) : Prop :=
  ∃ x, ∀ R : ℝ, ∃ H > (1 : ℝ), ∃ y z, Sound N q x y z H R

namespace Chime

-- Tools for star equations.
variable [Fintype I] (N : Net I X) (q : Quartet I) (H K : ℝ)

lemma spokes_i : spokes N q H K * N.wr q.iz 1 0 = spokes N q H K := by
  rw [spokes, mul_assoc,
    (N.commute_leaf (e := q.kz) (f := q.iz)
      ⟨q.ne_ik.symm, q.ne_kz⟩ ⟨q.ne_ik, q.ne_iz⟩ ..).eq,
    ← mul_assoc, mul_assoc (N.wr q.iz ..),
    (N.commute_leaf (e := q.jz) (f := q.iz)
      ⟨q.ne_ij.symm, q.ne_jz⟩ ⟨q.ne_ij, q.ne_iz⟩ ..).eq,
    ← mul_assoc (N.wr q.iz ..), N.common]

lemma spokes_j : spokes N q H K * N.wr q.jz.rev 1 0 = spokes N q H K := by
  refine absorb ?_ (N.rev q.jz 1 0 0)
  rw [spokes, mul_assoc,
    (N.commute_leaf (e := q.kz) (f := q.jz)
      ⟨q.ne_jk.symm, q.ne_kz⟩ ⟨q.ne_jk, q.ne_jz⟩ ..).eq,
    ← mul_assoc, mul_assoc (N.wr q.iz ..), N.common]

lemma spokes_k : spokes N q H K * N.wr q.kz.rev H 0 = spokes N q H K :=
  absorb_left _ (N.rev ..)

lemma spokes_ij : spokes N q H K * N.wr q.ij 2 0 = spokes N q H K :=
  absorb (absorb_mul (spokes_j ..) (spokes_i ..))
    (N.triangle q.through_ij (by norm_num) ..)

lemma spokes_ik : spokes N q H K * N.wr q.ik (1 + H) 0 = spokes N q H K :=
  absorb (absorb_mul (spokes_k ..) (spokes_i ..))
    (N.triangle q.through_ik le_rfl ..)

end Chime

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
