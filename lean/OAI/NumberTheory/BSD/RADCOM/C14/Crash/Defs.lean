module

public import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Load
public import OAI.NumberTheory.ShaFiniteness.Edge.Bound
public import OAI.NumberTheory.ShaFiniteness.Tensor.Block
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Crash
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

def encode : ℕ × Bool ≃ ℕ := by
  let := Denumerable.ofEncodableOfInfinite (ℕ × Bool)
  exact Denumerable.eqv _

/-- Both rails of a slot set. -/
def zone (s : Set ℕ) : Set ℕ := {n | (encode.symm n).1 ∈ s}

/-- Fresh rails. -/
def fresh (s : Set ℕ) : Set ℕ := {n | (encode.symm n).1 ∈ s ∧ (encode.symm n).2 = true}

/-- Permute the slots of the rails. -/
def relabel (π : Equiv.Perm ℕ) : Equiv.Perm ℕ :=
  encode.symm.trans ((π.prodCongr (Equiv.refl Bool)).trans encode)

def Swap (π : Equiv.Perm ℕ) : Prop :=
  {i | π i ≠ i}.Finite ∧ Function.Involutive π

universe u

/-- Game structure on the shelf lattice L. -/
structure Arena (ι : Type) (L : Type u) [RankLat L] where
  blk : BlockSystem L
  gen : Load → F L
  ok : ℕ → F L → Prop
  hit : Finset ℕ → ι → RIso L L

variable {ι : Type} {L : Type u} [RankLat L]

def run (e : RIso L L) (y : F L) : F L := pushF e y

namespace Arena
variable (T : Arena ι L)

/-- Swap realized on flags. -/
structure Switch (π : Equiv.Perm ℕ) (e : RIso L L) : Prop where
  inv : Function.Involutive (run e)
  on {s y} : T.blk.On s y → T.blk.On (relabel π '' s) (run e y)
  gen (c) : run e (T.gen c) = T.gen (c.perm π)
  ok {j y} : T.ok j y → T.ok (π j) (run e y)
  hit (s k y) : run e (run (T.hit s k) y) =
    run (T.hit (s.map π.toEmbedding) k) (run e y)

open scoped unitInterval

/-- Structural hypotheses. The hit actions live on (and freely update on)
the indicated slots. OK sets need not be closed; all final witnesses are
actual members. -/
structure Sound : Prop where
  gen_center (c) : len (T.gen c) = 0
  gen_size (c) : size (T.gen c) ^ 2 = c.v
  gen_cap (c) : Capped (T.gen c)
  gen_on (c) : T.blk.On (fresh c.s) (T.gen c)
  gen_scale (c) {t : ℝ} : 0 < t → T.gen (c.scale t) = dil t (T.gen c)
  gen_add {c d : Load} : Disjoint c.s d.s → T.gen (c+d) = cadd (T.gen c) (T.gen d)
  hit_on {s : Finset ℕ} {k A y} : zone s ⊆ A →
    (T.blk.On A (run (T.hit s k) y) ↔ T.blk.On A y)
  hit_fix {s : Finset ℕ} {k A y} : Disjoint (zone s) A →
    T.blk.On A y → run (T.hit s k) y = y
  hit_comm {s t k l} : Disjoint s t → Commute (T.hit s k) (T.hit t l)
  hit_union {s t k} : Disjoint s t → T.hit (s∪t) k = T.hit s k * T.hit t k
  ok_chord {j y z} : T.ok j y → T.ok j z → ∀ t : I, T.ok j (chord y z t)
  ok_hit {j s k y} : j ∉ s → (T.ok j (run (T.hit s k) y) ↔ T.ok j y)
  switch {π} : Swap π → ∃ e, T.Switch π e

def root (c : Load) (y : F L) : F L := cadd y (T.gen c)
def endpoint (c : Load) (y : F L) (k : ι) : F L := run (T.hit c.s k) y

variable [Fintype ι] [Nonempty ι]

def join (c : Load) (y : F L) : F L :=
  Finset.univ.sup' Finset.univ_nonempty (T.endpoint c y)

@[money_unfold] def tol (p : Param) := 1 / p.P ^ 12000
@[money_unfold] def temp (p : Param) := 1 - 2 * (1 / p.P ^ 3000)

/-- Motion and exponential tests. -/
structure Pass (p : Param) (η : ℝ) (c : Load) (y : F L) : Prop where
  motion (k : ι) :
    dist (T.root c y) (run (T.hit c.s k) (T.root c y)) ^ 2 ≤ tol p ^ 2 * c.v
  bnd {t : ℝ} : 0 < t → (∀ j ∈ c.s, t * c.w j ≤ η) → t^2 * c.v ≤ p.P^2000 →
    Edge.Bnd (dil t (T.root c y)) (dil t (T.join c y)) (temp p) (t^2 * c.v / 2 + p.P)

/-- Good actual witness at a load. -/
structure Good (p : Param) (η : ℝ) (c : Load) (y : F L) : Prop where
  centered : len y = 0
  capped : Capped y
  support : ∃ s : Finset ℕ, T.blk.On (zone s \ fresh c.s) y
  ok (j) : j ∈ c.s → T.ok j (dil (c.w j)⁻¹ y)
  pass (d : Load) : d.Sub c → d.s.Nonempty → T.Pass p η d y


/-- Seed witnesses at each nonempty load, with variance bound relative to
a (potentially large!) spectator flag. -/
def Seed (p : Param) (η : ℝ) : Prop :=
  ∀ c : Load, c.s.Nonempty → ∃ y z : F L, T.Good p η c y ∧
    (∃ s : Finset ℕ, Disjoint c.s s ∧ T.blk.On (zone s) z) ∧
    dist y z ^ 2 ≤ p.X^20 * c.v

end Arena

/-- Abstract collision theorem. -/
class Impact : Prop where
  close {ι : Type} [Fintype ι] [Nonempty ι]
      {L : Type u} [RankLat L] {T : Arena ι L} {p : Param} {η : ℝ} :
    Real.log (Fintype.card ι) ∈ Set.Icc (p.P^95) (p.P^105) →
    0 < η → T.Sound → T.Seed p η →
    ∃ (k l : ι) (j : ℕ) (y : F L), k ≠ l ∧ T.ok j y ∧
      dist (run (T.hit {j} k) y) (run (T.hit {j} l) y) ≤ 1 / p.P^4

end OAI.NumberTheory.BSD.RADCOM.C14.Crash
