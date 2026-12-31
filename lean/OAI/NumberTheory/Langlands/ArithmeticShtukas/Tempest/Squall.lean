module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

/-!
# Cloud parameters at the successor of the chosen stage

Syntax only. Law criterion `Capsule` later.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

section
variable {N : ℕ} (h : Stage N) (hs : h.size < N)

/-- The old tail, in the new packet indexing. -/
abbrev px : (h.next hs).Packet := Fin.castSucc h.tail

/-- The new tail (peel apart from `px`). -/
abbrev py : (h.next hs).Packet := Fin.last h.size

/-- Carry all old axes across (old tail lands in `px`). -/
abbrev more : h.Axis ↪ (h.next hs).Axis :=
  ⟨Option.map Fin.castSucc, Option.map_injective (Fin.castSucc_injective _)⟩

theorem px_ne_py : px h hs ≠ py h hs :=
  Fin.castSucc_ne_last _

theorem merge_x : h.merge (px h hs) = h.tail := h.merge_castSucc _
theorem merge_y : h.merge (py h hs) = h.tail := h.merge_last

theorem more_range (j : (h.next hs).Axis) :
    j ∈ Set.range (more h hs) ↔ j ≠ some (py h hs) := by
  constructor
  · rintro ⟨(_ | k),rfl⟩
    · intro hj; cases hj
    · exact fun hj => Fin.castSucc_ne_last k (Option.some.inj hj)
  · cases j with
    | none => exact fun _ => ⟨none, rfl⟩
    | some j =>
      change Fin (h.size + 1) at j
      induction j using Fin.lastCases with
      | last => exact fun hj => False.elim (hj rfl)
      | cast k => exact fun _ => ⟨some k, rfl⟩

end

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

/-- Joint chamber design and diagonal tie (fixed assignment for the induction step). -/
structure Cumulus (W : Hanger g) (S : Finset Nat.Primes)
    (h : Stage g.d.N) (hs : h.size < g.d.N) where
  can : (W.lock S).CanFold
  k : (W.gsys S (h.next hs)).Spec (W.gsys S h)
  σ : SpoolData W.bg.N.op
  stage : Diagonal.Stage σ W.store
  weather : Diagonal.Sky stage (stockOf (W.gdress S (h.next hs))) (stockOf (W.gdress S h))
  pier {M : Type} (A : UFrame M) : Pier stage (yachtOf (W.gdress S h)) A

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

/-- Exact raw harbor used for the whole era. -/
@[instance_reducible] def d : Harbor W.M
    (W.gsys S (h.next hs)).op (W.gsys S h).op c.σ where
  seed := W.seed
  test := W.test
  g := W.gdress S (h.next hs)
  h := W.gdress S h
  k := c.k.op
  i := ((W.lock S).reindex (more h hs)).op
  s := c.stage
  sky := c.weather
  pier := c.pier

/-- Angle indices (common to every chamber). -/
abbrev Ang := c.d.s.I

/-- Angle frame. -/
abbrev U := c.d.s.U

/-- Geometric rule for the diagonal knot. -/
abbrev Axes :=
  ∀ j {X} (t : (W.lock S).unary.pred X),
    c.k.sp ((W.lock S).axis j t) =
      (W.lock S).axis (Option.map h.merge j) t

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
