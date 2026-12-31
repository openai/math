module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeBase
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi
import OAI.NumberTheory.Langlands.Tensor.Count

/-!
# Tagged sum of jobs and its word types
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Envelope

structure Pool (H : Type) [Zero H] (good : C → Prop) (A B : Ports C) where
  I : Type
  [fin : Finite I]
  x : I → Job H A B
  w : Finset (H × ℝ)
  pos : w.Nonempty
  source : A.Good good
  target : B.Good good
  left : A.On w
  right : B.On w
  onW i : (x i).F.On w
  ok i : (x i).Ok good

attribute [instance] Pool.fin

namespace Pool

variable (d : Pool H good A B)

abbrev total : Job H A B where
  L := Σ i, (d.x i).L
  F := .direct d.w d.pos _ d.onW
  s := fun z => (d.x z.1).s z.2
  f := fun z => (d.x z.1).f z.2

lemma ok_total : d.total.Ok good :=
  ⟨d.source, d.target,
    .direct _ d.pos d.onW (fun i => (d.ok i).scores),
    fun z => (d.ok z.1).runs z.2⟩

abbrev Word (r : Shape) := r.pos → d.I

variable {r : Shape}

/-- Type is single-site sector. -/
def types (j : d.Word r) := (Format.single ()).sector j

abbrev Types (r : Shape) := Set.range (d.types (r := r))

def sort (j : d.Word r) : d.Types r := ⟨d.types j, j, rfl⟩

lemma card_types (r : Shape) : Nat.card (d.Types r) ≤ (Nat.card r.pos + 1)^Nat.card d.I := by
  exact (Format.single ()).card_sector_le r.pos

lemma sort_eq {j k : d.Word r} :
    d.sort k = d.sort j ↔ ∃ e : Equiv.Perm r.pos, ∀ i, k i = j (e i) := by
  constructor
  · intro h
    have h : d.types k = d.types j := congrArg Subtype.val h
    have hk : k ∈ d.types j := h ▸ Format.mem_sector_self _ _
    simpa using hk ()
  · rintro ⟨e, he⟩
    refine Subtype.ext (Format.sector_eq ?_)
    exact fun _ => ⟨e, fun i => by rw [he]⟩

abbrev Words (t : d.Types r) := {j // d.sort j = t}

instance (t : d.Types r) : Nonempty (d.Words t) := by
  obtain ⟨_, j, rfl⟩ := t
  exact ⟨⟨j, rfl⟩⟩

abbrev tag (r : Shape) (j : (d.total.pow r).L) : d.Word r :=
  fun i => (j i).1

def atType (t : d.Types r) : Set (d.total.pow r).L :=
  {j | d.sort (d.tag r j) = t}

lemma box (t : d.Types r) : (d.total.pow r).F.IsBox (d.atType t) := by
  intro j hj
  obtain ⟨z, hz⟩ := d.pos
  obtain ⟨k, hk, h⟩ := hj z
  have eq : d.tag r j = d.tag r k :=
    funext fun i => Format.direct_eqAt_tag _ d.pos _ d.onW _ _ _ hz (h i)
  exact (congrArg d.sort eq).trans hk

lemma sector_subset (j : (d.total.pow r).L) :
    d.total.F.sector j ⊆ d.atType (d.sort (d.tag r j)) := by
  intro k hk
  obtain ⟨z, hz⟩ := d.pos
  obtain ⟨e, h⟩ := hk z
  exact d.sort_eq.mpr ⟨e, fun i => Format.direct_eqAt_tag _ d.pos _ d.onW _ _ _ hz (h i)⟩

abbrev atWord (j : d.Word r) := Job.pack r (fun i => d.x (j i))

/-- Put the labels of a fixed word into the total job's power, after permutation. -/
def stamp (j : d.Word r) (e : Equiv.Perm r.pos) (k : (d.atWord j).L) :
    (d.total.pow r).L := fun i => ⟨_, k (e i)⟩

lemma stamp_range (j : d.Word r) (e : Equiv.Perm r.pos) (l : (d.total.pow r).L) :
    l ∈ Set.range (d.stamp j e) ↔ d.tag r l = j ∘ e := by
  constructor
  · rintro ⟨_, rfl⟩
    rfl
  · intro h
    have : d.tag r (l ∘ e.symm) = j := by
      funext i
      simpa [tag] using congrFun h (e.symm i)
    subst j
    refine ⟨(fun i => (l (e.symm i)).2), ?_⟩
    funext i
    exact congrArg l (e.symm_apply_apply i)

lemma stamp_loc (j : d.Word r) (e : Equiv.Perm r.pos) (z k l) :
    (d.total.pow r).F.eqAt z (d.stamp j e k) (d.stamp j e l) ↔ (d.atWord j).F.eqAt z k l := by
  simp only [Job.pow, Job.pack, total, stamp, atWord, Format.pi_eqAt, Format.direct_eqAt_same]
  symm
  exact e.surjective.forall

end Pool
end Envelope

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
