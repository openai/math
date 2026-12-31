module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips.Direct
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Diagonal and tagged direct sum rules: rectangular arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {good : C → Prop}

variable {S P : Type} [Finite P]

def tariff {L : P → Type} (s : ∀ i, L i → ℝ) (a : ∀ i, L i) : ℝ :=
  ∑ᶠ i, s i (a i)

theorem tariff_ok (r : P → S) {L : P → Type} (s : ∀ i, L i → ℝ) :
    (pins L r).LocalSum (tariff s) :=
  .pi fun _ => .single ..

theorem pins_on (r : P → S) {w : Finset S} (h : ∀ i, r i ∈ w) (L : P → Type) :
    (pins L r).On w := by
  intro z hz a b
  rw [pins_eq]
  exact fun i e => False.elim (hz (e ▸ h i))

theorem map_pins {T : Type} (r : P → S) (f : S → T) (L : P → Type) :
    (pins L r).map f = pins L (f ∘ r) := by
  ext z a b
  simp [pins_eq]
  exact ⟨fun h i e => h (r i) e.symm i rfl, fun h x hx i e => h i (by rw [← e,hx])⟩

variable {p : Price C H} {I : Type} [Finite I]

namespace Rect

variable (hp : p.Law good)
include hp

open Classical in
theorem diagonal [Nonempty I] [Nonempty P] (r : P → H × ℝ)
    {w : Finset (H × ℝ)} (hw : ∀ z, z ∈ w ↔ z ∈ Set.range r) :
    p.val .one .one (pins (fun _ => I) r) 0
      (fun a => if ∃ i, a = fun _ => i then aid _ else 0) =
        ↑(p.width w * Real.log (Nat.card I)) := by
  obtain ⟨i⟩ := ‹Nonempty P›
  have ne : w.Nonempty := ⟨r i,(hw _).mpr (Set.mem_range_self i)⟩
  let tag : I → P → I := fun j _ => j
  have h : Allowed good .one .one (.diag w ne) 0 (fun _ : I => aid _) :=
    ⟨by rintro ⟨⟩, by rintro ⟨⟩, .const 0, fun _ => .id _⟩
  rw [← hp.diag w ne]
  refine hp.pad h tag (fun _ _ e => congrFun e i) ?_ (.const 0) (fun _ => rfl)
    (fun a => ite_eq_left ⟨a,rfl⟩) (fun a k => ite_eq_right fun ⟨_,e⟩ => k ⟨_,e.symm⟩)
  intro z a b
  rw [pins_eq]
  change _ ↔ (z ∈ w → a = b)
  rw [hw]
  exact ⟨fun g ⟨j,e⟩ => g j e.symm,fun g j e => g ⟨j,e.symm⟩⟩

variable (A B : Chorus C I) (r : P → H × ℝ)
    {L : I → P → Type} [∀ i j, Finite (L i j)]

abbrev blockLeg (L : I → P → Type) (k : P) := Σ i, L i k

abbrev blockLabel (z : Σ i, ∀ k, L i k) : ∀ k, blockLeg L k :=
  fun k => ⟨z.1,z.2 k⟩

/-- Literal array direct sum: each small leg's index set is a disjoint union,
retaining scores per leg. `paste` adds, at label `blockLabel (i,a)`,
the respective summands' entries, padded on wires with projections/inclusions.
(The formula with sigma handles also the case of no small legs: in that
case it adds all summands at the only possible label.) -/
theorem direct (ha : A.Ready p good) (hb : B.Ready p good)
    (s : ∀ i k, L i k → ℝ) (f : A.Vecs B (fun i => ∀ k, L i k))
    (hf : ∀ i a, Runs (A.wire i) (B.wire i) (f i a))
    {w : Finset (H × ℝ)}
    (ne : w.Nonempty)
    (hw : ∀ z, z ∈ w ↔ A.Hit z ∨ B.Hit z ∨ z ∈ Set.range r) :
    let F := pins (blockLeg L) r
    let t := tariff (fun k (i : blockLeg L k) => s i.1 k i.2)
    let g := A.paste B f blockLabel
    Allowed good A.ports B.ports F t g ∧
      p.val A.ports B.ports F t g =
        Tensor.soft (p.width w) (fun i =>
          p.val (A.wire i) (B.wire i) (pins (L i) r) (tariff (s i)) (f i)) := by
  intro F t g
  have all (k) : r k ∈ w := (hw _).mpr (.inr (.inr (Set.mem_range_self _)))
  refine Chorus.tagged_price A B hp ha hb (fun i =>
    ⟨fun j => (ha j).blocks _,fun j => (hb j).blocks _,tariff_ok r (s i),hf i⟩)
    ?_ (tariff_ok ..) (fun _ _ => rfl)
  refine ⟨ne, fun j => (hw _).mpr (.inl ⟨_,rfl⟩), fun j => (hw _).mpr (.inr (.inl ⟨_,rfl⟩)),
    fun _ => pins_on r all _, pins_on r all _, ?_, fun z h =>
      ((hw z).mp h).imp_right (fun k => k.imp_right ?_)⟩
  · intro z i a b; simp [F,pins_eq,blockLabel]
  · rintro ⟨j,hj⟩ u v e
    rw [pins_eq] at e
    exact congrArg (fun a : blockLeg L j => a.1) (e j hj.symm)

end Rect

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Clips
