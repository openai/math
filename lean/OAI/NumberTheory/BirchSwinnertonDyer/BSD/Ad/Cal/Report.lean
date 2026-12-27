module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.State
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.MarchDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Rank

/-!
# Comparison interface

For the arithmetic endgame. The comparison theorem (`Compare.lean`)
asserts `CanCompare`, i.e. rank matches for arbitrary packet targets
and labels, in grids supplied by the client. In use:

* Take common grid constants by `exists_frame`.
* Choose schedule (ultrafilter and dyadic scales), arc height,
  band and test subgroups.
* `Win` gives the ambient worlds at those scales and approximations
  to the Galois targets. Then use `exists_frame` to supply actual
  Hodge grids in those worlds.
* `Win` now gives branch phases and turns and compares ranks on
  the transformed subgroups.

Thus ultimately the comparison is asserted on some grids, phases
and Galois approximations, simultaneously on all given packets and
tests. This file specifies the exact dependences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal

open _root_.Filter Filter Topology Door Common.TruncPath Macro

variable (v : Ultrafilter ℕ) (m : ℕ → ℕ)

/-- Macro setup with literal ultrafilter and dyadic schedule. -/
def dial (hm : Tendsto m v atTop) (s : ℕ → Ambient) : Macro ℕ where
  u := v
  s n := ⟨s n, 2 ^ m n, by positivity⟩
  large := (tendsto_pow_atTop_atTop_of_one_lt (by decide)).comp hm

section

variable (hm : Tendsto m v atTop) (s : ℕ → Ambient)

lemma dial_u : (dial v m hm s).u = v := rfl

lemma dial_k (n) : ((dial v m hm s).s n).k = 2 ^ m n := rfl

lemma dial_dy (he : ∀ n, Even (m n)) : (dial v m hm s).Dy := by
  apply Eventually.of_forall
  intro n
  obtain ⟨p,hp⟩ := he n
  exact ⟨p,by rw [dial_k,hp,pow_add,sq]⟩

end

abbrev Canvas (e : Macro ℕ) := ℤ → ℤ → e.Roll Span.core (Fin 2)

variable {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a) (q : b.J → Quill)

variable {e : Macro ℕ}

/-- Hodge assignment at specified positions. -/
def ink (W : Canvas e) (u : ℕ → Position b) : e.Roll Span.core (b.I × Fin 2) :=
  (Roll.multi (fun i => W (b.w i) (-b.w i))).turn (fun n => b.g (u n))

lemma ink_points (W : Canvas e) (τ : ℕ → ℂ) :
    ink b W (fun n => b.points q (τ n)) =
      (Roll.multi (fun i => W (b.w i) (-b.w i))).turn (fun n => b.frame q (τ n)) := rfl

abbrev Test (T : ℕ → Tile) := ∀ n, AddSubgroup ((T n).mail b.I)

def moved (T : ℕ → Tile) (p : ℕ → ℤ) (g : ℕ → L.G) (H : Test b T) : Test b T :=
  fun n => (H n).map (move b (T n) (p n) (g n))

/-- Rank of the Hodge state on a moved test. Uses *normalized*
rank (`Macro.Obj.rank`, i.e. full wire capacity = log-size). -/
def imprint (T : ℕ → Tile) (W : Canvas e) (τ : ℕ → ℂ)
    (p : ℕ → ℤ) (g : ℕ → L.G) (H : Test b T) : Dim e.full.u :=
  ((ink b W (fun n => b.points q (τ n))).restrict (fun n _ => (T n).B)).rank
    Span.core.lo Span.core.hi (fun j => moved b T p g H j.1)

def Painted (N : ℤ) (C : ℝ) (W : Canvas e) : Prop :=
  Grid N C W ∧ ∃ M : e.Roll Span.core (Fin 2), M.Step ∧ M.full = (W 0 0).full

/-- Congruence in forward and inverse batch matrices. -/
structure NearGal (d : ℕ) (y x : L.G) : Prop where
  fwd : (PadicInt.toZModPow d).mapMatrix (b.gal y) =
    (PadicInt.toZModPow d).mapMatrix (b.gal x)
  inv : (PadicInt.toZModPow d).mapMatrix (b.gal y⁻¹) =
    (PadicInt.toZModPow d).mapMatrix (b.gal x⁻¹)

/-- Comparison at fixed parameters and precision, uniform in
schedule, packets and tests. -/
def Win (U : OpenSubgroup L.G) (N : ℤ) (C : ℝ) (l r : ℕ) (c β ξ : ℝ) : Prop :=
  ∀ (v : Ultrafilter ℕ) (m : ℕ → ℕ) (hm : Tendsto m v atTop),
    let T : ℕ → Tile := fun n => ⟨l,r,m n⟩
    ∀ {I J : Type} [Finite I] [Finite J] (x : I → ℕ → U) (H : J → Test b T),
      ∃ (s : I → ℕ → Ambient) (g : I → ℕ → U),
        (∀ i n, NearGal b ⌊ξ * m n⌋₊ (g i n) (x i n)) ∧
        ∀ W : ∀ i, Canvas (dial v m hm (s i)), (∀ i, Painted N C (W i)) →
          ∃ (τ : I → ℕ → ℂ) (p : I → ℕ → ℤ),
            (∀ i n, IsPhase (T n) c β (τ i n)) ∧
            (∀ i i' j, imprint b q T (W i) (τ i) (p i) (fun n => g i n) (H j) =
              imprint b q T (W i') (τ i') (p i') (fun n => g i' n) (H j))

def CanCompare : Prop :=
  ∀ {L : Latch} {t : Tip L.U} {a : Arc t.base L.one}
    (b : Batch L t a) (q : b.J → Quill),
    ∃ U₀ : OpenSubgroup L.G, ∀ U : OpenSubgroup L.G, U ≤ U₀ →
      ∀ N : ℤ, 1 ≤ N → (∀ i, b.w i ∈ Set.Icc (-N) N) →
      ∀ C : ℝ, 0 < C →
      ∀ l r : ℕ, resolution N ≤ l → resolution N ≤ r →
      ∀ c β : ℝ, 0 < c → β ∈ Set.Ioc (0:ℝ) 1 →
      ∃ ξ > 0, Win b q U N C l r c β ξ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal
