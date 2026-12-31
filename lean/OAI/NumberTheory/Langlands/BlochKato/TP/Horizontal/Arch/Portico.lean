module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Defense
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp.Rack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Plectrum
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.CXMap

/-!
# The arch portico: marker read formula

This file decouples a measurement argument from the eventual codomain
(the REC volume). A seat is a family of maps from the copies of the
lamp, already braided, reading per our formula. `pullback` simply uses
left-inverse tests per block to descend vanishing of a seated sum to
vanishing on a block. The tests don’t have to intertwine.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch

open Studio Aura Scale CX

/-- Depth retained by reads. -/
structure Draught (I : Batch) (K : Type) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (S : Finset (Place ℚ)) (t : ℕ → ℝ → HD I K) (h : HB I) : Prop where
  tall (D : ℝ) : HB.const I D ≤ h
  level (x δ) : -badge S x h ≤ t x δ
  retained : ∃ v ∈ S, ∀ x δ D, 1 ≤ D → D ≤ δ → t x δ ≤ -pun x v (HB.const I D)

section Split

variable {K d J : Type} [Group K] [Fintype J]
    {χ : Chime K d} {C : Choir K d J} {U : K → Matrix J J ℝ}
variable {D Λ : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    [Ring Λ] {F : Fabric Λ D}

private lemma test_read (hc : C.Sound χ U)
    {σ : ℝ →+* F.Op F ∅ 0} {t : D}
    (w : ∀ b, Fin (C.wide b) → (F.slot ∅ t).H 1)
    (zero : ∑ b, cxMap ((C.ins b).map σ) t (w b) = 0)
    (b : C.B) : w b = 0 := by
  have h := congrArg (cxMap ((C.test b).map σ) t) zero
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)] at h
  · rwa [← LinearMap.comp_apply, ← cxMap_mul, ← Matrix.map_mul, hc.hit,
      Matrix.map_one _ (map_zero σ) (map_one σ), cxMap_one] at h
  · intro i _ ne
    rw [← LinearMap.comp_apply, ← cxMap_mul, ← Matrix.map_mul, hc.miss ne.symm,
      Matrix.map_zero _ (map_zero σ), cxMap_zero, LinearMap.zero_apply]

end Split

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] [DecidableEq d] {R : Rates K} {A : Aura K} {χ : Chime K d}
variable {I : Batch} {s : A.Shines R} {a : A.Alloy} {q : QBatch I} {S : Finset (Place ℚ)}
variable {r : A.Rink R χ} (g : r.Goalie s a q S)

variable {J : Type} [Fintype J] (C : Choir K d J)
variable {V : Type} [AddCommGroup V] [Module A.Z.R V]

variable {t : ℕ → ℝ → HD I K} {h : HB I}

/-- Lamp maps reading as injected marker columns. -/
def Seated (active : Set ℕ)
    (z : Draught I K S t h) (peek : ∀ x δ, V →ₗ[A.Z.R] J → ((A.dust I).X.slot ∅ (t x δ)).H 1)
    (σ : ℝ →+* (A.dust I).X.Op (A.dust I).X ∅ 0)
    (map : ∀ b, Fin (C.copies b) → r.lamp.X →ₗ[A.Z.R] V) : Prop :=
  ∀ b k l, ∀ x ∈ active, ∀ δ, peek x δ (map b k l) =
    cxMap ((C.ins b).map σ) _ (fun i =>
      ((A.dust I).X.up ∅ (z.level x δ)).H 1 (g.fund x (pick C b k i) h (r.lamp.insert I l)))

variable {C g} (map : ∀ b, Fin (C.copies b) → r.lamp.X →ₗ[A.Z.R] V)

def combine : r.lamp.Rack C →ₗ[A.Z.R] V :=
  ∑ b, ∑ k, map b k ∘ₗ LinearMap.proj k ∘ₗ LinearMap.proj b

variable {map}
variable {active : Set ℕ} {z : Draught I K S t h}
variable {peek : ∀ x δ, V →ₗ[A.Z.R] J → ((A.dust I).X.slot ∅ (t x δ)).H 1}
variable {σ : ℝ →+* (A.dust I).X.Op (A.dust I).X ∅ 0}

lemma pullback {U} (hc : C.Sound χ U)
    (seat : Seated g C active z peek σ map)
    {l} {x δ} (hx : x ∈ active)
    (zero : peek x δ (combine map l) = 0)
    (b : C.B) (i : Fin (C.wide b)) :
    ((A.dust I).X.up ∅ (z.level x δ)).H 1
      (∑ k, g.fund x (pick C b k i) h (r.lamp.insert I (l b k))) = 0 := by
  let w (b : C.B) := ∑ k, fun i =>
    ((A.dust I).X.up ∅ (z.level x δ)).H 1 (g.fund x (pick C b k i) h (r.lamp.insert I (l b k)))
  have h : ∑ b, cxMap ((C.ins b).map σ) _ (w b) = 0 := by
    rw [← zero]
    simp only [w, map_sum, combine, LinearMap.sum_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun k _ => (seat b k (l b k) x hx δ).symm
  simpa only [w, map_sum, Finset.sum_apply, Pi.zero_apply] using
    congrFun (test_read hc w h b) i

lemma full_rank {p : ℕ} [Fact p.Prime] {M : Rotor K p J} (hc : C.Sound χ M.U)
    (seat : Seated g C active z peek σ map)
    (strong : g.Strong)
    (wide : ∀ x ∈ active, r.active x) :
    ∀ x ∈ active, ∀ ε : ℝ, 0 < ε → ∃ δ, 0 ≤ δ ∧
      (C.rank : ENNReal) ≤ A.Z.length (LinearMap.range (peek x δ ∘ₗ combine map)) +
        ENNReal.ofReal ε := by
  intro x hx ε he
  obtain ⟨v, hv, retain⟩ := z.retained
  choose D hD stop using fun b =>
    strong (wide x hx) hv (fun k => pick_one hc b k (C.first b))
      (pick_first hc b) (Lamp.cap_pos C he)
  obtain ⟨d, hd⟩ := (Set.finite_range D).bddAbove
  refine ⟨max 0 d, le_max_left .., r.lamp.reach C he _ ?_⟩
  intro l hl b
  exact stop b (l b) (z.tall _) (z.level ..)
    (retain _ _ _ (hD b) ((hd (Set.mem_range_self b)).trans (le_max_right ..)))
    (pullback hc seat hx hl b (C.first b))

end OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Arch
