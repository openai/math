module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Lens

/-!
# Presentation data

Before matching: independent vertex data at baseline.
For production of a projected comparison; batched.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Filter TP

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

namespace Carousel

open Scale Studio CX

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {I : Batch} {J : Type} {R : Type} [Ring R] {F : Fabric R (HD I K)}
  {S : Finset (Place ℚ)}

/-- Vertex module, before matching. -/
def seat (S : Finset (Place ℚ)) (J : Type) (spin : F.Spin) (x : ℕ) :
    Submodule R (REC.file F J ∅ (REC.nest S 0 x)) where
  carrier := {u | REC.Keeps u ∧ ∀ n j, u n j ∈ spin.dot ∅ (REC.nest S 0 x n) 1}
  zero_mem' := ⟨(REC.port ..).zero_mem, fun _ _ => Submodule.zero_mem _⟩
  add_mem' h k := ⟨(REC.port ..).add_mem h.1 k.1,
    fun _ _ => Submodule.add_mem _ (h.2 ..) (k.2 ..)⟩
  smul_mem' r _ h := ⟨(REC.port ..).smul_mem r h.1,
    fun _ _ => Submodule.smul_mem _ r (h.2 ..)⟩

abbrev Tuple (S : Finset (Place ℚ)) (J : Type) (spin : F.Spin) (Δ : Type) :=
  ∀ x, Δ → seat S J spin x

variable {spin : F.Spin} {Δ : Type}

def mute (x : ℕ) (u : Tuple S J spin Δ) : Prop := u x = 0

/-- Submit arbitrary tuples as a Ship, i.e. at a particular cutoff. -/
def stamp : Tuple S J spin Δ →ₗ[R] Arc.Ship F (J × Δ) S where
  toFun u x j := (u x j.2).val 6 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mute.stamp {x : ℕ} {u : Tuple S J spin Δ} (h : mute x u) : stamp u x = 0 := by
  ext j
  change (u x j.2).val 6 j.1 = 0
  rw [show u x = 0 from h]
  rfl

def peek (x : ℕ) (d : ℝ) (u : Tuple S J spin Δ) : Prop :=
  ∀ i, (F.up ∅ (Arc.port_le_float S x d d)).H 1 (stamp u x i) = 0

variable [Fintype J] {B : Set ℕ} {M : Roll F J}

/-- Incidence for a directed test seam: Ride at the corresponding turned seam. -/
def coin (M : Roll F J) (x y : ℕ) (e : Seam K) (u : Tuple S J spin Δ) : Prop :=
  ∀ i, REC.Ride S M 0 y x (turn e) (u y i).val (u x i).val

def unit : (Δ → REC.Volume S 0.06 B M spin 0) →ₗ[R] Tuple S J spin Δ where
  toFun w x i := ⟨(w i).val x, (w i).fair.keeps x, (w i).fair.dot x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coin_unit {x y : ℕ} {e : Seam K} (hx : x ∈ B) (hy : y ∈ B)
    (ne : x ≠ y) (he : Postcard e) (w : Δ → REC.Volume S 0.06 B M spin 0) :
    coin M x y e (unit w) :=
  fun i => (w i).fair.ride _ _ _ hy hx ne.symm (REC.short_full.mpr he.turn)

/-- Read a solution batch through this amplified window. -/
def listen (S : Finset (Place ℚ)) (B : Set ℕ)
    (M : Roll F J) (spin : F.Spin) (Δ : Type) (x : ℕ) (d : NNReal) :=
  (Arc.read x d ∘ₗ stamp).comp
    (unit : (Δ → REC.Volume S 0.06 B M spin 0) →ₗ[R] Tuple S J spin Δ)

lemma listen_ker {E : Point} {X : Fabric E.R (HD I K)}
    {roll : Roll X J} {s : X.Spin} (x : ℕ) (d : NNReal) :
    ((REC.gaze (E := E) (M := roll) (spin := s) x).batch Δ).ker d =
      (listen S B roll s Δ x d).ker := by
  ext u
  rw [Gaze.batch_mem, LinearMap.mem_ker]
  change (∀ i, REC.view x d (u i) = 0) ↔ _
  exact ⟨fun hu => funext fun ji => congrFun (hu ji.2) ji.1,
    fun hu i => funext fun j => congrFun hu (j,i)⟩

end Carousel

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
