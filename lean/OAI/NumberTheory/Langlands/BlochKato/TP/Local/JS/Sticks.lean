module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Encode
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Stick
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Tile.TileRank

/-!
# Encoding with two sticks

Two systems of markers and a shared set of global probes.
Columns of joint readings. Packing lower bound on rank
by a polynomial evaluation code on a scalar mask.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open LinearMap

variable {A S : Type} [Zero A] [One A] [CommRing S]
  {E : Point} {V : Type} [AddCommGroup V] [Module E.R V]

local notation "D" => Module.End E.R V

structure Sticks (A : Type) [Zero A] [One A] (ρ : S →+* D) (T : Tile) (ι : Type) where
  x : Stick A ρ T
  y : Stick A ρ T
  cross (n n') : Commute (x.pen T.x n) (y.pen T.x n')
  ax : ι → A
  ay : ι → A

namespace Sticks

variable {ρ : S →+* Module.End E.R V} {T : Tile} {ι : Type} (P : Sticks A ρ T ι)

/-- Reading product. -/
def read (i : ι) : D := P.x.read (P.ax i) * P.y.read (P.ay i)

def low : D := P.x.low * P.y.low

def column : V →ₗ[E.R] (ι → V) := pi P.read

lemma read_comm (i) (s : S) : Commute (P.read i) (ρ s) :=
  .mul_left (P.x.read_comm _ _) (P.y.read_comm _ _)

lemma low_comm (s : S) : Commute P.low (ρ s) :=
  .mul_left (P.x.read_comm _ _) (P.y.read_comm _ _)

variable {I : Type}

/-- Capacity lower bound from an encodable test on a subfamily of probes. -/
theorem bound [Fintype I] {m : S} (hid : m * m = m)
    (c : I → ι) {x y : I → S} {k n : ℕ} {w : S}
    (hx : P.x.Raises m (P.ax ∘ c) x k)
    (hy : P.y.Raises m (P.ay ∘ c) y k)
    (code : Code x y k w n) (hV : E.length V ≠ ⊤) :
    n * E.rk (ρ (w*m)) ≤ (T.count : ℝ)^2 * E.rk (P.column ∘ₗ ρ m) := by
  let r (i : I) := P.read (c i) * ρ m
  let p := ρ m * P.low
  have pc (s : S) : Commute (ρ s) p :=
    .mul_right ((Commute.all s m).map ρ) (P.low_comm _).symm
  have enc : ∀ f ∈ rows x y k, encodable ρ r p f := by
    apply encodable_rows ρ r p pc
    intro a ha b hb
    obtain ⟨u, hu, sm, ux⟩ := hx a ha
    obtain ⟨v, -, -, vy⟩ := hy b hb
    refine ⟨u * v, fun i => ?_⟩
    have comm : Commute (P.y.read (P.ay (c i))) u :=
      hu _ (P.y.read_comm _) (fun _ => (P.cross _ _).symm)
    calc
      _ = (P.x.read (P.ax (c i)) * u) * (P.y.read (P.ay (c i)) * v) := by
        unfold r
        rw [read, mul_assoc _ (ρ m),
          ← mul_assoc (ρ m), sm]
        exact comm.mul_mul_mul_comm _ _

      _ = ρ (x i ^ a * m) * P.x.low * (ρ (y i ^ b * m) * P.y.low) :=
          congrArg₂ (·*·) (ux i) (vy i)
      _ = ρ ((x i ^ a * y i ^ b) * m) * P.low := by
          rw [(P.x.read_comm 0 _).mul_mul_mul_comm, ← map_mul, mul_mul_mul_comm _ m, hid]
          rfl
      _ = _ := by rw [map_mul, mul_assoc]; rfl
  have h := encodable_rk ρ r p code enc hV
  have small : E.rk (pi r) ≤ E.rk (P.column ∘ₗ ρ m) := by
    apply E.rk_le_of_ker _ hV
    intro v hv
    rw [mem_ker] at *
    exact funext fun i => congrFun hv (c i)
  have tile := T.rk_pair P.x.laws P.y.laws P.cross (ρ (w*m))
    (fun n => (P.x.comm _ n).symm) (fun n => (P.y.comm _ n).symm) 0 0 hV
  change (T.count : ℝ)^2 * E.rk (ρ (w*m) * P.low : D) = _ at tile
  rw [← tile, map_mul, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.trans small) (sq_nonneg _)

/-- Column ranks allocated to disjoint masks respect the total budget. -/
theorem masks {J : Type*} [Fintype J] (m : J → S)
    (hm : ∀ j, m j * m j = m j) (ho : Pairwise fun i j => m i * m j = 0)
    (hV : E.length V ≠ ⊤) :
    ∑ j, E.rk (P.column ∘ₗ ρ (m j)) ≤ E.rk P.column := by
  refine E.rk_masks_le _ _ _ (fun j => piMap (fun _ => ρ (m j))) ?_ ?_ ?_ hV
  · intro j _
    rw [← map_mul, hm]
  · intro i _ j _ hij
    rw [← map_mul, ho hij, map_zero]
  · intro j _
    ext v i
    exact congr($(P.read_comm i (m j)) v)

end Sticks
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
