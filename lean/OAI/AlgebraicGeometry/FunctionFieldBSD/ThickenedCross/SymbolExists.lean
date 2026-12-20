module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Symbols
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.ScalarSystem
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SymbolBasis

/-!
# Constructing positive symbols

For sufficiently large initial thickness, positive-order scalar obstructions
admit Hor 0 representatives with prescribed positive x-order. These give
a thickness-adapted family of symbols.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry BFlag Surf Jet Module

variable {k : Type} [Field k] [IsAlgClosed k] {d q : ℕ} (B : Board k d q)

theorem symbols_of_scalar (hR : ScalarSystem (fun n => B.merLine n 1)) :
    ∃ A₀, ∀ A ≥ A₀, Nonempty (B.Symbols A) := by
  obtain ⟨M, hM⟩ := hR.approximate
  refine ⟨2 * M, ?_⟩
  intro A hA
  let N (r : ℕ) := B.zeroLine (q*A) 1 ⊔ filtration k _ (q*A) none .x (r*A : ℕ)
  have anti : Antitone N := fun _ _ h =>
    sup_le_sup_left (fun _ hz => Bound.mono hz (Int.ofNat_le.mpr (Nat.mul_le_mul_right _ h))) _
  have last : N q = B.zeroLine (q*A) 1 := by
    apply sup_eq_left.mpr
    intro z hz
    rw [(mem_filtration.mp hz).vanish le_rfl]
    exact Submodule.zero_mem _

  have to_N (r : ℕ) {n : ℕ} (hn : n ≤ q*A) (he : r*A ≤ n) (z)
      (hz : cut hn z ∈ B.zeroLine n 1) : z ∈ N r := by
    obtain ⟨y, hy, v, hv, e⟩ := Submodule.mem_sup.mp hz
    obtain ⟨y, hyR, rfl⟩ := hR.lift hn _ hy
    let x := y + resize (q*A) none v
    have hx : x ∈ B.zeroLine (q*A) 1 :=
      Submodule.mem_sup.mpr ⟨_, hyR, _, (mem_filtration.mp hv).resize, rfl⟩
    refine Submodule.mem_sup.mpr ⟨x, hx, z - x, ?_, add_sub_cancel ..⟩
    have : (z - x).X n :=
      (cut_eq_zero hn).mp (by simp [x, e])
    exact this.mono (Int.ofNat_le.mpr he)
  let good (r : ℕ) (z : Jet k (Mark d) (q*A)) := z.Hor 0 ∧ z.X (r*A : ℕ)
  have rep (r) (hr : 1 ≤ r) (_ : r < q) (z) (hz0 : z ∈ N r) :
      ∃ y, good r y ∧ z - y ∈ N q := by
    obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.mp hz0
    obtain ⟨y, hy, hyX, he⟩ := hM _ _ z hz
    have := Nat.mul_le_mul_right A hr
    refine ⟨z - y, ⟨he.mono (by omega), Bound.sub hz hyX⟩, ?_⟩
    rw [last, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right]
    exact Submodule.add_mem _ hx (Submodule.mem_sup_left hy)

  have : FiniteDimensional k (Jet k (Mark d) (q*A) ⧸ B.zeroLine (q*A) 1) := hR.quotient _
  obtain ⟨Z, fin, wt, ζ, pos, lt, good, coord, span⟩ :=
    exists_weighted_reps (B.zeroLine (q*A) 1).mkQ N 1 q good anti
      (fun z => by simp [last]) rep
  rw [last] at span
  exact ⟨{
    Z := Z
    wt := wt
    pos := pos
    lt := lt
    ζ := ζ
    hor := fun z => (good z).1
    high := fun z => (good z).2
    ind := fun r _ hrq c hc => coord r c
      (to_N r (Nat.mul_le_mul_right A hrq) le_rfl _ hc)
    span := fun z hz => span z (to_N 1 (B.base_le A) (by simp) z hz) }⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
