module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ConnectedChart
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ComplexPatch
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.EquationSize
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Denominator

/-!
# Sample in the area

A CAD patch through x stays in its area.
-/

public section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Groups Arith Period MvPolynomial Set

theorem InArea.land {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
    {π : i → ι} {j : X.patch} {r : Root ι} {x} (h : InArea X π j r x)
    {c : ℕ} (safe : Safe c X.base (X.U j)) {d : ℝ} (hc : c ≤ d)
    (hd : 3 * (Nat.card ι : ℝ) + 10 ≤ d) (size : r.Size d d) :
    ∃ y ∈ area X π j r x, ∀ k, Cost ((d^8)^patchExponent (Nat.card ι))
      ((d^8)^patchExponent (Nat.card ι)) (y k) := by
  have ten : 10 ≤ d := by linarith
  have m : (Nat.card ι : ℝ) ≤ d := by linarith
  have one : 1 ≤ d := by linarith
  have le : d ≤ d^8 := le_self_pow₀ one (by decide)
  have n : (Nat.card r.σ : ℝ) ≤ d :=
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ r.inj)).trans m
  have den : IntMvSize (d^8) (d^8) r.denom :=
    (intSize_rename (size_D size ten le_rfl n m) r.inj).mono
      (pow_le_pow_right₀ one (by decide)) (by rw [← pow_succ])
  obtain ⟨S,conn,xs,signs,tests,y,ys,cost⟩ := complexPatch (q := d^8) (by linarith) x
  refine ⟨y, conn.subset_connectedComponentIn xs ?_ ys, cost⟩
  have sb : S ⊆ r.base := by
    intro z zs
    have key {p : MvPolynomial ι ℤ} (hp : IntMvSize (d^8) (d^8) p) :
        aeval x p = 0 ↔ aeval z p = 0 := by
      simpa only [aeval_map_algebraMap] using tests z zs (map (algebraMap ℤ qbar) p)
        ((hp.mvSize qbar (by linarith)).mono le_rfl (one.trans le) le_rfl)
    obtain ⟨h1,h2⟩ := r.mem_base.mp h.mem
    exact r.mem_base.mpr ⟨fun k => (key ((size.raw k).mono le le)).mp (h1 k),
      mt (key den).mpr h2⟩
  have sf := safe.pull h.inj h.projects
  have sh : S ⊆ r.hull x := (conn.subset_connectedComponentIn xs sb).trans subset_closure
  intro z zs
  exact ⟨sb zs, sf.table (sh xs) (sh zs) ((signs z zs).mono (hc.trans le)) h.sector⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
