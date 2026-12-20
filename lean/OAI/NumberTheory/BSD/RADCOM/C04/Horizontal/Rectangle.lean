module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Match
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Positive.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

/-!
# Ordinary geometry inputs for horizontal wall systems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.LitMult

class WallGeometry : Prop where
  imgLE_matched (E : Curve) {A : HMat ℕ} {s t : Finset ℕ} {a : Color} {v : QRow ℕ}
      {P : (a.curve E).Point KB} {g : ℕ → (a.curve E).Point KB}
      {r : ℚ} {d : ℕ → ℚ} :
    t ⊆ s → (∀ i ∈ t, color i = a) →
    v.Integral True (fun _ => a) color → v.Cols t → v ≠ 0 →
    IsOfFinAddOrder P → (∀ i ∈ t, IsOfFinAddOrder (g i)) → E.Matches a t v P g →
    0 ≤ r → (∀ i ∈ t, 0 ≤ d i) → ∑ i ∈ t, d i ≤ r →
    A.PD s → (A - r • v.sq).PD s →
    (A - ∑ i ∈ t, d i • (QMat.unitRow i).sq).PD s →
    ImgLE A (r • v.sq) (wall E a v P r)
      (fun i : t => d i • (QMat.unitRow i.val).sq)
      (fun i : t => wall E a (QMat.unitRow i.val) (g i) (d i))
  imgLEAt_cover (E : Curve) {A : HMat ℕ} {s} {a : Color} {v : QRow ℕ}
      {P : Bool → (a.curve E).Point KB} {r : Bool → ℚ}
      {p : Nat.Primes} (x : Abs (some p)) (b : ℝ) :
    E.Good p →
    v.Integral True (fun _ => a) color → v.Cols s → v ≠ 0 →
    (∀ i, P i ∈ (a.curve E).dyadic) → P false ≠ P true → (∀ i, 0 ≤ r i) →
    A.PD s → (A - r false • v.sq - r true • v.sq).PD s →
    ImgLEAt x b A 0 1 (fun i => r i • v.sq) (fun i => wall E a v (P i) (r i))

end OAI.NumberTheory.BSD.RADCOM.LitMult
