module
public import OAI.NumberTheory.BSD.C02.Spray.Kit
public import OAI.NumberTheory.BSD.C02.Shear.Calipers

/-!
Construction interface from ink prices to the local row system.
See `Kit` for `Sprayer`. Also registers basic results for a single
ink price on row tensor pairs without a `Calipers` family.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

class SprayerAPI : Prop where
  sprayer {I : Type 1} {K : Type} [Field K] [CharZero K]
    {c : Canvas I K} [c.toAtmos.Air] {D : Catalog Arena2}
    {lo : Ink c D} {hi} (cal : Calipers lo hi) :
    Nonempty (Sprayer lo hi)

  shear {I : Type 1} {K : Type} [Field K]
    {c : Canvas I K} {D : Catalog Arena2} {p : Ink c D}
    (h : p.Sound) {j k b : ℝ} (hj : 0 < j) (hle : j ≤ k) (hb : 0 ≤ b)
    (r : Rack D) {A} {y : Mist c.U K r.slot A} (hy : y.Compare c.toAtmos b) :
    p.prize r j (Mist.origin c.U K 1 A) y ≤
      p.prize r k (Mist.origin c.U K 1 A) y + ↑(Cost.real c.U (8*b^2/j))

  anti {I : Type 1} {K : Type} [Field K]
    {c : Canvas I K} {D : Catalog Arena2} {p : Ink c D}
    (h : p.Sound) {j k : ℝ} (hj : 0 < j) (hle : j ≤ k)
    (r : Rack D) {A} (x : Stream K 1 A) (y : Stream K r.slot A) :
    p.prize r k x y ≤ p.prize r j x y

end OAI.NumberTheory.BSD.C02
