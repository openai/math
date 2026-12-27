module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Inlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Underwrite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Trail


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Common Plate
open Esis Octave Garden Spray RegImage PathMark Waterline
open scoped Common.Analytic

variable {E : EC ℚ}
variable {D t : ℕ} [Tall D]

namespace PathMark.Waterline

open Character BSDSpec.RegImage

variable (l : Lantern (vine D t)) {ι : Type*} [Fintype ι]
  (φ : ι → PoseD D E) (w : ι → ℚ)

/-- Take slanted cup of α, β; descend to the modular curve;
transfer via φ with weights w over the punctured elliptic curve;
bridge to the regulator source of L. -/
def Recipe (L : Ledger E (t+1)) (α β : LiftK D t) (κ : Ensemble L.K) : Prop :=
  ∃ z, Descends (cup l α β) z ∧
    ∃ (C : (i : ι) → Crossing (φ i).f) (pr : Projection.{0} L.K (t+2)),
      Bridge E.sap.a E.sap.smooth pr (∑ i, w i • (C i).transfer z) κ

/-- x admits a presentation on the mirror open; any print
of any such presentation lifts x; these prints exist. -/
structure Printable (x : (vine D t).B here ℚ) : Prop where
  inks : ∃ c, Ink (family D t) x c
  prints (c) : ∃ α, Print (family D t) c α
  good {c α} : Ink (family D t) x c → Print (family D t) c α → valueB α = x

/-- Extension ξ equals minus the regulator for any output
of the recipe from lifts of x, y. Includes existence clauses. -/
structure Traced (x y : (vine D t).B here ℚ) (ξ : Target E (t+2)) : Prop where
  ledgers : Nonempty (Ledger E (t+1))
  left : Twice x
  right : Twice y
  outputs (L α β) : ∃ κ, Recipe l φ w L α β κ
  computes {L α β κ} :
    valueB α = x → valueB β = y →
    Recipe l φ w L α β κ →
    L.reg κ = -ξ

theorem printable {x} (hx : (family D t).Minted x) : Printable x :=
  ⟨ink_exists hx, (fresh_family D t).prints, fun g h => h.value hx g⟩

theorem recipe_exists (L : Ledger E (t+1)) (α β) :
    ∃ κ, Recipe l φ w L α β κ := by
  obtain ⟨z, hz⟩ := descends_exists (cup l α β)
  let C (i) := (vine_crossing ((φ i).feeds here)).some
  obtain ⟨κ, h⟩ := L.bridge_covers (pr := L.projection) (∑ i, w i • (C i).transfer z)
  exact ⟨κ, z, hz, C, L.projection, h⟩

theorem basin_reg {n : ℕ} (hn : 1 ≤ n) (L : Ledger E n)
    {pr : Projection.{0} L.K (n+1)}
    {y} {κ : Ensemble L.K}
    (h : Bridge E.sap.a E.sap.smooth pr y κ) :
    L.reg κ = -basin E n y := by
  apply Cord.Hom.push_injective ((sapOver E).twist (mass n)) ((sapOver E).symm.twist (mass n))
    (fun _ => LinearMap.ext (sapEq E).symm_apply_apply)
  rw [map_neg, basin_read]
  exact L.bridge hn h

theorem traced_of_casts {x y} {ξ : Target E (t+2)}
    (hx : Twice x) (hy : Twice y)
    (hc : l.Casts (charge (t+1))
      (∑ i, w i • ((φ i).feedsHigh t here).pourOne ℚ) x y ξ) :
    Traced l φ w x y ξ where
  ledgers := underwrite E _ (by omega)
  left := hx
  right := hy
  outputs := recipe_exists l φ w
  computes a b h := by
    obtain ⟨z, hz, C, _, k⟩ := h
    rw [basin_reg (by omega) _ k, trace_sum l (fun i => (φ i).feeds here) C w
      hx.precious.deg hy.precious.deg a b hz hc]

end PathMark.Waterline

namespace Esis.Octave

open Polar

variable {ι : Type} [Fintype ι] {P : ι → Tile D} {Q : Tile D}

theorem Concert.traced {φ : PoseD D E} {y} {Λ}
    (C : Concert φ t y P Q Λ) :
    Traced (lamp D t) (fun _ : Unit => φ) (fun _ => 1)
      (∑ i, raw t (P i)) (raw t Q) C.T.seq.cls :=
  traced_of_casts _ _ _ (.sum fun i => raw_twice (C.left i).1) (raw_twice C.right.1)
    (by rw [Fintype.sum_unique, one_smul]; exact C.casts)

theorem traced_proffer (hp : ∀ i, P i ≠ 0) (hq : Q ≠ 0) (t)
    {κ : Type*} [Fintype κ] (φ : κ → PoseD D E) (w : κ → ℚ) :
    Traced (lamp D t) φ (fun i => w i * hushSign t)
      (∑ i, raw t (P i)) (raw t Q) (∑ i, w i • proffer (φ i) t P Q) where
  ledgers := underwrite E _ (by omega)
  left := .sum fun i => raw_twice (hp i)
  right := raw_twice hq
  outputs := recipe_exists _ _ _
  computes a b h := by
    obtain ⟨z, hz, C, _, k⟩ := h
    rw [basin_reg (by omega) _ k, map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by
      rw [mul_smul, map_smul, basin_proffer hp hq (φ i) (C i) a b hz])

end Esis.Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
