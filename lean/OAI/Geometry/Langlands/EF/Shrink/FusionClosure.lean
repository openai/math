module

public import OAI.Geometry.Langlands.EF.Shrink.FusionAPI
import OAI.Geometry.Langlands.EF.Shrink.Shape.Locality
import OAI.Geometry.Langlands.EF.Shrink.NetLemmas

/-!
# The one-step Fusion identity

Putting the pieces together: take digits of raw fused tables.
For each record tuple we can use this exact expansion. Apply it to
terms passing the clipping tests, to get the algebra guarantee.
-/

noncomputable section

set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Shrink

open Fuse
open scoped Classical

namespace Shape.Loom

variable {d k d' s : ℕ} {S : Shape d k d' s} {b : Bool}
variable {G : Base d k} {x : G.OldArc → ℕ} {r : S.Rules} {P : Type}
variable (L : S.Loom b)

def fused (T : G.Old → P → Table d) (q : S.Recs r x)
    (o : S.New G) (i : ℕ) (pin : S.PinSlot → P) : Table d' := fun out inp =>
  digit (L.raw T q o pin out inp) i

/-- Exact digit expansion for one clipped term. -/
theorem fused_sum
    (T : G.Old → P → Table d) (hT : ∀ v p a c, |T v p a c| ≤ 1)
    (q : S.Recs r x)
    {M B D : ℕ}
    (hx : ∀ a, x a ≤ M)
    (hy : ∀ u, S.y q u ≤ M)
    (hvol : (s + 1) * (∑ a, x a) + S.width q ≤ B)
    (hD : Fintype.card L.Hidden * M ≤ D)
    (pins : G.Old → P)
    (pins' : S.New G → S.PinSlot → P)
    (hp : ∀ v, pins' (S.send b G v) (S.pinSlot b G v) = pins v)
    (j : ℤ) :
    (if |j| ≤ 2 * (B : ℤ) ∧ S.p q ≤ 3 * B ∧ S.n q ≤ 8 * B then
      2 ^ (j + S.p q - S.n q) * (S.strandTotal (fun v => T v (pins v)) q : ℚ)
    else 0) =
      ∑ i : S.Indices G D,
        if S.Accept B j q i then
          2 ^ S.nextShift j q i *
            (contract (S.rot b G).symm (S.outWidth q b)
              (fun o => L.fused T q o (i o) (pins' o)) : ℚ)
        else 0 := by
  split
  · rename_i h
    rw [← L.contract_raw T q _ pins' hp]
    let entry (o : S.New G) (w : Tile.Payload (S.outWidth q b)) :=
      L.raw T q o (pins' o)
        (fun a => msg w (o, a))
        (fun a => msg w ((S.rot b G).symm (o, a)))
    have sum := sum_digit entry (h := L.height q)
      (fun o w => L.abs_raw T hT q o ..)
      (fun o => (L.height_le q hx hy o).trans hD)
      ((L.sum_height q).trans hvol)
      (j + S.p q - S.n q)
    refine sum.trans (Finset.sum_congr rfl fun i _ => ?_)
    split
    · rename_i hi
      rw [ite_eq_left (show S.Accept B j q i from ⟨h.1, h.2.1, h.2.2, hi⟩)]
      rfl
    · rename_i hi
      exact (ite_eq_right fun ha => hi ha.2.2.2).symm
  · rename_i h
    exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun ha => h ⟨ha.1, ha.2.1, ha.2.2.1⟩).symm

end Shape.Loom

public theorem fusionAPI : FusionAPI := by
  intro d k d' s S
  let L b : S.Loom b := Classical.choice (S.exists_loom b)
  obtain ⟨m, hm⟩ := S.demand_local
  choose n hn using fun b => (L b).raw_local
  let cap := Finset.univ.sup (fun b => Fintype.card (L b).Hidden)
  refine ⟨{
    radius := max m (Finset.univ.sup n)
    cap := cap
    table := fun T q b => (L b).fused T q
    ternary := by intros; exact digit_ternary _
    demand := fun h => hm (h.mono (le_max_left ..))
    locality := ?_
    algebra := ?_ }⟩
  · intro G H P r x x' T T' q q' o o' b h
    obtain ⟨ht, hw⟩ := hn b (h.mono
      ((Finset.le_sup (Finset.mem_univ b)).trans (le_max_right ..)))
    refine ⟨?_, hw⟩
    unfold Shape.Loom.fused
    rw [ht]
  · intro G P r x T B D M Cr Br hr hT hx hy hvol hc hD b pins pins' hp j
    let t v := T v (pins v)
    have ht v out inp : |t v out inp| ≤ 1 := hT ..
    -- Apply clipping to the strand expansion.
    have hold : |contract G.oldRot.symm x t| ≤ 2 ^ B := by
      refine (abs_contract_le ht).trans (pow_le_pow_right₀ (by decide) ?_)
      obtain ⟨q⟩ := hr.nonempty x
      refine le_trans ?_ (hvol q)
      rw [add_mul, one_mul]
      exact le_add_right (le_add_left le_rfl)
    have hstrand (q : S.Recs r x) : |S.strandTotal t q| ≤ 2 ^ B :=
      (S.abs_strandTotal t q ht).trans (pow_le_pow_right₀ (by decide) (hvol q))
    have clip := (S.strand_expansion hr x t).clip j hold hstrand hc
    refine Eq.mp (congrArg (fun sum =>
      Noise B (2 ^ j * (contract G.oldRot.symm x t : ℚ) - sum)) ?_) clip
    -- Replace each surviving term, using the placement selected for it.
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcap : Fintype.card (L (b q)).Hidden ≤ cap :=
      Finset.le_sup (f := fun u => Fintype.card (L u).Hidden) (Finset.mem_univ _)
    exact (L (b q)).fused_sum T hT q hx (hy q) (hvol q)
      ((Nat.mul_le_mul_right _ hcap).trans hD) pins (pins' (b q)) (hp (b q)) j

end OAI.Geometry.Langlands.EF.Shrink
