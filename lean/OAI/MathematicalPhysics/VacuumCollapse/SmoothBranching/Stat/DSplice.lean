module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DProduction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickBill

/-!
# Contracting the physical vertices

Here we complete the bridge from production estimates to contractions
of Wick arrays (used in the estimates in V.D4–D5).

* Real versions of tariff estimates from `LP`, `Production`.
* Contractions by a wire (two wires for the cubic term).
* Transporting Division prices to contracted arrays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

open Micro Ultra Render D D.Division
open scoped FastInstances FastInstances.Normed

variable {ι : Type} [Fintype ι]
variable {I J K P : Hy Type} {m : Family (Mask I)} {x : Bool}
variable [Freq] {d : Hy Core} {α β γ δ δ' : Prop}
variable {p q r s s' A B C L M : Hy ℝ}

/-! ## Passing between real and complex bills -/

omit [Freq] in
theorem D.injectField_cLP (K : Type) [RCLike K] (p : ℝ) (f : V 4 → ι → ℝ) :
    injectField K (cLP p f) = cLP p (injectField K f) :=
  (cLP_map (F := ι → K) p (injectVec K) f).symm

theorem CStamp.inject (K : Type) [RCLike K] {f : Hy (V 4 → ι → ℝ)}
    (h : CStamp α p f A) : CStamp α p (injectField K f) A :=
  h.map (injectVec K).toContinuousLinearMap

theorem Tariff.rbill_iff {t : Tariff subpow I} {f : Family (I → V 4 → ι → ℝ)} :
    t.RBill α p f A ↔ t.CBill α p (fun i => injectField ℂ (f i)) A :=
  ⟨RBill.cbill, RBill.of_cbill⟩

section

variable [Later] [PacketAPI] [BridgeAPI]

namespace Tariff.RBill

variable [Testable I] {t : Tariff subpow I}

section

variable [LPAPI] {f : Family (I → V 4 → ι → ℝ)}

protected theorem cLP (h : t.RBill α p f A) (hq : Scale q) :
    t.RBill True q (fun i => cLP q (f i)) A := by
  simp only [rbill_iff, injectField_cLP]
  exact (rbill_iff.mp h).cLP hq

theorem cLP_same (h : t.RBill α p f A) (hq : Scale q) :
    t.RBill α p (fun i => cLP q (f i)) A := by
  simp only [rbill_iff, injectField_cLP]
  exact (rbill_iff.mp h).cLP_same hq

open Freq

variable {s : Hy (Finset ℕ)}

theorem sum_cLP (h : t.RBill α p f A) (hs : Ev (s ⊆ blocks N)) :
    t.RBill α p (fun i => ∑ j ∈ s, cLP (2 ^ j) (f i)) A := by
  simp only [rbill_iff, map_sum, injectField_cLP]
  exact (rbill_iff.mp h).sum_cLP hs

theorem remainder (h : t.RBill α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬Ev (i ∈ s) → 2 ^ i ≲ₛ p →
      (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    t.RBill False q (fun i => f i - ∑ j ∈ s, cLP (2 ^ j) (f i)) A := by
  simp only [rbill_iff, map_sub, map_sum, injectField_cLP]
  exact (rbill_iff.mp h).remainder hq hsmall hs miss

end

variable [SliceFeeAPI] {f : Family (I → Tensor)} {v w : Hy Tensor}

protected theorem lhs (h : t.RBill α p f A) (hd : Background d) :
    t.RBill α p (fun i => lhs d (f i)) (A * p ^ 2) := by
  simp only [rbill_iff, injectField_lhs]
  exact (rbill_iff.mp h).lhs hd

theorem lhs_cLP [LPAPI] (h : t.RBill α p f A) (hd : Background d) (hq : Scale q) :
    t.RBill True q (fun i => lhs d (cLP q (f i)) - cLP q (lhs d (f i))) (q * A) := by
  simp only [rbill_iff, map_sub, injectField_lhs, injectField_cLP]
  exact (rbill_iff.mp h).lhs_cLP hd hq

protected theorem quadOp (h : t.RBill α p f A) (hv : CStamp β q v B)
    (hd : Background d) (hm : BandMix α p β q γ r) :
    t.RBill γ r (fun i => quadOp d (f i) v) (A * B * (max p q) ^ 2) := by
  simp only [rbill_iff, injectField_quadOp]
  exact (rbill_iff.mp h).quadOp (hv.inject ℂ) hd hm

protected theorem cubicOp (h : t.RBill α p f A) (hv : CStamp β q v B) (hw : CStamp γ r w C)
    (hd : Background d) (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s') :
    t.RBill δ' s' (fun i => cubicOp d (f i) v w) (A * B * C * (max (max p q) r) ^ 2) := by
  simp only [rbill_iff, injectField_cubicOp]
  exact (rbill_iff.mp h).cubicOp (hv.inject ℂ) (hw.inject ℂ) hd hm hm'

end Tariff.RBill

namespace MBill

variable [Testable (P × I)]

section

variable [LPAPI] {f : Family (P → I → V 4 → ι → ℝ)}

protected theorem cLP (h : MBill m x α p f A) (hq : Scale q) :
    MBill m x True q (fun k i => cLP q (f k i)) A :=
  h.rbill.cLP hq

theorem cLP_same (h : MBill m x α p f A) (hq : Scale q) :
    MBill m x α p (fun k i => cLP q (f k i)) A :=
  h.rbill.cLP_same hq

open Freq

variable {s : Hy (Finset ℕ)}

theorem sum_cLP (h : MBill m x α p f A) (hs : Ev (s ⊆ blocks N)) :
    MBill m x α p (fun k i => ∑ j ∈ s, cLP (2 ^ j) (f k i)) A :=
  h.rbill.sum_cLP hs

theorem remainder (h : MBill m x α p f A) (hq : Scale q) (hsmall : p ≺ₛ N ^ 3)
    (hs : Ev (s ⊆ blocks N))
    (miss : ∀ i : Hy ℕ, Ev (i ∈ blocks N) → ¬Ev (i ∈ s) → 2 ^ i ≲ₛ p →
      (α → p ≲ₛ 2 ^ i) → 2 ^ i ≲ₛ q) :
    MBill m x False q (fun k i => f k i - ∑ j ∈ s, cLP (2 ^ j) (f k i)) A :=
  h.rbill.remainder hq hsmall hs miss

end

variable [SliceFeeAPI] {f : Family (P → I → Tensor)} {v w : Hy Tensor}

protected theorem lhs (h : MBill m x α p f A) (hd : Background d) :
    MBill m x α p (fun k i => lhs d (f k i)) (A * p ^ 2) :=
  h.rbill.lhs hd

theorem lhs_cLP [LPAPI] (h : MBill m x α p f A) (hd : Background d) (hq : Scale q) :
    MBill m x True q (fun k i => lhs d (cLP q (f k i)) - cLP q (lhs d (f k i))) (q * A) :=
  h.rbill.lhs_cLP hd hq

protected theorem quadOp (h : MBill m x α p f A) (hv : CStamp β q v B)
    (hd : Background d) (hm : BandMix α p β q γ r) :
    MBill m x γ r (fun k i => quadOp d (f k i) v) (A * B * (max p q) ^ 2) :=
  h.rbill.quadOp hv hd hm

protected theorem cubicOp (h : MBill m x α p f A) (hv : CStamp β q v B) (hw : CStamp γ r w C)
    (hd : Background d) (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s') :
    MBill m x δ' s' (fun k i => cubicOp d (f k i) v w) (A * B * C * (max (max p q) r) ^ 2) :=
  h.rbill.cubicOp hv hw hd hm hm'

end MBill

namespace Tariff.Pairs

variable [Testable I] [ExchangeAPI] {S : Hy Type} [Testable J] [Testable S]
variable {t : Tariff subpow I} {t₂ : Tariff subpow J} {t₃ : Tariff subpow S}
variable {ℓ : Family (S → I)} {r' : Family (S → J)}
variable {u : Family (I → Tensor)} {v : Family (J → Tensor)}

theorem quadReal [SliceFeeAPI]
    (h : Pairs p q r t t₂ t₃ ℓ r' L) (w : BandMix α p β q γ r)
    (hd : Background d) (hu : t.RBill α p u A) (hv : t₂.RBill β q v B) :
    t₃.RBill γ r (fun k => quadOp d (u (ℓ k)) (v (r' k)))
      (L * A * B * (max p q) ^ 2) := by
  simp only [rbill_iff, injectField_quadOp]
  exact h.quadOp w hd (rbill_iff.mp hu) (rbill_iff.mp hv)

variable {J' S' : Hy Type} [Testable J'] [Testable S']
variable {t₄ : Tariff subpow J'} {t₅ : Tariff subpow S'}
variable {a' : Family (S' → S)} {b : Family (S' → J')}

theorem cubicReal [SliceFeeAPI]
    {w : Family (J' → Tensor)}
    (h : Pairs p q s t t₂ t₃ ℓ r' L) (k : Pairs s r s' t₃ t₄ t₅ a' b M)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s')
    (hd : Background d) (hu : t.RBill α p u A)
    (hv : t₂.RBill β q v B) (hw : t₄.RBill γ r w C) :
    t₅.RBill δ' s' (fun i => cubicOp d (u (ℓ (a' i))) (v (r' (a' i))) (w (b i)))
      (M * (L * A * B) * C * (max (max p q) r) ^ 2) := by
  simp only [rbill_iff, injectField_cubicOp]
  exact h.cubicOp k hm hm' hd (rbill_iff.mp hu) (rbill_iff.mp hv) (rbill_iff.mp hw)

end Tariff.Pairs
end

/-! ## Wiring -/

namespace Splice

variable [MaskTheory]
variable [Testable (P × I)] [Testable (P × J)] [Testable (P × K)]
variable {n : Family (Mask J)} {o : Family (Mask K)} {y z : Bool}
variable {S : Hy Type} [Testable S] [∀ [UIdx], Fintype S] {w : Family (Wire I J K S)}
variable {f : Family (P → I → Tensor)} {g : Family (P → J → Tensor)}

section

variable [Later] [PacketAPI] [BridgeAPI] [SliceFeeAPI] [ExchangeAPI]

/-- Quadratic wire. -/
protected theorem quad
    (h : Splice p q r w m x n y o z L) (hm : BandMix α p β q γ r)
    (hd : Background d) (hf : MBill m x α p f A) (hg : MBill n y β q g B) :
    MBill o z γ r (fun a => w.run (fun i j => quadOp d (f a i) (g a j)))
      (L * A * B * (max p q) ^ 2) :=
  (h.pairs.quadReal hm hd hf.rbill hg.rbill).hook

variable {J' K' S' : Hy Type} [Testable (P × J')] [Testable (P × K')]
variable [Testable S'] [∀ [UIdx], Fintype S'] {w' : Family (Wire K J' K' S')}
variable {n' : Family (Mask J')} {o' : Family (Mask K')} {y' z' : Bool}
variable {v : Family (P → J' → Tensor)}

/-- Cubic wire. First pair the first two inputs, then tack on the last. -/
protected theorem cubic
    (h : Splice p q s w m x n y o z L) (h' : Splice s r s' w' o z n' y' o' z' M)
    (hm : BandMix α p β q δ s) (hm' : BandMix δ s γ r δ' s')
    (hd : Background d) (hf : MBill m x α p f A)
    (hg : MBill n y β q g B) (hv : MBill n' y' γ r v C) :
    MBill o' z' δ' s'
      (fun a => w'.run (fun k j' => w.run (fun i j => cubicOp d (f a i) (g a j) (v a j')) k))
      (M * (L * A * B) * C * (max (max p q) r) ^ 2) :=
  (h.pairs.cubicReal (h'.pairs.hook h.card) hm hm' hd hf.rbill hg.rbill hv.rbill).hook.hook

end

/-- The prices for quadratic division apply unchanged after contraction. -/
theorem prices {op : Hy Divider} (h : Splice p q r w m x n y o z L)
    (hop : Divider.Good op) (hd : Background d) (hp : Strong p) (hq : Strong q) (hr : Scale r)
    (hf : MBill m x True p f A) (hg : MBill n y True q g B) :
    Prices r (min p (min q r)) (L * A * B * (max p q) ^ 2) (MBill o z True r)
      (MBill m x True p (fun a i => lhs d (f a i)) (A*p))
      (MBill n y True q (fun a j => lhs d (g a j)) (B*q))
      (fun a k => cLP r (w.run (fun i j => quadOp d (f a i) (g a j)) k))
      (fun a => w.run (fun i j => op.b d p q r (f a i) (g a j)))
      (fun a k => cLP r (w.run (fun i j => quadOp d (f a i) (g a j)) k) -
        lhs d (w.run (fun i j => op.b d p q r (f a i) (g a j)) k)) := by
  have prices := hop.prices hd hp hq hr masked.isReal masked.isReal
    masked.isReal.hook h.pairs hf.rbill hg.rbill
  constructor
  · simp only [Wire.run, map_sum]
    exact prices.raw.hook
  · exact fun high => (prices.cost high).hook
  · intro high hf' hg'
    have eq (d : Core) : @lhs ℝ _ d = ⇑(lhsL ℝ d) := rfl
    simp only [Wire.run, eq, map_sum, ← Finset.sum_sub_distrib]
    exact (prices.error high hf'.rbill hg'.rbill).hook

end Splice

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
