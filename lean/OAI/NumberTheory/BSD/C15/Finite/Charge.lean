module

public import OAI.NumberTheory.BSD.C15.Finite.Ladder
public import OAI.NumberTheory.BSD.C03.Coord.Twist
public import OAI.NumberTheory.BSD.C14.Dual.RebatePoint
import OAI.NumberTheory.BSD.C15.Independent.Twist
import OAI.NumberTheory.BSD.Central.Point.RegularOps

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open HeckeWeil.AR ShaFiniteness Stage Obj AC
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {ι : Type*} {Ω : Amb}

namespace AC.Point

/-- A weighted family of points with a summed rebate inequality. -/
structure Rebates (s : Finset ι) (P : ι → A.Point) (t : ι → ℝ) : Prop where
  nonneg : ∀ q ∈ s, 0 ≤ t q
  sum {B D : A.Bundle} (f : B ⟶ᵦ D) {X : D.DCut} {Y : B.DCut}
      (hx : D.DGood X) (hy : B.DGood Y) :
    D.fee (X ⊓ f.fiber.dcomap Y) + B.fee (Y ⊔ f.fiber.dmap X) +
      ∑ q ∈ s, t q * (P q).dloss B D f.fiber X Y ≤ D.fee X + B.fee Y

section
variable [A.TorsionComplete] [BarePlace.EvalGap]
variable (v : ι → A.Place) (t : ι → ℝ) (ht : ∀ i, 0 < t i)

theorem rebates_point (s : Finset ι)
    (hc : (s : Set ι).Pairwise fun i j => (v i).coprime (v j)) :
    Rebates s (fun i => (v i).point _ (ht i)) (fun i => (v i).n * t i) where
  nonneg i _ := (mul_pos (v i).n_pos (ht i)).le
  sum f _ _ hx hy := Place.sum_point_rebate v t ht f hx hy s hc

theorem rebates_point_unit
    (hn : ∀ i, (v i).n = 1)
    (hc : Pairwise fun i j => (v i).coprime (v j))
    (s : Finset ι) :
    Rebates s (fun i => (v i).point _ (ht i)) t := by
  simpa only [hn, one_mul] using rebates_point v t ht s (fun _ _ _ _ ne => hc ne)

end

variable {s : Finset ι} {P : ι → A.Point} {t : ι → ℝ}
  {c : A.Coord Ω} {b : Lit.Budget Ω} {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}

theorem dloss_tw_ge (P : A.Point) (c : A.Coord Ω) (hb : 0 ≤ b) (hf : P.Regular B D f)
    (X : D.DCut) (Y : B.DCut) :
    P.dloss B D f X Y ≤ P.dloss B (c.tw b D) f X Y := by
  have h := P.dloss_comp_ge hf (P.regular_fiber (c.toTw hb D)) X Y
  rwa [Coord.toTw_fiber,Hom.id_dmap] at h

/-- Rebate inequality for regular arrows with a nonnegative budget. -/
theorem Rebates.tw (h : Rebates s P t)
    (hb : 0 ≤ b) (hi : B.Integral (c.tw b D) f)
    (hr : ∀ q ∈ s, (P q).Regular B D f)
    {X : D.DCut} {Y : B.DCut} (hx : D.DGood X) (hy : B.DGood Y) :
    D.fee (X ⊓ f.dcomap Y) + B.fee (Y ⊔ f.dmap X) +
      ∑ q ∈ s, t q * (P q).dloss B D f X Y ≤
    D.fee X + B.fee Y + b.degree * gap X (f.dcomap Y) := by
  have hsum : (c.tw b D).fee (X ⊓ f.dcomap Y) + B.fee (Y ⊔ f.dmap X) +
      ∑ q ∈ s, t q * (P q).dloss B (c.tw b D) f X Y ≤
      (c.tw b D).fee X + B.fee Y := h.sum hi.lift ((c.dgood_tw b D X).mpr hx) hy
  rw [c.fee_tw b D hx, c.fee_tw b D (hx.inf (hy.dcomap_tw hi))] at hsum
  rw [gap_eq, mul_sub, add_comm (_ + B.fee Y), sub_add_eq_add_sub, ← add_assoc _ _ (B.fee Y),
      le_sub_iff_add_le', ← add_assoc, ← add_assoc]
  exact (add_le_add le_rfl (Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left
    ((P q).dloss_tw_ge c hb (hr q hq) _ _) (h.nonneg q hq)))).trans hsum

/-- In particular a ladder step is chargeable. -/
theorem Rebates.chargeable (h : Rebates s P t)
    (hb : 0 ≤ b) (hi : B.Integral (c.tw b D) f)
    (hr : ∀ q ∈ s, (P q).Regular B D f) :
    C15.Ladder.Chargeable s P t B D f b.degree := by
  intro X hx hker
  refine ⟨hx.dmap_tw hi, ?_⟩
  change X ⊓ f.dcomap ⊥ = ⊥ at hker
  have hbot (P : A.Point) : P.dspec B ⊥ = ⊥ :=
    congrArg OrderDual.toDual (P.spec_top B)
  have hsum := h.tw hb hi hr hx B.dgood_bot
  rw [gap_eq,hker] at hsum
  simpa only [dloss,hbot,hker,DCut.len_bot,sub_zero,Bundle.fee_bot,bot_sup_eq,
    zero_add,add_zero,C15.Ladder.loss,Hom.dker] using hsum

end AC.Point

namespace C15.PK.Net

variable {c : A.Coord Ω} {b : Lit.Budget Ω} {P : Nat.Primes → A.Point}
  {W : Net} {n m : ℕ} {ρ R H : ℝ}

theorem Rich.failure (hrich : W.Rich n ρ R H b.degree m) (L : Ladder A)
    (h : Point.Rebates W.ps P (fun q => ρ * Real.log q))
    (hb : 0 ≤ b)
    (hi : ∀ i, (L.B (i+1)).Integral (c.tw b (L.B i)) (L.f i (i+1)))
    (hreg : ∀ q ∈ W.ps, ∀ i j, i ≤ j → (P q).Regular (L.B j) (L.B i) (L.f i j))
    (hne : L.start ≠ ⊥) (hgood : (L.B 0).DGood L.start)
    (hu : (L.B 0).fee L.start ≤ R * m * len L.start)
    (hv : ∀ i, 2 * i ≤ m → ∀ X, (L.B i).DGood X →
      -(H * m) * len X ≤ (L.B i).fee X)
    (hloss : ∀ q ∈ W.ps, ∀ i, 2 * (i + W.block n q) ≤ m →
      0.98 * len (L.J i) ≤
        Ladder.loss (P q) (L.B (i + W.block n q)) (L.B i) (L.f i (i + W.block n q)) (L.J i)) :
    ∃ i, 2 * i < m ∧ L.J i ⊓ (L.f i (i+1)).dker ≠ ⊥ := by
  obtain ⟨l, k, hl, hk, gain⟩ := hrich
  have hpos : 0 < len L.start := by
    simpa using strictMono_len (bot_lt_iff_ne_bot.mpr hne)
  obtain ⟨i, hil, hker⟩ := L.failure h.nonneg hk hpos hgood hu (hv l hl)
    (fun i => h.chargeable hb (hi i) (fun q hq => hreg q hq _ _ (Nat.le_succ i))) hreg
    (fun q hq i hi => hloss q hq i (by omega)) gain
  exact ⟨i, by omega, hker⟩

end C15.PK.Net
end OAI.NumberTheory.BSD
