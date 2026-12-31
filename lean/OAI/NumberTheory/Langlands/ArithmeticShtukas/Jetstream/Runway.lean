module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Ranks
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Cabot
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Glide
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena.Fleet

/-!
# Landing a paid annual layer

Compare the read diagram in the bulk category to the annual ambient
cuts. It suffices for the total of annual rank shortages to vanish.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream

open LatticeModifications PIT Supply Cube Filter
open scoped Ac Topology

variable {I D ι : Type} {M : Machine I} {n : ℕ}

open scoped ENNReal

@[instance_reducible]
def runway (r : Reader M D) (X : Board M D n) : Arena r.heart.C n where
  obj := wire r X
  edge := lead r X
  hi _ := ⊤
  lo _ := ⊥

theorem runway_gauge (r : Reader M D) (X : Board M D n) (k) (t) :
    len _ ((runway r X).gauge k t) = (len _).rk ((runway r X).arrow k t) := by
  let ℓ := len r.heart.C
  apply (ENNReal.ofReal_eq_ofReal_iff (ℓ.nonneg _) (ℓ.nonneg _)).mp
  change ℓ.en _ = ℓ.en.rk _
  rw [Arena.gauge, Arena.length_defect]
  simp only [Arena.upper,Arena.lower,runway,layerCut,Sb.prodPi_top,Sb.prodPi_bot]
  rw [ℓ.en.eGap_bot]
  simp
  rfl

theorem runway_good (r : Reader M D) (X : Board M D n) (k) :
    fullRank r X k ↔ (runway r X).cost (len _) k ≤ 0 := by
  simp only [Arena.cost,shortage,runway_gauge,Arena.arrow,Runway.src,Runway.tgt,
    max_le_iff,le_refl,true_and,sub_nonpos,Length.rk_aid]
  rfl

variable {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}]

structure Landing (m : Bulk U C) (r : Reader M D) (X : Board M D n) (k : ℕ)
    (F : AF r.heart.C m.plan.cat) (x : ∀ i, Arena (C i) n) where
  clip (v) : Ringed k v → Sq ((Arena.bulk m x).obj v) (F (wire r X v))
  hi (v) (pv) : (clip v pv).hi = (Arena.bulk m x).hi v
  lo (v) (pv) : (clip v pv).lo = (Arena.bulk m x).lo v
  square (v w) (pv pw) (g : Edge v w) :
    (clip v pv).Square (clip w pw) ((Arena.bulk m x).edge v w g) (F.map (lead r X v w g))

theorem Landing.land {m : Bulk U C} {r : Reader M D} {X : Board M D n} {k : ℕ}
    {F : AF r.heart.C m.plan.cat} {x : ∀ i, Arena (C i) n}
    (h : Landing m r X k F x)
    (exactF : F.Exact) (sizeF : ∀ Z, elen _ (F Z) = ENNReal.ofReal (len _ Z))
    (tiny : Tendsto (fun i => m.factor i * (x i).cost (len _) k) U.f (𝓝 0)) :
    fullRank r X k := by
  let y := runway r X
  let c : Arena.Glide k (Arena.bulk m x) (y.fly F) := {
    clip := h.clip
    mate := h.square
    high v pv := by
      change (h.clip v pv).pull (F.sub ⊤) = _
      rw [AF.sub_top,Sq.pull_top]
      exact h.hi _ _
    low v pv := by
      change (h.clip v pv).pull (F.sub ⊥) = _
      rw [AF.sub_bot,Sq.pull_bot]
      exact h.lo _ _ }
  rw [runway_good, Arena.cost]
  apply le_of_eq
  refine tendsto_nhds_unique (Arena.bulk_cost m x k _ (fun _ => (len _).nonneg _) ?_) tiny
  intro t
  rw [c.gauge_length (elen _), ← (elen _).iso (y.fly_gauge exactF k t).some]
  exact sizeF _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
