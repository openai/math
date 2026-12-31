module

public import OAI.NumberTheory.Langlands.Bose.Layer.LayerSale
public import OAI.NumberTheory.Langlands.Bose.Tray.FactorTray
public import OAI.NumberTheory.Langlands.Bose.Fresh
public import OAI.NumberTheory.Langlands.Tensor.Price.Compare
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI

/-! # Reduction bound and exact fresh prices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor
open _root_.MeasureTheory Filter Topology

namespace Tray

open Analysis.Langlands

open Layer

variable {K k ι L : Type} [Field K] [Field k] [Fintype ι] [Fintype L]
  {t : Finset Space} {l : ι → Lens Space} {f : ι → Space → ℝ}

section

variable {R : Type} [CommRing R]

def post (φ : R →+* K) : (L → R) →+* (L → K) where
  toFun y z := φ (y z)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem map_layout (φ : R →+* K) (t b l) (y : ι → L → R) :
    (layout t b l y).map (post φ) = layout t b l (fun i => post φ (y i)) := by
  rw [layout, layout, Sheet.map_mul_hom, Sheet.map_prod_hom]
  simp_rw [Lens.map_sheet]
  have hl : (labels t id).map (post φ : (L → R) →+* _) = labels t id :=
    map_labels t (id : L → L) φ id
  rw [hl]

theorem cost_le [ScoreAPI] (σ : Stage Space K) (r : Stage Space k)
    (φ : R →+* K) (ψ : R →+* k)
    (he : ∀ {α} [Finite α] (A : Format Space α) (v : α → R),
      r.p.eval A (ψ ∘ v) ≤ σ.p.eval A (φ ∘ v)) (x : Sheet Space R) :
    r.p.cost (x.map ψ) ≤ σ.p.cost (x.map φ) := by
  induction x using Sheet.inductionOn with | mk F v =>
    rw [Sheet.map_mk, Sheet.map_mk, r.sheet.cost_mk, σ.sheet.cost_mk]
    refine iSup_mono fun t => iSup_mono fun _ => ?_
    let d := Function.Embedding.subtype (· ∈ t)
    exact wExtend_mono (r.law.score_le_of_ring σ.law ψ φ he (v ∘ d) (F.pull d).valid)

theorem sale_map (σ : Stage Space K) (φ : R →+* K)
    (x : Sheet Space (L → R)) :
    sale σ (x.map (post φ)) = σ.p.cost ((x.map fun y => ∑ j, y j).map φ) := by
  rw [sale_eq, Sheet.map_map, Sheet.map_map]
  simp [post]
end

variable [ChordAPI] [Nonempty L]

theorem split_lower [Fintype k]
    {r : Stage Space k} (cal : r.Calibrated) (ht : t.Nonempty)
    (up : ∀ i, (l i).Upgrade (suppFun t) (f i))
    (band : ∀ i, FreshBand (Fintype.card k) t (f i))
    {C : Type} (e : L ≃ C × (ι → k)) :
    ↑(meanWidth t * Real.log (Nat.card L) + ∑ i, gain r.b t (f i)) ≤
      sale r (layout t r.b l (fun i z => (e z).2 i)) := by
  classical
  let inj (c : C) := e.symm (c, 0)
  have : Function.Injective inj := fun _ _ h => congrArg Prod.fst (e.symm.injective h)
  have : Finite C := Finite.of_injective inj this
  let := Fintype.ofFinite C
  have : Nonempty C := ⟨(e Classical.ofNonempty).1⟩
  rw [split_sale, sale_labels cal ht]
  have eq : meanWidth t * Real.log (Nat.card L) =
      meanWidth t * Real.log (Nat.card C) +
        ∑ _i : ι, meanWidth t * Real.log (Fintype.card k) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod,
      Fintype.card_fun, Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have cast (z : ι → ℝ) : (↑(∑ i, z i) : EReal) = ∑ i, (z i : EReal) :=
    map_sum (⟨⟨_, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) z _
  rw [eq, add_assoc, ← Finset.sum_add_distrib, EReal.coe_add, cast]
  exact add_le_add le_rfl (Finset.sum_le_sum (fun _ _ => slot_lower cal.eu (band _) (up _)))

variable [SheetAPI] [WidthAPI]

omit [ChordAPI] in
theorem calibrate {p : Price Space K} {τ} (hp : p.MetricLaw τ) (na : τ.side = 0)
    {b} (hb : 0 < b) : (stage hp na hb).Calibrated :=
  ⟨euclidean hp na hb, hp.toLaw.width_eq na hp.gap_eq⟩

theorem exact_sale [ScoreAPI]
    {σ : Stage Space K} (cal : σ.Calibrated) (ht : t.Nonempty)
    {q : ℕ} {y : ι → L → K} (fresh : Fresh σ.p σ.τ q y)
    (up : ∀ i, (l i).Upgrade (suppFun t) (f i))
    (band : 1 < q → ∀ i, FreshBand q t (f i)) :
    sale σ (layout t σ.b l y) =
      ↑(meanWidth t * Real.log (Nat.card L) + ∑ i, gain σ.b t (f i)) := by
  have u := upper cal ht up fresh.abs_le
  cases fresh with
  | empty => simp [layout, sale_labels cal ht]
  | @slot R k C _ _ _ φ ψ p hp hq int he e lift =>
    refine le_antisymm u ?_
    let := Fintype.ofFinite k
    choose z fz gz using lift
    let r := stage hp rfl σ.pos
    have lo := split_lower (calibrate hp rfl σ.pos) ht up (by
      rw [Nat.card_eq_fintype_card] at hq
      rw [hq]
      exact band (by rw [← hq];exact Fintype.one_lt_card)) e
    refine lo.trans ?_
    change sale r (layout t σ.b l _) ≤ _
    have a : y = fun i => post φ (z i) := funext fun i => funext fun j => (fz i j).symm
    have b : (fun i j => (e j).2 i) = fun i => post ψ (z i) := funext fun i => funext fun j => (gz i j).symm
    rw [a, b, ← map_layout, ← map_layout, sale_map, sale_map]
    exact cost_le σ r φ ψ he _

end Tray
end OAI.NumberTheory.Langlands.Bose
