module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Asset

@[expose] public noncomputable section

open OAI.NumberTheory.RankCircuits Bose Filter Topology
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.CT.Deliver
open Dusk

variable {S : Scene} {p : Nat.Primes}
variable {α β γ P Q : Type}

/-- Exposing a fresh finite alphabet P. -/
structure Expands [Finite P] (x : Ledger S p α) (X : Ledger S p (α × P)) : Prop where
  eq (d : Day S p) {γ : Type} [Finite γ] (f : γ → α) (z : Ledger S p γ) :
    cost d (pre f x + z) = cost d (pre (Prod.map f id) X + pre Prod.fst z)

lemma expands_zero : Expands (0 : Ledger S p α) (0 : Ledger S p (α × Unit)) := by
  refine ⟨fun d γ _ _ z => ?_⟩
  simp only [map_zero, zero_add]
  exact (cost_equiv d (.prodPUnit _) z).symm

namespace Expands

variable [Finite P] [Finite Q] {x : Ledger S p α} {X : Ledger S p (α × P)}

lemma charge [Finite α] (h : Expands x X) (d : Day S p) : cost d x = cost d X := by
  simpa using h.eq d id 0

lemma pull (h : Expands x X) (f : β → α) :
    Expands (pre f x) (pre (Prod.map f id) X) := by
  refine ⟨fun d γ _ g z => ?_⟩
  rw [pre_pre, pre_pre]
  exact h.eq d (f ∘ g) z

lemma extra (h : Expands x X) (y : Ledger S p α) :
    Expands (x + y) (X + pre Prod.fst y) := by
  refine ⟨fun d γ _ f z => ?_⟩
  simp only [map_add, add_assoc, pre_pre]
  rw [h.eq, map_add (pre _), pre_pre]
  rfl

lemma add {y : Ledger S p α} {Y : Ledger S p (α × Q)}
    (h : Expands x X) (k : Expands y Y) :
    Expands (x + y) (P := P × Q)
      (pre (Prod.map id Prod.fst) X + pre (Prod.map id Prod.snd) Y) := by
  refine ⟨fun d γ _ f z => ?_⟩
  rw [map_add (pre _), add_assoc, h.eq, map_add (pre _), pre_pre, add_left_comm, k.eq]
  symm
  rw [← cost_equiv d (.prodAssoc γ P Q)]
  simp only [map_add, pre_pre]
  rw [add_assoc, add_left_comm]
  rfl

end Expands

/-- The thermal coin. -/
def coin : (ℕ+ → ℝ) →+ Ledger S p α where
  toFun c := pack fun i => Aero.coin (c ⟨i.t, i.pos⟩)
  map_zero' := show cash (0 : ℝ) = _ from map_zero _
  map_add' _ _ := by simp [pack_add]

lemma coin_eq (c) :
    coin c = (pack fun i => Aero.coin (c ⟨i.t,i.pos⟩) : Ledger S p α) := rfl

@[simp] lemma pre_coin (f : β → α) (c) :
    pre (S := S) (p := p) f (coin c) = coin c := by
  simp only [coin_eq, pre_pack, Aero.pre_coin]

@[simp] lemma coin_const (c : ℝ) :
    coin (fun _ => c) = (cash c : Ledger S p α) := rfl

lemma Expands.plus [Finite P] {x : Ledger S p α} {X : Ledger S p (α × P)}
    (h : Expands x X) (c) :
    Expands (x + coin c) (X + coin c) := by
  simpa only [pre_coin] using h.extra (coin c)

/-- Raw device rendering, temperature-indexed. -/
def mint (S : Scene) (x : ℕ+ → Device S.Site (α → Cp p)) : Ledger S p α :=
  pack fun i => Aero.mint _ (x ⟨i.t,i.pos⟩)

variable (S) (x : ℕ+ → Device S.Site (α → Cp p))

lemma mint_eq : mint S x = pack fun i => Aero.mint _ (x ⟨i.t,i.pos⟩) := rfl

lemma mint_pre (f : β → α) :
    mint S (fun t => (x t).map (fun g => g ∘ f)) = pre f (mint S x) := by
  simp only [mint_eq, pre_pack, Aero.pre_mint]

lemma mint_prod (y : ℕ+ → Device S.Site (α → Cp p)) :
    mint S (fun t => (x t).prod (y t)) = mint S x + mint S y := by
  simp only [mint_eq, Aero.mint_prod, pack_add]

lemma mint_bonus (b : ℕ+ → ℝ) :
    mint S (fun t => (x t).bonus (b t)) = mint S x + coin b := by
  simp only [mint_eq, Aero.mint_bonus, coin_eq, pack_add]

lemma expands_mint [Fintype P] (y : ℕ+ → Device S.Site (α × P → Cp p))
    (h : ∀ t, ∃ e : (y t).X ≃ (x t).X, (y t).loc.Local (x t).loc e ∧
      (∀ w, (y t).w w = (x t).w (e w)) ∧
      ∀ w a, (x t).val (e w) a = ∑ j, (y t).val w (a,j)) :
    Expands (mint S x) (mint S y) := by
  refine ⟨fun d γ _ f z => ?_⟩
  let := Fintype.ofFinite γ
  obtain ⟨z,rfl⟩ := pack_surj z
  simp only [mint_eq, pre_pack, ← pack_add]
  refine tendsto_nhds_unique (cost_spec ..) ((cost_spec ..).congr fun i => ?_)
  obtain ⟨e,he,hw,hv⟩ := h ⟨i.t,i.pos⟩
  obtain ⟨D,hD⟩ := Aero.mint_surj _ (z i)
  rw [← hD]
  simp only [Aero.pre_mint, ← Aero.mint_prod, Aero.cost_mint']
  refine i.market.iso (e.prodCongr (.refl _)) (fun _ _ _ p => ⟨he _ p.1,p.2⟩) ?_
    (fun _ => congrArg (· + _) (hw _))
  rintro ⟨w,j⟩
  change ∑ a : γ × P, (y ⟨i.t,i.pos⟩).val w (f a.1,a.2) * D.val j a.1 =
    ∑ a : γ, (x ⟨i.t,i.pos⟩).val (e w) (f a) * D.val j a
  simp only [Fintype.sum_prod_type, hv, Finset.sum_mul]

open OAI.NumberTheory.ExtendedRiemannHypothesis

lemma mint_scale {c : Cp p} (hc : c ≠ 0) :
    mint S (fun t => (x t).map (fun f a => c * f a)) = mint S x := by
  have h : Tendsto (fun i => Real.log ‖c‖ / i.t) (dawn S p) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_t_real S p)
  conv => rhs; rw [← zero_add (mint S x), ← map_zero cash, ← pack_coin_lim h]
  rw [mint_eq, mint_eq, ← pack_add]
  refine pack_congr (.of_forall fun i => ?_)
  have eq : i.market.q.val (.subsingle _ Unit) (fun _ => c) = ↑(Real.log ‖c‖ / i.t) := by
    rw [QPrice.val_const]
    change scaleBot 1 (logBot (i.w c)) = _
    rw [scaleBot_one, logBot_of_ne_zero (i.w.pos hc).ne', i.log_w]
  rw [← Aero.post_eq_coin _ eq, Aero.post, ← Aero.mint_prod]
  symm
  refine Aero.mint_eq (.punitProd _) (fun _ _ _ q => q.2) (fun _ => ?_) (fun _ => zero_add _)
  ext
  rfl

end OAI.NumberTheory.BSD.RADCOM.CT.Deliver
