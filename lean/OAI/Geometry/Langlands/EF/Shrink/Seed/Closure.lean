module

public import OAI.Geometry.Langlands.EF.Shrink.Seed.API
import OAI.Geometry.Langlands.EF.Shrink.Seed.Bundle
import OAI.Geometry.Langlands.EF.Graph
import Mathlib.Tactic.Ring

/-!
# Seed at large scale

Produce the grid, place a graph within node capacity, and check all
size bounds. This closes the seed assertion.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Seed

open Page

theorem card_face (i) : Nat.card (Face i) = 2^i := by
  rw [Nat.card_eq_fintype_card]
  simp [Face, ZMod.card]

def split (i j : ℕ) {k} (h : k = i+j) : Face k ≃+ Face i × Face j where
  toEquiv :=
    let e : Fin k ≃ Fin i ⊕ Fin j := Fintype.equivOfCardEq (by simp [h])
    (e.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  map_add' _ _ := rfl

variable {s : Scale} {α : Type} [Bits α] {d u : ℕ}

theorem setup_exists (C : Grid s) (G : XGraph s.Lane (pos α))
    (hd : 4 ≤ d) (hu : u ≤ C.m) (div : 2^u ∣ pages s)
    (room : Nat.card G.V * high C ≤ pages s) :
    Nonempty (Setup C G d u) := by
  obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le hu
  let σ : High C ≃+ Face w × Face u := split w u ((add_comm u w) ▸ hw)
  obtain ⟨b, hb⟩ := div
  obtain ⟨node⟩ : Nonempty (Fin b × Face u ≃ Node s) := by
    rw [← Finite.card_eq, Nat.card_prod, card_face, Nat.card_fin, Nat.card_fin, hb, mul_comm]
  obtain ⟨ι⟩ : Nonempty (G.V × Face w ↪ Fin b) := by
    let := Fintype.ofFinite G.V
    apply Function.Embedding.nonempty_of_card_le
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_prod]
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := u) (by decide : 0 < 2))
    rwa [mul_assoc, mul_comm b, ← hb, ← card_face u, ← Nat.card_prod,
      ← Nat.card_congr σ.toEquiv]
  let splitNode : Shell C G ≃ (G.V × Face w) × Face u :=
    (Equiv.prodCongr (Equiv.refl _) σ.toEquiv).trans (Equiv.prodAssoc _ _ _).symm
  refine ⟨{ slot := Fin.castLEEmb hd
            fib := ⟨Fin b, node⟩
            node := (splitNode.toEmbedding.trans
              (ι.prodMap (Function.Embedding.refl _))).trans node.toEmbedding
            move := fun x => σ.symm (0, x)
            shift := ?_ }⟩
  intro v h r a
  let p x := (ι (v, (σ x).1), (σ x).2)
  change node ((node.symm (node (p h))).1, (node.symm (node (p h))).2 + a.1) =
    node (p (h + σ.symm (0, a.1)))
  simp [p]

structure Large (s : Scale) : Prop where
  size : 100 ≤ s.L
  dim : s.L * 41 ≤ s.n
  constants : Nat.card Truth ≤ s.n

namespace Large

variable (h : Large s)
include h

theorem big : 100 ≤ s.n := by have := h.size; have := h.dim; omega

theorem split_gain : s.n^4 + s.n * s.L * 40 + s.n * s.L ≤ s.n^6 := by
  have hn := h.big
  calc
    _ = s.n^4 + s.n * (s.L * 41) := by ring
    _ ≤ s.n^4 + s.n * s.n := Nat.add_le_add_left (Nat.mul_le_mul_left _ h.dim) _
    _ ≤ s.n^4 + s.n^4 := by
      rw [← pow_two]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (by decide)) _
    _ = s.n^4 * 2 := by ring
    _ ≤ s.n^5 := by
      rw [pow_succ _ 4]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ s.n^6 := Nat.pow_le_pow_right (by omega) (by decide)

theorem grid : ∃ C : Grid s, s.n * s.L ≤ C.m := by
  have hdim := h.split_gain
  let k := s.n * s.L * 40
  obtain ⟨m, hm⟩ : ∃ m, s.n^6 = m + (s.n^4 + k) :=
    ⟨s.n^6 - (s.n^4 + k), by omega⟩
  obtain ⟨bit⟩ : Nonempty (Face k ≃ Fin s.f) := by
    rw [← Finite.card_eq, card_face, Nat.card_fin, s.f_eq, s.b_eq, s.t_eq,
      ← pow_mul 2, ← pow_mul]
  refine ⟨⟨m, k, ((split _ _ hm).trans
    ((AddEquiv.refl _).prodCongr (split _ _ rfl))).symm, bit⟩, ?_⟩
  change _ ≤ m
  omega

theorem divides (hu : u ≤ s.n * s.L) : 2^u ∣ pages s := by
  refine Nat.dvd_div_of_mul_dvd ?_
  rw [s.e_eq]
  refine dvd_trans ?_ (Nat.dvd_mul_left _ s.r)
  rw [s.T_eq, s.P_eq, s.b_eq, s.t_eq, ← pow_mul 2, ← pow_mul, ← pow_add, ← pow_add]
  refine Nat.pow_dvd_pow _ (le_trans ?_ (Nat.pow_le_pow_right
    (lt_of_lt_of_le (by decide) h.big) (by decide : 6 ≤ 10)))
  have := h.split_gain
  omega

theorem fits : Nat.card Truth * s.f ^ 4 ≤ 2^s.b := by
  rw [s.f_eq, s.b_eq, s.t_eq, ← pow_mul 2, ← pow_mul, ← pow_mul]
  have hn := h.big
  refine le_trans (Nat.mul_le_mul_right _ (h.constants.trans Nat.lt_two_pow_self.le)) ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have base : ∀ i : ℕ, 16 ≤ i → i * 161 ≤ 2^i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have hlo : s.n ≤ s.n * s.L := Nat.le_mul_of_pos_right _ (by have := h.size; omega)
  have := base (s.n * s.L) (by omega)
  omega

theorem slack : 2 * s.t^20 ≤ s.b^20 := by
  rw [s.b_eq, ← pow_mul]
  have ht : 2 ≤ s.t := by rw [s.t_eq]; have := h.big.trans Nat.lt_two_pow_self.le; omega
  refine le_trans (Nat.mul_le_mul_right _ ht) ?_
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by have := h.size; omega)

omit h in
theorem bpos (s : Scale) : 0 < s.b := by
  rw [s.b_eq, s.t_eq]
  exact Nat.pow_pos (Nat.pow_pos (by decide))

theorem room (C : Grid s) {v} (hv : v * s.H ≤ 2 * s.e * s.t^20) :
    v * high C ≤ pages s := by
  have hp : 0 < s.P := by rw [s.P_eq]; exact Nat.pow_pos (by decide)
  have hb : 0 < s.b^20 := Nat.pow_pos (bpos s)
  have eq : s.H = high C * (s.P * s.f) := by
    rw [← s.card_lane, ← Nat.card_congr C.lane.toEquiv, Nat.card_prod,
      Nat.card_prod, Nat.card_congr C.bit, Nat.card_fin,
      card_face (s.n^4), s.P_eq]
    rfl
  refine (Nat.le_div_iff_mul_le (Nat.mul_pos hp hb)).mpr (Nat.le_of_mul_le_mul_right ?_ hb)
  calc
    _ = v * s.H := by rw [eq, s.f_eq]; ring
    _ ≤ 2 * s.e * s.t^20 := hv
    _ = s.e * (2 * s.t^20) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h.slack
theorem seed_at (hd : 4 ≤ d) : At s d := by
  obtain ⟨C, hC⟩ := h.grid
  let M := s.e * s.t^20 / s.H
  have enough v (hv : v ≤ M + M) : v * s.H ≤ 2 * s.e * s.t^20 := by
    refine le_trans (Nat.mul_le_mul_right _ hv) ?_
    rw [← two_mul, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  intro α _ hα
  refine ⟨layout C α, ?_, ?_⟩
  · change Nat.card (_ × _) ≤ _
    rw [Nat.card_prod, Nat.card_fin]
    exact (h.room C (enough (width α) (hα.trans (Nat.le_add_right _ _)))).trans (Nat.div_le_self _ _)
  intro N hN u hu
  rw [s.b_eq, s.t_eq, ← pow_mul, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at hu
  obtain ⟨G, hv, hG⟩ := hN.graph
  have den := enough _ (hv.trans (Nat.add_le_add (le_refl _) hα))
  obtain ⟨S⟩ := setup_exists C G hd (hu.trans hC) (h.divides hu) (h.room C den)
  exact ⟨S.schema, S.rack, S.state, S.fits (bpos s) h.fits,
    S.active_count.trans_le den, fun _ _ => rfl, fun z => (S.semantics z).trans (hG z).symm⟩

end Large

/-- Initial frames exist at all sufficiently large scales. -/
public theorem seed : Theorem := by
  intro L hL d hd
  refine (Filter.eventually_ge_atTop (max (L * 41) (Nat.card Truth))).mono ?_
  intro n hn
  exact Large.seed_at ⟨hL, (le_max_left ..).trans hn, (le_max_right ..).trans hn⟩ hd

end OAI.Geometry.Langlands.EF.Shrink.Seed
