module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Mesh

/-!
# Finite cones and saturated pins
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

namespace Node

variable {D : Deck} {p q : Node D} {k : ℕ} {C x : ℝ}

/-! ## Finite boxes -/

def code (p : Node D) := (p.s, p.z)

lemma inj : Function.Injective (@code D) :=
  fun _ _ e => Node.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

def brick (D : Deck) (k : ℕ) (C : ℝ) : Finset (ℕ × ℤ) :=
  let b : ℤ := ⌈C / D.mesh k⌉₊
  Finset.Iic k ×ˢ Finset.Icc (-b) b

/-- Nodes through k layers in a bounded lag box. -/
def rack (D : Deck) (k : ℕ) (C : ℝ) : Finset (Node D) :=
  ((brick D k C).preimage code inj.injOn).filter (fun p => |p.center| ≤ C)

lemma mem_rack : p ∈ rack D k C ↔ p.s ≤ k ∧ |p.center| ≤ C := by
  simp only [rack, Finset.mem_filter, Finset.mem_preimage, brick,
    code, Finset.mem_product, Finset.mem_Iic, Finset.mem_Icc]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,abs_le.mp ?_⟩, h.2⟩⟩
  have h' := h.2
  rw [center, Deck.center, abs_mul, abs_of_pos (D.mesh_pos _)] at h'
  have he : |(p.z : ℝ)| ≤ C / D.mesh k :=
    (le_div_iff₀' (D.mesh_pos _)).mpr
      ((mul_le_mul_of_nonneg_right (D.mesh_anti h.1) (abs_nonneg _)).trans h')
  exact_mod_cast he.trans (Nat.le_ceil _)

lemma card_rack (D : Deck) (k : ℕ) (hC : 0 ≤ C) :
    ((rack D k C).card : ℝ) ≤ (k+1) * (2*(C / D.mesh k) + 3) := by
  let b := ⌈C / D.mesh k⌉₊
  have hb : (brick D k C).card = (k+1) * (2*b+1) := by
    unfold brick
    rw [Finset.card_product, Nat.card_Iic, Int.card_Icc]
    congr 1
    change (↑b + 1 - -(b : ℤ)).toNat = _
    omega
  have h : (rack D k C).card ≤ (k+1) * (2*b+1) := by
    rw [← hb]
    exact Finset.card_le_card_of_injOn code (fun _ h =>
      Finset.mem_preimage.mp (Finset.mem_filter.mp h).1) inj.injOn
  have hceil : (b : ℝ) < C / D.mesh k + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hC (D.mesh_pos _).le)
  refine (Nat.cast_le (α:=ℝ)).mpr h |>.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

instance : LocallyFiniteOrderBot (Node D) := by
  classical
  refine LocallyFiniteOrderBot.ofIic _ (fun q =>
    (rack D q.s (|q.center| + (Free.T+1))).filter (· ≤ q)) (fun q p => ?_)
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  refine mem_rack.mpr ⟨s_mono h, ?_⟩
  have hp := hull_mono h p.center_mem
  rw [abs_le]
  constructor
  · linarith [hull_span q.center_mem hp, neg_le_abs q.center]
  · linarith [hull_span hp q.center_mem, le_abs_self q.center]

/-! ## Maximal free index -/

lemma exists_free (D : Deck) : ∃ p : Node D, p.s = 0 := by
  have h : D.layer 0 2 ≠ 0 := div_ne_zero
    ((Free.plateau_raw (x:=2) ⟨le_rfl, by linarith [Free.T_ge]⟩).symm ▸ one_ne_zero)
    Free.area_pos.ne'
  obtain ⟨S,hs,he,_⟩ := active D 2 0
  have hn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => h (by rw [← he, e]; simp)
  obtain ⟨p,hp⟩ := hn
  exact ⟨p,hs _ hp⟩

lemma exists_top_free (D : Deck) :
    ∃ p : Node D, p.s = 0 ∧ ∀ q, q.s = 0 → q ≤ p := by
  let S := rack D 0 (Free.T+1)
  have h (p : Node D) : p ∈ S ↔ p.s = 0 := by
    rw [mem_rack, Nat.le_zero, and_iff_left_iff_imp]
    intro hp
    rw [abs_le]
    constructor <;> linarith [center_free hp, Free.T_ge]
  obtain ⟨q,hq⟩ := exists_free D
  obtain ⟨p,hp,hm⟩ := Finset.exists_maximal (s:=S) ⟨q,(h q).mpr hq⟩
  have hp' := (h p).mp hp
  exact ⟨p,hp',fun q hq => (free_total hq hp').elim id (hm ((h q).mpr hq))⟩

def freeEnd (D : Deck) := (exists_top_free D).choose

@[simp] lemma freeEnd_s : (freeEnd D).s = 0 := (exists_top_free D).choose_spec.1

lemma le_freeEnd : p ≤ freeEnd D ↔ p.s = 0 := by
  refine ⟨fun h => ?_, (exists_top_free D).choose_spec.2 p⟩
  exact Nat.eq_zero_of_le_zero ((s_mono h).trans_eq freeEnd_s)

lemma sum_freeEnd (D : Deck) (x : ℝ) :
    ∑ p ∈ Finset.Iic (freeEnd D), p.inc x = Free.leaf x :=
  sum_layer_eq (fun _ hp => le_freeEnd.mp (Finset.mem_Iic.mp hp))
    (fun _ h _ => Finset.mem_Iic.mpr (le_freeEnd.mpr h))

/-! ## Saturation

The odd center index nearest a lag reaches the entire layer
and all earlier layers not just at the point but within a
small neighborhood. -/

/-- Saturating index on positive layer k+1. -/
def pin (D : Deck) (x : ℝ) (k : ℕ) : Node D where
  s := k+1
  z := 2 * ⌊x / D.mesh (k+1) / 2⌋ + 1
  valid h := by omega

@[simp] lemma pin_s : (pin D x k).s = k+1 := rfl

lemma pin_charge : (pin D x k).charge = 2*(k+1)+1 := by
  rw [charge, parity, pin_s, ite_eq_right k.succ_ne_zero]
  simp only [pin]
  omega

lemma pin_near : |x - (pin D x k).center| ≤ D.mesh (k+1) := by
  rw [center, pin_s]
  nth_rw 1 [← one_mul (D.mesh (k+1))]
  refine D.center_gap ?_
  unfold pin
  push_cast
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (x / D.mesh (k+1) / 2),
    Int.lt_floor_add_one (x / D.mesh (k+1) / 2)]

lemma pin_close : |x - (pin D x k).center| ≤ D.σ := pin_near.trans (D.mesh_le _)

lemma pin_mono (D : Deck) (x : ℝ) : Monotone (pin D x) := by
  intro k l h
  rcases h.lt_or_eq with h|rfl
  · refine le_of_gap (by rw [pin_charge, pin_charge]; omega) ?_
    rw [pin_s, pin_s]
    refine (abs_sub_le _ x _).trans ?_
    rw [abs_sub_comm _ x]
    exact add_le_add pin_near pin_near
  · exact le_rfl

lemma pin_hits {y : ℝ} (hn : |y-x| ≤ D.mesh (k+1) / 8)
    (hs : p.s ≤ k+1) (hp : p.inc y ≠ 0) : p ≤ pin D x k := by
  let q := pin D x k
  have hc : |p.center - q.center| < D.mesh p.s + D.mesh q.s := by
    rw [show q.s = k+1 from rfl]
    have hq : |x - q.center| ≤ D.mesh (k+1) := pin_near
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp hn, abs_le.mp (focus hp), abs_le.mp hq,
      D.mesh_anti hs, D.mesh_pos (k+1)]
  rcases comparable hc with h|h
  · exact h
  rcases h.lt_or_eq with h|e
  · have hp' : p.s ≠ 0 := (Nat.lt_of_lt_of_le
      (show 0 < q.s from k.succ_pos) (s_mono h.le)).ne'
    have hlt := charge_strict h hp'
    unfold q at hlt
    rw [pin_charge] at hlt
    have := p.charge_bounds
    omega
  · exact e.ge

lemma pin_thick {y : ℝ} (hn : |y-x| ≤ D.mesh (k+1) / 8) :
    Real.exp y * (∑ p ∈ Finset.Iic (pin D x k), p.inc y) =
      Free.thick y + D.σ * (k+1 : ℕ) :=
  thick_eq (fun _ h => s_mono (Finset.mem_Iic.mp h))
    (fun _ hs hp => Finset.mem_Iic.mpr (pin_hits hn hs hp))

lemma pin_thick_pos {y : ℝ} (hn : |y-x| ≤ D.mesh (k+1) / 8) :
    0 < ∑ p ∈ Finset.Iic (pin D x k), p.inc y := by
  apply pos_of_mul_pos_right _ (Real.exp_pos y).le
  rw [pin_thick hn]
  exact add_pos_of_nonneg_of_pos (Free.thick_nonneg _) (mul_pos D.σ_pos (by positivity))

end Node

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
