module

public import OAI.Geometry.PlaneColoring.Parity.Circuit.Scene
public import OAI.Geometry.PlaneColoring.Fan.Model.Guarantee
public import OAI.Geometry.PlaneColoring.Fan.Model.ProofVertex

/-!
# Observing shots via Fan

Lemmas for interpreting direction codes and field formulas.
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Parity.Circuit

open FiniteModel Words Fan Fan.Schema

/-! ### Indexing positions -/

def idx (k : Hex) : J := BitVec.ofNat 3 k.val

lemma idx_lt (k : Hex) : idx k < 6 := by revert k; decide
lemma hex_idx (k : Hex) : hex (idx k) = k := by revert k; decide
lemma parity_hex (k : J) : parity (hex k) = odd k := by revert k; decide
lemma odd_idx (k : Hex) : odd (idx k) = parity k := by revert k; decide

section
variable {k : J}

lemma idx_hex (hk : k < 6) : idx (hex k) = k := by revert k; decide
lemma hex_val (hk : k < 6) : (hex k).val = k.toNat := by revert k; decide
lemma hex_up (hk : k < 6) : hex (up k) = hex k + 1 := by revert k; decide
lemma hex_down (hk : k < 6) : hex (down k) = hex k - 1 := by revert k; decide
lemma hex_adj (hk : k < 6) (t) :
    hex (adj k t) = if t then hex k - 1 else hex k + 1 := by revert k t; decide
lemma hex_opp (hk : k < 6) : hex (opp k) = hex k + 3 := by revert k; decide

lemma adj_lt (hk : k < 6) (t) : adj k t < 6 := by revert k t; decide
lemma opp_lt (hk : k < 6) : opp k < 6 := by revert k; decide

end

/-! ### Formulas on words -/

def has (w : Word) (k : J) (c : C) : Prop :=
  color c ∈ w (hex k)

lemma uniform_iff (w : Word) (b : Bool) :
    Uniform (fun k => has w k 5) b ↔ Stripe b w := by
  change Uniform (fun k => 5 ∈ w (hex k)) b ↔ _
  simp only [Uniform]
  constructor
  · intro h k hk
    have := h (idx k) ⟨idx_lt _,by rwa [odd_idx]⟩
    rwa [hex_up (idx_lt k),hex_down (idx_lt k),hex_idx] at this
  · rintro h k ⟨hk,ho⟩
    rw [hex_up hk,hex_down hk]
    exact h _ (by rwa [parity_hex])

lemma full_iff (w : Word) (b : Bool) :
    Full (fun k => has w k 5) b ↔ FullStripe b w := by
  change Full (fun k => 5 ∈ w (hex k)) b ↔ _
  simp only [Full]
  constructor
  · intro h k hk
    have := h (idx k) ⟨idx_lt _,by rwa [odd_idx]⟩
    rwa [hex_idx] at this
  · rintro h k ⟨_,ho⟩
    exact h _ (by rwa [parity_hex])

lemma agree_iff (w v : Word) (k : J) :
    Agree (has w k) (has v k) ↔ w (hex k) = v (hex k) := by
  constructor
  · intro h
    ext c
    simpa only [has,color_codeC] using h (codeC c) (codeC_lt c)
  · intro h c _
    rw [has,has,h]

lemma palette_fifteen : palette 15 = centerFour := by decide
lemma palette_thirtyOne : palette 31 = centerFive := by decide

/-! ### Rail observations -/

variable {H : Cover} {s : Stage}

def wordsAt (m : Model H s) (i : s.Slot) (j : J) (t : Bool) : Set Word :=
  (H.plot m.base).cl (pic m i j).α t

variable (m : Model H s) (i : s.Slot) (k j : J) (t : Bool)

lemma observeA :
    m.view.A i rootV (dir k j) t = has ((pic m i j).w t) k := by
  simp only [Model.view,m.point_root,Frame.sample_eq_word,dir_j,dir_k]
  rfl

lemma rail_iff (p : Palette) :
    m.rail i rootV (dir k j) t p ↔ ∃ w ∈ wordsAt m i j t, w (hex k) = p := by
  rw [Model.rail,m.point_root,Frame.angle,dir_k,dir_j]
  exact cluster_iff_nat _

lemma observeB (p : Mask) :
    m.view.B i rootV (dir k j) t p ↔ ∃ w ∈ wordsAt m i j t, w (hex k) = palette p :=
  rail_iff ..

lemma observeH :
    m.view.railH i rootV (dir k j) t = fun c => ∀ w ∈ wordsAt m i j t, has w k c := by
  funext c
  apply propext
  constructor
  · intro h w hw
    exact h _ ((rail_iff ..).mpr ⟨w,hw,rfl⟩)
  · intro h p hp
    obtain ⟨w,hw,rfl⟩ := (rail_iff ..).mp hp
    exact h w hw

lemma observeY (c : C) :
    m.view.railY i rootV (dir k j) t c ↔ ∃ w ∈ wordsAt m i j t, has w k c := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨w,hw,rfl⟩ := (rail_iff ..).mp hp
    exact ⟨w,hw,h⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨_,(rail_iff ..).mpr ⟨w,hw,rfl⟩,h⟩

/-! ### Positions on the rim -/

lemma angle_dir (hk : k < 6) :
    (m.frame i).angle (dir k j) = (pic m i j).α + (hex k).val := by
  rw [Frame.angle,dir_j,dir_k,hex_val hk]
  rfl

lemma point_rim {k j : J} (hk : k < 6) (hj : j < h s.lot) :
    m.point i (rim k j) = tip m.base (pic m i j).α (hex k) := by
  rw [rim,m.point_step i rootV_safe (dir_ok.mpr ⟨hk,hj⟩),m.point_root,
    angle_dir m i k j hk]
  rfl

include m in
lemma first_lt : 0 < h s.lot := m.valid.1

/-! ### Blocker size -/

include m in
lemma multi_blocker [H.Good] {x : ℂ} {p : Mask} (h : H.Blocker x (palette p)) :
    multi s.lot p :=
  ⟨by rw [BitVec.le_def,← palette_card]; exact h.card_ge,
    (m.letter_pal h.1).2⟩

end OAI.Geometry.PlaneColoring.Parity.Circuit
