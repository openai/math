module
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Tint
public import OAI.NumberTheory.HeckeWeil.Flats.Stamp.Settle

/-!
# Fixed-rate templates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Stamp

open OAI.NumberTheory.Transcendence Schanuel TensorPrice
open Filter
open scoped Classical

variable {M : Market} {D : Type} [Fintype D] {r : Request M.S D}

lemma stencil_of_tests {k n h : ℕ} {u : ℝ} {P : Set ℚ} {A : Set (Obj ℚ M.S)}
    (hp : P.Finite)
    (hall : ∀ w ∈ A, CaseOK M (k * r.mass) r.mark u P w)
    (small : (Nat.card (M.S → P)) ^ 2 ≤ 2 ^ n)
    (ht : Tests A h (n / 2) r.layout ask) :
    Stencil M r k n h u := by
  let := hp.fintype
  obtain ⟨W, hw, g, d⟩ := ht
  choose T hT hy using fun i : W =>
    CaseOK.tint (r := r) (hall _ (g i.val i.prop))
  refine ⟨W × (M.S → P), inferInstance, Function.uncurry T, ?_,
    fun j => ⟨(hT j.1 j.2).qty, (hT j.1 j.2).mark, (hT j.1 j.2).charge⟩, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, ← Nat.card_eq_fintype_card]
    rify at small ⊢
    apply le_of_sq_le_sq _ (by positivity)
    have hm : (W.card : ℝ) ^ 2 ≤ 2 ^ n := by
      refine (pow_le_pow_left₀ (by positivity) hw 2).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    rw [mul_pow, sq ((2 : ℝ) ^ n)]
    gcongr
  · intro f cf hf
    exact d f (fun x => tiny (cf x)) fun w mw =>
      hy ⟨w, mw⟩ f (fun j => hf (⟨w, mw⟩, j))

open scoped Pointwise in
lemma stencil_of_buy {k : ℕ} {u : ℝ}
    (h : AsymptoticSpan (bundle r.edge r.width) (M.tray (k * r.mass) r.mark u)) (c : ℕ) :
    ∀ᶠ n in atTop, Stencil M (r.scale n) k n (c * n) (n * u) := by
  obtain ⟨A, hA, g, t⟩ := h c (1 / 2) (by norm_num)
  obtain ⟨P, hP, all⟩ := CaseOK.palette hA g
  filter_upwards [t, grow 1 ((Nat.card P * Nat.card M.S) * 2)] with n ht hs
  obtain ⟨hp, b⟩ := count_palette hP n
  rw [one_mul, pow_mul, pow_mul] at hs
  refine stencil_of_tests (P := P ^ n) (A := Words A n) hp ?_ ?_ ?_
  · rw [Request.mass_scale, mul_left_comm k n]
    exact all n
  · rw [Nat.card_fun]
    exact le_trans (by gcongr) hs
  · rw [Nat.cast_mul, show (n : ℝ) / 2 = 1 / 2 * n by ring]
    apply ht
    change (kit _ _).obj = _
    rw [kit_obj, ← bundle_smul]; rfl

/-- One fixed base request, with repetition count sufficiently large,
admits a balanced block constrained structurally on each path.
The base rate is increased by a constant per repetition, irrespective
of the size of the base request. -/
lemma template [Laws] {k L H : ℕ} (ck : M.Cushion k)
    (hr : 0 < r.mass) (hL : 0 < L) :
    ∀ᶠ n in atTop, ∃ B : Block M (r.scale n),
      B.Good (bump M k) L H ∧ B.reserve ≤ n * (M.minimum r + bump M k) := by
  filter_upwards [stencil_of_buy (ck.buy hr) (H * r.mass), eventually_ge_atTop 1,
    grow ((L * bump M k + H) * r.mass + 3) 1] with n hs hn big
  rw [show H * r.mass * n = H * (r.scale n).mass by rw [Request.mass_scale]; ring] at hs
  have nm : n ≤ (r.scale n).mass := by
    rw [Request.mass_scale]; exact Nat.le_mul_of_pos_right _ hr
  have := ck.nn r
  obtain ⟨B, g, e⟩ := hs.settle hn nm hL (by positivity) (by
    rw [Request.mass_scale]; rw [pow_one] at big
    nlinarith only [big, Nat.zero_le ((L * bump M k + H) * r.mass)])
  refine ⟨B, g, ?_⟩
  rw [e]
  unfold bump
  push_cast
  nlinarith [show (0 : ℝ) ≤ n * M.overhead by positivity]

end OAI.NumberTheory.HeckeWeil.Flats.Stamp
