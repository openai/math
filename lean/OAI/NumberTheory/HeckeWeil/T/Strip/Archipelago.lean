module
public import OAI.NumberTheory.HeckeWeil.T.Strip.Soft
public import OAI.NumberTheory.HeckeWeil.T.Middle.Copy
public import OAI.NumberTheory.HeckeWeil.T.Volume.Market

/-!
# Separate at two hubs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

namespace Strip

open Gen Gen.Ctx

variable {K : Type} [Field K] {C : Tariff K} {P : Price Site C}
variable {r L J : ℝ} {s : Finset Plane} {k : ℕ}

/-- Archipelago of cloud sites, positive shore at L and negative shore at -J. -/
def sea (r : ℝ) (s : Finset Plane) (L J : ℝ) := insert (hub L) (market r s (hub (-J)))

lemma left : hub L ∈ sea r s L J := Finset.mem_insert_self ..

lemma right : hub (-J) ∈ sea r s L J :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self ..)

lemma sub : zone r s ⊆ sea r s L J :=
  (Finset.subset_insert ..).trans (Finset.subset_insert ..)

lemma mid : (0 : Site) ∈ sea r s L J := sub (zone_base ..)

lemma span (hL : 0 < L) (hJ : 0 < J) :
    dist (hub L) (hub (-J)) = L + J := by
  rw [dist_hub, sub_neg_eq_add, abs_of_pos (add_pos hL hJ)]

lemma wide (r : ℝ) (s : Finset Plane) (hL : 0 < L) (hJ : 0 < J) :
    L + J ≤ width (sea r s L J) := by
  rw [← span hL hJ, ← width_pair]
  exact width_mono (Finset.insert_subset left (Finset.singleton_subset_iff.mpr right))

section
variable (C) (r) (s) (k)

/-- Uniform scale of errors. -/
def fog := C.unit r s * Real.log (k + 2)

lemma fog_log : C.unit r s * Real.log k ≤ fog C r s k := by
  refine mul_le_mul_of_nonneg_left ?_ (C.unit_nonneg ..)
  rcases k with _ | k
  · rw [Nat.cast_zero, Real.log_zero, zero_add]; positivity
  exact Real.log_le_log (by positivity) (by linarith)

lemma fog_nn : 0 ≤ fog C r s k :=
  mul_nonneg (C.unit_nonneg ..) (Real.log_nonneg (by linarith))

lemma fog_bool : C.unit r s * Real.log (Nat.card Bool) ≤ fog C r s k := by
  refine mul_le_mul_of_nonneg_left ?_ (C.unit_nonneg ..)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
  exact Real.log_le_log (by norm_num) (by linarith)

lemma fog_c : C.c * Real.log (Nat.card Bool) ≤ fog C r s k :=
  (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left
    (width_nonneg _)).trans (zone_price C r s)) (Real.log_natCast_nonneg _)).trans (fog_bool ..)

end

variable {X : Type} [Finite X]
variable {V : View Site X} {w : X → ℝ} {T : X → K} {f : X → Bool}

/-- Conditional separation earns the negative shore's width. -/
lemma conditional (P : Price Site C) (hL : 0 < L) (hJ : 0 < J)
    (hw : V.Score w) (supp : V.supp ⊆ sea r s L J)
    (kn : ∀ b ∈ market r s (hub (-J)), V.Has b f)
    (T : X → K) (k : ℕ) :
    soft (J + C.c) (P.lots V w T f) ≤ P.score V w T + ↑(fog C r s k) := by
  refine (Price.soft_raise (add_pos_of_pos_of_nonneg hJ C.c_nonneg).le hJ.le C.c_nonneg
    le_rfl _).trans (add_le_add ?_ (WithBot.coe_le_coe.mpr (fog_c ..)))
  refine P.lots_conditional hw supp (z := {0, hub L})
    (Finset.insert_subset mid (Finset.singleton_subset_iff.mpr left))
    (Finset.mem_insert_self ..) (kn _ (Finset.mem_insert_of_mem (zone_base ..))) ?_ hJ ?_ ?_ T
  · intro b hb hn
    rcases Finset.mem_insert.mp hb with e | hb
    · simp [e] at hn
    exact kn b hb
  · rw [width_pair, dist_zero_left, norm_hub, abs_of_pos hL]
    exact add_pos_of_pos_of_nonneg hL C.c_nonneg
  · rw [width_pair, dist_zero_left, norm_hub, abs_of_pos hL, add_comm]
    exact wide r s hL hJ

/-- Two-shore separation earns both widths. -/
lemma separate (back : Backing P) (hL : 0 < L) (hJ : 0 < J)
    (hv : V.Separates) (hw : V.Score w) (supp : V.supp ⊆ sea r s L J)
    (ha : Middle.Aware V (hub L) T f) (hb : Middle.Aware V (hub (-J)) T f)
    (k : ℕ) :
    soft (L + J + C.c + C.c) (P.lots V w T f) ≤
      P.score V w T + ↑(4 * fog C r s k) := by
  have along : dist (hub L) 0 + dist 0 (hub (-J)) = dist (hub L) (hub (-J)) := by
    rw [span hL hJ, dist_zero_right, dist_zero_left, norm_hub, norm_hub,
      abs_neg, abs_of_pos hL, abs_of_pos hJ]
  let W := V ⊔ View.copy 0 f
  have eq : P.lots V w T f = P.lots W w T f := by
    funext i
    refine P.sc_congr ?_ (fun _ _ => rfl)
    intro x hx y hy b
    replace hx : f x = i ∧ _ := (without_expected_type mem_of_indicator_ne hx)
    replace hy : f y = i ∧ _ := (without_expected_type mem_of_indicator_ne hy)
    exact (and_iff_left (fun _ => hx.1.trans hy.1.symm)).symm
  have ws : W.supp ⊆ sea r s L J := by
    rw [show W.supp = _ from V.supp_sup _]
    exact Set.union_subset supp ((View.supp_copy _ _).trans (Set.singleton_subset_iff.mpr mid))
  have we : W.Separates := fun _ _ h => hv fun b => (h b).1
  have known : Price.Known W T f 0 := fun _ _ _ _ e => e.2 rfl
  have out : ∀ b ∈ sea r s L J, b ∉ zone r s → Price.Known W T f b := by
    intro b hm hn x y hx hy e
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact ha _ hx _ hy e.1
    rcases Finset.mem_insert.mp hm with rfl | hm
    · exact hb _ hx _ hy e.1
    · contradiction
  rw [eq]
  refine (Price.soft_raise (by linarith [C.c_nonneg]) (add_nonneg (width_nonneg (sea r s L J))
    C.c_nonneg) C.c_nonneg (by linarith [wide r s hL hJ]) _).trans ?_
  refine (add_le_add ((P.lots_lower we (hw.mono le_sup_left) (zone_base ..) ws sub known out).trans
    (add_le_add (Middle.copy back (by simp [Nat.card_eq_fintype_card]) along hv hw ha hb) le_rfl))
    le_rfl).trans ?_
  rw [add_assoc, add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  linarith [fog_c C r s k, fog_bool C r s k, mul_le_mul_of_nonneg_right (zone_price C r s)
    (Real.log_natCast_nonneg (Nat.card Bool))]

end Strip

end OAI.NumberTheory.HeckeWeil.T
