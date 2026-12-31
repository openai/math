module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Packing

/-!
# Stability of grids

Small changes in frame coordinates change samples only by small stabilized
matching entropy, under the expected cardinality compatibility. Use rounding
boundaries have vanishing mass, by doubling on residues.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Function

private def defect (x : ℝ) := |x - round x|

private lemma defect_int (x : ℝ) (k : ℤ) : defect (x + k) = defect x := by
  rw [defect, round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub, defect]

private lemma double (x : ℝ) :
    defect (x+x) ≤ 2 * defect x ∧ defect (x+x) ≤ 2 * (1/2 - defect x) := by
  unfold defect
  have h := abs_sub_round x
  constructor
  · refine (round_le _ (round x + round x)).trans ?_
    rw [Int.cast_add, add_sub_add_comm, ← two_mul, abs_mul]
    norm_num
  rcases le_total 0 (x - round x) with h'|h'
  · refine (round_le _ (round x + round x + 1)).trans ?_
    push_cast
    rw [abs_of_nonneg h'] at h ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · refine (round_le _ (round x + round x - 1)).trans ?_
    push_cast
    rw [abs_of_nonpos h'] at h ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma margins (J : Type) [Finite J] (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ {A : Type} [Finite A]
      (f : A → J → ℝ) (d : A → A), Injective d →
      (∀ a j, ∃ k : ℤ, f (d a) j = (f a j + f a j) + k) →
      ∃ G : Set A, (1 - ε) * Nat.card A ≤ G.ncard ∧
        ∀ a ∈ G, ∀ j y, |y - f a j| ≤ r → round y = round (f a j) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((Nat.card J : ℝ) / ε)
  let r : ℝ := (1/5) / 2^n
  have hr : 0 < r := by unfold r; positivity
  have hb : 2^n * r = 1/5 := by unfold r; field_simp
  refine ⟨r,hr,?_⟩
  intro A _ f d hd he
  let P (x) := 1/2 - defect x ≤ r
  let B := {a | ∃ j, P (f a j)}
  have hsep (j : J) (a : A) (ha : P (f a j)) (l : ℕ) (hl : 0 < l) (hn : l ≤ n) :
      ¬ P (f (d^[l] a) j) := by
    have est : defect (f (d^[l] a) j) ≤ 2^l * r := by
      clear hn
      induction l with
      | zero => omega
      | succ l ih =>
        rw [iterate_succ_apply']
        obtain ⟨k,hk⟩ := he (d^[l] a) j
        rw [hk, defect_int]
        by_cases h : l = 0
        · subst l
          rw [pow_one, iterate_zero_apply]
          exact (double _).2.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
        rw [pow_succ', mul_assoc]
        exact (double _).1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
    have est2 := est.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) hr.le)
    have hr' : r ≤ 2^n * r := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    unfold P
    linarith
  choose j hj using show ∀ a : B, ∃ j, P (f a j) from fun a => a.2
  have aux (a b : B) (l m : Fin n) (hj' : j a = j b)
      (h : d^[l.val] a = d^[m.val] b) : l.val ≤ m.val := by
    by_contra! hl
    have e : d^[l.val - m.val] a = b := by
      apply hd.iterate m.val
      rwa [← iterate_add_apply, Nat.add_sub_cancel' hl.le]
    exact hsep _ _ (hj a) (l.val-m.val) (by omega) (by omega) (by rw [e,hj']; exact hj b)
  have hfin := Nat.card_le_card_of_injective
    (fun p : Fin n × B => (j p.2, d^[p.1.val] p.2)) (by
      rintro ⟨l,a⟩ ⟨m,b⟩ e
      obtain ⟨hj',h⟩ := Prod.mk.inj e
      obtain rfl : l = m :=
        Fin.ext ((aux a b l m hj' h).antisymm (aux b a m l hj'.symm h.symm))
      exact Prod.ext rfl (Subtype.ext (hd.iterate l.val h)))
  refine ⟨Bᶜ,?_,fun a ha i y hy => ?_⟩
  · have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin] at hfin
    have hm : (B.ncard : ℝ) ≤ ε * Nat.card A := by
      apply le_of_mul_le_mul_left _ hn'
      calc
        _ ≤ (Nat.card J : ℝ) * Nat.card A := by
          rw [← Nat.card_coe_set_eq]
          exact_mod_cast hfin
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact ((div_lt_iff₀ hε).mp hn).le
    have he' := congrArg (Nat.cast : ℕ → ℝ) (Set.ncard_add_ncard_compl B)
    rw [Nat.cast_add] at he'
    linarith
  · have h : r < 1/2 - |f a i - round (f a i)| := lt_of_not_ge (fun h => ha ⟨i,h⟩)
    rw [round_eq_iff]
    constructor
    · linarith [neg_abs_le (y - f a i), neg_abs_le (f a i - round (f a i))]
    · linarith [le_abs_self (y - f a i), le_abs_self (f a i - round (f a i))]

namespace Frame

variable {ι : Type} [Fintype ι]
  {N : ℕ} [NeZero N] {b : Bool} (c : Code ι N b)
  (F : Type) [Field F] [NumberField F]

/-- Stability modulus, tested on variants s of a source grid T
(hashes copied from T along some projection, letters landing in the
target ideal and with corresponding coordinate control). -/
@[expose] public def Stable (ε δ : ℝ) : Prop :=
  ∀ {w w' : FinPlace F} (T : Frame ι w) (U : Frame ι w')
    (s : Sample F (output ι N)) (p : s.A → Cells ι w N),
    (∃ d, Injective d ∧ ∀ a, (p (d a)).1 = (p a).1 + (p a).1) →
    (∀ a, s.hash a = (T.grid c).hash (p a)) →
    Injective s.y →
    (∀ a, s.y a ∈ U.I) →
    (∀ a, ‖U.x (s.y a) - T.x (T.letter (p a))‖ ≤ δ) →
    (U.grid c).amount ≤ (1+δ) * s.amount →
    s.Match (U.grid c) ε

variable {F}

public lemma accurate_compare {w w' : FinPlace F} (T : Frame ι w) (U : Frame ι w')
    {b' : Bool} (c' : Code ι N b')
    (a : Cells ι w N) (y : 𝓞 F) (hy : y ∈ U.I)
    (hx : ‖c'.M (U.x y) - c.M (T.x (T.letter a))‖ ≤ 1) :
    U.Accurate c' y ((T.grid c).hash a) 2 := by
  exact ⟨hy,_,rfl,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hx (nearest_error _)).trans (by norm_num))⟩

variable (F) in
public theorem exists_stable {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Stable c F ε δ := by
  obtain ⟨η,hη,hm⟩ := Sample.match_close (F := F) (V := output ι N) (coef_pos ι 2) hε
  obtain ⟨r,hr,h⟩ := margins (ι ⊕ (Bool × ι)) (η/2) (by positivity)
  obtain ⟨t,ht,hc⟩ := Metric.continuous_iff.mp c.M.continuous 0 (min r 1) (by positivity)
  let δ := min (min (t/2) r) (min (η/2) 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨⟨hδt,hδr⟩,hδη,hδ1⟩ : (δ ≤ t/2 ∧ δ ≤ r) ∧ δ ≤ η/2 ∧ δ ≤ 1 :=
    by simp only [← le_min_iff]; exact le_rfl
  refine ⟨δ,hδ,hδ1,?_⟩
  intro w w' T U s p dd hh hi hy hx ha
  obtain ⟨d,hd,hdp⟩ := dd
  let f (a) := T.x (T.letter (p a))
  have hc' (a) : ‖c.M (U.x (s.y a)) - c.M (f a)‖ ≤ min r 1 := by
    rw [← map_sub]
    simpa using (hc (a := U.x (s.y a) - f a) (by
      rw [dist_zero_right]
      exact (hx a).trans_lt (by linarith))).le
  refine hm _ _ (U.few_grid c s hi (fun a => ?_) 2 (fun a => ?_) ?_) ?_
  · rw [hh]
    exact accurate_compare c T U c _ _ (hy a) ((hc' a).trans (min_le_right ..))
  · refine (norm_le_norm_sub_add _ _).trans ((add_le_add (hx a) (T.bound_letter _)).trans ?_)
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    push_cast; linarith
  · exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) s.amount_pos.le)
  obtain ⟨G,hG,hg⟩ := h (fun a => Sum.elim (f a) (c.M (f a))) d hd (by
    intro a
    obtain ⟨k,hk⟩ := T.integer _
      (T.I.sub_mem (T.mem (p (d a))) (T.I.add_mem (T.mem (p a)) (T.mem (p a))))
      (by simp [T.red_letter, hdp])
    rw [map_sub, map_add, sub_eq_iff_eq_add, add_comm (vec k)] at hk
    change f (d a) = f a + f a + vec k at hk
    obtain ⟨k',he,-⟩ := c.integral k
    rintro (i|i)
    · exact ⟨k i, congrFun hk i⟩
    rw [hk, map_add, map_add, he]
    exact ⟨k' i,rfl⟩)
  have hcG : (G.ncard : ℝ) ≤ s.common (U.grid c) := by
    unfold Sample.common
    refine Nat.cast_le.mpr ((Set.ncard_le_ncard ?_).trans
      (Set.ncard_image_le (f := Prod.fst)))
    intro a ha
    have he : nearest (U.x (s.y a)) = liftVec (p a).2 := by
      refine Eq.trans ?_ (T.nearest_letter (p a))
      exact funext fun i => hg _ ha (.inl i) _
        ((norm_le_pi_norm (U.x (s.y a) - f a) i).trans ((hx a).trans hδr))
    obtain ⟨z,hz⟩ := U.mem_print (hy a) he
    refine ⟨(a,z),Prod.ext hz.symm ?_,rfl⟩
    change s.hash a = residue N (nearest (c.M (U.x (U.letter z))))
    rw [hh,hz]
    symm
    exact congrArg (residue N) (show nearest (c.M (U.x (s.y a))) = nearest (c.M (f a)) from
      funext fun i => hg _ ha (.inr i) _ ((norm_le_pi_norm _ i).trans
        ((hc' a).trans (min_le_left ..))))
  refine le_trans ?_ (hG.trans hcG)
  have hs := s.amount_pos
  rw [sub_mul, one_mul]
  exact (sub_le_sub (max_le (le_mul_of_one_le_left hs.le (by linarith)) ha)
    (mul_le_mul_of_nonneg_left (le_max_left ..) hη.le)).trans (by
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hs.le)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
