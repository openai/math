module
public import OAI.NumberTheory.HeckeWeil.T.Middle.Anti

/-!
# Cheap midpoint copying with backing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X Y : Type} [Finite X] [Finite Y]

namespace Middle

variable {P : Price E C} (B : Backing P) {o a b : E}
variable {I : Type} [Finite I]
variable {V : View E X} {w : X → ℝ} {T : X → K} {f : X → I}

/-- The label is known at a site on the live support. -/
def Aware (V : View E X) (a : E) (T : X → K) (f : X → I) :=
  ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → V.rel a x y → f x = f y

variable {R : Type} [Finite R]

/-- Apply kernel to register with label. -/
def term (T : X → K) (f : X → I) (M : Matrix Y I B.F) (p : X × Y) :=
  T p.1 * B.e (M p.2 (f p.1))

lemma term_le (hv : V.Separates) (hw : V.Score w)
    (s t : E) (hs : Aware V s T f)
    {M : Matrix (I × (R × R)) I B.F} (hm : purse B o a b s t M) :
    P.score (V.prod (out I R o a b)) (pairScore w 0) (term B T f M) ≤
      P.score V w T +
        ↑((dist s t + C.c) * Real.log (Nat.card R) + 2 * C.c * Real.log (Nat.card I)) := by
  let U (p : X × I) := if p.2 = f p.1 then T p.1 else 0
  have e : P.score V w T = P.score (V.prod (View.atom s I)) (pairScore w 0) U := by
    refine P.sc_match id (fun x => (x, f x)) (by simp) ?_
      (by simp [pairScore]) (by simp [U]) (fun x _ => ⟨x, rfl⟩) ?_
    · exact fun x hx y hy _ => ⟨fun h => ⟨h, fun e => hs x hx y hy (e ▸ h)⟩, And.left⟩
    · rintro ⟨x, i⟩ h
      by_cases hi : i = f x
      · exact ⟨x, by rw [hi]⟩
      · simp [U, hi] at h
  rw [e]
  refine le_trans ?_ (add_le_add le_rfl hm)
  rw [← add_assoc]
  apply B.slot (View.separates_atom ..) _ (.const 0) (.const 0) M hv hw
  · let := Fintype.ofFinite I
    intro x y; simp [term, U, mv_apply, mul_comm]
  · exact (View.separates_atom ..).prod ((View.separates_atom ..).prod (View.separates_atom ..))

include B

lemma step [Nonempty I] (hI : 1 < Nat.card I) (he : dist a o + dist o b = dist a b)
    (hv : V.Separates) (hw : V.Score w) (ha : Aware V a T f) (hb : Aware V b T f)
    {s : Finset E} (ma : a ∈ s) (mb : b ∈ s) (mo : o ∈ s) (ms : V.supp ⊆ s) :
    P.score (V ⊔ View.copy o f) w T ≤
      P.score V w T + ↑(2 * C.c * Real.log (Nat.card I)) + ↑(C.pad s * Real.log 2) := by
  obtain ⟨D, _, _, L, M, hl, hm, hid⟩ := telescope B o a b he hI
  let := Fintype.ofFinite D
  let W := ghzView {a, b} D
  let r := (dist a b + C.c) * Real.log (Nat.card D)
  have wire : P.score W 0 1 = ↑r := by
    unfold W r
    rw [P.ghz_score (Finset.insert_nonempty ..)]
    simp [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, width_pair, Nat.card_eq_fintype_card]
  let F (i : Bool) := term B T f (if i then L else M)
  have entry x i u v : (∑ j, F j) (x, i, u, v) =
      if i = f x ∧ u = v then T x else 0 := by
    rw [Finset.sum_apply, Fintype.sum_bool]
    simp only [F, term, ite_true, Bool.false_eq_true, ite_false]
    rw [← mul_add, ← map_add, hid]
    by_cases hi : i = f x <;> by_cases hu : u = v <;> simp [hi, hu]
  have eq : P.score (V ⊔ View.copy o f) w T + ↑r =
      P.score (V.prod (out I D o a b)) (pairScore w 0) (∑ i, F i) := by
    rw [← wire, ← P.sc_prod (t := 0) (hw.mono le_sup_left) (.const 0)]
    refine P.sc_embed (fun p => (p.1, f p.1, p.2, p.2))
      (by intro x y; simp [Prod.ext_iff]; grind) ?_ (fun _ _ => rfl) (by intro; rw [entry]; simp) ?_
    · simp [W, out, ends]; grind
    · rintro ⟨x, i, u, v⟩ h
      rw [entry] at h
      split at h
      · rename_i e; exact ⟨(x, u), by rw [e.1, e.2]⟩
      · contradiction
  apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := r))).mp
  rw [eq]
  have hs := P.fold (show s.Nonempty from ⟨_, ma⟩)
  refine (P.sc_fold (s := pairScore w 0) hs ?_ (hw.prod (.const 0)) F).trans ?_
  · refine (View.supp_prod ..).trans (Set.union_subset ms
      ((View.supp_prod ..).trans (Set.union_subset ((View.supp_atom ..).trans
        (Set.singleton_subset_iff.mpr mo)) ?_)))
    exact (View.supp_prod ..).trans (Set.union_subset
      ((View.supp_atom ..).trans (Set.singleton_subset_iff.mpr ma))
      ((View.supp_atom ..).trans (Set.singleton_subset_iff.mpr mb)))
  · refine (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono hs.nonneg (d := fun _ => P.score V w T +
      ↑(r + 2 * C.c * Real.log (Nat.card I))) ?_).trans ?_
    · rintro (_ | _)
      · simpa only [dist_comm b a] using! term_le B hv hw b a hb hm
      · exact term_le B hv hw a b ha hl
    · rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Fintype.card_bool, Nat.cast_ofNat, WithBot.coe_add]
      exact le_of_eq (by ac_rfl)

omit B [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite X] [Finite I] in
lemma Aware.pow (ha : Aware V a T f) (n : ℕ) :
    Aware (V.pow n) a (tpow T n) (fun x => f ∘ x) :=
  fun _ hx _ hy h => funext fun i => ha _ (Price.tpi_ne.mp hx i) _ (Price.tpi_ne.mp hy i) (h i)

lemma copy [Nonempty I] (hI : 1 < Nat.card I) (he : dist a o + dist o b = dist a b)
    (hv : V.Separates) (hw : V.Score w) (ha : Aware V a T f) (hb : Aware V b T f) :
    P.score (V ⊔ View.copy o f) w T ≤
      P.score V w T + ↑(2 * C.c * Real.log (Nat.card I)) := by
  let s := insert a (insert b (insert o V.finite_supp.toFinset))
  refine le_of_thin fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually
      (eventually_ge_atTop (C.pad s * Real.log 2))] with n hn hr
  rw [← P.sc_power (hw.mono le_sup_left), nsmul_add, ← P.sc_power hw,
    show (V ⊔ View.copy o f).pow n = V.pow n ⊔ View.copy o (fun x => f ∘ x) by
      ext; simp [forall_and, funext_iff]; grind]
  have hpow : 1 < Nat.card (Fin n → I) := by
    rw [Nat.card_fun, Nat.card_fin]
    exact one_lt_pow₀ hI hn.ne'
  refine (step B hpow he (hv.pow n) (hw.pow n) (ha.pow n) (hb.pow n) (s := s)
    (by simp [s]) (by simp [s]) (by simp [s]) ((V.supp_pow n).trans
      (fun x hx => by simp [s, hx]))).trans
      (add_le_add (add_le_add le_rfl ?_) (WithBot.coe_le_coe.mpr hr))
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow,
    nsmul_eq_scaleBot hn, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]
  exact le_of_eq (by congr 1; ring)

end Middle

end OAI.NumberTheory.HeckeWeil.T
