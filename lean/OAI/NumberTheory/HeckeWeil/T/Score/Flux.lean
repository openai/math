module
public import OAI.NumberTheory.HeckeWeil.T.Score.Direct

/-!
# Stable information-change costs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

variable {X Y S : Type}

/-- Information-change cost, stable under pullback. -/
def Flux (P : Price E C) (V W : View E X) (c : ℝ) : Prop :=
  ∀ ⦃Z : Type⦄ [Finite Z] (f : Z → X), Change P.book (V.comap f) (W.comap f) c

namespace Flux
variable {P : Price E C} {V W R S' : View E X} {c d : ℝ}

lemma refl (P : Price E C) (V : View E X) : Flux P V V 0 := fun _ _ _ => Change.refl _ _

lemma sup (h : Flux P V W c) (k : Flux P R S' d) :
    Flux P (V ⊔ R) (W ⊔ S') (c + d) := fun _ _ _ => (h _).sup (k _)

lemma sup_right (h : Flux P V W c) (R : View E X) : Flux P (V ⊔ R) (W ⊔ R) c := by
  simpa using h.sup (refl P R)

lemma sup_left (h : Flux P V W c) (R : View E X) : Flux P (R ⊔ V) (R ⊔ W) c := by
  simpa using (refl P R).sup h

lemma comap (h : Flux P V W c) (f : Y → X) : Flux P (V.comap f) (W.comap f) c :=
  fun _ _ g => h (f ∘ g)

lemma prod_right (h : Flux P V W c) (R : View E Y) : Flux P (V.prod R) (W.prod R) c :=
  (h.comap Prod.fst).sup_right (R.comap Prod.snd)

lemma prod_left (h : Flux P V W c) (R : View E Y) : Flux P (R.prod V) (R.prod W) c :=
  (h.comap Prod.snd).sup_left (R.comap Prod.fst)

lemma sum {I : Type} (u : Finset I) (V W : I → View E X) (r : I → ℝ)
    (h : ∀ i ∈ u, Flux P (V i) (W i) (r i)) :
    Flux P (u.sup V) (u.sup W) (∑ i ∈ u, r i) := by
  induction u using Finset.induction_on with
  | empty => simpa using refl P ⊥
  | insert i u hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hi]
    exact (h i (by simp)).sup (ih (fun j hj => h j (by simp [hj])))

lemma pow (h : Flux P V W c) (n : ℕ) : Flux P (V.pow n) (W.pow n) (n • c) := by
  have e (V : View E X) : V.pow n = Finset.univ.sup (fun i => V.comap (· i)) := by
    ext; simp [OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup]
  rw [e, e]
  simpa using sum Finset.univ _ _ _ (fun (i : Fin n) _ => h.comap (fun x : Fin n → X => x i))

variable [Finite X]

lemma bound (h : Flux P V W c) (T) : P.book.vval W T ≤ P.book.vval V T + ↑c :=
  (h id).bound T

lemma score (h : Flux P V W c) {s} (hs : V.Score s) (T) :
    P.score W s T ≤ P.score V s T + ↑c := by
  obtain ⟨u, hu, hv⟩ := finite_cover W.fin
  have g := P.fold hu
  refine le_of_thin fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0, marginal_light V g.nonneg he] with n hn l
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  nth_rw 1 [← sum_cut V T]
  refine (P.sc_cover g ((W.supp_pow n).trans hv) _ _ (fun m => m.mono hs _)).trans
    (l.bound g.nonneg fun m => ?_)
  refine (add_le_add ((h.pow n).bound _) le_rfl).trans ?_
  rw [add_right_comm, nsmul_add, WithBot.coe_nsmul]
  exact add_le_add (P.cut_le hn hs m T) le_rfl

end Flux

namespace Price

variable (P : Price E C)

lemma flux_copy [Finite Y] (f : X → Y) (a b : E) :
    Flux P (View.copy a f) (View.copy b f) (dist a b * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.change_copy a b (f ∘ g)

lemma flux_atom [Finite X] (a b : E) :
    Flux P (View.atom a X) (View.atom b X) (dist a b * Real.log (Nat.card X)) :=
  P.flux_copy id a b

lemma flux_drop [Finite Y] (f : X → Y) (a : E) :
    Flux P (View.copy a f) ⊥ (C.c * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.drop_copy a (f ∘ g)

lemma flux_drop_many [Finite Y] (f : X → Y) (u : Finset E) :
    Flux P (View.copies u f) ⊥ (u.card * C.c * Real.log (Nat.card Y)) :=
  fun _ _ g => P.rules.drop_copies u (f ∘ g)

lemma flux_erase (hc : ¬ C.arch) (V : View E X) : Flux P V ⊥ 0 :=
  fun _ _ g => P.rules.ultra_drop hc (V.comap g)

lemma flux_ultra (hc : ¬ C.arch) {V W : View E X} (hw : W ≤ V) : Flux P V W 0 := by
  simpa [sup_eq_left.mpr hw] using (P.flux_erase hc V).sup_right W

variable [Finite X]

lemma flux_map (V : View S X) (f g : S → E) :
    Flux P (V.map f) (V.map g) (freight V f g) := by
  rw [map_signals V f, map_signals V g]
  exact Flux.sum _ _ _ _ (fun _ _ => P.flux_copy _ _ _)

lemma sc_move (V : View S X) {s} (hs : V.Score s) (f g : S → E) (T) :
    P.score (V.map g) s T ≤ P.score (V.map f) s T + ↑(freight V f g) :=
  (P.flux_map V f g).score (hs.map f) T

end Price

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma freight_fin (V : View S X) (f g : S → E) :
    (∑ᶠ a, dist (f a) (g a) * Real.log (Nat.card (Quotient (V.setoid a)))) = freight V f g := by
  refine finsum_eq_sum_of_support_subset _ fun a (ha : _ ≠ 0) => ?_
  simp only [Set.Finite.coe_toFinset]
  by_contra h
  have : Subsingleton (Quotient (V.setoid a)) := ⟨by
    rintro ⟨x⟩ ⟨y⟩
    exact Quotient.sound (V.rel_of_notMem h x y)⟩
  apply ha
  cases isEmpty_or_nonempty (Quotient (V.setoid a)) with
  | inl => simp
  | inr => simp

end OAI.NumberTheory.HeckeWeil.T
