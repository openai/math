module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Convex

/-!
# Placement convexity and free insertions

If a value is held, an actual copy can be supplied without affecting
the price. This works also after extending the context and is uniform
in all coefficients, for any plane price.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
variable {S E K : Type} [Field K] {v : AbsoluteValue K ℝ} [Finite E]

namespace Price

/-! ## Varying the placement of an addition to the context -/

variable (p : PlanePrice v)

omit [Finite E] in
private lemma sup_map (V : View Plane E) (W : View S E) (f : S → Plane) :
    V ⊔ W.map f = (V.map Sum.inl ⊔ W.map Sum.inr).map (Sum.elim id f) := by
  rw [View.map_sup, View.map_map, View.map_map,
    show Sum.elim id f ∘ Sum.inl = id from rfl, View.map_id]; rfl

lemma cost_sup_map_eq_bot (V : View Plane E) (W : View S E)
    (T : E → K) (f g : S → Plane) :
    p.cost (V ⊔ W.map f) T = ⊥ ↔ p.cost (V ⊔ W.map g) T = ⊥ := by
  rw [sup_map V W f, cost_map_eq_bot, sup_map V W g, cost_map_eq_bot]

lemma convexOn_cost_sup_map (V : View Plane E) (W : View S E) (T : E → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V ⊔ W.map f) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro f _ g _ a b ha hb hab
  have h : Sum.elim id (a • f + b • g) = a • Sum.elim id f + b • Sum.elim id g := by
    funext i; cases i <;> simp [← add_smul, hab]
  dsimp only
  rw [sup_map, h, sup_map V W f, sup_map V W g]
  exact (p.convexOn_cost _ T).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convexOn_cost_sup_scale (V W : View Plane E) (T : E → K) :
    ConvexOn ℝ Set.univ
      (fun r : ℝ => (p.cost (V ⊔ W.map (r • ·)) T).unbotD 0) := by
  refine ⟨convex_univ, ?_⟩
  intro r _ s _ a b ha hb hab
  have h : (fun x : Plane => (a • r + b • s) • x) =
      a • (fun x : Plane => r • x) + b • (fun x : Plane => s • x) := by
    funext x; simp only [smul_eq_mul, add_smul, mul_smul]; rfl
  dsimp only
  rw [h]
  exact (p.convexOn_cost_sup_map ..).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

lemma convex_free (V : View Plane E) (W : View S E) (T : E → K) :
    Convex ℝ {f | p.cost (V ⊔ W.map f) T = p.cost V T} := by
  intro f hf g hg a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hf hg ⊢
  refine le_antisymm ?_ (p.cost_mono le_sup_left _)
  rcases eq_or_ne (p.cost V T) ⊥ with he | he
  · exact ((p.cost_sup_map_eq_bot V W T _ f).mpr (hf.trans he)).le.trans bot_le
  have h := (p.convexOn_cost_sup_map V W T).2 (Set.mem_univ f) (Set.mem_univ g) ha hb hab
  dsimp only at h
  rw [hf, hg, ← add_smul, hab, one_smul] at h
  exact (WithBot.le_coe_unbotD _ _).trans ((WithBot.coe_le_coe.mpr h).trans (lift_unbotD he).le)

lemma convex_free_copy (V : View Plane E) {X : Type} (x : E → X) (T : E → K) :
    Convex ℝ {s | p.cost (V ⊔ View.copy s x) T = p.cost V T} := by
  have h := p.convex_free V (View.copy () x) T
  simp only [View.map_copy] at h
  intro s hs t ht
  exact h (show (fun _ => s) ∈ _ from hs) (show (fun _ => t) ∈ _ from ht)

/-! ## Free insertions and holdings -/

variable {V : View Plane E} {X : Type}

private lemma cost_sup_copy_aux (T : E → K)
    {s : Plane} {x : E → X} (h : V.Holds s x) :
    ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ View.copy s x) T = p.cost W T := by
  induction h with
  | actual hx =>
    intro W h
    rw [sup_eq_left.mpr (hx.copy_le.trans h)]
  | @combine s _ _ _ x y z _ _ h ihx ihy =>
    intro W hw
    refine le_antisymm ?_ (p.cost_mono le_sup_left _)
    calc
      _ ≤ p.cost (W ⊔ View.copy s x ⊔ View.copy s y) T := by
        apply p.cost_mono
        exact fun _ _ _ ⟨⟨hw', hx⟩, hy⟩ => ⟨hw', fun e => h _ _ (hx e) (hy e)⟩
      _ = p.cost W T := by rw [ihy _ (hw.trans le_sup_left), ihx _ hw]
  | segment _ _ ha hb hab ihs iht =>
    intro W hw
    exact p.convex_free_copy W _ T (ihs W hw) (iht W hw) ha hb hab

lemma cost_sup_copy (T : E → K) {s : Plane} {x : E → X} (h : V.Holds s x) :
    p.cost (V ⊔ View.copy s x) T = p.cost V T :=
  p.cost_sup_copy_aux T h V le_rfl

private lemma cost_sup_eq (T : E → K)
    {ι : Type*} (t : Finset ι) (U : ι → View Plane E)
    (h : ∀ i ∈ t, ∀ W : View Plane E, V ≤ W → p.cost (W ⊔ U i) T = p.cost W T) :
    p.cost (V ⊔ t.sup U) T = p.cost V T := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [Finset.sup_insert, sup_comm (U i), ← sup_assoc,
      h i (Finset.mem_insert_self ..) _ le_sup_left]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

lemma cost_sup_copies (T : E → K) {s : Finset Plane} {x : E → X} (h : V.HoldsOn s x) :
    p.cost (V ⊔ View.copies s x) T = p.cost V T := by
  rw [View.copies_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i hi => p.cost_sup_copy_aux T (h i hi))

lemma cost_sup_join_copies (T : E → K) {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.HoldsOn (s i) (x i)) :
    p.cost (V ⊔ View.join fun i => View.copies (s i) (x i)) T = p.cost V T := by
  cases nonempty_fintype ι
  rw [View.join_eq_sup]
  exact p.cost_sup_eq T _ _ (fun i _ _ hw => p.cost_sup_copies T ((h i).mono hw))

/-! ## Centered prices -/

lemma center_sup_copy {s : Plane} {x : E → X} (h : V.center.Holds s x) :
    p.center (V ⊔ View.copy s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copy 1 h]

lemma center_sup_copies {s : Finset Plane} {x : E → X} (h : V.center.HoldsOn s x) :
    p.center (V ⊔ View.copies s x) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_copies 1 h]

lemma center_sup_join_copies {ι : Type*} [Finite ι] {X : ι → Type}
    (s : ι → Finset Plane) (x : ∀ i, E → X i)
    (h : ∀ i, V.center.HoldsOn (s i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) = p.center V := by
  rw [center, center, View.center_sup_left, p.cost_sup_join_copies 1 s x h]

lemma convexOn_center (U : View S E) :
    ConvexOn ℝ Set.univ (fun f => p.center (U.map f)) := by
  simp only [center, View.center, sup_comm _ (View.atom _ _)]
  exact p.convexOn_cost_sup_map ..

lemma center_map_zero (V : View S E) :
    p.center (V.map (fun _ => 0)) = 0 := by
  have h : (V.map (fun _ => (0 : Plane))).center = (⊥ : View Plane E).center := by
    refine View.center_ext fun s hs a b => ?_
    simp [hs.symm]
  rw [← p.center_center, h, p.center_center, center_bot]

end Price

namespace ColdPrice

lemma center_hom (p : ColdPrice K) (V : View Plane E) {a : ℝ} (ha : 0 ≤ a) :
    p.center (V.map (a • ·)) = a * p.center V := by
  rcases ha.eq_or_lt with rfl | h
  · simp [Price.center_map_zero]
  rw [Price.center, Price.center, ← V.map_center _ (smul_zero a),
    p.cost_hom _ _ h]
  cases p.cost V.center 1
  · exact (mul_zero _).symm
  · rfl

lemma center_map_add_le (p : ColdPrice K) (V : View S E) (f g : S → Plane) :
    p.center (V.map (f + g)) ≤ p.center (V.map f) + p.center (V.map g) := by
  have hm : (0 : ℝ) ≤ 1/2 := by norm_num
  have h := (p.convexOn_center V).2 (Set.mem_univ f) (Set.mem_univ g) hm hm (by norm_num)
  dsimp only at h
  rw [← smul_add, show (1/2 : ℝ) • (f + g) = ((1/2 : ℝ) • ·) ∘ (f + g) from rfl,
    ← View.map_map, p.center_hom _ hm, smul_eq_mul, smul_eq_mul] at h
  linarith

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
