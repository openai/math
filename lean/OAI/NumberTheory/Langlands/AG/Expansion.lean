module

public import OAI.NumberTheory.Langlands.AG.Strong
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Cohomology
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Relative fixed-point expansions

One can change coefficients from operational cohomology of a base `T`
to a field. Typically we will take `T` classifying torus bundles; then,
after inverting characters, the equivariant Chow groups of a relative space
`X` may be spanned by certain sections ("fixed points"). To state
an expansion without introducing modules of operations with localized coefficients,
we test against linear forms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Op

noncomputable section

variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
  {X Y T : C} {f : X ⟶ T} {g : Y ⟶ T} {u : X ⟶ Y} {α : Op f} {β : Op g}

/-- Class supported on a section. -/
def point (s : T ⟶ X) (e : s ≫ f = 𝟙 T) : Op f :=
  (unit T).post s e

lemma point_congr {s t : T ⟶ X} (h : s = t) {es : s ≫ f = 𝟙 T} {et : t ≫ f = 𝟙 T} :
    point s es = point t et := by subst s; rfl

lemma point_degree (s : T ⟶ X) (e : s ≫ f = 𝟙 T) : (point s e).HasDegree 0 :=
  (unit_degree _).post _

lemma point_id (T : C) :
    point (𝟙 T) (Category.id_comp _) = unit T :=
  post_id _ (.id _)

omit [HasPullbacks C] in
lemma _root_.OAI.NumberTheory.Langlands.AG.BRep.sec [ProperCancel C] (rf : BRep f) {s : T ⟶ X} (e : s ≫ f = 𝟙 T) :
    BProper s :=
  .of_comp (by rw [e]; exact .id _) rf

lemma point_post [ProperCancel C] (pu : BProper u) (rg : BRep g) (eu : u ≫ g = f)
    (s : T ⟶ X) (e : s ≫ f = 𝟙 T) (ev : (s ≫ u) ≫ g = 𝟙 T) :
    (point s e).post u eu = point (s ≫ u) ev := by
  have rf := eu ▸ pu.rep.comp rg
  exact post_post _ (rf.sec e) pu rg _ _ _

lemma point_thenAs [ProperCancel C] (ru : BRep u) (rg : BRep g) (eu : u ≫ g = f)
    (a : Op u) (s : T ⟶ Y) (e : s ≫ g = 𝟙 T)
    {W : C} {i : W ⟶ X} {h : W ⟶ T}
    (P : IsPullback i h u s) (ei : i ≫ f = h) :
    (point s e).thenAs a eu = (a.base P).post i ei := by
  rw [point, post_thenAs _ _ (rg.sec e) rg ru P e eu (Category.comp_id _) ei,
    unit_thenAs _ (ru.base P)]

/-- Base cohomology action. -/
def scale : A T →ₗ[ℚ] Op f →ₗ[ℚ] Op f :=
  thenAsₗ (Category.comp_id _)

lemma scale_def (r : A T) (a : Op f) : scale r a = r.thenAs a (Category.comp_id _) := rfl

lemma scale_one (rf : BRep f) (a : Op f) : scale 1 a = a := unit_thenAs _ rf

lemma scale_coh (r x : A T) : scale r x = r * x := (mul_comm r x).symm

lemma scale_post (pu : BProper u) (rg : BRep g) (eu : u ≫ g = f) (r : A T) (a : Op f) :
    scale r (a.post u eu) = (scale r a).post u eu :=
  thenAs_post _ _ (.id _) pu rg _ _ _ _

lemma scale_thenAs (ru : BRep u) (rg : BRep g) (eu : u ≫ g = f)
    (r : A T) (a : Op g) (b : Op u) :
    scale r (a.thenAs b eu) = (scale r a).thenAs b eu :=
  (assoc _ _ _ (.id _) rg ru _ _ _ _).symm

lemma scale_mul (rf : BRep f) (r t : A T) (a : Op f) :
    scale (r * t) a = scale r (scale t a) := by
  rw [← scale_coh]
  exact (scale_thenAs rf (.id _) _ ..).symm

lemma scale_point [ProperCancel C] (rf : BRep f) (s : T ⟶ X) (e : s ≫ f = 𝟙 T)
    (r : A T) : scale r (point s e) = r.post s e := by
  rw [point, scale_post (rf.sec e) rf, scale_def, thenAs_unit _ (.id _)]

lemma point_scale [ProperCancel C] (rf : BRep f) (s : T ⟶ X) (e : s ≫ f = 𝟙 T)
    (r : A X) :
    (point s e).thenAs r (Category.id_comp _) = scale (A.pull s r) (point s e) := by
  rw [scale_point rf]
  exact point_thenAs (.id _) rf _ _ _ _ (.id_vert s) e

variable {K : Type*} [Field K] {φ : A T →+* K}
  {I J : Type*} [Fintype I] {s : I → (T ⟶ X)} {c : I → K}
  {e : ∀ i, s i ≫ f = 𝟙 T}

/-- An expression of a class by point classes, valid with coefficients changed via `φ`. -/
def Expansion (φ : A T →+* K) (a : Op f) (s : I → (T ⟶ X))
    (e : ∀ i, s i ≫ f = 𝟙 T) (c : I → K) : Prop :=
  ∀ (l : Op f →+ K), (∀ r x, l (scale r x) = φ r * l x) →
    l a = ∑ i, c i * l (point (s i) (e i))

namespace Expansion

lemma add {a b : Op f} {d : I → K} (ha : Expansion φ a s e c) (hb : Expansion φ b s e d) :
    Expansion φ (a + b) s e (c + d) := by
  intro l hl
  rw [map_add, ha l hl, hb l hl]
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma scale_left (ha : Expansion φ α s e c) (r : A T) :
    Expansion φ (scale r α) s e (fun i => φ r * c i) := by
  intro l hl
  rw [hl, ha l hl, Finset.mul_sum]
  simp only [mul_assoc]

lemma single [Unique I] (φ : A T →+* K)
    (s : T ⟶ X) (e : s ≫ f = 𝟙 T) :
    Expansion φ (point s e) (fun _ : I => s) (fun _ => e) (fun _ => 1) := by
  intro l hl; simp

lemma one [Unique I] (φ : A T →+* K) :
    Expansion φ (1 : A T) (fun _ : I => 𝟙 T) (fun _ => Category.id_comp _) (fun _ => 1) := by
  rw [A.one_def, ← point_id]
  apply single

lemma reindex [Fintype J] (ha : Expansion φ α s e c) (σ : I ≃ J)
    {t : J → (T ⟶ X)} {q : ∀ j, t j ≫ f = 𝟙 T} {d : J → K}
    (hs : ∀ i, s i = t (σ i)) (hc : ∀ i, c i = d (σ i)) :
    Expansion φ α t q d := by
  intro l hl
  rw [ha l hl, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ _ (hc i)
    (congrArg _ (point_congr (hs i)))

lemma congr (ha : Expansion φ α s e c)
    {t : I → (T ⟶ X)} {q : ∀ i, t i ≫ f = 𝟙 T} {d : I → K}
    (hs : ∀ i, s i = t i) (hc : ∀ i, c i = d i) :
    Expansion φ α t q d :=
  ha.reindex (Equiv.refl _) hs hc

lemma map (ha : Expansion φ α s e c) (D : Op f →ₗ[ℚ] Op g)
    (hD : ∀ r a, D (scale r a) = scale r (D a))
    (l : Op g →+ K) (hl : ∀ r b, l (scale r b) = φ r * l b) :
    l (D α) = ∑ i, c i * l (D (point (s i) (e i))) :=
  ha (l.comp D.toAddMonoidHom) (fun _ _ => by simp [hD, hl])

lemma post [ProperCancel C] (ha : Expansion φ α s e c) (pu : BProper u)
    (rg : BRep g) (eu : u ≫ g = f) :
    Expansion φ (α.post u eu) (fun i => s i ≫ u)
      (fun i => by rw [Category.assoc, eu, e]) c := by
  intro l hl
  refine (ha.map (postₗ u eu) (fun _ _ => (scale_post pu rg eu ..).symm) l hl).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun x => c i * l x) (point_post pu rg eu _ _ _)

lemma cap [ProperCancel C] (ha : Expansion φ α s e c) (rf : BRep f) (r : A X) :
    Expansion φ (α.thenAs r (Category.id_comp _)) s e
      (fun i => c i * φ (A.pull (s i) r)) := by
  intro l hl
  refine (ha.map ((thenAsₗ (Category.id_comp _)).flip r)
    (fun _ _ => (scale_thenAs (.id _) rf _ ..).symm) l hl).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.flip_apply, thenAsₗ_apply, point_scale rf, hl, mul_assoc]

lemma coeff {a : A T} {s : I → (T ⟶ T)} {e : ∀ i, s i ≫ 𝟙 T = 𝟙 T}
    (ha : Expansion φ a s e c) :
    φ a = ∑ i, c i := by
  refine (ha φ.toAddMonoidHom (fun r x => ?_)).trans ?_
  · change φ _ = _
    rw [scale_coh, map_mul]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : s i = 𝟙 _ := (Category.comp_id _).symm.trans (e i)
    have hpt : point (s i) (e i) = 1 := (point_congr hi).trans (point_id _)
    change _ * φ _ = _
    rw [hpt, map_one, mul_one]

lemma integral [ProperCancel C] (ha : Expansion φ α s e c) (pf : BProper f) :
    φ (α.post f (Category.comp_id _)) = ∑ i, c i :=
  (ha.post pf (.id _) _).coeff

variable {sy : I → (T ⟶ Y)} {ey : ∀ i, sy i ≫ g = 𝟙 T}
  {L : I → Type*} [∀ i, Fintype (L i)]

/-- Tower rule. The hypotheses about each point can be discharged using
`point_thenAs` and `Expansion.post`. -/
lemma thenAs (hb : Expansion φ β sy ey c)
    (rg : BRep g) (ru : BRep u) (eu : u ≫ g = f)
    {a : Op u} {sx : ∀ i, L i → (T ⟶ X)} {ex : ∀ i j, sx i j ≫ f = 𝟙 T}
    {d : ∀ i, L i → K}
    (ha : ∀ i, Expansion φ ((point (sy i) (ey i)).thenAs a eu)
      (sx i) (ex i) (d i)) :
    Expansion φ (β.thenAs a eu) (fun i : Sigma L => sx i.1 i.2)
      (fun _ => ex ..) (fun i => c i.1 * d i.1 i.2) := by
  intro l hl
  refine (hb.map ((thenAsₗ eu).flip a) (fun _ _ => (scale_thenAs ru rg _ ..).symm)
    l hl).trans ?_
  rw [Fintype.sum_sigma]
  simp only [LinearMap.flip_apply, thenAsₗ_apply, fun i => ha i l hl,
    Finset.mul_sum, mul_assoc]

lemma fiber [ProperCancel C] (ru : BRep u) (rg : BRep g) (eu : u ≫ g = f)
    {y : T ⟶ Y} (ey : y ≫ g = 𝟙 T) {a : Op u}
    {W : C} {i : W ⟶ X} {h : W ⟶ T}
    (P : IsPullback i h u y)
    {t : I → (T ⟶ W)} {et : ∀ j, t j ≫ h = 𝟙 T}
    (ha : Expansion φ (a.base P) t et c)
    (ht : ∀ j, t j ≫ i = s j) :
    Expansion φ ((point y ey).thenAs a eu) s e c := by
  have ei : i ≫ f = h := by
    rw [← eu, ← Category.assoc, P.w, Category.assoc, ey, Category.comp_id]
  rw [point_thenAs ru rg eu _ _ _ P ei]
  exact (ha.post ((rg.sec ey).base P.flip) (eu ▸ ru.comp rg) ei).congr ht (fun _ => rfl)

end Expansion

/-! ## Fixed-point restrictions -/

section


/-- Cohomology lift via a strong orientation. -/
def pdLift (Ω : Op f) : Op f →ₗ[ℚ] A X := divide Ω (Category.id_comp _)

/-- Fixed-point restriction. -/
def stalk (Ω : Op f) (s : T ⟶ X) : Op f →ₗ[ℚ] A T :=
  (A.pull s).toLinearMap.comp (pdLift Ω)

lemma stalk_def (Ω : Op f) (s : T ⟶ X) (α : Op f) :
    stalk Ω s α = A.pull s (pdLift Ω α) := rfl

lemma scale_pull (rf : BRep f) (r : A T) (a : Op f) :
    scale r a = a.thenAs (A.pull f r) (Category.id_comp _) := by
  simpa only [base_id, scale_def, A.pull_apply] using (interchange r a (.id _) rf (.id_vert f)
    (Category.comp_id _) (Category.id_comp _)).symm

variable [BMLaws C]
namespace Strong

variable {Ω : Op f} {n : ℤ}

lemma pdLift_spec (h : Ω.Strong n) (α : Op f) :
    Ω.thenAs (pdLift Ω α) (Category.id_comp _) = α :=
  h.then_divide (.id _) _ _

lemma pdLift_self (h : Ω.Strong n) : pdLift Ω Ω = 1 :=
  h.cancel (.id _) (Category.id_comp _) (by rw [h.pdLift_spec, A.one_def, thenAs_unit _ h.rep])

lemma stalk_self (h : Ω.Strong n) (s : T ⟶ X) : stalk Ω s Ω = 1 := by
  rw [stalk_def, h.pdLift_self, map_one]

lemma pdLift_mul (h : Ω.Strong n) (α : Op f) (x : A X) :
    pdLift Ω (α.thenAs x (Category.id_comp _)) = x * pdLift Ω α := by
  apply h.cancel (.id _) (Category.id_comp _)
  rw [h.pdLift_spec, A.mul_def, ← assoc Ω _ _ h.rep (.id _) (.id _)
    (Category.id_comp _) (Category.id_comp _), h.pdLift_spec]

lemma stalk_scale (h : Ω.Strong n) (s : T ⟶ X) (es : s ≫ f = 𝟙 _) (r : A T) (α : Op f) :
    stalk Ω s (scale r α) = r * stalk Ω s α := by
  rw [stalk_def, scale_pull h.rep, h.pdLift_mul, map_mul, ← A.pull_comp, es, A.pull_id]
  rfl

lemma stalk_degree (h : Ω.Strong n) (s : T ⟶ X) {m : ℤ} (ha : α.HasDegree m) :
    (stalk Ω s α).HasDegree (m - n) :=
  (h.divide_degree (.id _) _ ha).pull _

end Strong

namespace Expansion

variable {Ω : Op f} {n : ℤ}

lemma stalk_apply (ha : Expansion φ α s e c)
    (h : Ω.Strong n) (t : T ⟶ X) (et : t ≫ f = 𝟙 _) :
    φ (stalk Ω t α) = ∑ i, c i * φ (stalk Ω t (point (s i) (e i))) :=
  ha (φ.toAddMonoidHom.comp (stalk Ω t).toAddMonoidHom)
    fun r a => (congrArg φ (h.stalk_scale _ et r a)).trans (map_mul φ ..)

lemma stalk_diag (ha : Expansion φ α s e c)
    (h : Ω.Strong n) (i : I)
    (hoff : ∀ j ≠ i, stalk Ω (s i) (point (s j) (e j)) = 0) :
    φ (stalk Ω (s i) α) = c i * φ (stalk Ω (s i) (point (s i) (e i))) := by
  rw [ha.stalk_apply h _ (e i), Fintype.sum_eq_single i]
  intro j ne
  rw [hoff j ne, map_zero, mul_zero]

lemma inverse_euler (ha : Expansion φ Ω s e c)
    (h : Ω.Strong n) (i : I)
    (hoff : ∀ j ≠ i, stalk Ω (s i) (point (s j) (e j)) = 0) :
    c i * φ (stalk Ω (s i) (point (s i) (e i))) = 1 := by
  rw [← ha.stalk_diag h i hoff, h.stalk_self, map_one]

lemma of_strong [ProperCancel C] (ho : Expansion φ Ω s e c) (h : Ω.Strong n) (α : Op f) :
    Expansion φ α s e (fun i => c i * φ (stalk Ω (s i) α)) := by
  simpa only [h.pdLift_spec, stalk_def] using ho.cap h.rep (pdLift Ω α)

end Expansion

namespace Strong

variable {Ω : Op g} {n : ℤ}

lemma pdLift_post (h : Ω.Strong n) (pu : BProper u) (eu : u ≫ g = f) (α : Op f) :
    pdLift Ω (α.post u eu) = (divide Ω eu α).post u (Category.comp_id _) := by
  apply h.cancel (.id _) (Category.id_comp _)
  rw [h.pdLift_spec, thenAs_post _ _ h.rep pu (.id _) _ _ eu eu,
    h.then_divide pu.rep]

lemma stalk_post (h : Ω.Strong n) (pu : BProper u) (eu : u ≫ g = f) (α : Op f)
    {s : T ⟶ Y} {W : C} {i : W ⟶ X} {t : W ⟶ T} (P : IsPullback i t u s) :
    stalk Ω s (α.post u eu) = ((divide Ω eu α).base P).post t (Category.comp_id _) := by
  rw [stalk_def, h.pdLift_post pu, A.pull_apply]
  exact post_base _ pu (.id _) _ P _ P

lemma stalk_point_zero [ProperCancel C] (h : Ω.Strong n) {s t : T ⟶ Y}
    (et : t ≫ g = 𝟙 T)
    {W : C} {i j : W ⟶ T} (P : IsPullback i j t s)
    (hz : Subsingleton (Op j)) :
    stalk Ω s (point t et) = 0 := by
  rw [point, h.stalk_post (h.rep.sec et) _ _ P]
  exact (congrArg (postₗ j _) (hz.elim _ 0)).trans (map_zero _)

end Strong

end

end
end OAI.NumberTheory.Langlands.AG.Op
