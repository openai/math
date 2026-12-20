module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Relative
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Test

/-! Sampling and some operations for probe bundles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11EC

open CategoryTheory AG AG.Space

variable {I J K : Type} {X Y : Space KB} {R : LR KB}

variable [Fintype I] [Fintype J]
variable [CubeLaw]

namespace IsTwist

variable {L : Line M} {d : ℤ} (h : IsTwist L d) (hd : 0 < d)
variable (a : I → Γ) (w : I → ℤ)
variable [Cohigher] [Curve.ThetaPositive] [UnaryRR]
include h hd

section

variable [Unary] [JetDivision]

lemma rows_left {S : Finset Γ} (hS : d < S.card) :
    Mat.SplitMono (pathRows a w L d S) :=
  ((h.hasRel a w hd).sampled_mono (fun x : S => tor x)
    (fun q => (h.degree_family _ _ q).detect hS) : _)

lemma rows_right {S : Finset Γ} [DecidableEq (↥S)] (hS : (S.card : ℤ) < d) :
    Mat.SplitEpi (pathRows a w L d S) :=
  ((h.hasRel a w hd).sampled_epi (fun x : S => tor x)
    (fun q => (h.degree_family _ _ q).surj hS) : _)

end

lemma row_mul {L' : Line M} {d'} (h' : IsTwist L' d') (hd' : 0 < d')
    {u} (hu : u ∈ code (L'-L)) :
    ∃ f ∈ (pathVB a w L d).hom (pathVB a w L' d'),
      ∀ x, pathRow a w L' d' x * f = u x • pathRow a w L d x := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  let pr := fst M (mp I)
  have hg := Bundle.smul_mem ((L'-L).comap_mem pr hs) (h.hasRel a w hd).mem
  have e : (L'-L).pull pr + family (path a w) L = family (path a w) L' := by
    simp only [family, pr, Line.pull_sub, ← add_assoc, sub_add_cancel]
  rw [Line.twist_bundle, e] at hg
  obtain ⟨f,hf,ef⟩ := (h'.hasRel a w hd').lift hg
  refine ⟨f,hf,fun x => ?_⟩
  let ι := (tor x).pair (𝟙 (mp I))
  have hu : ι.comap (pr.comap s) = algebraMap KB _ (evalT s x) :=
    ((h'.sub h).comap_tor hs x : _)
  have k := congrArg (fun N => Matrix.map N ι.comap) ef
  rw [Matrix.map_mul, Mat.map_smul, hu, algebraMap_smul] at k
  exact k

lemma row_zero {u} (hu : u ∈ code L) :
    ∃ f ∈ (torLine a).bundle.hom (pathVB a 0 L d),
      ∀ x, pathRow a 0 L d x * f = u x • (1 : Matrix Unit Unit (mp I).Fn) := by
  obtain ⟨s,hs,rfl⟩ := mem_code.mp hu
  let pr := fst M (mp I)
  have hg := Bundle.smul_mem (L.comap_mem pr hs)
    (((torLine a).pull (snd M _)).bundle.one_mem)
  have e : family (path a 0) L = L.pull pr + (torLine a).pull (snd _ _) := by
    rw [path_zero, family_tors]
  rw [Line.twist_bundle, ← e] at hg
  obtain ⟨f,hf,ef⟩ := (h.hasRel a 0 hd).lift (W := (torLine a).bundle) hg
  refine ⟨f,hf,fun x => ?_⟩
  let ι := (tor x).pair (𝟙 (mp I))
  have hu : ι.comap (pr.comap s) = algebraMap KB _ (evalT s x) :=
    (h.comap_tor hs x : _)
  have k := congrArg (fun N => Matrix.map N ι.comap) ef
  rw [Matrix.map_mul, Mat.map_smul, Mat.map_one, hu, algebraMap_smul] at k
  exact k

lemma row_reindex (e : J ≃ I) :
    ∃ f ∈ ((pathVB (a ∘ e) (w ∘ e) L d).pull (rename e)).hom (pathVB a w L d),
      IsUnit f ∧ ∀ x, pathRow a w L d x * f =
        (pathRow (a ∘ e) (w ∘ e) L d x).map (rename e).comap := by
  have g := (h.hasRel (a ∘ e) (w ∘ e) hd).pull (rename e)
  -- change the target line only, not the chosen bundle or row
  have hl : family (path a w) L =
      (family (path (a ∘ e) (w ∘ e)) L).pull (Hom.prod (𝟙 _) (rename e)) := by
    rw [family_reindex e, path_rename]
  rw [← hl] at g
  obtain ⟨f,hf,b,_,hfb,_,ef,_⟩ := (h.hasRel a w hd).compare g
  refine ⟨f,hf,.of_mul_eq_one _ hfb,fun x => ?_⟩
  let ι := (tor x).pair (𝟙 (mp I))
  have k := congrArg (fun N => Matrix.map N ι.comap) ef
  rw [Matrix.map_mul] at k
  exact k

end IsTwist

namespace IsMat

variable [Unary] [JetDivision]
variable {F : Type} [Field F] {L : Line (mp I)} {B} (h : IsMat L B)
variable (q : FiberPt (mp I) F)
include h

/-- Equality on a path segment implies equality along it. -/
lemma propagate
    (s t : (q.fiber (family (𝟙 _) L)).sects)
    (a : I → Γ) (w : I → ℤ) {S : Finset Γ} (hS : qval B w < S.card)
    (he : ∀ x ∈ S, s.val (basePoint q.φ (tors (pathT a w x))) =
      t.val (basePoint q.φ (tors (pathT a w x)))) (x : Γ) :
    s.val (basePoint q.φ (tors (pathT a w x))) = t.val (basePoint q.φ (tors (pathT a w x))) := by
  have hd : Degree q.φ ((q.fiber (family (𝟙 _) L)).pull ((path a w).base q.φ)) (qval B w) := by
    change Degree q.φ (q.fiber ((family (𝟙 _) L).pull ((path a w).prod (𝟙 _)))) _
    rw [← family_pull, Category.comp_id]
    exact (h.pull_path a w).degree_family a w q
  simp_rw [← tor_path] at he ⊢
  let r := (q.fiber (family (𝟙 _) L)).Γpull ((path a w).base q.φ)
  have hst : r s = r t := hd.detect hS (funext fun y => he _ y.property)
  exact congrArg (Fn.eval (basePoint q.φ (tor x))) (congrArg Subtype.val hst)

lemma grid_detect
    (s t : (q.fiber (family (𝟙 _) L)).sects)
    {S : I → Finset Γ} (hS : ∀ i, B i i < (S i).card)
    (he : ∀ x, (∀ i, x i ∈ S i) →
      s.val (basePoint q.φ (tors x)) = t.val (basePoint q.φ (tors x))) :
    s = t := by
  classical
  have Hall (u : Finset I) (x) (hx : ∀ i ∉ u, x i ∈ S i) :
      s.val (basePoint q.φ (tors x)) = t.val (basePoint q.φ (tors x)) := by
    induction u using Finset.induction generalizing x with
    | empty => exact he _ (by simpa using hx)
    | @insert i u _ ih =>
      let a := Function.update x i 0
      let w : I → ℤ := Pi.single i 1
      have hp : pathT a w (x i) = x := by
        funext j
        rcases eq_or_ne j i with rfl | hn
        · simp [pathT, a, w]
        · simp [pathT, a, w, hn]
      rw [← hp]
      apply h.propagate q s t a w (S := S i)
      · rw [qval_single]; exact hS i
      intro y hy
      apply ih
      intro j hj
      rcases eq_or_ne j i with rfl | hn
      · simpa [pathT, a, w] using hy
      · simpa [pathT, a, w, hn] using hx j (by simpa [hn] using hj)
  exact Subtype.ext (sub_eq_zero.mp (dense_test q.φ dense_tors (s-t).property
    (fun x => sub_eq_zero.mpr (Hall Finset.univ x (by simp)))))

end IsMat

lemma IsMat.rows_left [Unary] [JetDivision] [Cohigher] [Curve.ThetaPositive] [Curve.RR]
    {L : Line surf} {B} (h : IsMat L B) (hp : BinPos B)
    {S : Finset Tor2} {S₁ S₂ : Finset Γ}
    (h₁ : B 0 0 < S₁.card) (h₂ : B 1 1 < S₂.card)
    (hS : ∀ x ∈ S₁, ∀ y ∈ S₂, ![x,y] ∈ S) :
    Mat.SplitMono (surfRows L B S) := by
  refine (h.hasRel hp).sampled_mono (fun x : S => tors x) (fun q s t e => ?_)
  refine h.grid_detect q s t (S := ![S₁,S₂]) ?_ (fun x hx => ?_)
  · intro i; fin_cases i
    · exact h₁
    · exact h₂
  · have hxS : x ∈ S := by
      rw [show x = ![x 0,x 1] by funext i; fin_cases i <;> rfl]
      exact hS _ (hx 0) _ (hx 1)
    exact congrFun e ⟨x,hxS⟩

end OAI.NumberTheory.BSD.RADCOM.C11EC
