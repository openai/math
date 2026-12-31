module

public import OAI.NumberTheory.Langlands.AG.Tangent.Pure
public import OAI.NumberTheory.Langlands.AG.Tangent.RankOne
public import OAI.NumberTheory.Langlands.AG.EQCPic

/-!
# The Veronese step: extracting a line quotient
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {k : Type} [CommRing k]
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

open scoped TensorProduct
open Space

variable {ι : Type} {E : ι → EQC G} {l : List ι} {N : EQC G} {i : ι}

section

/-- Repeated tensoring of bundles yields a bundle. -/
lemma bundle_word (h : (E i).val.IsBundle) (m : ℕ) :
    (EQC.word E (List.replicate m i)).val.IsBundle := by
  induction m with
  | zero => exact (QC.unit_isLine _).isBundle
  | succ m ih => exact h.tensor ih

def tensorLine (L : ELine G) (i : ι) (m : ℕ) : ELine G :=
  ⟨EQC.word (fun _ => L.sheaf) (List.replicate m i), by
    induction m with
    | zero => exact QC.unit_isLine _
    | succ m ih => exact L.isLine.tensor ih⟩

lemma cls_tensorLine (L : ELine G) (i : ι) (m : ℕ) :
    (tensorLine L i m).cls = m • L.cls := by
  induction m with
  | zero => rw [zero_smul]; exact ELine.cls_one
  | succ m ih =>
    change (L.mul (tensorLine L i m)).cls = _
    rw [ELine.cls_mul, ih, succ_nsmul']

def tensorMap (q : E i ⟶ N) : (m : ℕ) →
    (EQC.word E (List.replicate m i) ⟶ EQC.word (fun _ => N) (List.replicate m i))
  | 0 => 𝟙 (EQC.unit G)
  | m+1 => EQC.tensorHom q (tensorMap q m)

lemma tensorMap_surj {q : E i ⟶ N} (hq : QC.Surjective q.hom) (m : ℕ) :
    QC.Surjective (tensorMap q m).hom := by
  intro A x
  induction m with
  | zero => rw [tensorMap]; exact fun v => ⟨v,rfl⟩
  | succ m ih =>
    rw [tensorMap]
    exact TensorProduct.map_surjective (g := q.hom.appL x) (g' := (tensorMap q m).hom.appL x)
      (hq x) ih

lemma tensorMap_eval (q : E i ⟶ N) {A} (x : X A)
    (u : ∀ j, (E j).val.obj x →ₗ[A] A) (v : N.val.obj x →ₗ[A] A)
    (h : ∀ a, v (q.hom.app x a) = u i a)
    (m : ℕ) (t : (EQC.word E (List.replicate m i)).val.obj x) :
    WordTensor.eval (fun _ => v) (List.replicate m i) ((tensorMap q m).hom.app x t) =
      WordTensor.eval u (List.replicate m i) t := by
  induction m with
  | zero => rw [tensorMap]; rfl
  | succ m ih =>
    let f := (WordTensor.eval (fun _ => v) (List.replicate (m+1) i)).comp
      ((tensorMap q (m+1)).hom.appL x)
    let g := WordTensor.eval u (List.replicate (m+1) i)
    suffices f = g by exact DFunLike.congr_fun this t
    refine TensorProduct.ext' ?_
    intro a b
    unfold f; rw [tensorMap]
    exact congrArg₂ (· * ·) (h a) (ih b)

end

lemma descend_eval {F : EQC G} {s : N ⟶ F} (hs : SimpleTest s)
    (B : ELine G) (q : N ⟶ B.sheaf) (hq : QC.Surjective q.hom)
    {A} (x : X A) (hz : ∀ a, q.hom.app x a = 0 → s.hom.app x a = 0)
    (u : N.val.obj x →ₗ[A] A) (w : F.val.obj x)
    (e : ∀ a, s.hom.app x a = u a • w) :
    ∃ v : B.sheaf.val.obj x →ₗ[A] A, ∀ a, v (q.hom.app x a) = u a := by
  have := (B.isLine.isBundle x).projective
  obtain ⟨t,ht⟩ := (q.hom.appL x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hq x))
  refine ⟨u.comp t, fun a => ?_⟩
  rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  generalize hb : t (q.hom.app x a) - a = b
  have hw : u b • w = 0 := by
    rw [← e]
    apply hz
    rw [← hb, QC.Hom.app_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun ht _)
  rw [← mul_one (u b)]
  apply hs.one x (fun m => u b * m = 0)
  · intro d c
    change u b • d (s.hom.app x c) = 0
    rw [← map_smul, e, smul_comm, hw, smul_zero, map_zero]
  · intro a b h j
    rw [mul_add, h, j, add_zero]

section

variable (L : ELine G) {m : ℕ}
variable (s : EQC.word E (List.replicate (m+1) i) ⟶ L.sheaf)

theorem extract' (hE : (E i).val.IsBundle) (hs : QC.Surjective s.hom)
    (h : Determines G (PureAt s)) :
    ∃ (B : ELine G) (q : E i ⟶ B.sheaf), QC.Surjective q.hom ∧ L.cls = (m+1) • B.cls := by
  let T : EQC.Bund G := ⟨_,bundle_word hE m⟩
  let F := EQC.homObj T L.sheaf
  let a : E i ⟶ F := EQC.curry T s
  have aux {A} (x : X A) (u : ∀ j, (E j).val.obj x →ₗ[A] A) (v : L.sheaf.val.obj x)
      (e : ∀ t, s.hom.app x t = WordTensor.eval u (List.replicate (m+1) i) t • v) :
      ∃ w, ∀ b, a.hom.app x b = u i b • w := by
    refine ⟨(WordTensor.eval u (List.replicate m i)).smulRight v, fun b => QC.happ_ext fun c => ?_⟩
    change s.hom.app x (b ⊗ₜ[A] c) = u i b • (WordTensor.eval u (List.replicate m i) c • v)
    rw [e, ← mul_smul]; rfl
  have ha : SimpleTest a :=
    simple_curry hE T L s hs (h.mono (by rintro A x ⟨u,v,e⟩; exact ⟨_,aux x u v e⟩))
  obtain ⟨B,q,hq,hz⟩ := ha.left (QC.IsBundle.homObj T.val L.isLine.isBundle)
  let R := tensorLine B i (m+1)
  let t : _ ⟶ R.sheaf := tensorMap q (m+1)
  obtain ⟨K,k,hk⟩ := EQC.exists_kernel (p := t) (tensorMap_surj hq _) (bundle_word hE _)
    R.isLine.isBundle
  have : k ≫ s = 0 := by
    refine h hk.left L.isLine.isBundle ?_
    rintro A x ⟨u,v,e⟩ b
    obtain ⟨w,hw⟩ := aux x u v e
    obtain ⟨d,hd⟩ := descend_eval ha B q hq x (hz x) _ _ hw
    have h0 : (tensorMap q (m+1)).hom.app x (k.hom.app x b) = 0 :=
      (hk.exact x _).mpr ⟨b,rfl⟩
    change s.hom.app x (k.hom.app x b) = 0
    rw [e, ← tensorMap_eval q x u d hd, h0, map_zero, zero_smul]
  obtain ⟨g,hg⟩ := hk.exists_desc s this
  have : IsIso ((EQC.forget G).map g) := by
    apply (QC.isIso_iff_surjective_rank g.hom R.isLine.isBundle L.isLine.isBundle).mpr
    rw [← hg] at hs
    exact ⟨QC.Surjective.of_comp (f := t.hom) hs,
      fun x => (R.isLine.fiberRank x).trans (L.isLine.fiberRank x).symm⟩
  have := isIso_of_reflects_iso g (EQC.forget G)
  exact ⟨B,q,hq,(ELine.cls_eq (M := R) (asIso g).symm).trans (cls_tensorLine ..)⟩

theorem extract (hx : Reduced X) (hE : (E i).val.IsBundle) (hs : QC.Surjective s.hom)
    (h : Often (PureAt s)) :
    ∃ (B : ELine G) (q : E i ⟶ B.sheaf), QC.Surjective q.hom ∧ L.cls = (m+1) • B.cls :=
  extract' L s hE hs (h.determines hx)

end

lemma FiberPure.factor (L R : ELine G) (s : EQC.word E l ⟶ R.sheaf)
    (g : R.sheaf ⟶ L.sheaf) (h : FiberPure (s ≫ g)) :
    QC.surjLocus (s ≫ g).hom ⊆ {t | ∃ (A : CommAlgCat.{0} k) (y : X A) (p : PrimeSpectrum A),
       point y p = t ∧ PureAt s y} := by
  intro t
  induction t using Pt.inductionField with
  | point K x =>
    intro ht
    obtain ⟨F,_,_,φ,u,v,e⟩ := h x
    let y := X.map φ x
    have hy : point y ⊥ = point x ⊥ :=
      (point_map φ x ⊥).trans (congrArg _ (Subsingleton.elim _ _))
    rw [← hy, QC.surjLocus_field] at ht
    have hg : Function.Surjective (g.hom.app y) := by
      intro v
      obtain ⟨b,rfl⟩ := ht v
      exact ⟨s.hom.app y b,rfl⟩
    obtain ⟨w,hw⟩ := hg v
    refine ⟨_,y,⊥,hy,u,w,fun t => ?_⟩
    apply (QC.bijective_of_surjective_rank _ R.isLine.isBundle L.isLine.isBundle y hg
      (fun _ => (R.isLine.fiberRank _).trans (L.isLine.fiberRank _).symm)).1
    rw [QC.Hom.app_smul, hw]
    exact e t

lemma FiberPure.often_factor (L R : ELine G) (s : EQC.word E l ⟶ R.sheaf)
    (g : R.sheaf ⟶ L.sheaf) (h : FiberPure (s ≫ g))
    (hd : Dense (QC.surjLocus (s ≫ g).hom)) : Often (PureAt s) :=
  hd.mono (h.factor L R s g)

end OAI.NumberTheory.Langlands.AG.Tangent
