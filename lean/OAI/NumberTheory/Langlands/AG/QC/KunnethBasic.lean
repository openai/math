module

public import OAI.NumberTheory.Langlands.AG.QC.BoxTensor
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.QC.Reconstruct
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.ChartFin
import OAI.NumberTheory.Langlands.AG.FpqcDesc
import OAI.NumberTheory.Langlands.IsBC.Res
import OAI.NumberTheory.Langlands.IsBC.CancelTensor

/-!
# Degree-zero Künneth for spaces over a field

A section of an external tensor product can be evaluated at a pair of points
to obtain a tensor (over the base field) of fibers. Under finite detection,
every natural family of such comes from a tensor of sections.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space
open scoped ModuleCat.Algebra TensorProduct

namespace QC

open Langlands

variable {k : Type} [Field k] {X Y : Space k}
  {M : QC X} {N : QC Y}
  {A A' B B' : CommAlgCat.{0} k}
  {x : X A} {x' : X A'} {y : Y B} {y' : Y B'}

private abbrev C (A B : CommAlgCat.{0} k) := pushout (fromBase A) (fromBase B)
private abbrev i (A B : CommAlgCat.{0} k) := pushout.inl (fromBase A) (fromBase B)
private abbrev j (A B : CommAlgCat.{0} k) := pushout.inr (fromBase A) (fromBase B)
private abbrev pair (x : X A) (y : Y B) : (X ×ₛ Y) (C A B) := ⟨X.map (i _ _) x, Y.map (j _ _) y⟩

/-- Two cancellations of base change across a pushout square. -/
private lemma two_cancel {D : CommAlgCat.{0} k} {u : A ⟶ D} {v : B ⟶ D}
    (sq : IsPushout (fromBase A) (fromBase B) u v)
    {P : ModuleCat.{0} A} {Q : ModuleCat.{0} B} {P' Q' : ModuleCat.{0} D}
    {f : P →ₛₗ[u.hom.toRingHom] P'} (hf : IsBC f)
    {g : Q →ₛₗ[v.hom.toRingHom] Q'} (hg : IsBC g) :
    ∃ e : P ⊗[k] Q ≃+ P' ⊗[D] Q', ∀ p q, e (p ⊗ₜ q) = f p ⊗ₜ g q := by
  let := Module.compHom Q' u.hom.toRingHom
  obtain ⟨e, he⟩ : ∃ e : P ⊗[k] Q ≃+ P ⊗[A] Q',
      ∀ p q, e (p ⊗ₜ q) = p ⊗ₜ g q :=
    (hg.res sq.flip.cr).cancelTensor P (fun _ _ => rfl)
  obtain ⟨d, hd⟩ := hf.cancelTensor Q' (fun _ _ => rfl)
  refine ⟨((e.trans (TensorProduct.comm _ _ _).toAddEquiv).trans d).trans
    (TensorProduct.comm _ _ _).toAddEquiv, ?_⟩
  intro p q
  change TensorProduct.comm _ _ _ (d (TensorProduct.comm _ _ _ (e (p ⊗ₜ q)))) = _
  rw [he, TensorProduct.comm_tmul, hd, TensorProduct.comm_tmul]

private lemma fiber_exists (M : QC X) (N : QC Y) (x : X A) (y : Y B) :
    ∃ e : M.obj x ⊗[k] N.obj y ≃+ (boxTensor M N).obj (pair x y),
      ∀ m n, e (m ⊗ₜ n) = M.map (i A B) rfl m ⊗ₜ N.map (j A B) rfl n :=
  two_cancel (IsPushout.of_hasPushout _ _) (M.isBC (i A B) rfl) (N.isBC (j A B) rfl)

private def fiber (M : QC X) (N : QC Y) (x : X A) (y : Y B) :
    M.obj x ⊗[k] N.obj y ≃+ (boxTensor M N).obj (pair x y) :=
  (fiber_exists M N x y).choose

private lemma fiber_tmul (m : M.obj x) (n : N.obj y) :
    fiber M N x y (m ⊗ₜ n) = M.map (i A B) rfl m ⊗ₜ N.map (j A B) rfl n :=
  (fiber_exists M N x y).choose_spec m n

private lemma map_square {D D' : CommAlgCat.{0} k} {z : X D} {z' : X D'}
    {u : A ⟶ D} {v : A' ⟶ D'} {φ : A ⟶ A'} {r : D ⟶ D'}
    (w : u ≫ r = φ ≫ v)
    (hu : X.map u x = z) (hv : X.map v x' = z')
    (hφ : X.map φ x = x') (hr : X.map r z = z')
    (m : M.obj x) :
    M.map v hv (M.mapBase φ hφ m) = M.map r hr (M.map u hu m) := by
  rw [mapBase_apply, map_map, map_map]
  congr 1
  exact w.symm

private lemma fiber_map
    (φ : A ⟶ A') (ψ : B ⟶ B') (h : X.map φ x = x') (l : Y.map ψ y = y')
    (r : C A B ⟶ C A' B') (e : i _ _ ≫ r = φ ≫ i _ _) (d : j _ _ ≫ r = ψ ≫ j _ _)
    (w : (X ×ₛ Y).map r (pair x y) = pair x' y') (t : M.obj x ⊗[k] N.obj y) :
    fiber M N x' y' (TensorProduct.map (M.mapBase φ h) (N.mapBase ψ l) t) =
      (boxTensor M N).map r w (fiber M N x y t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ a b => rw [map_add, map_add, map_add, map_add', a, b]
  | tmul m n =>
    rw [TensorProduct.map_tmul, fiber_tmul, fiber_tmul]
    rw [map_square e rfl rfl h (congrArg Prod.fst w) m,
      map_square d rfl rfl l (congrArg Prod.snd w) n]
    symm
    exact tensor_map_tmul r w _ _

private def eval₂ (s : (boxTensor M N).Sec) (x : X A) (y : Y B) :
    M.obj x ⊗[k] N.obj y :=
  (fiber M N x y).symm (s.eval (pair x y))

private lemma eval₂_naturality (s : (boxTensor M N).Sec)
    (φ : A ⟶ A') (ψ : B ⟶ B') (h : X.map φ x = x') (l : Y.map ψ y = y') :
    TensorProduct.map (M.mapBase φ h) (N.mapBase ψ l) (eval₂ s x y) =
      eval₂ s x' y' := by
  obtain ⟨r, e, d⟩ := (IsPushout.of_hasPushout (fromBase A) (fromBase B)).exists_desc
    (φ ≫ i A' B') (ψ ≫ j A' B') (by rw [fromBase_comp, fromBase_comp])
  have w : (X ×ₛ Y).map r (pair x y) = pair x' y' := by
    apply Prod.ext
    · change X.map r (X.map _ x) = _
      rw [← X.map_comp, e, X.map_comp, h]
    · change Y.map r (Y.map _ y) = _
      rw [← Y.map_comp, d, Y.map_comp, l]
  apply (fiber M N x' y').injective
  rw [fiber_map φ ψ h l r e d w]
  rw [eval₂, eval₂, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, s.naturality]

private lemma eval₂_ext {s t : (boxTensor M N).Sec}
    (h : ∀ A B (x : X A) (y : Y B), eval₂ s x y = eval₂ t x y) : s = t := by
  refine Sec.ext fun A ⟨x, y⟩ => ?_
  obtain ⟨r, e, d⟩ := (IsPushout.of_hasPushout (fromBase A) (fromBase A)).exists_desc
    (𝟙 A) (𝟙 A) rfl
  have w : (X ×ₛ Y).map r (pair x y) = ⟨x, y⟩ := by
    apply Prod.ext
    · change X.map r (X.map _ x) = x
      rw [← X.map_comp, e, X.map_id]
    · change Y.map r (Y.map _ y) = y
      rw [← Y.map_comp, d, Y.map_id]
  have he : s.eval (pair x y) = t.eval (pair x y) :=
    (fiber M N x y).symm.injective (h A A x y)
  rw [← s.naturality r w, ← t.naturality r w, he]

private lemma eval₂_box (v : M.Sec ⊗[k] N.Sec) (x : X A) (y : Y B) :
    eval₂ (boxTensorSecs M N v) x y =
      TensorProduct.map (M.evalBase x) (N.evalBase y) v := by
  apply (fiber M N x y).injective
  rw [eval₂, AddEquiv.apply_symm_apply]
  induction v using TensorProduct.inductionOn with
  | add _ _ a b => simp [a, b]
  | tmul s t =>
    rw [TensorProduct.map_tmul, fiber_tmul, evalBase_apply, evalBase_apply,
      s.naturality, t.naturality, boxTensorSecs_tmul_eval]

/-- Injectivity for the external tensor product of sections. -/
public lemma boxTensorSecs_injective (M : QC X) (N : QC Y) :
    Function.Injective (boxTensorSecs M N) := by
  intro v v' hv
  refine evalTensor₂_ext fun A B x y => ?_
  rw [← eval₂_box, ← eval₂_box, hv]

/-- Surjectivity under finite detection of sections in both factors. -/
public lemma boxTensorSecs_surjective_of_finiteDetection
    (hm : M.FiniteDetection) (hn : N.FiniteDetection) :
    Function.Surjective (boxTensorSecs M N) := by
  intro s
  obtain ⟨v, hv⟩ := hm.exists_evalTensor₂ hn (eval₂ s) (eval₂_naturality s)
  exact ⟨v, eval₂_ext fun A B x y => (eval₂_box _ _ _).trans (hv A B x y)⟩

end QC
end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.AG.QC

open Space
open scoped TensorProduct

public lemma finiteDetection {k : Type} [CommRing k] {X : Space k}
    [IsScheme X] [CompactSpace X.Pt] (M : QC X) :
    M.FiniteDetection := by
  obtain ⟨n, c, h⟩ := Chart.fin_cover X
  have hc : ZarJoint (fun i => (c i).ι) := ZarJoint.of_open (fun i => (c i).openImm)
    (by simpa only [Chart.range_ptMap] using h)
  refine ⟨Fin n, inferInstance, fun i => (c i).A, fun i => (c i).x,
    fun s hs => hc.fpqc.sec_ext fun i => Sec.ext fun _ φ => ?_⟩
  change s.eval (X.map φ (c i).x) = 0
  erw [← s.naturality φ rfl, hs, map_zero']

variable {k : Type} [Field k] {X Y : Space k}
  [IsScheme X] [CompactSpace X.Pt] [IsScheme Y] [CompactSpace Y.Pt]
  {M : QC X} {N : QC Y}

public lemma boxTensorSecs_bijective (M : QC X) (N : QC Y) :
    Function.Bijective (boxTensorSecs M N) :=
  ⟨boxTensorSecs_injective M N,
    boxTensorSecs_surjective_of_finiteDetection M.finiteDetection N.finiteDetection⟩

/-- Degree-zero Künneth equivalence. -/
@[expose] public def kunneth (M : QC X) (N : QC Y) :
    M.Sec ⊗[k] N.Sec ≃ₗ[k] (boxTensor M N).Sec :=
  LinearEquiv.ofBijective _ (boxTensorSecs_bijective M N)

@[simp] public lemma kunneth_apply (t : M.Sec ⊗[k] N.Sec) :
    kunneth M N t = boxTensorSecs M N t := rfl

end OAI.NumberTheory.Langlands.AG.QC
