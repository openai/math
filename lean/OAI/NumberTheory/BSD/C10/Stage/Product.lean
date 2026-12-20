module
public import OAI.NumberTheory.BSD.C10.Stage.Sample
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
@[expose] public section

open MeasureTheory Filter

namespace OAI.NumberTheory.BSD.C10.Sample

variable {Ω Λ : Sample}

lemma mean_congr_ae {f g : Ω → ℝ} (hf : Integrable f Ω.law)
    (e : f =ᵐ[Ω.law] g) : Ω.mean f = Ω.mean g := by
  rw [Ω.mean_integral hf, Ω.mean_integral (hf.congr e)]
  exact integral_congr_ae e

variable (Ω Λ)

lemma mean_pull {p : Ω → Λ} (hp : MeasurePreserving p Ω.law Λ.law)
    {f : Λ → ℝ} (hf : Integrable f Λ.law) :
    Ω.mean (fun x => f (p x)) = Λ.mean f := by
  have h : Integrable (fun x => f (p x)) Ω.law :=
    (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [Ω.mean_integral h, Λ.mean_integral hf, ← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable
    (hp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm

lemma mean_prod {f : Ω × Λ → ℝ}
    (hf : Integrable f (Ω.law.prod Λ.law)) :
    (Ω.prod Λ).mean f = Ω.mean (fun x => Λ.mean (fun y => f (x,y))) := by
  have e : (fun x => ∫ y, f (x,y) ∂Λ.law) =ᵐ[Ω.law]
      (fun x => Λ.mean (fun y => f (x,y))) :=
    hf.prod_right_ae.mono fun _ hx => (Λ.mean_integral hx).symm
  rw [(Ω.prod Λ).mean_integral hf, ← mean_congr_ae hf.integral_prod_left e,
      Ω.mean_integral hf.integral_prod_left]
  exact integral_prod f hf

lemma mean_prod_symm {f : Ω × Λ → ℝ}
    (hf : Integrable f (Ω.law.prod Λ.law)) :
    (Ω.prod Λ).mean f = Λ.mean (fun y => Ω.mean (fun x => f (x,y))) := by
  have e : (fun y => ∫ x, f (x,y) ∂Ω.law) =ᵐ[Λ.law]
      (fun y => Ω.mean (fun x => f (x,y))) :=
    hf.prod_left_ae.mono fun _ hx => (Ω.mean_integral hx).symm
  rw [(Ω.prod Λ).mean_integral hf, ← mean_congr_ae hf.integral_prod_right e,
      Λ.mean_integral hf.integral_prod_right]
  exact integral_prod_symm f hf

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma measure_reindex (e : I ≃ J) :
    MeasurePreserving (fun (x : J → Ω) i => x (e i)) (Ω.pow J).law (Ω.pow I).law :=
  (measurePreserving_piCongrLeft (fun _ => Ω.law) e).symm

lemma measure_split (e : K ≃ I ⊕ J) :
    MeasurePreserving (fun (x : K → Ω) =>
      (fun i => x (e.symm (.inl i)), fun j => x (e.symm (.inr j))))
      (Ω.pow K).law ((Ω.pow I).law.prod (Ω.pow J).law) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => Ω.law)).comp (Ω.measure_reindex e.symm)

lemma measure_res (a : I ↪ J) :
    MeasurePreserving (fun (x : J → Ω) i => x (a i)) (Ω.pow J).law (Ω.pow I).law := by
  classical
  let e := (Equiv.sumCongr (Equiv.ofInjective a a.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range a))
  exact measurePreserving_fst.comp (Ω.measure_split e.symm)

lemma mean_res (a : I ↪ J) {f : (I → Ω) → ℝ} (hf : Integrable f (Ω.pow I).law) :
    (Ω.pow J).mean (fun x => f (fun i => x (a i))) = (Ω.pow I).mean f :=
  mean_pull (Ω.pow J) (Ω.pow I) (Ω.measure_res a) hf

lemma mean_res_cont (a : I ↪ J) {f : (I → Ω) → ℝ} (hf : Continuous f) :
    (Ω.pow J).mean (fun x => f (fun i => x (a i))) = (Ω.pow I).mean f :=
  Ω.mean_res _ ((Ω.pow I).integrable_cont hf)

lemma mean_single (i : I) {f : Ω → ℝ} (hf : Integrable f Ω.law) :
    (Ω.pow I).mean (fun x => f (x i)) = Ω.mean f :=
  mean_pull (Ω.pow I) Ω (measurePreserving_eval _ i) hf

variable (e : K ≃ I ⊕ J)

lemma measure_elim :
    MeasurePreserving (fun p : (I → Ω) × (J → Ω) => Sum.elim p.1 p.2)
      ((Ω.pow I).law.prod (Ω.pow J).law) (Ω.pow (I ⊕ J)).law := by
  convert measurePreserving_sumPiEquivProdPi_symm (fun _ => Ω.law) using 1
  funext p k
  cases k <;> rfl

lemma measure_merge :
    MeasurePreserving (fun p : (I → Ω) × (J → Ω) => Sum.elim p.1 p.2 ∘ e)
      ((Ω.pow I).law.prod (Ω.pow J).law) (Ω.pow K).law :=
  (Ω.measure_reindex e).comp Ω.measure_elim

lemma mean_merge {f : (K → Ω) → ℝ} (hf : Integrable f (Ω.pow K).law) :
    (Ω.pow K).mean f =
      (Ω.pow I).mean (fun x => (Ω.pow J).mean (fun y => f (Sum.elim x y ∘ e))) := by
  rw [← mean_pull ((Ω.pow I).prod (Ω.pow J)) _ (Ω.measure_merge e) hf]
  exact mean_prod _ _ (((Ω.measure_merge e).integrable_comp hf.aestronglyMeasurable).mpr hf)

lemma mean_merge_symm {f : (K → Ω) → ℝ} (hf : Integrable f (Ω.pow K).law) :
    (Ω.pow K).mean f =
      (Ω.pow J).mean (fun y => (Ω.pow I).mean (fun x => f (Sum.elim x y ∘ e))) := by
  rw [← mean_pull ((Ω.pow I).prod (Ω.pow J)) _ (Ω.measure_merge e) hf]
  exact mean_prod_symm _ _ (((Ω.measure_merge e).integrable_comp hf.aestronglyMeasurable).mpr hf)

lemma mean_elim {f : (I ⊕ J → Ω) → ℝ} (hf : Integrable f (Ω.pow (I ⊕ J)).law) :
    (Ω.pow (I ⊕ J)).mean f =
      (Ω.pow I).mean (fun x => (Ω.pow J).mean (fun y => f (Sum.elim x y))) :=
  Ω.mean_merge (.refl _) hf

lemma mean_elim_symm {f : (I ⊕ J → Ω) → ℝ} (hf : Integrable f (Ω.pow (I ⊕ J)).law) :
    (Ω.pow (I ⊕ J)).mean f =
      (Ω.pow J).mean (fun y => (Ω.pow I).mean (fun x => f (Sum.elim x y))) :=
  Ω.mean_merge_symm (.refl _) hf

end OAI.NumberTheory.BSD.C10.Sample
