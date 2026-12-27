module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.PiControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.ImageControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Plot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic

/-!
# Tame realization of presented projectives

The matrix and lattice-map tameness criteria here include the
scaled versions, hence also ordinary tameness (`Budget.basic`).
The criterion `scaledTame_evalRaw_iff` for a presented map
requires tame presentation of the source; the upper bound
(matrix tame implies evaluated map tame) does not.
-/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

namespace Lat

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

attribute [-simp] End.one_def End.mul_def

variable {P : Probe.{u}} [P.Saturated] {I : Type} {b : Budget I}

section Pi

variable {J : I → Type} {X : ∀ i, J i → Lat P} {Z : I → Lat P}

theorem scaledTame_ι [∀ i, Finite (J i)] (j : ∀ i, J i) :
    ScaledTame b (fun i => ι (X i) (j i)) :=
  .of_integral (.of_ocost_zero fun _ => Ban.ocost_ι ..) (fun _ => integral_ι ..)

theorem scaledTame_π [∀ i, Finite (J i)] (j : ∀ i, J i) :
    ScaledTame b (fun i => π (X i) (j i)) :=
  .of_integral (.of_ocost_zero fun _ => Ban.ocost_π ..) (fun _ => integral_π ..)

variable [∀ i, Fintype (J i)]

theorem scaledTame_pi_iff {f : ∀ i, Z i ⟶ pi (X i)}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i))) :
    ScaledTame b f ↔
      ScaledTame (b.comp (fun k : Σ i, J i => k.1)) (fun k => f k.1 ≫ π (X k.1) k.2) := by
  constructor
  · exact fun h => (h.reindex Sigma.fst).comp (scaledTame_π _)
  · intro h
    refine (ScaledTame.sum (f := fun i j => (f i ≫ π _ j) ≫ ι _ j) hc
      (h.comp (scaledTame_ι _))).congr fun i => ?_
    simp [← Preadditive.comp_sum, pi_total]

theorem scaledTame_pi_iff' {f : ∀ i, pi (X i) ⟶ Z i}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i))) :
    ScaledTame b f ↔
      ScaledTame (b.comp (fun k : Σ i, J i => k.1)) (fun k => ι (X k.1) k.2 ≫ f k.1) := by
  constructor
  · exact fun h => (scaledTame_ι _).comp (h.reindex Sigma.fst)
  · intro h
    refine (ScaledTame.sum (f := fun i j => π _ j ≫ ι _ j ≫ f i) hc
      ((scaledTame_π _).comp h)).congr fun i => ?_
    simp [← Category.assoc, ← Preadditive.sum_comp, pi_total]

theorem scaledTame_pi_pi_iff {K : I → Type} [∀ i, Fintype (K i)]
    {Y : ∀ i, K i → Lat P} {f : ∀ i, pi (X i) ⟶ pi (Y i)}
    (hc : ScaledModerate b.v b.T (fun i => Fintype.card (J i)))
    (hr : ScaledModerate b.v b.T (fun i => Fintype.card (K i))) :
    ScaledTame b f ↔ ScaledTame (b.comp (fun k : Σ i, K i × J i => k.1))
      (fun k => ι (X k.1) k.2.2 ≫ f k.1 ≫ π (Y k.1) k.2.1) := by
  rw [scaledTame_pi_iff hr, scaledTame_pi_iff']
  · exact ⟨fun h => h.reindex (fun k : Σ i, K i × J i => ⟨⟨k.1, k.2.1⟩, k.2.2⟩),
      fun h => h.reindex (fun k : Σ j : Σ i, K i, J j.1 => ⟨k.1.1, k.1.2, k.2⟩)⟩
  · exact hc.comp Sigma.fst

end Pi

section Image

variable {X Y : I → Lat P} {f : ∀ i, X i ⟶ Y i} (M : ∀ i, Image (f i))

theorem ScaledTame.image_proj (hf : ScaledTame b f) :
    ScaledTame b (fun i => (M i).proj) :=
  hf.of_le (fun _ _ => (Image.ocost_proj ..).le)
    (fun _ _ _ => (Image.denom_nsmul_proj ..).le)

theorem ScaledTame.image_incl : ScaledTame b (fun i => (M i).incl) :=
  .of_integral (.of_ocost_zero fun _ => Image.ocost_incl _) (fun _ => Image.integral_incl _)

end Image

variable {W : Lat P} {R : Type*} [Ring R] {ρ : R →+* End W}

theorem scaledTame_matrixPi_iff {m n : I → Shape}
    {A : ∀ i, Matrix (m i) (n i) R} (hr : b.Fits m) (hc : b.Fits n) :
    ScaledTame b (fun i => matrixPi ((A i).map ρ)) ↔ (plotOf ρ).Good b A := by
  rw [scaledTame_pi_pi_iff hc hr]
  simp only [matrixPi_entry]
  exact ⟨fun h => ⟨hr, hc, h⟩, fun h => h.tame⟩

theorem scaledTame_matrixPi {m n : I → Shape}
    {A : ∀ i, Matrix (m i) (n i) R} (h : (plotOf ρ).Good b A) :
    ScaledTame b (fun i => matrixPi ((A i).map ρ)) :=
  (scaledTame_matrixPi_iff h.row h.col).mpr h

variable {X Y : I → Raw R} {f : ∀ i, X i ⟶ Y i}

theorem scaledTame_projector (hx : (plotOf ρ).Good b (fun i => (X i).proj)) :
    ScaledTame b (fun i => projector ρ (X i)) := scaledTame_matrixPi hx

theorem controlled_evalRaw (hw : W.IsControlled)
    (hx : (plotOf ρ).Good b (fun i => (X i).proj)) :
    Controlled b.u (fun i => (evalRaw ρ).obj (X i)) := by
  have h : Controlled b.u (fun i => W.power (X i).shape) := by
    exact Controlled.pi (b.moderate hx.row) (hw.const _)
  exact h.image h (scaledTame_projector hx).tame (fun i => rawImage ρ (X i))

private theorem ocost_comp_raw_incl {Z : Lat P} {A : Raw R}
    (g : Z ⟶ (evalRaw ρ).obj A) (t : ℝ) :
    ocost (g ≫ (rawImage ρ A).incl).arch t = ocost g.arch t := by
  rw [Ban.ocost_preimage, Ban.ocost_preimage, comp_arch, Ban.comp_hom]
  erw [(rawImage ρ A).ball_eq]
  rfl

theorem scaledTame_comp_raw_incl {Z : I → Lat P}
    {g : ∀ i, Z i ⟶ (evalRaw ρ).obj (X i)} :
    ScaledTame b (fun i => g i ≫ (rawImage ρ (X i)).incl) ↔ ScaledTame b g := by
  constructor
  · intro h
    refine h.of_le (fun _ _ => (ocost_comp_raw_incl ..).ge) (fun _ _ _ => ?_)
    rw [← Preadditive.nsmul_comp, denom_comp_raw_incl]
  · exact fun h => h.comp (.image_incl _)

theorem scaledTame_evalRaw (hf : (plotOf ρ).Good b (fun i => (f i).matrix)) :
    ScaledTame b (fun i => (evalRaw ρ).map (f i)) := by
  rw [← scaledTame_comp_raw_incl]
  refine ((ScaledTame.image_incl (fun i => rawImage ρ (X i))).comp
    (scaledTame_matrixPi hf)).congr fun i => ?_
  erw [← matrix_evalRaw_map, rawImage_incl_proj_assoc]

theorem scaledTame_evalRaw_iff
    (hx : (plotOf ρ).Good b (fun i => (X i).proj)) (hy : b.Fits (fun i => (Y i).shape)) :
    ScaledTame b (fun i => (evalRaw ρ).map (f i)) ↔
      (plotOf ρ).Good b (fun i => (f i).matrix) := by
  refine ⟨fun h => ?_, scaledTame_evalRaw⟩
  rw [← scaledTame_matrixPi_iff hy hx.row]
  exact (((scaledTame_projector hx).image_proj (fun i => rawImage ρ (X i))).comp
    (scaledTame_comp_raw_incl.mpr h)).congr (fun _ => matrix_evalRaw_map ..)

theorem scaledTame_evalIncl (j : ∀ i, (X i).shape)
    (hx : (plotOf ρ).Good b (fun i => (X i).proj)) :
    ScaledTame b (fun i => evalIncl ρ (X i) (j i)) := by
  simp only [evalIncl_eq]
  exact (scaledTame_ι _).comp ((scaledTame_projector hx).image_proj _)

theorem scaledTame_evalProj (j : ∀ i, (X i).shape) :
    ScaledTame b (fun i => evalProj ρ (X i) (j i)) :=
  (ScaledTame.image_incl (fun i => rawImage ρ (X i))).comp (scaledTame_π _)

variable {u : I → ℝ}

theorem controlled_evalRaw_basic (hw : W.IsControlled)
    (hx : (plotOf ρ).Good (Budget.basic u) (fun i => (X i).proj)) :
    Controlled u (fun i => (evalRaw ρ).obj (X i)) :=
  (controlled_evalRaw hw hx).mono
    (((Poly.const u 1).add (Poly.refl u).abs).congr fun i => (Budget.basic_u _ i).symm)

theorem tame_evalRaw (hf : (plotOf ρ).Good (Budget.basic u) (fun i => (f i).matrix)) :
    Tame u (fun i => (evalRaw ρ).map (f i)) :=
  ScaledTame.basic_iff.mp (scaledTame_evalRaw hf)

theorem tame_evalRaw_iff
    (hx : (plotOf ρ).Good (Budget.basic u) (fun i => (X i).proj))
    (hy : (Budget.basic u).Fits (fun i => (Y i).shape)) :
    Tame u (fun i => (evalRaw ρ).map (f i)) ↔
      (plotOf ρ).Good (Budget.basic u) (fun i => (f i).matrix) :=
  ScaledTame.basic_iff.symm.trans (scaledTame_evalRaw_iff hx hy)

section Single

variable (hρ : ∀ a, (ρ a).coeHom.IsTame)
include hρ

private theorem good_single {m n : Shape} (A : Matrix m n R) :
    (plotOf ρ).Good (Budget.basic (fun _ : Unit => 0)) (fun _ => A) := by
  refine ⟨.const .., .const .., ?_⟩
  exact plotOf_tame_basic_iff.mpr (Tame.of_finite fun _ => hρ _)

variable {X Y : Raw R}

theorem isControlled_evalRaw (hw : W.IsControlled) (X : Raw R) :
    ((evalRaw ρ).obj X).IsControlled :=
  controlled_evalRaw_basic hw (good_single hρ X.proj)

theorem isTame_evalRaw (f : X ⟶ Y) : ((evalRaw ρ).map f).IsTame :=
  tame_evalRaw (good_single hρ f.matrix)

theorem isTame_evalIncl (i : X.shape) : (evalIncl ρ X i).IsTame :=
  ScaledTame.basic_iff.mp (scaledTame_evalIncl (fun _ => i) (good_single hρ X.proj))

omit hρ in
theorem isTame_evalProj (i : X.shape) : (evalProj ρ X i).IsTame :=
  ScaledTame.basic_iff.mp (scaledTame_evalProj _)

end Single

end Lat
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
