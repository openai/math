module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Test
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus.Tray.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Flutter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OriginAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Hull


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus

open _root_.CategoryTheory CategoryTheory Limits Probe P3 Vol Weft SharedCat Log

variable {P : Probe.{0}} [P.Saturated] (p : Nat.Primes)

attribute [local irreducible] Adic.Hat Frac.functor

/-! ## Terms of the cleared cone -/

open P5.Delta

private lemma light_bin {q : ℕ} {A B : P.RAb} (h : Light q A) (s : Light q B) :
    Light q (A ⊞ B) := by
  obtain ⟨m₁,h₁,c₁⟩ := h
  obtain ⟨m₂,h₂,c₂⟩ := s
  constructor
  · rw [show q • 𝟙 (A ⊞ B) = biprod.map (q • 𝟙 A) (q • 𝟙 B) from
      biprod.hom_ext _ _ (by simp) (by simp)]
    infer_instance
  · change Parity.toll q (BinSum.std A B).pt ≠ _
    rw [Parity.toll_bin]
    exact ENNReal.add_ne_top.mpr ⟨h₁,h₂⟩
  · apply Adic.complete_of_retraction (biprod.lift (c₁.desc biprod.fst) (c₂.desc biprod.snd))
    apply biprod.hom_ext <;> simp

private lemma light_model (Z : Lat P) (i : ℤ) :
    Light p (modelTerm (Z.unit p) (Z.unit p) i) := by
  have h : Light p (Z.unit p) :=
    ⟨Lat.tf_unit p Z p p.prop.pos,(Parity.adm_unit p Z).finite_cokernel,
      Adic.Hat.complete _ _⟩
  refine modelInd h h ?_ i
  intro j hj hj'
  have z := modelTerm_zero (Z.unit p) (Z.unit p) j hj hj'
  refine ⟨⟨fun _ _ _ => z.eq_of_tgt _ _⟩, ?_,
    Adic.complete_of_killed 0 (z.eq_of_src _ _)⟩
  exact (RAb.entropy_eq_zero.mpr ((Adic.Red.functor p.val).map_isZero z)).trans_ne
    (by simp)

private lemma clean_cone {Z : Lat P} {a b : Z.unit p ⟶ Z.unit p} {X : ℤ → P.RAb}
    (K : Glide X a b) (h : Tray.Floats.{1,1} p K) (m : ∀ i, Light p (X i)) :
    Clean p K.cone where
  terms i := light_bin (light_model p Z (i+1)) (m i)
  killed U _ z i := Tray.cone_killed p K h U z i

/-! ## Volume of the model -/

private lemma fee {Z : Lat P} (d : Z.unit p ⟶ Z.unit p)
    (h : Comparable ((Frac.functor (some p.val)).map d)) :
    Fined (Model d) ∧ ν (Model d) = -index ((Frac.functor (some p.val)).map d) := by
  have := h.isIso
  have : Mono (Frac.ι (some p.val) (Z.unit p)) :=
    inferInstanceAs (Mono (Z.unitι p))
  have : Mono d := mono_of_mono_fac (Frac.ι_map (some p.val) d).symm
  obtain ⟨-,c,i⟩ := h.lengths
  rw [i, RAb.entropy_eq_zero.mpr (isZero_kernel_of_mono d),
    ENNReal.toReal_zero, sub_zero]
  exact model_fee d ‹Mono d› c

private lemma delta {Z : Lat P} (a b : Z.unit p ⟶ Z.unit p)
    (ha : IsIso ((Frac.functor (some p.val)).map a))
    (s : Z.adic p ⟶ Z.adic p)
    (hs : b ≫ Z.unitι p = a ≫ Z.unitι p ≫ s)
    (hμ : IsIso (𝟙 _ + s)) :
    Fined (Model a) ∧ Fined (Model (a+b)) ∧
      ν (Model (a+b)) - ν (Model a) = logDet (𝟙 _ + s) := by
  have e : (Frac.functor (some p.val)).map (a+b) =
      (Frac.functor (some p.val)).map a ≫ (𝟙 _ + s) := by
    apply Frac.hom_ext (Frac.isLocal_obj _ _)
    rw [Frac.ι_map, Frac.ι_map_assoc, Preadditive.add_comp,
      Preadditive.comp_add, Category.comp_id, Preadditive.comp_add]
    exact congrArg (a ≫ Z.unitι p + ·) hs
  have u := Parity.adm_unit p Z
  have h₀ : Comparable ((Frac.functor (some p.val)).map a) := ⟨u,u,ha⟩
  have h₁ : Comparable (𝟙 _ + s) := ⟨u,u,hμ⟩
  obtain ⟨f,h⟩ := fee p a h₀
  obtain ⟨g,k⟩ := fee p (a+b) ⟨u,u,by rw [e]; infer_instance⟩
  refine ⟨f,g,?_⟩
  rw [k, h, e, index_comp h₀ h₁]
  unfold index
  abel

public theorem cash (constant : ∀ {M : ℤ → P.RAb} (K : Ink M),
    Clean p K → Fined K.sat0 → Fined K.sat1 → ν K.sat1 = ν K.sat0)
    {X : ℤ → Tray P.RAb p} {Z : Lat P} {b : cup p Z ⟶ cup p Z}
    (D : Glide X (𝟙 _) b) (h : Glide.Flows.{1,1} D)
    (Y : Ink (fun i => (X i).lat)) (m : Tray.Meets D.toInk Y)
    (terms : ∀ i, Light p (X i).lat)
    (e : IsIso (𝟙 _ + b))
    (h0 : Fined Y.sat0) (h1 : Fined Y.sat1) :
    ν Y.sat1 - ν Y.sat0 = logDet (Tray.view.map (𝟙 _ + b)) := by
  let s : Z.adic p ⟶ Z.adic p := Tray.view.map b
  have hμ : IsIso (Tray.view.map (𝟙 _ + b)) := by infer_instance
  rw [Functor.map_add, Tray.view.map_id] at hμ ⊢
  obtain ⟨k,b',K,hb,rfl,hk⟩ := Tray.glide D Y m h
  have hs : b' ≫ Z.unitι p = (p.val ^ k • 𝟙 _) ≫ Z.unitι p ≫ s := by
    rw [← Category.assoc, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.nsmul_comp]
    exact hb
  obtain ⟨f,g,d⟩ := delta p _ _ (Parity.invert_scale ..) s hs hμ
  obtain ⟨f₀,e₀⟩ := cone_sat0 K h0 f
  obtain ⟨f₁,e₁⟩ := cone_sat1 K h1 g
  have hc := clean_cone p K hk terms
  have eq := constant K.cone hc f₀ f₁
  rw [e₁,e₀] at eq
  exact (sub_eq_sub_iff_sub_eq_sub.mp eq).trans d

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Annulus
