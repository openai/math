module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CompactLimit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

import OAI.NumberTheory.BirchSwinnertonDyer.Compact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties


public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

namespace BSD.P3.Vol

open Probe Probe.RAb

open SharedCat

variable {P : Probe.{u}} [P.Saturated]


open Category Preadditive Opposite

namespace Completion

open Adic

section Reduction
variable {C : Type*} [Category* C] [Abelian C] {X Y Z : C}

lemma exact_red (m : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g] (h : ExactPair f g) :
    ExactPair (Red.map m f) (Red.map m g) := by
  refine .of_isCokernel ?w ?_
  case w =>
    change (Red.functor m).map _ ≫ (Red.functor m).map _ = _
    rw [← Functor.map_comp, h.zero, Functor.map_zero]
  apply CokernelCofork.IsColimit.ofπ'
  intro T t ht
  have e : f ≫ mk m Y ≫ t = 0 := by
    rw [← Red.mk_map_assoc, ht, comp_zero]
  let u := h.desc _ e
  have e' : m • u = 0 := (cancel_epi g).mp (by
    rw [comp_nsmul, h.g_desc, ← nsmul_comp, nsmul_mk, zero_comp, comp_zero])
  refine ⟨Red.desc m u e', (cancel_epi (mk m Y)).mp ?_⟩
  rw [Red.mk_map_assoc, Red.mk_desc, h.g_desc]

end Reduction

lemma exact_lim {X Y Z : ℕᵒᵖ ⥤ P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z} [Epi g]
    (h : ExactPair f g) (hx : ∀ n, LCCompact (X.obj (op n)))
    (hy : ∀ n, LCCompact (Y.obj (op n))) (hz : ∀ n, LC (Z.obj (op n))) :
    ExactPair (limMap f) (limMap g) := by
  let k := kernel.lift g f h.zero
  have : Epi k := (ShortComplex.exact_iff_epi_kernel_lift _).mp h.exact
  have hc (n : ℕ) : LCCompact ((kernel g).obj (op n)) := by
    have s := (IsSES.kernel g).app (op n)
    exact ((hy n).kernel (hz n) _).iso ((kernelIsKernel _).conePointUniqueUpToIso s.isKernel)
  have : Epi (limMap k) := LCCompact.epi_limMap hx (fun n => (hc n).lc) k (fun n => by infer_instance)
  have ex := (Tower.shortExact_lim (IsSES.kernel g).shortExact (LCCompact.acyclic hc)).ses
  have ex' := (exactPair_epi_comp_iff (limMap k)).mpr ex.toExactPair
  change ExactPair (lim.map k ≫ lim.map (kernel.ι g)) _ at ex'
  rw [← Functor.map_comp, kernel.lift_ι] at ex'
  exact ex'

variable {X Y Z : P.RAb} {f : X ⟶ Y} {g : Y ⟶ Z}

private def towers (p : ℕ) (f : X ⟶ Y) : tower p X ⟶ tower p Y where
  app _ := Red.map _ f
  naturality _ _ a := (Red.map_restrict f (pow_dvd_pow p (leOfHom a.unop))).symm

omit [P.Saturated] in
private lemma hat_map (p : ℕ) (f : X ⟶ Y) : Hat.map p f = limMap (towers p f) := by
  apply Hat.hom_ext
  intro n
  rw [Hat.map_π]
  exact (limMap_π (towers p f) (op n)).symm

lemma exact_hat (p : ℕ) [Epi g] (h : ExactPair f g)
    (hx : ∀ n : ℕ, LCFinite (Red (p^n) X))
    (hy : ∀ n : ℕ, LCFinite (Red (p^n) Y))
    (hz : ∀ n : ℕ, LCFinite (Red (p^n) Z)) :
    ExactPair (Hat.map p f) (Hat.map p g) := by
  have : ∀ i, Epi ((towers p g).app i) := fun i => inferInstanceAs (Epi (Red.map _ g))
  have : Epi (towers p g) := NatTrans.epi_of_epi_app _
  rw [hat_map, hat_map]
  exact exact_lim (.of_app (fun _ => exact_red _ h))
    (fun n => (hx n).compact) (fun n => (hy n).compact) (fun n => (hz n).compact.lc)

section
variable {C : Type*} [Category* C] [Abelian C] [LengthInf C] {A B D : C}

private lemma erk_of_kernel {f : A ⟶ B} {g : A ⟶ D} (h : kernel.ι f ≫ g = 0) :
    erk g ≤ erk f := by
  have ex : ExactPair (kernel.ι f) (factorThruImage f) :=
    (exactPair_comp_mono_iff (image.ι f)).mp (by rw [image.fac]; exact .kernel f)
  rw [← image.fac f, erk_comp_mono]
  rw [← ex.g_desc g h]
  exact erk_comp_le_left ..

omit [LengthInf C] in
private lemma kc (m : ℕ) (D : C) : m • kernel.ι (m • 𝟙 D) = 0 := by
  simpa [comp_nsmul] using kernel.condition (m • 𝟙 D)

private lemma erk_mul (z : A ⟶ D) (a b : ℕ) (hz : (a*b) • z = 0) :
    elen (kernel (b • 𝟙 D)) + erk (b • z) ≤ elen (kernel ((a*b) • 𝟙 D)) := by
  let d := (a*b) • 𝟙 D
  let f := b • kernel.ι d
  rw [← elen_kernel_add_erk f]
  apply add_le_add
  · let k := kernel.lift d (kernel.ι (b • 𝟙 D)) (by
      rw [show d = _ from rfl, comp_nsmul, comp_id, mul_smul, kc, smul_zero])
    let l := kernel.lift f k (by unfold k f; rw [comp_nsmul, kernel.lift_ι, kc])
    have : Mono l := mono_of_mono_fac (show l ≫ kernel.ι f ≫ kernel.ι d =
        kernel.ι (b • 𝟙 D) by simp [l,k])
    exact elen_le_of_mono l
  · let k := kernel.lift d z (by simpa [d,comp_nsmul])
    have : b • z = k ≫ f := by simp [f,k]
    rw [this]
    exact erk_comp_le_right ..

/-- Compute with the connecting homomorphism. -/
private lemma connecting {f : A ⟶ B} {g : B ⟶ D} (s : IsSES f g)
    {W : C} (x : W ⟶ A) (y : W ⟶ B) (a b : ℕ) (h : x ≫ f = (a*b) • y) :
    elen (kernel (b • 𝟙 D)) + erk (x ≫ mk a _) ≤ elen (kernel ((a*b) • 𝟙 D)) := by
  have := s.mono
  have hz : (a*b) • (y ≫ g) = 0 := by
    rw [← nsmul_comp, ← h, assoc, s.zero, comp_zero]
  refine le_trans (add_le_add le_rfl (erk_of_kernel ?_)) (erk_mul _ _ _ hz)
  let k := kernel.ι (b • (y ≫ g))
  have hk : (b • (k ≫ y)) ≫ g = 0 := by
    rw [nsmul_comp, assoc, ← comp_nsmul (f := k)]
    exact kernel.condition _
  let t := s.lift _ hk
  have e : k ≫ x = a • t := (cancel_mono f).mp (by
    rw [assoc, h, comp_nsmul, nsmul_comp, s.lift_f, mul_smul])
  rw [← assoc, e, nsmul_comp, ← comp_nsmul (f := t), nsmul_mk, comp_zero]

lemma mono_hat [HasLimitsOfShape ℕᵒᵖ C] (p : ℕ)
    {f : A ⟶ B} {g : B ⟶ D} (s : IsSES f g)
    (h : (⨆ n : ℕ, elen (kernel (p^n • 𝟙 D))) ≠ ⊤) :
    Mono (Hat.map p f) := by
  -- Test stage n against all higher stages.
  apply Preadditive.mono_of_cancel_zero
  intro T k hk
  apply Hat.hom_ext
  intro n
  rw [zero_comp, ← erk_eq_zero]
  let c m := elen (kernel (p^m • 𝟙 D))
  apply bot_unique
  apply (ENNReal.add_le_add_iff_right h).mp
  rw [bot_eq_zero, zero_add, ENNReal.add_iSup]
  refine iSup_le fun m => le_trans ?_ (le_iSup c (n+m))
  let e := pullback.fst (k ≫ Hat.π p A (n+m)) (mk _ A)
  let x := pullback.snd (k ≫ Hat.π p A (n+m)) (mk _ A)
  have xe : e ≫ k ≫ Hat.π p A (n+m) = x ≫ mk _ A := pullback.condition
  have z : (x ≫ f) ≫ mk (p^(n+m)) B = 0 := by
    rw [assoc, ← Red.mk_map, ← assoc, ← xe, assoc, assoc, ← Hat.map_π, ← assoc k, hk,
      zero_comp, comp_zero]
  obtain ⟨W,d,hd,y,hy⟩ := comp_mk_eq_zero z
  have H : e ≫ k ≫ Hat.π p A n = x ≫ mk _ A := by
    rw [← Hat.π_restrict p A (Nat.le_add_right n m), ← assoc k, ← assoc e,
      xe, assoc, Red.mk_restrict]
  rw [← erk_epi_comp e, H, ← erk_epi_comp d, ← assoc, add_comm]
  dsimp only [c]; conv_rhs => rw [pow_add]
  exact connecting s (d ≫ x) y _ _ (by rw [assoc, hy, pow_add])

end

lemma ses_hat (p : ℕ) (h : IsSES f g)
    (hx : ∀ n : ℕ, LCFinite (Red (p^n) X))
    (hy : ∀ n : ℕ, LCFinite (Red (p^n) Y))
    (hz : ∀ n : ℕ, LCFinite (Red (p^n) Z))
    (hker : (⨆ n : ℕ, (kernel (p^n • 𝟙 Z)).entropy) ≠ ⊤) :
    IsSES (Hat.map p f) (Hat.map p g) := by
  have := h.epi
  exact ⟨exact_hat p h.toExactPair hx hy hz, mono_hat p h hker, Hat.epi_map p g⟩

end Completion

omit [P.Saturated] in
lemma LCFinite.mono_hat {X Y : P.RAb} (hy : LCFinite Y) (p : ℕ) (f : X ⟶ Y) [Mono f] :
    Mono (Adic.Hat.map p f) := by
  refine Completion.mono_hat p (IsSES.cokernel f) ?_
  exact ne_top_of_le_ne_top hy (iSup_le fun _ => (elen_kernel_le _).trans (elen_cokernel_le _))

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
