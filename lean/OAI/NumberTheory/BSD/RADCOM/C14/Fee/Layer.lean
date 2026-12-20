module
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Price
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer
import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.ShaFiniteness.Flags.ProductFlag

/-! Layer extensions of family fees. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Sector
open Sheet Coh NFlag MeasureTheory
open scoped BigOperators

variable {W : Coh} [W.Metric] {ι : Type*} [Fintype ι]

section Product
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

private abbrev Fam (X : W.G.Back.Ob) (ι : Type*) [Fintype ι] :=
  WProd (fun _ : ι => NC X) (fun _ => ⟨1, by norm_num⟩)

private def raw {X : W.G.Back.Ob} (U : Fam X ι) : ι → W.G.Back.Cut :=
  fun i => (U i).val

private def batch (X : W.G.Back.Ob) (x : ι → W.G.Back.NFlag) : F (Fam X ι) :=
  WProd.join fun i => (x i).valAt X

private theorem batch_get (X : W.G.Back.Ob) (x : ι → W.G.Back.NFlag) (i : ι) :
    WProd.get (batch X x) i = (x i).valAt X := by
  rw [batch, WProd.get_join]

variable {X : W.G.Back.Ob} {x : ι → W.G.Back.NFlag}

private theorem batch_cut (h : ∀ i, (x i).host = X) (t : ℝ) :
    raw (OAI.NumberTheory.HeckeWeil.AR.cut (batch X x) t) = fun i => (x i).cut t := by
  funext i
  rw [batch, WProd.cut_join, cut_at _ (h i)]
  rfl

private theorem batch_add (h : ∀ i, (x i).host = X) (y : ι → W.G.Back.NFlag) :
    batch X (fun i => x i + y i) = cadd (batch X x) (batch X y) :=
  WProd.get_ext fun i => by rw [WProd.get_cadd]; simp only [batch_get, valAt_add (h i)]

private theorem batch_smul (h : ∀ i, (x i).host = X) (a : ℝ) :
    batch X (fun i => a • x i) = dil a (batch X x) :=
  WProd.get_ext fun i => by rw [WProd.get_dil]; simp only [batch_get, valAt_smul (h i)]

private theorem batch_simple (h : ∀ i, (x i).host = X) (s : ∀ i, (x i).Simple) :
    OAI.NumberTheory.ShaFiniteness.Simple (batch X x) := by
  refine (Set.Finite.pi' (fun i => (Simple_at _ (h i)).mp (s i))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [batch, WProd.cut_join]
  exact fun i => ⟨t,rfl⟩

private theorem integrable_batch (h : ∀ i, (x i).host = X) (s : ∀ i, (x i).Simple)
    (f : (ι → W.G.Back.Cut) → ℝ) (hb : f (fun _ => ⊥) = 0)
    (ht : f (fun _ => X.full) = 0) :
    Integrable (fun t => f (fun i => (x i).cut t)) := by
  simp_rw [← batch_cut h]
  exact (batch_simple h s).integrable (f := fun U => f (raw U)) hb ht

end Product

namespace Panel

variable [BackAPI] [BackLocal] [W.TensorCompat] [W.Strict]
variable {A B : W.C.Ob} {v : W.Place} {T : ℝ} {Z : Sector W ι}
  (p : Z.Panel v T A)
variable {x y : ι → W.G.Back.NFlag}
include p

section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

private theorem priceF_spread (h : ∀ i, (x i).host = W.H A) :
    Z.priceF v T A x = spread (fun U => Z.price v T A (raw U)) (batch (W.H A) x) := by
  rw [priceF, spread_eq_integral (by exact p.price_full)]
  simp_rw [batch_cut h]

public theorem priceF_add (u : ∀ i, W.StepF A (x i)) (w : ∀ i, W.StepF A (y i)) :
    Z.priceF v T A (fun i => x i + y i) ≤ Z.priceF v T A x + Z.priceF v T A y := by
  let D : Set (Fam (W.H A) ι) := {U | ∀ i, W.Regular A (raw U i)}
  have good {x} (u : ∀ i, W.StepF A (x i)) : SimpleOn D (batch (W.H A) x) := by
    have h := fun i => (u i).host
    refine ⟨batch_simple h (fun i => (u i).simple), fun t i => ?_⟩
    rw [batch_cut h]
    exact (u i).regular t
  rw [p.priceF_spread (fun i => ((u i).add (w i)).host),
      p.priceF_spread (fun i => (u i).host), p.priceF_spread (fun i => (w i).host),
      batch_add (fun i => (u i).host)]
  exact (good u).spread_cadd_le (good w)
    ⟨fun _ h _ k i => (h i).sup (k i), fun _ h _ k i => (h i).inf (k i)⟩
    p.price_bot (fun _ h _ k => p.price_submod h k)

public theorem priceF_smul (u : ∀ i, (x i).host = W.H A) {c : ℝ} (hc : 0 ≤ c) :
    Z.priceF v T A (fun i => c • x i) = c * Z.priceF v T A x := by
  rw [p.priceF_spread (fun i => (host_smul ..).trans (u i)),
      p.priceF_spread u, batch_smul u]
  exact spread_dil p.price_bot hc _

end

public section

theorem priceF_indic {U : ι → W.G.Back.Cut} (u : ∀ i, U i ≤ (W.H A).full) :
    Z.priceF v T A (fun i => (W.H A).indic (U i)) = Z.price v T A U := by
  have eq (t : ℝ) :
      Z.price v T A (fun i => ((W.H A).indic (U i)).cut t) =
        (Set.Ioc 0 1).indicator (fun _ => Z.price v T A U) t := by
    simp only [cut_indic (u _)]
    rcases le_or_gt t 0 with h|h
    · rw [Set.indicator_of_notMem (fun k => h.not_gt k.1)]
      simp only [ite_eq_left h, p.price_full]
    rcases le_or_gt t 1 with k|k
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 1 from ⟨h,k⟩)]
      simp only [ite_eq_right h.not_ge, ite_eq_left k]
    rw [Set.indicator_of_notMem (fun i => k.not_ge i.2)]
    simp only [ite_eq_right h.not_ge, ite_eq_right k.not_ge, p.price_bot]
  simp_rw [priceF, eq]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const]
  simp

theorem price_integrable (u : ∀ i, W.StepF A (x i)) :
    Integrable (fun t => Z.price v T A (fun i => (x i).cut t)) :=
  integrable_batch (fun i => (u i).host) (fun i => (u i).simple)
    (Z.price v T A) p.price_bot p.price_full

theorem priceF_nonneg (u : ∀ i, W.StepF A (x i)) : 0 ≤ Z.priceF v T A x :=
  integral_nonneg fun t => p.price_nonneg (fun i => (u i).regular t)

theorem priceF_eq (u : ∀ i, W.StepF A (x i)) {f : W.G.Back.NFlag}
    (hf : ∀ t, f.cut t = Z.sum (fun i => (x i).cut t)) :
    Z.priceF v T A x = v.liftPriceF T (A * Z.E) f + W.deltaF T A x := by
  rw [priceF, Place.liftPriceF, ← p.register.neutral.integral_delta u,
      ← sub_eq_iff_eq_add,
      ← integral_sub (p.price_integrable u) (p.register.neutral.integrable_delta u _)]
  simp_rw [price, add_sub_cancel_right, hf]

theorem priceF_compare (u : ∀ i, W.StepF A (x i)) (w : ∀ i, W.StepF A (y i)) :
    Z.priceF v T A x ≤ Z.priceF v T A y + (𝔼 i, (x i).d₁ (y i)) + W.deltaF T A x := by
  have di (i) : Integrable (fun t => dist ((x i).cut t) ((y i).cut t) / W.r A) :=
    (NFlag.integrable_dist ((u i).host.trans (w i).host.symm)).div_const _
  have d (i) : (x i).d₁ (y i) = ∫ t, dist ((x i).cut t) ((y i).cut t) / W.r A := by
    rw [integral_div, NFlag.integral_dist (u i).host (w i).host, rk_H,
        mul_div_cancel_left₀ _ p.register.pos.ne']
  have dy := integrable_expect di
  have dx := p.register.neutral.integrable_delta u T
  have zy := p.price_integrable w
  simp_rw [d]
  rw [priceF, priceF, ← integral_expect di, ← p.register.neutral.integral_delta u,
      ← integral_add' zy dy, ← integral_add (zy.add dy) dx]
  exact integral_mono (p.price_integrable u) ((zy.add dy).add dx)
    (fun t => p.price_compare (fun i => (u i).regular t) (fun i => (w i).regular t))

theorem priceF_free {x : W.G.Back.NFlag} (u : W.FreeF A x) :
    Z.priceF v T A (fun _ => x) = 0 := by
  simp [priceF, p.price_free (u.free _)]

theorem priceF_act (u : ∀ i, W.StepF A (x i)) {f : W.C.Back.Arr}
    (hf : f :ₒ A.back ⟶ B.back) (iso : f.Iso) :
    Z.priceF v T B (fun i => (W.Harr f).act (x i)) = Z.priceF v T A x := by
  have h := fun i => (u i).host.trans (W.Harr_on hf).src.symm
  simp_rw [priceF, (W.iso_Harr iso).cut_act (h _),
    p.price_map (fun i => (u i).regular _) hf iso]

theorem priceF_ll (u : ∀ i, W.StepF A (x i)) (b : W.Register B) :
    Z.priceF v T (B * A) (fun i => (x i).ll (W.H B)) = Z.priceF v T A x := by
  simp_rw [priceF, cut_ll, p.price_ll (fun i => (u i).regular _) b]

theorem priceF_rr (u : ∀ i, W.StepF A (x i)) (b : W.Register B) :
    Z.priceF v T (A * B) (fun i => (x i).rr (W.H B)) = Z.priceF v T A x := by
  simp_rw [priceF, cut_rr, p.price_rr (fun i => (u i).regular _) b]

end
end Panel

public theorem priceF_shift (Z : Sector W ι) (v : W.Place) (T : ℝ) (A : W.C.Ob)
    (x : ι → W.G.Back.NFlag) (t : ℝ) :
    Z.priceF v T A (fun i => (x i).shift t) = Z.priceF v T A x := by
  simp_rw [priceF, cut_shift]
  exact integral_sub_right_eq_self (fun r => Z.price v T A (fun i => (x i).cut r)) _

end OAI.NumberTheory.BSD.RADCOM.C14.Sector
