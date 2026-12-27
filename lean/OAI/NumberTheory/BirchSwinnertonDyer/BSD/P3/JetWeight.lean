module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Eventually
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite

/-!
# Weights of jet restrictions
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Vol Precision
open scoped ENNReal Topology

namespace Precision

/-- The standard parameter in weights of jets. -/
@[expose] noncomputable def size (n : ℕ) : ℝ := ell n

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
    {X Y : ℕ → C} {f : ∀ n, X n ⟶ Y n} {w : ℕ → ℝ}

theorem size_atTop : Tendsto size atTop atTop :=
  tendsto_ell_atTop.comp tendsto_natCast_atTop_atTop

theorem weight_vanish {t : ℕ → ℝ} (hf : Weight size w f)
    (gap : ∀ z, Poly size z → ∀ᶠ n in atTop, w n + z n ≤ t n) :
    Tendsto (fun n => ocost (f n) (t n)) atTop (𝓝 0) := by
  have hv := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp size_atTop)
  rw [ENNReal.ofReal_zero] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => zero_le) ?_
  obtain ⟨p, hp⟩ := weight_iff.mp hf
  have g := gap _ (((Poly.refl size).abs.add (Poly.refl size)).growth p)
  filter_upwards [size_atTop.eventually (eventually_ge_atTop 1), g] with n hn hh
  exact le_trans (ocost_mono _ hh) (hp n _ hn)

theorem rate_of_weight {r : ℝ} (hf : Weight size w f)
    (hw : ∀ t > r, ∀ᶠ n in atTop, w n ≤ t * n) :
    HasRate r f := by
  intro t ht
  suffices h : Tendsto (fun n => ocost (f n) (t*n)) atTop (𝓝 0) from
    Negl.mono (Negl.const ENNReal.one_ne_top) (h.eventually (ge_mem_nhds zero_lt_one))
  apply weight_vanish hf
  obtain ⟨s, hs, hst⟩ := exists_between ht
  intro z hz
  filter_upwards [hw s hs, hz.eventually_lt_mul tendsto_natCast_atTop_atTop
    (sub_pos.mpr hst)] with n hn h
  linarith [le_abs_self (z n)]

theorem good_of_weight (hf : Weight size (fun _ => 0) f) : IsGood f :=
  rate_of_weight hf (fun _ ht => Eventually.of_forall (fun _ => by positivity))

end Precision

namespace Vol

variable {P : Probe} [P.Saturated]
    {𝕜 : Type} [RCLike 𝕜] {I : Type*}
    {J : I → Type} [∀ i, Finite (J i)]
    {X : I → Ban 𝕜 P} {Y : ∀ i, J i → Ban 𝕜 P}
    {u w : I → ℝ}


theorem Weight.of_pi {F : ∀ i, X i ⟶ Ban.pi (Y i)}
    (hJ : Moderate u (fun i => Nat.card (J i)))
    (h : Weight (fun x : Sigma J => u x.1) (fun x => w x.1)
      (fun x => F x.1 ≫ Ban.π _ x.2)) :
    Weight u w F := by
  let := fun i => Fintype.ofFinite (J i)
  suffices h' : Weight u w
      (fun i => ∑ j, (F i ≫ Ban.π _ j) ≫ Ban.ι _ j) by
    simpa [Category.assoc, ← Preadditive.comp_sum, Ban.pi_total] using h'
  refine ScaledWeight.sum (F := fun i j => (F i ≫ Ban.π _ j) ≫ Ban.ι _ j)
    (by simpa [Nat.card_eq_fintype_card] using hJ) ?_
  exact (h.comp (ScaledWeight.of_ocost_zero (w := fun _ => 0)
    (fun _ => Ban.ocost_ι ..))).of_le (by simp)

theorem Weight.of_pi_source {F : ∀ i, Ban.pi (Y i) ⟶ X i}
    (hJ : Moderate u (fun i => Nat.card (J i)))
    (h : Weight (fun x : Sigma J => u x.1) (fun x => w x.1)
      (fun x => Ban.ι _ x.2 ≫ F x.1)) :
    Weight u w F := by
  let := fun i => Fintype.ofFinite (J i)
  suffices h' : Weight u w (fun i => ∑ j, Ban.π _ j ≫ Ban.ι _ j ≫ F i) by
    simpa only [← Category.assoc, ← Preadditive.sum_comp, Ban.pi_total,
      Category.id_comp] using h'
  refine ScaledWeight.sum (F := fun i j => Ban.π _ j ≫ Ban.ι _ j ≫ F i)
    (by simpa [Nat.card_eq_fintype_card] using hJ) ?_
  exact ((ScaledWeight.of_ocost_zero (w := fun _ => 0)
    (fun _ => Ban.ocost_π ..)).comp h).of_le (by simp)

theorem Weight.of_entries {K : I → Type} [∀ i, Finite (K i)] {Z : ∀ i, K i → Ban 𝕜 P}
    {F : ∀ i, Ban.pi (Y i) ⟶ Ban.pi (Z i)}
    (hJ : Moderate u (fun i => Nat.card (J i))) (hK : Moderate u (fun i => Nat.card (K i)))
    (h : Weight (fun x : Σ i, K i × J i => u x.1) (fun x => w x.1)
      (fun x => Ban.ι _ x.2.2 ≫ F x.1 ≫ Ban.π _ x.2.1)) :
    Weight u w F := by
  refine Weight.of_pi (F := F) hK ?_
  refine Weight.of_pi_source (Y := fun x : Sigma K => Y x.1)
    (F := fun x => F x.1 ≫ Ban.π _ x.2)
    (hJ.comp (fun x : Sigma K => x.1)) ?_
  exact h.reindex (fun x : Σ x : Sigma K, J x.1 => ⟨x.1.1, x.1.2, x.2⟩)

open Germ

/-- Entire-family weight gives weight for any moderate jet lengths. -/
theorem EWeight.jAt {A B : I → Entire (Ban ℂ P)} {f : ∀ i, A i ⟶ B i}
    (hf : EWeight u w (fun i => (f i).series)) (Q : Idx) {n : I → ℕ}
    (hn : Moderate u (fun i => n i)) :
    Weight u w (fun i => Germ.jAt Q (n i) (f i)) := by
  have hc : Moderate u (fun i => Nat.card (Fin (n i))) := by simpa
  refine Weight.of_entries (F := fun i => Germ.jAt Q (n i) (f i)) hc hc ?_
  have he : EWeight u w (fun i => expansion Q (f i)) :=
    hf.center Q.disk.c Q.disk.r
  let J := Σ i, Fin (n i) × Fin (n i)
  have h := (he.reindex (fun x : J => x.1)).coeff 0 (fun x => (x.2.1:ℕ) - x.2.2)
  simp only [zero_mul, sub_zero] at h
  simp only [ι_jAt_π, Jensen.toe]
  exact h.ite (fun x => x.2.2 ≤ x.2.1) ScaledWeight.zero

end Vol

namespace Precision

theorem moderate_cast : Moderate size (fun n => n) := Poly.refl size

end Precision
namespace Germ

theorem moderate_n (Q : Idx) : Moderate size (fun N => Q.n N) := by
  simp only [Idx.n, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  exact ((Moderate.const ..).mul moderate_cast).add (Moderate.const ..)

variable {P : Probe} [P.Saturated] (Q : Idx)

theorem jet_weight {X Y : ℕ → Entire (Ban ℂ P)} {w : ℕ → ℝ}
    (f : ∀ n, X n ⟶ Y n) (hf : EWeight size w (fun n => (f n).series)) :
    Weight size w (fun n => jAt Q (Q.n n) (f n)) :=
  EWeight.jAt (f := f) hf Q (moderate_n Q)

theorem jet_good {X Y : Entire (Ban ℂ P)} (f : X ⟶ Y) :
    IsGood (fun n => jAt Q (Q.n n) f) :=
  good_of_weight (jet_weight Q (fun _ => f) (f.isEntire.eWeight size))

end Germ
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
