module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Adic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Stretched
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.CompactLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Red
import OAI.NumberTheory.BirchSwinnertonDyer.Compact

/-!
# Unit lattices on lanes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity

open _root_.CategoryTheory CategoryTheory Limits Category Probe SharedCat P3 Vol
open scoped ENNReal

local notation:max "F" p:max => Frac.functor (some (p:ℕ))

variable {P : Probe.{0}} [P.Saturated] (p : Nat.Primes)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

attribute [local irreducible] Adic.Hat Frac.functor

private lemma series {f : ℤ → ℝ≥0∞}
    (h : Stretched (fun _ =>0) (fun n:ℤ => |(n:ℝ)|) f) (g : ∀ n, f n≠⊤) :
    ∑' n, f n < ⊤ := by
  have half (a : ℕ → ℤ) (ha : ∀ n:ℕ, (n:ℝ) ≤ |(a n:ℝ)|) :
      ∑' n, f (a n) < ⊤ :=
    have w : StretchedSeq (fun _:Unit =>0) (fun n => f (a n.2)) :=
      (h.reindex (fun n:Unit × ℕ => a n.2)).lower (fun n => ha n.2)
    lt_top_iff_ne_top.mpr (Stretched.tsum_ne_top w () (fun _ => g _))
  rw [← tsum_nat_add_neg_add_one ENNReal.summable, ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨half _ (by simp),
    half _ (by intro n; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]; simp)⟩

lemma toll_unit (X : Lat P) :
    (cokernel (p.val • 𝟙 (X.unit p))).entropy =
    ENNReal.ofReal X.dim * ENNReal.ofReal (Real.log p.val) := by
  have h := Adic.Hat.redIso p.val X.disc 1
  rw [pow_one] at h
  refine (RAb.entropy_iso h).trans ?_
  rw [Lat.entropy_red _ _ p.prop.pos,
    ENNReal.ofReal_mul' (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))]

omit [P.Saturated] in
lemma span_unit (X : Lat P) :
    IsIso ((F p).map (X.unitι p)) := by
  rw [Lat.unitι, Frac.map_ι]
  exact (Frac.isLocal_obj _ _).isIso_ι

lemma adm_unit (X : Lat P) : Adm p (X.unit p) := by
  refine tf_adm (Lat.tf_unit _ _ _ p.prop.pos) ?_ ?_
  · unfold Lat.unit Adic.Hat
    apply LCCompact.limit
    intro n
    apply LCFinite.compact
    change (Adic.Red (p.val ^ n) X.disc).entropy ≠ ⊤
    rw [Lat.entropy_red _ _ (pow_pos p.prop.pos _)]
    exact ENNReal.ofReal_ne_top
  · rw [toll, toll_unit]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def Flutter (Y : ℤ → Lat P) : Prop :=
  Stretched (fun _ =>0) (fun n:ℤ => |(n:ℝ)|) (fun n => ENNReal.ofReal (Y n).dim)

lemma speed_unit {Y : ℤ → Lat P} (h : Flutter Y) :
    Speed p (fun n => (Y n).unit p) := by
  intro b hb
  simp_rw [toll_unit, mul_comm (↑(b _):ℝ≥0∞)]
  apply series
  · simp_rw [← ENNReal.ofReal_natCast]
    refine ((show Stretched _ _ _ from h).mul_const _ ENNReal.ofReal_ne_top).mul_poly ?_
    unfold Poly at *
    simpa using hb
  · intro n; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)

omit [P.Saturated] in
lemma speed_iso {Y Y' : ℤ → P.RAb} (h : Speed p Y) (u : ∀ n, Y n ≅ Y' n) :
    Speed p Y' := by
  have eq (n) : toll p (Y' n)=toll p (Y n) :=
    RAb.entropy_iso ((Adic.Red.functor p.val).mapIso (u n).symm)
  intro b hb
  change ∑' n, (b n:ℝ≥0∞)*toll p (Y' n)<⊤
  simp_rw [eq]
  exact h b hb

variable {R : ℤ → P.RAb} {B : ∀ n, Subobject (R n)}

lemma calibrated_iso (Y : ℤ → Lat P) (u : ∀ n, (Y n).adic p ≅ R n)
    (w : ∀ n, B n=imageSubobject ((Y n).unitι p ≫ (u n).hom)) (n) :
    ∃ e : (Y n).unit p ≅ (B n:P.RAb),
      e.hom ≫ (B n).arrow = (Y n).unitι p ≫ (u n).hom := by
  rw [w, imageSubobject_mono]
  exact ⟨(Subobject.underlyingIso _).symm, by simp⟩

lemma calibrated_rapid (Y : ℤ → Lat P) (h : Flutter Y)
    (u : ∀ n, (Y n).adic p ≅ R n)
    (w : ∀ n, B n=imageSubobject ((Y n).unitι p ≫ (u n).hom)) : Rapid p B := by
  choose e we using calibrated_iso p Y u w
  refine ⟨fun n => (Frac.isLocal_obj _ _).of_iso (u n),
    fun n => (adm_unit p _).compact.iso (e n), fun n => ?_, speed_iso p (speed_unit p h) e⟩
  have := span_unit p (Y n)
  rw [← isIso_comp_left_iff ((F p).map (e n).hom), ← Functor.map_comp, we, Functor.map_comp]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity
