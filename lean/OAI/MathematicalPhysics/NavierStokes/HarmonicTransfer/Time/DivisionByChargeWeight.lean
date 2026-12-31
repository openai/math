module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Division
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeeleyExtensionForShortSlab
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Compact
import OAI.Analysis.AsymptoticField.Hahn
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Time
namespace Divider

open Analysis.AsymptoticField Set TrigonometricField
open scoped FastPack

variable [Scale]

abbrev E := TrigonometricField timeTile
abbrev F := TrigonometricField fullTime

/-! ## Extend input with charge bound -/

abbrev Slow (w : Width) (f : F) := TrigonometricField.Rate 1 (fun _ => w.tRate) f

variable {w : Width} {f : E} {M : ℝ}

lemma ok (w : Width) : fullTime.RateOK 1 (fun _ => w.tRate) := by
  refine ⟨fun _ _ => w.tRate_pos, fun _ _ =>
    ⟨cpowN (-Real.log w.tRate), ?_, fun _ _ => ⟨trivial, le_rfl⟩⟩, fun _ _ _ _ _ _ => le_rfl⟩
  rw [norm_cpowN, Real.exp_neg, Real.exp_log w.tRate_pos]

lemma low (w : Width) : ‖emissionTimescale‖⁻¹ ≤ w.tRate := le_sig.trans w.sig_le_tRate
lemma collar (w : Width) : radius < w.tRate⁻¹ := by cases w <;> tfast

abbrev modes (w : Width) := {v : 𝓡 | ‖v‖ ≤ w.tRate⁻¹}

lemma make {g : 𝓡 → 𝓒} (hg : Regular g) (h : ∀ t, JetBound (modes w) g t M) :
    ∃ y : F, Slow w y ∧ ∀ t, y t = g t := by
  let y : F := .of g ⟨hg, M, fun t _ =>
    (h t).mono_set (fun _ hv => (mem_cap.mp hv).trans (cap_le.trans (collar w).le))⟩
  have he (t) : y t = g t := TrigonometricField.of_apply _ _ (show t ∈ fullTime.dom from trivial)
  refine ⟨y, ⟨M, fun t ht => (TrigonometricField.rateAt_single_iff_cjet w.tRate_pos ht).mpr ?_⟩, he⟩
  rw [funext he]; exact h t

lemma alphaJet (w : Width) (t : 𝓡) : JetBound (modes w) alphaStep t ‖alphaStep t‖ :=
  (jet_alphaStep t).mono_set fun _ hv =>
    le_trans hv ((inv_le_comm₀ w.tRate_pos norm_rise_pos).mpr (rise_rate.trans w.sig_le_tRate))

lemma Slow.jet {g : F} (h : Slow w g) (t) : JetBound (modes w) g t ‖g‖ :=
  have ht : t ∈ fullTime.dom := trivial
  (TrigonometricField.rateAt_single_iff_cjet w.tRate_pos ht).mp (h.rateAt (ok w) ht)

/-- Extend to the full line by Seeley (with dummy second variable). The
charge bound persists: before start by early silence; after stop
it is just the ordinary bound. -/
def rhs : E →L[𝓒] F :=
  (slice 0).comp ((Seeley.op (b := timeTile)).comp fst)

lemma rhs_slow (h : Charged w M f) : Slow w (rhs f) :=
  (Seeley.rate_time_op _ (low w) (collar w) h.rate.fst).slice zero_mem

lemma value (f : E) (t) : rhs f t = Seeley.op (b := timeTile) (fst f) (t, 0) :=
  slice_apply _ zero_mem trivial

lemma agree (h : Charged w M f) {t} (ht : t ∈ timeTile.dom) : rhs f t = f t := by
  rw [value, Seeley.op_agree _ (low w) (collar w) h.rate.fst ht zero_mem]
  exact fst_apply _ ⟨ht, zero_mem⟩

lemma rhs_bound (h : Charged w M f) (t) : ‖rhs f t‖ ≤ M * ‖alphaStep t‖ := by
  rcases le_total t start with ht | ht
  · rw [value, Seeley.op_early _ zero_mem _ (early_start.mono ht), norm_zero]
    · exact mul_nonneg h.nonneg (norm_nonneg _)
    intro s hs he
    have e : s ≤ -emissionTimescale - rise :=
      le_of_not_gt fun g => not_early₁ (he.shift_le ((sub_le_comm.mp g.le).trans (by tfast)))
    refine (fst_apply _ ⟨hs, zero_mem⟩).trans ?_
    simpa [alpha_zero hs e] using h.bound s hs
  rcases le_total t stop with h' | h'
  · have ht := Time.sub ⟨ht, h'⟩
    simpa [agree h ht, alpha_apply ht, norm_algebraMap'] using h.bound t ht
  · rw [value, alphaStep_one ((neg_nonpos.mpr (cpowN_pos _).le).trans
      (stop_pos.le.trans h')), norm_one, mul_one]
    refine (norm_apply_le ..).trans ((Seeley.norm_op_le _).trans ?_)
    exact (norm_fst _).trans_le h.norm

/-!
## Linear division

Use a Hahn–Banach argument in the full-line space (via
`UltraGauge.split_nested`). We extend a partial linear section from charged
inputs, with a bound in terms of the charged norm. At each step the
admissible values for the extension to a new input must meet a nest
of ball constraints, simultaneously solvable by saturation.

We extend first within narrow, then wide. Thus we get a single
section that works for both.
-/

def gauge : UltraGauge 𝓒 E where
  bound f M := Charged .wide M f
  nonneg := Charged.nonneg
  zero := Charged.zero
  sub := Charged.sub_max
  smul a {_ _} h := h.smul a

def relation (w : Width) : Submodule 𝓒 (E × F) where
  carrier := {p | (∃ M, Charged w M p.1) ∧ Slow w p.2 ∧
    ∀ t, (alphaStep t : 𝓒) * p.2 t = rhs p.1 t}
  zero_mem' := ⟨⟨_, Charged.zero⟩, Rate.zero, by simp⟩
  add_mem' := by
    rintro p q ⟨⟨_, hp⟩, rp, ep⟩ ⟨⟨_, hq⟩, rq, eq⟩
    refine ⟨⟨_, hp.add_max hq⟩, Rate.add rp rq, fun t => ?_⟩
    rw [Prod.snd_add, TrigonometricField.add_apply, mul_add, ep, eq,
      Prod.fst_add, map_add, TrigonometricField.add_apply]
  smul_mem' := by
    rintro b p ⟨⟨_, hp⟩, rp, ep⟩
    refine ⟨⟨_, hp.smul b⟩, Rate.smul rp b, fun t => ?_⟩
    rw [Prod.smul_snd, TrigonometricField.smul_apply, smul_eq_mul, mul_left_comm _ b, ep,
      Prod.smul_fst, map_smul, TrigonometricField.smul_apply, smul_eq_mul]

/-- Exact single-input solve by saturation of regularized solutions. -/
lemma single (hf : Charged w M f) :
    ∃ y, (f, y) ∈ relation w ∧ ‖y‖ ≤ M := by
  obtain ⟨g, rg, jg, eg⟩ := exists_factor hf.nonneg (inv_pos.mpr w.tRate_pos)
    regular_alphaStep (rhs f).reg alphaStep_nonneg (alphaJet w) (rhs_slow hf).jet (rhs_bound hf)
  obtain ⟨y, hy, eq⟩ := make rg jg
  exact ⟨y, ⟨⟨_, hf⟩, hy, fun t => by rw [eq]; exact eg t⟩,
    TrigonometricField.norm_le fun t _ => by rw [eq]; exact (jg t).norm⟩

lemma closed : SMClosed (fun g => ∀ t, (alphaStep t : 𝓒) * g t = rhs 0 t) :=
  (SMClosed.eqOn (NearlyInternalOn.const 0)
    ((OpenRep.compl_singleton 0).preimage regular_alphaStep.ofReal.ni)).congr fun _ => by
    simp [EqOn, or_iff_not_imp_left]

lemma liftable (w : Width) : gauge.Liftable (relation w) := by
  constructor
  -- Homogeneous space is spherically complete, again by saturation.
  · intro c r B hc hr hB hb h
    obtain ⟨g, rg, jg, eg, near⟩ := closed.nest (f := fun j => c j)
      (inv_pos.mpr w.tRate_pos) hB hr
      (fun j => ⟨(c j).reg, fun t => ((hc j).2.1.jet t).mono (hb j), (hc j).2.2⟩)
      (fun i j hij t => ((c j - c i).norm_apply_le t).trans (h i j hij))
    obtain ⟨y, hy, eq⟩ := make rg jg
    exact ⟨y, ⟨⟨_, Charged.zero⟩, hy, fun t => by rw [eq, eg]⟩,
      fun i => TrigonometricField.norm_le fun t
        _ => by rw [TrigonometricField.sub_apply, eq]; exact near i t⟩
  · rintro f y ⟨⟨_, hf⟩, -⟩ _ h
    -- A wide bound becomes narrow too on a narrow input.
    exact single ⟨hf.rate, h.bound⟩

lemma widen : relation w ≤ relation .wide := by
  rintro p ⟨⟨_, h⟩, r, e⟩
  exact ⟨⟨_, h.wide⟩, Rate.mono r (fun _ _ => w.tRate_pos.le)
    (fun _ _ => w.tRate_le), e⟩

/-! ## Return to the slab; symmetrize -/

def Works (L : E →ₗ[𝓒] E) : Prop :=
  ∀ w M f, Charged w M f →
    alpha * L f = f ∧ ‖L f‖ ≤ M ∧ TrigonometricField.Rate 1 (fun _ => w.tRate) (L f)

lemma slab_solution : ∃ L, Works L := by
  obtain ⟨L, hn, hw⟩ := gauge.split_nested (liftable .narrow) (liftable .wide) widen
  let res : F →L[𝓒] E := TrigonometricField.restrict (subset_univ _) (Subset.refl _)
  refine ⟨res.toLinearMap.comp L, fun w M f hf => ?_⟩
  have h : gauge.Splits (relation w) L := by cases w <;> assumption
  obtain ⟨_, hy, -⟩ := single hf
  obtain ⟨⟨-, hs, he⟩, hb⟩ := h hy
  have n : ‖res (L f)‖ ≤ ‖L f‖ := norm_restrict_le ..
  refine ⟨?_, n.trans (hb _ hf.wide),
    hs.map_const res _ (fun g => TrigonometricField.pd_restrict _ _ g _)⟩
  ext t ht
  have e : res (L f) t = L f t := restrict_apply _ _ _ ht
  change (alpha * res (L f)) t = _
  rw [TrigonometricField.mul_apply, e, alpha_apply ht]
  exact (he t).trans (agree hf ht)

/-- Average operator with its conjugate to respect reality. -/
lemma symmetric : ∃ L, Works L ∧ ∀ f, star (L f) = L (star f) := by
  obtain ⟨L, hL⟩ := slab_solution
  let c := (starLinearEquiv (A := E) 𝓒).toLinearMap
  let L' : E →ₗ[𝓒] E := c ∘ₛₗ L ∘ₛₗ c
  have form (f) : L' f = star (L (star f)) := rfl
  refine ⟨(2 : 𝓒)⁻¹ • (L + L'), fun w M f hf => ?_, fun f => ?_⟩
  · obtain ⟨he, hb, hr⟩ := hL _ _ _ hf
    obtain ⟨he', hb', hr'⟩ := hL _ _ _ hf.star
    rw [LinearMap.smul_apply, LinearMap.add_apply, form]
    have ht : ‖(2 : 𝓒)⁻¹‖ = 1 := by rw [norm_inv, norm_ofNat_col, inv_one]
    refine ⟨?_, um_smul_left ht.le (um_add hb ((norm_star _).trans_le hb')),
      (hr.add hr'.star).smul _⟩
    have h : alpha * star (L (star f)) = f := by rw [← star_alpha, ← star_mul', he', star_star]
    rw [mul_smul_comm, mul_add, he, h, ← two_smul 𝓒 f, inv_smul_smul₀ two_ne_zero]
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, form]
    rw [star_smul, star_add, star_star, star_star, add_comm, star_inv₀, star_ofNat]

/-! ## Analytic dependence -/

/-- Although divide needn't be continuous, it carries analytic discs of
bounded charged norm and fixed rate to analytic discs. Use the
norming family of tests f(t)/α(t) wherever defined; the charged
bound on a finite linear combination can be read off from these tests. -/
lemma rigid {L} (hL : Works L) (w M) : RigOn L {f | Charged w M f} := by
  intro f hf hm r hr
  let test (t : 𝓡) : E →L[𝓡] 𝓒 :=
    ((alpha t)⁻¹ • TrigonometricField.evL t : E →L[𝓒] 𝓒).restrictScalars 𝓡
  have cost (g : E) {t : 𝓡} (ht : alpha t ≠ 0) {b} :
      ‖test t g‖ ≤ b ↔ ‖g t‖ ≤ b * ‖alpha t‖ := by
    change ‖(alpha t)⁻¹ * g t‖ ≤ _ ↔ _
    rw [norm_mul, norm_inv, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr ht)]
  have d (t : {t // t ∈ timeTile.dom ∧ alpha t ≠ 0}) :
      BDisc (fun x => test t (f x)) M :=
    ⟨fun hx => (hf _ hx).comp_left (test t),
      fun hx => (cost _ t.property.2).mpr ((hm _ hx).bound _ t.property.1)⟩
  refine BDisc.affine (g := (L.restrictScalars 𝓡) ∘ f) d zero_le_one ?_ hr
  intro n y hy a _ b _ h
  simp only [Function.comp_apply, one_mul, ← map_smul, ← map_sum]
  let g := ∑ j, a j • f (y j)
  obtain ⟨c, cg⟩ : ∃ c, Charged w c g := Finset.sum_induction _ (fun g => ∃ c, Charged w c g)
    (by rintro _ _ ⟨_, x⟩ ⟨_, y⟩; exact ⟨_, x.add_max y⟩)
    ⟨_, Charged.zero⟩ (fun j _ => ⟨_, (hm _ (hy j)).smul_real _⟩)
  refine (hL w b g ⟨cg.rate, fun t ht => ?_⟩).2.1
  by_cases e : alpha t = 0
  · simpa [e] using cg.bound t ht
  rw [← cost _ e]
  unfold g
  rw [map_sum]; simp only [map_smul]
  exact h ⟨t, ht, e⟩

end Divider

open Divider

public theorem buildDivision : WStep () (Division : DivisionLaw) := by
  filter_upwards with _
  intro _
  obtain ⟨L, hL, hc⟩ := symmetric
  let : Division := ⟨L⟩
  exact ⟨inferInstance, ⟨fun h => (hL _ _ _ h).1,
    fun h => (hL _ _ _ h).2.1, fun h => (hL _ _ _ h).2.2, hc, rigid hL⟩⟩

end HarmonicTransfer.Time

end

end OAI.MathematicalPhysics.NavierStokes
