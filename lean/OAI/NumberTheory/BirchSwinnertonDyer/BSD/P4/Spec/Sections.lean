module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Continuity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.AImpl.AcyclicImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Rare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Topology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Sequential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth

/-! # Fiber selection, sectional criteria, and scalar linearity of rapid approximants -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped Topology ENNReal

namespace BSD.P4.Spec
open P3 P3.Vol P3.Dyad _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {𝕜 : Type} [RCLike 𝕜]
variable {P : Probe} [P.Saturated] {X Y : Ban 𝕜 P}

namespace Polar

section
omit [P.Saturated]

private def mulI (X : Ban 𝕜 P) : X.real ⟶ X.real :=
  (X.action RCLike.I).real

@[reassoc]
private lemma sq (X : Ban 𝕜 P) (hi : (RCLike.I : 𝕜) ≠ 0) : mulI X ≫ mulI X = -𝟙 _ := by
  simp [mulI, ← Ban.comp_real, ← Scalars.mul, RCLike.I_mul_I_of_nonzero hi]

open Classical in
private def pol (f : X.real ⟶ Y.real) : X.real ⟶ Y.real :=
  if (RCLike.I : 𝕜) = 0 then f else (1/2 : ℝ) • (f - mulI X ≫ f ≫ mulI Y)

private lemma pol_real (f : X ⟶ Y) : pol f.real = f.real := by
  have e : mulI X ≫ f.real = f.real ≫ mulI Y := Ban.hom_ext (f.linear _)
  unfold pol
  split_ifs with hi
  · rfl
  rw [← Category.assoc, e, Category.assoc, sq _ hi]
  simp [← two_smul ℝ, smul_smul]

private lemma pol_isLinear (f : X.real ⟶ Y.real) :
    X.scalar.Inter Y.scalar (pol f).hom := by
  have he : mulI X ≫ pol f = pol f ≫ mulI Y := by
    by_cases hi : (RCLike.I : 𝕜) = 0
    · simp [mulI, hi]
    · simp [pol, hi, sq_assoc _ hi, sq _ hi, add_comm]
  have hI : X.scalar RCLike.I ≫ (pol f).hom = (pol f).hom ≫ Y.scalar RCLike.I :=
    congrArg Ban.Hom.hom he
  have hr (r : ℝ) : X.scalar r ≫ (pol f).hom = (pol f).hom ≫ Y.scalar r :=
    (pol f).linear r
  intro z
  rw [← RCLike.re_add_im z, Scalars.add, Scalars.add, Scalars.mul, Scalars.mul]
  rw [Preadditive.add_comp, Preadditive.comp_add, hr, Category.assoc, hr,
    ← Category.assoc, hI, Category.assoc]

private lemma pol_sub (f g : X.real ⟶ Y.real) : pol (f - g) = pol f - pol g := by
  unfold pol
  split_ifs
  · rfl
  simp [smul_sub]
  abel

end

private lemma costI (X : Ban 𝕜 P) : ocost (mulI X) 0 = 0 := by
  rw [mulI, Ban.ocost_real, Ban.action_eq_smul]
  exact le_antisymm ((ocost_smul _ _ (s := 0) (by
    simp only [Real.exp_zero, RCLike.norm_I]
    split <;> norm_num)).trans (ocost_id _ le_rfl).le) zero_le

private lemma rkPol (f : X.real ⟶ Y.real) :
    Ban.rk (pol f) ≤ Ban.rk f + Ban.rk f := by
  unfold pol
  split
  · exact le_self_add
  rw [← Category.id_comp (f - _), ← Linear.smul_comp]
  exact (Ban.rk_comp_le_right ..).trans <|
    (Ban.rk_sub_le ..).trans <| add_le_add le_rfl
      ((Ban.rk_comp_le_right ..).trans (Ban.rk_comp_le_left ..))

private lemma costPol (f : X.real ⟶ Y.real) (t : ℝ) :
    ocost (pol f) t ≤ ocost f t + ocost f t := by
  unfold pol
  split
  · exact le_self_add
  rw [sub_eq_add_neg]
  refine (ocost_smul _ _ (s := t + Real.log 2) ?_).trans ?_
  · rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  refine (ocost_add _ _ (s := t) (t := t) ?_).trans ?_
  · rw [Real.exp_add, Real.exp_log (by norm_num)]
    linarith
  rw [ocost_neg]
  refine add_le_add le_rfl ?_
  have h := ocost_comp f (mulI Y) t 0
  rw [costI, add_zero, add_zero] at h
  have h' := ocost_comp (mulI X) (f ≫ mulI Y) 0 t
  rw [costI, zero_add, zero_add] at h'
  exact h'.trans h

end Polar
open Polar

lemma rapid_criterion {ι : Type*} (f : ι → (X ⟶ Y)) :
    Rapid f ↔
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ t : ℝ, ∀ i, ocost (f i) t ≤ ε) ∧
      ∃ (d : ℕ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ i t, 1 ≤ t →
        ∃ (Z : Ban 𝕜 P) (a : X ⟶ Z) (b : Z ⟶ Y),
          Z.rank ≤ ENNReal.ofReal ((2+t)^d) ∧ ocost (f i - a ≫ b) (-t) ≤ C := by
  constructor
  · intro h
    obtain ⟨p,c,hc,hp⟩ := h.approximation
    obtain ⟨d,hd⟩ := (p+p).power
    refine ⟨tight_iff.mp h.tight, d, c+c, by simpa, fun i t ht => ?_⟩
    obtain ⟨Z,a,b,hZ,hab⟩ := hp i t ht
    have rk : Ban.rk (a ≫ b) ≤ ENNReal.ofReal (p t) :=
      (Ban.rk_comp_le_right ..).trans ((Ban.rk_le_source b).trans hZ)
    let g : X ⟶ Y := ⟨_, pol_isLinear (a ≫ b)⟩
    refine ⟨_, Ban.factorRange g, (Ban.range g).ι, ?_, ?_⟩
    · change Ban.rk (pol (a ≫ b)) ≤ _
      refine (rkPol _).trans ((add_le_add rk rk).trans ?_)
      rw [← ENNReal.ofReal_add (p.nonneg t) (p.nonneg t)]
      exact ENNReal.ofReal_le_ofReal (hd t (by linarith))
    · rw [Ban.factorRange_ι, ← Ban.ocost_real, Ban.sub_real]
      change ocost ((f i).real - pol (a ≫ b)) _ ≤ _
      rw [← pol_real (f i), ← pol_sub]
      exact (costPol ..).trans (add_le_add hab hab)
  · rintro ⟨ht,d,c,hc,h⟩
    refine ⟨tight_iff.mpr ht, (2 + Growth.id)^d, c, hc, fun i t ht => ?_⟩
    obtain ⟨Z,a,b,hZ,hab⟩ := h i t ht
    refine ⟨Z.real, a.real, b.real, ?_, ?_⟩
    · simpa [max_eq_right (zero_le_one.trans ht)]
    · rwa [← Ban.comp_real, ← Ban.sub_real, Ban.ocost_real]

namespace GridTest
omit [P.Saturated]
open Probe Probe.RAb

lemma cost_image {U : P.C} (f : X ⟶ Y) (A : X.obj.Part) (y : Y.obj U) :
    (A.image f.hom).cost y =
      cost (fun a => ∃ x, A x ∧ f.hom x = Y.obj.res a y) := by
  rw [← cost_loc_eq]
  · simp only [Part.cost, Part.image_apply, Pre.res_comp]
  · rintro V W a b ⟨x,hx,e⟩
    refine ⟨_, A.res b hx, ?_⟩
    simp [← e]

def Charges {Z : Ban 𝕜 P} (f : X ⟶ Y) (g : Y ⟶ Z) (t : ℝ) :=
  ⨆ U, ⨆ y : Y.obj U, ⨆ (_ : Y.ball 1 y ∧ g.hom y = 0),
    cost (fun a => ∃ x, X.ball (Real.exp t) x ∧ f.hom x = Y.obj.res a y)

lemma charges_fill {Z : Ban 𝕜 P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Charges f g = fill f g := by
  ext t
  simp only [Charges, fill, h, cost_image]
  rfl

def Hits {Z : Ban 𝕜 P} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  ∀ U (y : Y.obj U), g.hom y = 0 →
    ∃ s ∈ P.top U, ∀ V (a : V ⟶ U), s a → ∃ x, f.hom x = Y.obj.res a y

lemma hits_of_exact {Z : Ban 𝕜 P} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f.hom ≫ g.hom = 0)
    (h : (ShortComplex.mk _ _ w).Exact) : Hits f g := by
  intro U y hy
  have hl : Loc (fun a => ∃ x, f.hom x = Y.obj.res a y) :=
    (exact_eq_zero_iff h y).mp hy
  let p : ∀ {V}, (V ⟶ U) → Prop := fun a => ∃ x, f.hom x = Y.obj.res a y
  exact ⟨⟨fun _ b => Persistent p b, fun hv => hv.res⟩,
    hl.persistent, fun _ b (hv : Persistent p b) => Persistent.now (p := p) hv⟩

lemma exact_of_hits {Z : Ban 𝕜 P} (f : X ⟶ Y) (g : Y ⟶ Z) (w : f.hom ≫ g.hom = 0)
    (h : Hits f g) : (ShortComplex.mk _ _ w).Exact := by
  refine (exact_iff _).mpr ?_
  intro U y hy
  obtain ⟨s,hs,lift⟩ := h U y hy
  exact ((mem_top _).mp hs).mono (fun a => lift _ a)

open Paired

variable (Q : Pair (Ban 𝕜 P) (ZMod 2))

/-- Degree i+1 differential in explicit coordinates. -/
def d (i : ZMod 2) : (Q.R i).prod (Q.R (i+1)) ⟶ (Q.R (i+1)).prod (Q.R (i+1+1)) :=
  Ban.lift (Ban.desc (Q.blocks.a i) (Q.blocks.p (i+1)))
    (Ban.desc (Q.blocks.b i) (Q.blocks.c (i+1)))

lemma diff₀ : differential Q 1 = d Q 0 := by
  exact (Q.blocks.block'_rfl 0 (Ban.bin _ _) (Ban.bin _ _)).trans (Ban.bin_mat ..)

lemma diff₁ : differential Q 0 = d Q 1 := by
  exact (Q.blocks.block'_rfl 1 (Ban.bin _ _) (Ban.bin _ _)).trans (Ban.bin_mat ..)

lemma i_or (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

lemma hits (h : Acyclic Q) (i : ZMod 2) : Hits (d Q i) (d Q (i+1)) := by
  have H (j) := hits_of_exact _ _ _ ((acyclic_iff_differential _).mp h j)
  rcases i_or i with rfl|rfl
  · exact Eq.mp (congrArg₂ Hits (diff₀ Q) (diff₁ Q)) (H 1)
  · exact Eq.mp (congrArg₂ Hits (diff₁ Q) (diff₀ Q)) (H 0)

lemma hits_iff : (∀ i : ZMod 2, Hits (d Q i) (d Q (i+1))) ↔ Acyclic Q := by
  refine ⟨fun h => (acyclic_iff_differential _).mpr (fun i => exact_of_hits _ _ _ ?_),
    hits Q⟩
  rcases i_or i with rfl|rfl
  · exact Eq.mpr (congrArg₂ Hits (diff₁ Q) (diff₀ Q)) (h 1)
  · exact Eq.mpr (congrArg₂ Hits (diff₀ Q) (diff₁ Q)) (h 0)

lemma charges (i : ZMod 2) :
    Charges (d Q i) (d Q (i+1)) = fill (differential Q (i+1)) (differential Q (i+1+1)) := by
  refine (charges_fill ..).trans ?_
  rcases i_or i with rfl|rfl
  · exact (congrArg₂ fill (diff₀ Q) (diff₁ Q)).symm
  · exact (congrArg₂ fill (diff₁ Q) (diff₀ Q)).symm

end GridTest
open Paired Potential Jensen MeasureTheory

abbrev grid_eval (F : Pair (Entire (Ban ℂ P)) (ZMod 2)) (z : ℂ) := F.map (Entire.eval z)

variable (F : Pair (Entire (Ban ℂ P)) (ZMod 2))

theorem choose_fibers (h : RapidSeries F) (z : ℂ) (hz : Acyclic (grid_eval F z)) {S : Set ℂ}
    (hs : Sᶜ ∉ ap z) :
    ∃ u : ℕ → ℂ, (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 z) ∧ TightFill (grid_eval F ∘ u) := by
  exact (AImpl.tuned F h.nuc z).select hz (· ∈ S) hs

theorem grid_sequence (h : RapidSeries F)
    (hp : ∀ᵐ w ∂volume, ∀ i, IsIso ((grid_eval F w).blocks.p i))
    (z : ℂ) (hz : Acyclic (grid_eval F z)) :
    ∃ u : ℕ → ℂ,
      RapidPair (grid_eval F ∘ u) ∧
      TightFill (grid_eval F ∘ u) ∧
      (∀ n i, IsIso ((grid_eval F (u n)).blocks.p i)) ∧
      ∀ t i, Tendsto (fun n ↦ (grid_eval F (u n)).blocks.get t i)
        atTop (𝓝 ((grid_eval F z).blocks.get t i)) := by
  let S := {w | ∀ i, IsIso ((grid_eval F w).blocks.p i)}
  have hs : Sᶜ ∉ ap z := (hp.filter_mono (ap_le_ae z)).frequently
  obtain ⟨u, hu, ht, hf⟩ := choose_fibers F h z hz hs
  refine ⟨u, ?_, hf, hu, ?_⟩
  · obtain ⟨R,hR⟩ := ht.norm.bddAbove_range
    have rp : RapidPair (fun w : {w : ℂ // ‖w‖ ≤ R} ↦ grid_eval F w.val) := by
      intro t i
      have := h.rapid t i R
      cases t <;> simpa
    exact rp.reindex (fun k ↦ ⟨u k,hR (Set.mem_range_self k)⟩)
  · intro t i
    have hct := ((F.blocks.get t i).isEntire.continuous_eval.tendsto z).comp ht
    cases t <;> exact hct

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
