module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Intrinsic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.OrCut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SubOpt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Sections package

Functorialities from the universal property and rank formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good] {F : Level}
variable {X : A.C} [Neutral X] {f g : TimeAxis → Cut X} {s t : Cut X}

lemma gamma (h : T.Orbit F s f) (w : ℝ) :
    T.Γ w s = Target.sectionCut ⟨f,h.act⟩ T w := by
  refine le_antisymm (sSup_le ?_) (le_sSup (show _ ∈ _ from ?_))
  · rintro Y ⟨E,g,hg,p⟩
    obtain rfl := h.unique hg
    exact (Target.passes ⟨_,h.act⟩ hg.factors).mp p
  · exact ⟨F,f,h,(Target.passes ⟨_,h.act⟩ h.factors).mpr le_rfl⟩

private lemma passes_iff (h : T.Orbit F s f) {w} {Y : Cut (T.obj w ⊗ X)} :
    T.Passes F f Y ↔ Y ≤ T.Γ w s := by
  rw [gamma h]
  exact Target.passes ⟨_,h.act⟩ h.factors

private lemma passes_gamma (h : T.Orbit F s f) (w) : T.Passes F f (T.Γ w s) :=
  (passes_iff h).mpr le_rfl

private lemma size_gamma (h : T.Orbit F s f) (w) : size (T.Γ w s) = Hcut s w := by
  rw [gamma h,Target.rank]
  exact congrArg (fun x => Hcut x w) h.one

omit [Shifts A] in
private lemma Hcut_le_box (s : Cut X) (w : ℝ) :
    Hcut s w ≤ w⁺ * size s := by
  refine Hcut_le (fun x _ hx => ?_)
  exact (add_le_of_nonpos_left (cutDeg_nonpos x)).trans
    (mul_le_mul (le_posPart w) (size_mono hx) (size_nonneg x) (posPart_nonneg w))

private lemma of_clear {s : Cut X} (hs : Clear s) (w : ℝ) :
    T.Γ w s = cylR _ s := by
  have h := T.orbit_clear Classical.ofNonempty hs
  refine (eq_of_le_of_size_le ((passes_iff h).mp ?_) ?_).symm
  · refine fun ε hε => ⟨1, by norm_num, fun z p hp _ _ => ?_⟩
    rw [dirDist_of_le le_sup_right]
    exact mul_nonneg (Profile.mu_nonneg hp.nonneg) hε.le
  · rw [size_gamma h, cylR, size_tensorCut, size_cut_top, mass_obj]
    exact Hcut_le_box s w

private lemma gamma_mono (hf : T.Orbit F s f) {g} (hg : T.Orbit F t g) (h : ∀ z, f z ≤ g z) (w : ℝ) :
    T.Γ w s ≤ T.Γ w t := by
  refine (passes_iff hg).mp (fun ε hε => ?_)
  obtain ⟨δ, hδ, hl⟩ := passes_gamma hf w ε hε
  exact ⟨δ, hδ, fun z _ hp hF hw =>
    (dirDist_mono le_rfl (orCut_mono le_rfl (h z))).trans (hl z hp hF hw)⟩

private lemma gamma_inf (hf : T.Orbit F s f) {g} (hg : T.Orbit F t g) (w : ℝ) :
    T.Γ w (s ⊓ t) = T.Γ w s ⊓ T.Γ w t := by
  have h := hf.inf hg
  refine le_antisymm (le_inf (gamma_mono h hf (fun _ => inf_le_left) _)
    (gamma_mono h hg (fun _ => inf_le_right) _)) ?_
  refine (passes_iff h).mp (fun ε hε => ?_)
  obtain ⟨a, ha, ha'⟩ := passes_gamma hf w _ (half_pos hε)
  obtain ⟨b, hb, hb'⟩ := passes_gamma hg w _ (half_pos hε)
  refine ⟨_, lt_min ha hb, fun z p hp hF hw => ?_⟩
  change dirDist _ (orCut _ (f z ⊓ g z)) ≤ _
  rw [orCut_inf_right]
  refine (dirDist_inf_le ..).trans ((add_le_add (ha' z hp hF (hw.mono (min_le_left _ _)))
    (hb' z hp hF (hw.mono (min_le_right _ _)))).trans ?_)
  rw [← mul_add, add_halves]

private lemma gamma_pull (hf : T.Orbit F s f) {Y : A.C} [Neutral Y] {w v : ℝ}
    (u : T.obj w ⟶ T.obj v)
    (hu : ∀ {p : Profile}, p.Basic → p.AtLevel F → pullCut u (T.kernel v p) = T.kernel w p)
    (t : Y ⟶ X) :
    T.Γ w (pullCut t s) = pullCut (u ⊗ₘ t) (T.Γ v s) := by
  refine eq_of_forall_le_iff (fun U => ?_)
  rw [← pushCut_le_iff, ← passes_iff (hf.pull t), ← passes_iff hf]
  unfold Passes
  refine forall_congr' (fun ε => forall_congr' (fun _ => exists_congr (fun δ =>
    and_congr_right (fun _ => forall_congr' (fun z => forall_congr' (fun p =>
    forall_congr' (fun hp => forall_congr' (fun hF => ?_))))))))
  -- just pulling the two-cylinder test
  have hpull : pullCut (u ⊗ₘ t) (cylL (T.kernel v p) X ⊔ cylR _ (f z)) =
      cylL (T.kernel w p) Y ⊔ cylR _ (pullCut t (f z)) := by
    change pullCut _ (orCut _ (f z)) = _
    rw [pullCut_orCut, hu hp hF]
    rfl
  rw [dirDist_pushCut, hpull]

private lemma Hcut_left (s : Cut X) (w : ℝ) (Y : A.C) [Neutral Y] :
    Hcut (cylL s Y) w ≤ Hcut s w * mass Y := by
  rw [mul_comm]
  have e := cap_lift_bound Y s 0 w
  rw [zero_add, (deviation_eq_zero_iff ..).mpr (semistable_zero Y), zero_mul,
    abs_nonpos_iff, sub_eq_zero] at e
  rw [← e]
  refine Hcut_le ?_
  intro x hx h
  let t := (β_ X Y).hom
  have hm : pushCut t x ≤ cylR Y s :=
    (pushCut_mono t h).trans (pushCut_braiding s _).le
  have he := (hx.push t).le_Hcut hm w
  rw [cutChi, hx.cutDeg_push_iso, size_pushCut_mono] at he
  exact he

private lemma gamma_cyl (hf : T.Orbit F s f) (w : ℝ) (Y : A.C) [Neutral Y] :
    T.Γ w (cylL s Y) =
      pushCut (α_ _ _ _).hom (cylL (T.Γ w s) Y) := by
  have hc := hf.cylL Y
  refine (eq_of_le_of_size_le ?_ ?_).symm
  · refine (passes_iff hc).mp (fun ε hε => ?_)
    obtain ⟨c, hcp, hcY⟩ := shrink (mass Y) hε
    obtain ⟨δ, hδ, h⟩ := passes_gamma hf w c hcp
    refine ⟨δ, hδ, fun z p hp hF hw => ?_⟩
    have ht : cylL (T.kernel w p) (X ⊗ Y) ⊔ cylR _ (cylL (f z) Y) =
        pushCut (α_ _ _ _).hom (cylL (cylL (T.kernel w p) X ⊔ cylR _ (f z)) Y) := by
      unfold cylL cylR
      rw [sup_tensorCut, pushCut_sup, pushCut_associator, pushCut_associator, tensorCut_top_top]
    rw [ht]
    apply (dirDist_pushCut_le ..).trans
    rw [cylL, cylL, dirDist_tensorCut_right, size_cut_top]
    apply (mul_le_mul_of_nonneg_right (h z hp hF hw) (mass_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcY (Profile.mu_nonneg hp.nonneg)
  · rw [size_gamma hc, size_pushCut_mono, cylL, cylL, size_tensorCut,
      size_cut_top, size_gamma hf]
    exact Hcut_left s w Y

theorem deliver (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X] :
    T.Sections F X where
  clear h w := by rw [gamma h]; exact Target.clear ..
  size h := size_gamma h
  passes_iff h := passes_iff h
  prior_size h w _ hm := by
    rw [gamma h,Target.prior_size _ _ _ hm]
    exact congrArg (fun x => Hcut x _) h.one
  prior_leak h ε he := by
    obtain ⟨δ,d,k⟩ := Target.thin ⟨_,h.act⟩ T h.factors he
    refine ⟨δ,d, fun w z _ _ hm _ hp _ i => ?_⟩
    rw [gamma h]
    exact (h.act.transfer T w (Target.clear ..) hm.nonneg hp.nonneg z).trans (k w z hp i)
  of_clear hs := of_clear hs
  inf h g := gamma_inf h g
  cyl h := gamma_cyl h
  pull u _ _ h w := by
    rw [← id_tensorHom]
    exact gamma_pull h _ (fun _ _ => pullCut_id _) u
  pull_tape h _ _ u hu := by simpa using (gamma_pull h u hu (𝟙 _)).symm

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
