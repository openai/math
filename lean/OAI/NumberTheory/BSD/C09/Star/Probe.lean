module

public import OAI.NumberTheory.BSD.C09.Star.Frame
public import OAI.NumberTheory.BSD.C09.Vol.Sound
public import OAI.NumberTheory.BSD.C08.Gain.Focus
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Scale.API
import OAI.NumberTheory.BSD.Prob.Degree.Call
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Focusing probes on the center

* Call comparison under translation of a kernel interval.
* Available probes, unmasked and masked: given a finite list
  of profiles and compactly smaller profiles, find a positive
  probe mass `m` such that eventually in z we have a probe `F`
  (thin enough at z) satisfying `Focus` at that mass.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Star

open Filter Topology HeckeWeil.AR

variable {G : PhaseGroup}

/-- The inverse-early filter used with a mask. -/
def maskLate : Filter (Z G) := (Rot.up : Filter ℝ).map fun n => (Rot.τ n)⁻¹

instance : (maskLate (G := G)).NeBot := map_neBot

theorem maskLate_le : (maskLate (G := G)) ≤ comap Z.freq atTop := by
  rw [maskLate, ← tendsto_iff_comap, tendsto_map'_iff]
  simpa [Function.comp_def, Real.exp_neg] using Real.tendsto_exp_atTop.mono_left Rot.up_le

variable {A : AC} [A.Tensor] {T : Kernel A G} {w : ℝ}

def Available (T : Kernel A G) {w : ℝ} (L : (T.tape w).Cut) (l : Filter (Z G)) : Prop :=
  ∀ {ι : Type} [Finite ι] (e : ι → ℝ), (∀ i, 0 < e i) →
    ∀ {δ : ℝ}, 0 < δ → ∃ m > 0, ∀ᶠ z in l, ∃ F : Profile G,
      T.cost.Regular F ∧
      (∀ i, F.Thin z (e i)) ∧
      Focus (T.tape w).D L (T.K w F) m z.freq F.comass δ

variable [A.Ambient] [T.Sound]
  [DiagTheory] {P Q : Profile G}

theorem cost_good (T : Kernel A G) [T.Sound] : T.cost.Good := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.cost_good

theorem good_K (w : ℝ) (hP : T.cost.Regular P) :
    (T.tape w).Good (T.K w P) := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  exact h.good_K w hP

theorem call_tr [KernelCrossAPI] [ScaleAPI]
    (w : ℝ) (hP : T.cost.Regular P) (hQ : T.cost.Regular Q) (hle : Q ≤ P) (z : Z G) (t : ℝ) :
    (T.tape w).D.callBetween (T.K w (P.tr z)) (T.K w (Q.tr z)) (z.freq * t) =
    z.freq * (T.tape w).D.callBetween (T.K w P) (T.K w Q) t := by
  obtain ⟨_,_,R,h⟩ := T.exists_good
  have := h.rich
  rw [← h.tr_K, ← h.tr_K]
  exact Rot.Code.callBetween_tr ⟨good_K w hP, h.core_K ..⟩ ⟨good_K w hQ, h.core_K ..⟩
    (T.K_anti w hle) z t

variable [Kernel.FocusAPI] {l : Filter (Z G)} {η δ : ℝ}

private theorem raw (hP : T.cost.Regular P) (hw : P.mass < w)
    (cases' : P = 0 ∨ l = maskLate) (hη : 0 < η) :
    ∀ᶠ F in T.focus 1, ∀ᶠ z in l,
      let X := T.K w (P.tr z⁻¹)
      len (T.K w P) - len (X ⊓ T.K w F) = F.mass ∧
      (T.tape w).D.callBetween (X ⊓ T.K w F) X (len (T.K w P)) ≤ η * F.mass := by
  obtain ⟨_,_,_,h⟩ := T.exists_good
  rw [T.rank_K, max_eq_left (sub_nonneg.mpr hw.le)]
  rcases cases' with rfl|rfl
  · rw [Profile.mass_zero] at hw
    filter_upwards [h.toBase.focus_len 1 hw, h.focus_call 1 hw hη] with F hr hc
    refine Eventually.of_forall fun z => ?_
    rw [T.rho_eq_one, one_mul] at hr
    rw [Z.freq_one, mul_one, T.rho_eq_one, one_mul] at hc
    simp only [Profile.tr_zero, T.K_zero, top_inf_eq, Profile.mass_zero, sub_zero]
    exact ⟨by rw [hr, sub_sub_cancel], hc⟩
  · filter_upwards [h.focus_mask 1 hP.lsc hw hη] with F hf
    rw [maskLate, eventually_map]
    filter_upwards [hf] with n hn
    obtain ⟨hr,hc⟩ := hn
    rw [T.rank_K, Profile.mass_tr, max_eq_left (sub_nonneg.mpr hw.le), T.rho_eq_one, one_mul] at hr
    rw [Z.freq_one, mul_one, T.rho_eq_one, one_mul] at hc
    rw [inv_inv]
    exact ⟨hr, hc (good_K w ((cost_good T).regular_tr hP _))⟩

omit [A.Tensor] [A.Ambient] [T.Sound] [DiagTheory] [Kernel.FocusAPI] in
private theorem accurate (T : Kernel A G) (u : ℝ) (hδ : 0 < δ) :
    ∀ᶠ F in T.focus 1,
      F.comass * F.mass + |F.mass - F.comass| * u ≤ δ * F.mass := by
  have h := (T.focus_comass 1).add (((T.focus_ratio 1).const_sub 1).abs.mul_const u)
  rw [Z.freq_one, sub_self, abs_zero, zero_mul, add_zero] at h
  filter_upwards [h.eventually_lt_const hδ, T.focus_pos 1] with F hf hp
  change F.comass + |1 - F.comass / F.mass| * u < δ at hf
  rw [one_sub_div hp.ne', abs_div, abs_of_pos hp] at hf
  cash only [hf,hp]

variable [KernelCrossAPI] [ScaleAPI]

private theorem available (hP : T.cost.Regular P) (hw : P.mass < w)
    (cases' : P = 0 ∨ l = maskLate) : Available T (T.K w P) l := by
  intro ι _ e he δ hδ
  obtain ⟨_,_,_,h⟩ := T.exists_good
  have := h.toBase.focus_neBot 1
  have thin : ∀ᶠ F in T.focus 1, ∀ i, F.Thin 1 (e i) :=
    eventually_all.mpr fun i => T.focus_thin 1 (he i)
  obtain ⟨F, ⟨⟨hF,ht⟩,ha⟩,hr⟩ := ((((h.toBase.focus_eventually 1 hδ).and thin).and
    (accurate T (len (T.K w P)) (half_pos hδ))).and (raw hP hw cases' (half_pos hδ))).exists
  have preg := h.focus_regular hF
  have cg := cost_good T
  refine ⟨F.mass, hF.pos, ?_⟩
  filter_upwards [hr] with z hz
  obtain ⟨hlen,hcall⟩ := hz
  have fz := cg.regular_tr preg z
  have back := cg.regular_tr hP z⁻¹
  have reg : (T.tape w).D.reg (T.K w P) := good_K w hP
  have regi := (T.tape w).D.reg_inf reg (good_K w fz)
  have hlen' : len (T.K w P) - len (T.K w P ⊓ T.K w (F.tr z)) = F.mass := by
    rwa [← T.K_sup, T.rank_K _ (_ ⊔ _), ← Profile.mass_tr (_ ⊔ _) z⁻¹, Profile.tr_sup,
      Profile.tr_tr, mul_inv_cancel, Profile.tr_one, ← T.rank_K, T.K_sup]
  have hb := (F.tr z).comass_nonneg
  refine ⟨F.tr z, fz, fun i => ?_, hF.pos, hb, reg, regi, hlen', ?_, ?_⟩
  · simpa only [one_mul] using (ht i).tr z
  · exact le_antisymm
      (((T.tape w).D.callOn_mono inf_le_right _).trans (h.call_K w fz.lsc).le)
      ((T.tape w).D.callOn_nonneg ..)
  · have scale := call_tr w (cg.regular_sup back preg) back le_sup_left z (len (T.K w P))
    rw [Profile.tr_sup, Profile.tr_tr, inv_mul_cancel, Profile.tr_one, T.K_sup, T.K_sup] at scale
    refine (add_le_add (shift regi inf_le_left _ hb) le_rfl).trans ?_
    rw [hlen', mul_comm (len _), scale, Profile.comass_tr, mul_comm F.mass, ← mul_sub,
      abs_mul, abs_of_pos z.freq_pos]
    cash only [mul_le_mul_of_nonneg_left hcall z.freq_pos.le,
      mul_le_mul_of_nonneg_left ha z.freq_pos.le]

theorem available_mask (hP : T.cost.Regular P) (hw : P.mass < w) :
    Available T (T.K w P) maskLate :=
  available hP hw (.inr rfl)

theorem available_top (T : Kernel A G) [T.Sound] (hw : 0 < w) (l : Filter (Z G)) :
    Available T (w := w) ⊤ l := by
  rw [← T.K_zero w]
  exact available (cost_good T).regular_zero (by rwa [Profile.mass_zero]) (.inl rfl)

end OAI.NumberTheory.BSD.C09.Star
