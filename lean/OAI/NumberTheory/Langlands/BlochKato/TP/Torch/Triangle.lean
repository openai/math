module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Affine
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge.March
import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Two-packet triangle transfer

Reduce to affine fans by a telescope.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Edge Filter

namespace Rail

lemma level_mono {μ} {d : Rail μ} (hd : 0 ≤ d.slope) : Monotone d.level :=
  fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right h hd)

def returnAt {μ} (d : Rail μ) (r : ℝ) : Rail μ :=
  ⟨d.dial, d.level r, -d.slope⟩

lemma return_dial {μ} (d : Rail μ) (r) : (d.returnAt r).dial = d.dial := rfl

lemma return_level {μ} (d : Rail μ) (r z) :
    (d.returnAt r).level z = d.level (r-z) := by
  unfold returnAt level
  dsimp only
  ring

end Rail

namespace Cartridge

variable {μ L : Type} [Finite μ] [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {p : Pin} {a : μ → ℝ} {c : ℝ}
variable {x : L} {X : GField → Word μ u} {s t : ℝ}
variable {ι κ : Type*}

private def batch (u : Ultrafilter ℕ) (p : Pin) (a : μ → ℝ) (D : ι → Rail μ)
    (F : GField) (s : ℝ) :=
  ⨅ i, (D i).dial.lit u F p a ((D i).level s)

omit [Finite μ] in
private lemma batch_anti {D : ι → Rail μ} (h : ∀ i, 0 ≤ (D i).slope) {F} :
    Antitone (batch u p a D F) := fun _ _ h' =>
  iInf_mono fun i => Dial.lit_anti (Rail.level_mono (h i) h')

private lemma batch_cap [BookAPI] (hu : (u : Filter ℕ) ≤ atTop)
    (p : Pin) (a : μ → ℝ) {D : ι → Rail μ} (h : ∃ i, 0 < (D i).slope) :
    ∃ b, ∀ z > b, ∀ F, batch u p a D F z = ⊥ := by
  obtain ⟨i,h⟩ := h
  refine ⟨((D i).dial.flood (Pin.width p) a - (D i).base) / (D i).slope,
    fun z hz F => bot_unique (iInf_le_of_le i (Dial.lit_high hu ?_).le)⟩
  unfold Rail.level
  linarith [(div_lt_iff₀ h).mp hz]

omit [Finite μ] in
private lemma tilt_room [Finite κ] {E : κ → Rail μ} (hE : ∀ i, 0 ≤ (E i).slope)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i z w, z-w ≤ δ →
      (E i).level z - ε ≤ (E i).level (w-δ) := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => (E i).slope)).bddAbove
  let K := max M 1
  have hK : 0 < 2*K := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_right ..))
  let δ := min (ε/(2*K)) 1
  have hd : 0 < δ := lt_min (div_pos hε hK) zero_lt_one
  have hr : δ*(2*K) ≤ ε := (le_div_iff₀ hK).mp (min_le_left ..)
  refine ⟨δ,hd,min_le_right ..,fun i z w h => ?_⟩
  have hk : (E i).slope ≤ K := (hM (Set.mem_range_self i)).trans (le_max_left ..)
  have hi := mul_le_mul (show z-w+δ ≤ 2*δ by linarith) hk (hE i) (by positivity)
  unfold Rail.level
  linarith

variable [Finite ι] [Finite κ] [SceneAPI]

theorem Match.triangle (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (ht : C.Tells u (Pin.width p) a c)
    (D : ι → Rail μ) (E : κ → Rail μ)
    (hD : ∀ i, 0 ≤ (D i).slope) (hE : ∀ i, 0 ≤ (E i).slope)
    (hD' : ∃ i, 0 < (D i).slope) (hE' : ∃ i, 0 < (E i).slope)
    (hin : ∀ z w : ℝ, z+w < s+t → ∀ᶠ F in atTop,
      X F ≤
        (⨅ i, (D i).dial.lit u F p a ((D i).level z)) ⊔
        (⨅ i, (E i).dial.lit u F p a ((E i).level w))) :
    x ≤ (⨅ i, (C.eval (D i).dial).ge ((D i).level s)) ⊔
      (⨅ i, (C.eval (E i).dial).ge ((E i).level t)) := by
  obtain ⟨b,hb⟩ := batch_cap hu p a hD'
  obtain ⟨d,hd⟩ := batch_cap hu p a hE'
  let B := max s (b+1)
  let A := min s (s+t-d-2)
  have hB : s ≤ B := le_max_left ..
  have hA : A ≤ s := min_le_left ..
  have hab := hA.trans hB
  let R := Sum.elim D (fun i => (E i).returnAt (s+t))
  have hfan (ε : ℝ) (hε : 0 < ε) : ∀ᶠ F in atTop,
      X F ≤ ⨆ z ∈ Set.Icc A B, ⨅ i, (R i).dial.lit u F p a ((R i).level z - ε) := by
    obtain ⟨δ,hδ,hδ',herr⟩ := tilt_room hE hε
    refine march hab hδ (p := batch u p a D)
      (q := fun F z => batch u p a E F (s+t-z-δ)) (fun _ => batch_anti hD) ?_ ?_ ?_ ?_ ?_
    · exact fun F _ _ h => batch_anti hE (sub_le_sub (sub_le_sub_left h _) le_rfl)
    · intro F
      exact hd _ (by linarith [show A ≤ s+t-d-2 from min_le_right ..]) _
    · exact hb _ (by linarith [show b+1 ≤ B from le_max_right ..])
    · intro z _
      exact hin z _ (by linarith)
    · intro F z w hz h hw hstep
      refine le_iSup₂_of_le z ⟨hz,h.trans hw⟩ (le_iInf ?_)
      rintro (i|i)
      · exact inf_le_left.trans (iInf_le_of_le i (Dial.lit_anti (sub_le_self _ hε.le)))
      · simp only [R, Sum.elim_inr, Rail.return_dial, Rail.return_level]
        refine inf_le_right.trans (iInf_le_of_le i (Dial.lit_anti ?_))
        exact herr _ _ _ (by linarith)
  let l (j : Bool) := if j then s else A
  let r (j : Bool) := if j then B else s
  have cov (z : ℝ) (hz : z ∈ Set.Icc A B) : ∃ j, z ∈ Set.Icc (l j) (r j) :=
    (le_total s z).elim (fun h => ⟨true,h,hz.2⟩) (fun h => ⟨false,hz.1,h⟩)
  refine (hx.affine hu hc ht R hab l r cov hfan).trans (iSup_le ?_)
  rintro (_|_)
  · refine le_sup_of_le_right (le_iInf fun i => iInf_le_of_le (.inr i) ?_)
    simp only [R,l,r,Bool.false_eq_true, ↓reduceIte, Sum.elim_inr, Rail.return_dial,
      Rail.return_level]
    exact Score.ge_antitone _ (le_min (Rail.level_mono (hE i) (by linarith))
      (Rail.level_mono (hE i) (by linarith)))
  · refine le_sup_of_le_left (le_iInf fun i => iInf_le_of_le (.inl i) ?_)
    exact Score.ge_antitone _ (show (D i).level s ≤ min ((D i).level s) ((D i).level B)
      from le_min le_rfl (Rail.level_mono (hD i) hB))

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
