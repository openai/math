module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Cartridge.Shear
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge.Cover

/-!
# Affine fan transfer at matched cuts

SI affine principle variant. Apply dial ranks to a blend of rising
and falling rails; retrieve the abstract inclusion by splitting across
finitely many closed intervals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Edge Filter

def Rail.mirror {μ} (r : Rail μ) : Rail μ := ⟨r.dial, r.base, -r.slope⟩

lemma Rail.mirror_dial {μ} (r : Rail μ) : r.mirror.dial = r.dial := rfl
lemma Rail.mirror_level {μ} (r : Rail μ) (z : ℝ) : r.mirror.level (-z) = r.level z := by
  simp [Rail.mirror, Rail.level]

private lemma box_bounds {κ : Type*} [Finite κ] (A B : ℝ) (l r : κ → ℝ) :
    ∃ K : ℝ, 0 < K ∧ (∀ z ∈ Set.Icc A B, |z| ≤ K) ∧
      (∀ i, |l i| ≤ K) ∧ ∀ i, |r i| ≤ K := by
  obtain ⟨x,hx⟩ := ((Set.finite_range l).image abs).bddAbove
  obtain ⟨y,hy⟩ := ((Set.finite_range r).image abs).bddAbove
  let K := max 1 (max (max (-A) B) (max x y))
  obtain ⟨h₁,⟨ha,hb⟩,hx',hy'⟩ :
      1 ≤ K ∧ (-A ≤ K ∧ B ≤ K) ∧ x ≤ K ∧ y ≤ K := by
    simp only [← max_le_iff]; exact le_rfl
  exact ⟨K,zero_lt_one.trans_le h₁,
    fun _ hz => abs_le.mpr ⟨(neg_le.mp ha).trans hz.1,hz.2.trans hb⟩,
    fun i => (hx ⟨_,Set.mem_range_self i,rfl⟩).trans hx',
    fun i => (hy ⟨_,Set.mem_range_self i,rfl⟩).trans hy'⟩

namespace Cartridge

variable {μ L : Type} [Finite μ] [CompleteLattice L] [Ranked L] [CutOK L]
variable {C : Cartridge μ L} {u : Ultrafilter ℕ} {p : Pin} {a : μ → ℝ} {c : ℝ}
variable {x : L} {X : GField → Word μ u}
variable {ι κ : Type*} [Finite ι] [Finite κ]
variable [SceneAPI]

theorem Match.affine (hx : C.Match u p a c x X)
    (hu : (u : Filter ℕ) ≤ atTop) (hc : 0 ≤ c)
    (ht : C.Tells u (Pin.width p) a c)
    (R : ι → Rail μ)
    {A B : ℝ} (hab : A ≤ B)
    (l r : κ → ℝ)
    (cov : ∀ z ∈ Set.Icc A B, ∃ j, z ∈ Set.Icc (l j) (r j))
    (hin : ∀ ε : ℝ, 0 < ε → ∀ᶠ F in atTop,
      X F ≤ ⨆ z ∈ Set.Icc A B, ⨅ i, (R i).dial.lit u F p a ((R i).level z - ε)) :
    x ≤ ⨆ j, ⨅ i, (C.eval (R i).dial).ge (min ((R i).level (l j)) ((R i).level (r j))) := by
  cases isEmpty_or_nonempty ι
  · obtain ⟨j,_⟩ := cov A ⟨le_rfl,hab⟩
    exact le_iSup_of_le j (le_iInf (fun i => isEmptyElim i))
  let v j i := min ((R i).level (l j)) ((R i).level (r j))
  let f t := ⨆ j, ⨅ i, (C.eval (R i).dial).ge (t - -v j i)
  have hf : Closed f :=
    closed_iSup fun _ => closed_iInf fun _ => (closed_ge _).shift _
  suffices x ≤ f 0 by simpa [f,v]
  refine hf.extend fun ε hε => ?_
  obtain ⟨K,hK,hK',hl,hr⟩ := box_bounds A B l r
  obtain ⟨d,d_top,d_raw,d_eval⟩ := rising C u p a R hK hε B
  obtain ⟨e,e_top,e_raw,e_eval⟩ := rising C u p a (fun i => (R i).mirror) hK hε (-A)
  have hx' : x ≤ (C.eval (d.plus e)).ge 0 := by
    refine hx.le_of (match_level hu) hu hc ht ?_
    filter_upwards [hin (ε/4) (by positivity)] with F h
    refine h.trans (iSup₂_le fun z hz => ?_)
    have hR := e_raw F (-z) (by rw [abs_neg]; exact hK' z hz) (neg_le_neg hz.1)
    simp only [Rail.mirror_level, Rail.mirror_dial] at hR
    rw [Dial.lit_plus]
    refine le_trans (le_inf ?_ ?_) (le_blend _ _ (show 0 ≤ z + -z by simp))
    · refine le_trans (le_inf ?_ le_rfl) (d_raw F z (hK' z hz) hz.2)
      exact iInf_le_of_le (Classical.ofNonempty : ι) Dial.lit_le
    · refine le_trans (le_inf ?_ le_rfl) hR
      exact iInf_le_of_le (Classical.ofNonempty : ι) Dial.lit_le
  rw [eval] at hx'
  refine (hx'.trans (blend_cover (closed_ge (C.eval d)) (closed_ge (C.eval e))
    hab d_top e_top l r cov)).trans (iSup_mono fun j => le_iInf fun i => ?_)
  rcases le_total 0 (R i).slope with h|h
  · refine inf_le_left.trans ((d_eval _ (hl j) i h).trans ((C.eval _).ge_antitone ?_))
    linarith [show v j i ≤ _ from min_le_left ..]
  · have hej := e_eval (-r j) (by rw [abs_neg]; exact hr j) i (neg_nonneg.mpr h)
    rw [Rail.mirror_level, Rail.mirror_dial] at hej
    refine inf_le_right.trans (hej.trans ((C.eval _).ge_antitone ?_))
    linarith [show v j i ≤ _ from min_le_right ..]

end Cartridge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
