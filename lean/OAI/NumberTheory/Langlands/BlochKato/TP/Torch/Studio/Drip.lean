module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Puff
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.LitLaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Gap

/-!
# Site reading has no rank jumps

Multiply by a low-budget puff to shift a finite jet threshold. The resulting book sits in
a slightly enlarged deck; intersecting it back costs only the volume difference. The case
of infinity follows directly from box volume.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open Filter Topology Edge MPoly MvPolynomial

variable {μ : Type} [Finite μ]

lemma breadth_cont : Continuous (breadth (μ := μ) 0) := by
  let := Fintype.ofFinite μ
  unfold breadth
  simp_rw [finprod_eq_prod_of_fintype]
  fun_prop

lemma smooth (g L : ℝ → ℝ) (hl : Continuous L) (l0 : L 0 = 0)
    (h : ∀ {ε r s : ℝ}, 0 < ε → s ≤ ε+r → g r - g s ≤ L ε) :
    Continuous g := by
  refine continuous_iff_continuousAt.mpr fun s => Metric.continuousAt_iff.mpr fun d hd => ?_
  obtain ⟨ε,hε,h'⟩ : ∃ ε, 0 < ε ∧ L ε < d :=
    ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
      (hl.continuousWithinAt.eventually (gt_mem_nhds (l0.trans_lt hd)))).exists
  refine ⟨ε,hε, fun {r} hr => ?_⟩
  rw [Real.dist_eq, abs_lt] at hr ⊢
  constructor <;> linarith [h hε (show s ≤ ε+r by linarith), h hε (show r ≤ ε+s by linarith)]

variable [BookAPI] {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
variable {F : GField} {p : Pin} {a : μ → ℝ} {i : μ}
include hu

lemma cont_jet (hp : p.Through F) {x} (hx : x ∈ F.subfield) :
    Continuous (fun t => rate F (deck u F p a ⊓ jet u i x t)) := by
  let f : Poly μ := X i - C x
  have hf : f ≠ 0 := linear_ne i x
  have hF : overAt F f := overAt_linear i hx
  obtain ⟨q,hq,hc⟩ := coal_exists hF
  let X := deck u F p a
  refine smooth _ (fun ε =>
    breadth 0 ((2*ε) • trimSize f + a) * max (2*ε * Pin.width q + Pin.width p) 0 -
      rate F X) ?_ ?_ ?_
  · exact .sub (.mul (breadth_cont.comp (by fun_prop)) (by fun_prop)) continuous_const
  · dsimp only [X]; rw [rate_deck hu hp]; simp
  intro ε r s he hs
  let τ := puff u f ε
  let Y := deck u F ((2*ε) • q + p) ((2*ε) • trimSize f + a)
  have h2 : 0 ≤ 2*ε := by positivity
  have inc : X ≤ Y := book_mono
    (le_add_of_nonneg_left (smul_nonneg h2 hc.1)) le_rfl
    (le_add_of_nonneg_left (smul_nonneg h2 (fun i => (trim_pos f i).le)))
  have hx' : Legal X := legal_deck hu
  have hy : Legal Y := legal_deck hu
  let J t := X ⊓ jet u i x t
  let Z := times τ (J r)
  have hj (t) : Legal (J t) := ⟨hx'.tame.inf tame_jet, hx'.fits.mono inf_le_left⟩
  have hz : Legal Z := (hj r).times hu _
  have hτ : τ ≠ 0 := puff_ne hf
  have zy : Z ≤ Y := by
    rintro _ ⟨z,⟨hz,_⟩,rfl⟩
    have hm := book_mul (puff_deck hu hf hF hc he) hz
    rw [add_zero] at hm
    exact hm
  have zx : Z ⊓ X ≤ J s := by
    rintro _ ⟨⟨z,⟨_,hz⟩,rfl⟩,hx⟩
    exact ⟨hx, puff_jet hs hz⟩
  calc
    rate F (J r) - rate F (J s) ≤ gapW F Z X :=
      sub_le_sub (rate_times hu F hτ (hj r)).ge (rate_mono F (hj s).fits zx)
    _ ≤ gapW F Y X := gapW_mono hu F hz hy hx' zy
    _ = _ := by
      rw [gapW, inf_eq_right.mpr inc]
      dsimp only [Y]
      rw [rate_deck hu ((hq.smul _).add hp), map_add, map_smul, smul_eq_mul]

lemma cont_sprig (hp : p.Through F) {x} (hx : (Dial.site i x).Over F) :
    Continuous (fun t => rate F (deck u F p a ⊓ sprig u a i x t)) := by
  cases x with
  | some x => exact cont_jet hu hp (hx x rfl)
  | none =>
    have he (t) :
        deck u F p a ⊓ sprig u a i none t = deck u F p (a ⊓ shorten a i t) := by
      rw [sprig, deck, book, inf_assoc, rect_inf, sup_idem]
      rfl
    simp_rw [he, rate_deck hu hp]
    refine .mul (breadth_cont.comp (continuous_pi fun j => ?_)) continuous_const
    change Continuous (fun t => min (a j) (shorten a i t j))
    rcases eq_or_ne j i with rfl|hne
    · simp_rw [shorten_here]; fun_prop
    · simp_rw [shorten_other hne]; exact continuous_const

lemma cont_site (hp : p.Through F) {x} (hx : (Dial.site i x).Over F) :
    Continuous (fun t => rate F ((Dial.site i x).lit u F p a t)) := by
  let X := deck u F p a
  let J := sprig u a i x
  have hc : Continuous (fun t => rate F (X ⊓ J t)) := cont_sprig hu hp hx
  suffices h : ∀ t, rate F ((Dial.site i x).lit u F p a t) = rate F (X ⊓ J t) by
    simp_rw [h]
    exact hc
  intro t
  apply le_antisymm

  · refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Iio t)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact rate_mono F ((legal_deck hu).fits.mono inf_le_left)
      (inf_le_inf le_rfl (close_le J hs))
  · exact rate_mono F (Dial.legal_lit hu).fits (inf_le_inf le_rfl
      (le_close_iff.mpr fun _ h => sprig_anti h.le))

lemma cont_pile_site (w : ℝ) (a : μ → ℝ) (i : μ) (x : Option (AlgClosure ℚ)) :
    Continuous ((Dial.site i x).pile u w a) :=
  cont_site hu (sky_through _ _) (Dial.site i x).eventually_over.exists.choose_spec

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
