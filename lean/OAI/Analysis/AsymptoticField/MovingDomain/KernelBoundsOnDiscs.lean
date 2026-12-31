module

public import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
public import OAI.Analysis.AsymptoticField.CompactKernelFamilies
public import OAI.Analysis.AsymptoticField.BoundsOnDiscs
import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
import OAI.Analysis.AsymptoticField.ChartIntegration


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] [ColFD E]

namespace CargoOp

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [ModelVectorSpace F F₀] [ColFD F]
variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}

-- Weighted collection. Gain two kinds of localization along the slit:
-- only need the estimates off center, and support need only be bounded
-- over each compact Chebyshev interval.
theorem fare_integral {f : 𝓡 × AsymptoticVector3 → E} (hf : Lading slit (slit ×ˢ univ) f)
    {A : ℝ} (ha : 0 ≤ A) (z : AsymptoticVector3)
    (hp : ∀ y, 0 < ‖z - y‖ → Fare (fun t => f (t, y)) (A / ‖z - y‖ ^ 3)) :
    Fare (fun t => spaceIntegral (freeze f t)) A := by
  refine fare_iff.mpr ⟨ha, hf.reg_integral.ni, fun a r h k hk => ?_⟩
  have hn := hf.reg.ni.swapPair.mono (prod_mono .rfl h.sub)
  have hb := hf.uniform kSet_Icc h.sub
  unfold freeze
  rw [h.cheb_spaceIntegral (f := fun y t => f (t, y)) hn hb]
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  obtain ⟨R, g⟩ := hb
  refine norm_spaceIntegral_le_of_center ⟨h.ni_cheb hn k, R, fun y hy =>
    h.cheb_zero (fun t ht => g t ht y hy) k⟩ z (fun y => ?_)
  rw [norm_sub_rev]
  rcases (norm_nonneg (z - y)).eq_or_lt with hz | hy
  · simpa [← hz] using mul_nonneg ha (norm_nonneg _)
  rw [← le_div_iff₀' (pow_pos hy _), mul_div_right_comm]
  exact (hp y hy).cheb h hk

-- Same estimate on labels by a stationary change of variables.
theorem fare_integral_labels {Ω Y} {f : 𝓡 × AsymptoticVector3 → E}
    (hy : Travel (slit ×ˢ Ω) Y) (hf : Lading slit (slit ×ˢ Ω) f)
    (hd : ∀ y ∈ Ω, 1 ≤ ‖(frame Y (0, y)).det‖)
    {A : ℝ} (ha : 0 ≤ A) (z : AsymptoticVector3)
    (hp : ∀ y ∈ Ω, 0 < ‖z - Y (0, y)‖ →
      Fare (fun t => f (t, y)) (A / ‖z - Y (0, y)‖ ^ 3)) :
    Fare (fun t => spaceIntegral ((fibre (slit ×ˢ Ω) t).indicator (freeze f t))) A := by
  let Z := fun p : 𝓡 × AsymptoticVector3 => Y (0, p.2)
  have hg : Travel (slit ×ˢ Ω) Z :=
    hy.baseOn (f := fun _ => 0) hy.op (by unfold feed; fun_prop)
      (fun _ hx => ⟨zero_mem_slit, hx.2⟩)
  obtain ⟨_, hk, hi⟩ := hf.compact
  refine (fare_integral (hf.denPush hg) ha z ?_).congr <| fun t _ =>
    ((hg.slice t).spaceIntegral_denPush (hk.slice t) (hf.reg.freeze t).ni (hi.slice t)).symm
  intro x hx
  by_cases hm : x ∈ freeze Y 0 '' Ω
  · obtain ⟨y, hym, rfl⟩ := hm
    have hle : ‖|(frame Y (0, y)).det|⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_abs_eq_norm]
      exact inv_le_one_of_one_le₀ (hd y hym)
    have l := ((LineExtensionBound.const _ _).mono hle).smul (hp y hym hx)
    rw [one_mul] at l
    exact l.congr (fun t ht => hg.denPush_apply (p := (t, y)) ⟨ht, hym⟩)
  · refine ((LineExtensionBound.zero _).mono (by positivity)).congr (fun _ _ => denPush2_off ?_)
    rintro ⟨p, hp, e⟩
    exact hm ⟨p.2, hp.2, congrArg Prod.snd e⟩

open Filter Topology in
omit [ColFD E] in
/-- Estimate along a single slit. Need keel and size controls
only for target-source separations, for actual contributors. -/
public theorem fare_emit (hT : CargoOp m T) {Ω Y f x A G}
    (hy : Travel (slit ×ˢ Ω) Y)
    (hf : Lading slit (slit ×ˢ Ω) f)
    (hx : RegularOn x slit)
    (hd : ∀ y ∈ Ω, 1 ≤ ‖(frame Y (0, y)).det‖)
    (ha : 0 ≤ A) (hg : 0 ≤ G)
    (hp : ∀ y ∈ Ω, Fare (fun t => f (t, y)) A)
    (hk : ∀ y ∈ Ω, (∃ t ∈ slit, f (t, y) ≠ 0) →
      Keel (fun t => x t - Y (t, y)) ∧ ‖x 0 - Y (0, y)‖ ^ m ≤ G) :
    Fare (fun t => emitOp T (slit ×ˢ Ω) Y f (t, x t)) (A * G) := by
  obtain ⟨K, h⟩ := hT
  have hn := ((COp.reg_emitOp h.op hy hf).comp (RegularOn.id.prod hx)
    (fun _ ht => ⟨ht, trivial⟩)).ni
  suffices raw : ∀ d, 0 < d → Fare
      (fun t => emitRaw K d (slit ×ˢ Ω) Y f (t, x t)) (A * G) by
    refine fare_iff.mpr ⟨mul_nonneg ha hg, hn, fun a r he k hi => ?_⟩
    have l := ((h.tends_emitRaw hy hf kSet_Icc he.sub).comp (fun t => (t, x t))).mono
      (fun _ ht => ⟨ht, trivial⟩)
    apply le_of_tendsto (x := 𝓝[>] (0 : 𝓡)) (he.cheb_limit hn (mem_of_superset self_mem_nhdsWithin
      (fun _ hd => (raw _ hd).ni)) l k).norm
    exact mem_of_superset self_mem_nhdsWithin (fun _ hd => (raw _ hd).cheb he hi)
  intro d hd'
  let g := fun p : 𝓡 × AsymptoticVector3 => K d (x p.1 - Y p) (f p)
  have hz (p) (hp : f p = 0) : g p = 0 := by
    unfold g; rw [hp]; exact (h.linear hd' _).map_zero
  have w : Lading slit (slit ×ˢ Ω) g := by
    have hx' : RegularOn (fun p => x p.1) (slit ×ˢ Ω) :=
      hx.comp RegularOn.id.fst (fun _ hp => hp.1)
    exact h.kernel_lading hd' hf (hx'.sub hy.reg)
  refine fare_integral_labels hy w hd (mul_nonneg ha hg) (x 0) ?_
  intro y hy' hyx
  by_cases b : ∃ t ∈ slit, f (t, y) ≠ 0
  · obtain ⟨hr, hb⟩ := hk y hy' b
    exact (h.fare hd' hr (hp y hy') hyx (le_max_left ..)).mono <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (by positivity)
  · push Not at b
    exact ((LineExtensionBound.zero _).mono (by positivity)).congr (fun t ht => hz _ (b t ht))

end CargoOp

/-! ## Valuation discs -/

public section

section

theorem Keel.of_bdisc {p : 𝓡 → AsymptoticVector3} (h : BDisc p ‖p 0‖) {r : 𝓡} (hr : ‖r‖ < 1) :
    Keel (fun t => p (r * t)) :=
  (Keel.const (p 0)).perturb_rel (BDisc.fare_sub h hr) hr

end

/-! ## Parameterized versions -/

omit [Scale] in
theorem feed_domain {α β γ : Type} {V : Set α} {Ω : Set β} {D : Set (γ × β)}
    {a : α → γ} (h : ∀ t ∈ V, fibre D (a t) = Ω) :
    V ×ˢ univ ∩ feed a ⁻¹' D = V ×ˢ Ω := by
  ext ⟨t, y⟩
  change (_ ∧ y ∈ fibre D (a t)) ↔ (t ∈ V ∧ y ∈ Ω)
  by_cases ht : t ∈ V
  · simp [ht, h t ht]
  · simp [ht]

namespace CargoOp

variable {F : Type} {F₀ : ℕ → Type} [Model F F₀] [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  [ModelVectorSpace F F₀] [ColFD F]
variable {P : Type} {P₀ : ℕ → Type} [Model P P₀] [NormedAddCommGroup P] [NormedSpace 𝓡 P]
  [ModelVectorSpace P P₀]

variable {m : ℕ} {T : (AsymptoticVector3 → E) → AsymptoticVector3 → F}
variable {U : Set P} {D : Set (P × AsymptoticVector3)}
  {Y : P × AsymptoticVector3 → AsymptoticVector3} {f : P × AsymptoticVector3 → E}
  {x : 𝓡 → AsymptoticVector3} {a : 𝓡 → P} {Ω : Set AsymptoticVector3} {A G : ℝ}

omit [ColFD E] in
theorem fare_emit_line (hT : CargoOp m T) (hy : Travel D Y) (hf : Lading U D f)
    (ha : RegularOn a slit) (hm : MapsTo a slit U)
    (hΩ : ∀ t ∈ slit, fibre D (a t) = Ω)
    (hx : RegularOn x slit) (hd : ∀ y ∈ Ω, 1 ≤ ‖(frame Y (a 0, y)).det‖)
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hp : ∀ y ∈ Ω, Fare (fun t => f (a t, y)) A)
    (hk : ∀ y ∈ Ω, (∃ t ∈ slit, f (a t, y) ≠ 0) →
      Keel (fun t => x t - Y (a t, y)) ∧ ‖x 0 - Y (a 0, y)‖ ^ m ≤ G) :
    Fare (fun t => emitOp T D Y f (a t, x t)) (A * G) := by
  have e := feed_domain hΩ
  have y := hy.base openRep_slit ha
  have w := hf.base openRep_slit ha hm
  rw [e] at y w
  have g := hT.fare_emit y w hx hd hA hG hp hk
  rw [← e] at g
  exact g.congr (fun t ht => (emitOp_base T Y f a (q := (t, x t)) ht).symm)

theorem bdisc_emit_line (hT : CargoOp m T) (hy : Travel D Y) (hf : Lading U D f)
    (ha : RegularOn a {t | ‖t‖ < 1}) (hm : MapsTo a {t | ‖t‖ < 1} U)
    (hΩ : ∀ t, ‖t‖ < 1 → fibre D (a t) = Ω)
    (hx : RegularOn x {t | ‖t‖ < 1}) (hd : ∀ y ∈ Ω, 1 ≤ ‖(frame Y (a 0, y)).det‖)
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hp : ∀ y ∈ Ω, BDisc (fun t => f (a t, y)) A)
    (hk : ∀ y ∈ Ω, (∃ t, ‖t‖ < 1 ∧ f (a t, y) ≠ 0) →
      BDisc (fun t => x t - Y (a t, y)) ‖x 0 - Y (a 0, y)‖ ∧ ‖x 0 - Y (a 0, y)‖ ^ m ≤ G) :
    BDisc (fun t => emitOp T D Y f (a t, x t)) (A * G) := by
  rw [bdisc_iff_fare]
  intro r hr
  have l : RegularOn (r * ·) slit := by fun_prop
  have s : MapsTo (r * ·) slit {t | ‖t‖ < 1} :=
    fun _ ht => BDisc.norm_rescale hr (norm_le_of_slit ht)
  refine hT.fare_emit_line hy hf (ha.comp l s) (hm.comp s) (fun t ht => hΩ _ (s ht))
    (hx.comp l s) (by simpa) hA hG (fun y yy => BDisc.fare (hp y yy) hr) ?_
  rintro y yy ⟨t, tt, ne⟩
  obtain ⟨k, g⟩ := hk y yy ⟨_, s tt, ne⟩
  exact ⟨Keel.of_bdisc k hr, by simpa⟩

theorem bdisc_emit (hT : CargoOp m T) {Y f}
    (hy : Travel ({t : 𝓡 | ‖t‖ < 1} ×ˢ Ω) Y)
    (hf : Lading {t | ‖t‖ < 1} ({t : 𝓡 | ‖t‖ < 1} ×ˢ Ω) f)
    (hx : RegularOn x {t | ‖t‖ < 1}) (hd : ∀ y ∈ Ω, 1 ≤ ‖(frame Y (0, y)).det‖)
    (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hp : ∀ y ∈ Ω, BDisc (fun t => f (t, y)) A)
    (hk : ∀ y ∈ Ω, (∃ t, ‖t‖ < 1 ∧ f (t, y) ≠ 0) →
      BDisc (fun t => x t - Y (t, y)) ‖x 0 - Y (0, y)‖ ∧ ‖x 0 - Y (0, y)‖ ^ m ≤ G) :
    BDisc (fun t => emitOp T ({t | ‖t‖ < 1} ×ˢ Ω) Y f (t, x t)) (A * G) :=
  hT.bdisc_emit_line hy hf .id (fun _ => id)
    (fun _ ht => fibre_prod_of_mem ht _) hx hd hA hG hp hk

end CargoOp

end
end AsymptoticField.MovingDomain

end

end OAI.Analysis
