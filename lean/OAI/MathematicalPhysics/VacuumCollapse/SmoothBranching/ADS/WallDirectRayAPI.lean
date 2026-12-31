module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre

/-!
# Splicing rays and sheets

API for the concatenation assertions used as we progress through
ADd3, ADe, ADl1–3. We only need concatenate sheets at finite order
(the overlap reparametrization will be cut off near the seam, requiring
that many derivatives through a neighborhood).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix

namespace Ray
open Extensions

section Basic

variable {M : Mfd 4} {W : Wall M} {K L : Set M}
  {e e' : V 3 → M} {B B' : Set (V 3)}
  {F a b a' b' : cyl → M} {d c δ : sph 2 → ℝ}
  {k j : ℕ∞ω} {f : sph 2 → sph 2} {t : ℝ} {β : cyl → cyl}
  {p q : Tangent M} {x : cyl} {z : Stamp} {X : Set Stamp} {A A' : Set cyl}

/-! ## Germ congruence -/

lemma Space.congr (h : Space W a x) (ha : a' =ᶠ[𝓝 x] a) : Space W a' x := by
  refine ⟨h.cd.congr_of_eventuallyEq ha, ?_, ha.eq_of_nhds.symm ▸ h.phys⟩
  unfold Lor.first Mfd.pullback
  rw [jac_congr ha, ha.eq_of_nhds]
  exact h.posDef

lemma Latch.congr (h : Latch W a z p) (ha : a' =ᶠ[𝓝 z.1] a) : Latch W a' z p := by
  refine ⟨h.space.congr ha, h.base.trans ha.eq_of_nhds.symm, ?_⟩
  rw [jac_congr ha]
  exact h.momentum

lemma Feed.congr (h : Feed W K e B a X) (he : EqOn e' e B)
    (ha : ∀ z ∈ X, a' =ᶠ[𝓝 z.1] a) :
    Feed W K e' B a' X := by
  constructor
  · exact fun x hx => (he hx).symm ▸ h.1 hx
  · rw [he.image_eq]
    intro p hp hl
    obtain ⟨q, l, z, hz, hq⟩ := h.2 p hp hl
    exact ⟨q, l, z, hz, hq.congr (ha z hz)⟩

lemma Cut.congr (h : Cut W F t f a d) (ha : ∀ y, a' =ᶠ[𝓝 (d y, y)] a) :
    Cut W F t f a' d where
  cd := h.cd
  space y := (h.space y).congr (ha y)
  eqn y := (h.eqn y).trans (ha _).eq_of_nhds.symm
  sign y := by
    unfold dot
    rw [jac_congr (f := a') (ha (f y))]
    exact h.sign y

lemma Sail.congr (h : Sail W K k a d b c) (ha : ∀ y, a' =ᶠ[𝓝 (d y, y)] a)
    (hb : ∀ y, b' =ᶠ[𝓝 (c y, y)] b) : Sail W K k a' d b' c := by
  obtain ⟨F, h, h₀, f, hf, hs, h₁⟩ := h
  exact ⟨F, h, h₀.congr ha, f, hf, hs, h₁.congr hb⟩

lemma Land.congr (h : Land W K k a d β δ) (ha : ∀ y, a' =ᶠ[𝓝 (d y, y)] a) :
    Land W K k a' d β δ := by
  obtain ⟨F, h, h₀, h₁⟩ := h
  exact ⟨F, h, h₀.congr ha, h₁⟩

lemma Lit.of_image_subset (h : Lit W K e B A) (he : e' '' B' ⊆ e '' B) :
    Lit W K e' B' A :=
  ⟨mapsTo_iff_image_subset.mpr (he.trans h.1.image_subset),
    fun p hp => h.2 p (he hp)⟩

lemma Link.end_mem (h : Link W K p q) : q.base ∈ K := by
  obtain ⟨_, T, hT, γ, _, m, _, _, e, _⟩ := h
  exact e ▸ m T ⟨hT.le, le_rfl⟩

/-! ## Monotonicity -/

lemma Feed.mono_left (h : Feed W K e B a X) (hB : B' ⊆ B) :
    Feed W K e B' a X :=
  ⟨h.1.mono_left hB, fun p hp => h.2 p (image_mono hB hp)⟩

lemma Feed.mono_right (h : Feed W K e B a X) {Y : Set Stamp} (hX : X ⊆ Y) :
    Feed W K e B a Y := by
  refine ⟨h.1, fun p hp hl => ?_⟩
  obtain ⟨q, l, z, hz, hq⟩ := h.2 p hp hl
  exact ⟨q, l, z, hX hz, hq⟩

lemma Link.mono (h : Link W K p q) (hK : K ⊆ L) : Link W L p q := by
  obtain ⟨hl, T, hT, γ, g, m, e⟩ := h
  exact ⟨hl, T, hT, γ, g, fun t ht => hK (m t ht), e⟩

lemma Lit.mono (h : Lit W K e B A) (hK : K ⊆ L) : Lit W L e B A := by
  refine ⟨h.1.mono_right hK, fun p hp hl => ?_⟩
  obtain ⟨q, l, e⟩ := h.2 p hp hl
  exact ⟨q, l.mono hK, e⟩

lemma Sheet.of_le (h : Sheet W K k F) (hj : j ≤ k) : Sheet W K j F :=
  { h with cd := fun x hx => (h.cd x hx).of_le hj }

lemma Sail.of_le (h : Sail W K k a d b c) (hj : j ≤ k) :
    Sail W K j a d b c := by
  obtain ⟨F, h, h₀, f, hf, hs, h₁⟩ := h
  exact ⟨F, h.of_le hj, h₀, f, hf.of_le hj, hs, h₁⟩

lemma Land.of_le (h : Land W K k a d β δ) (hj : j ≤ k) :
    Land W K j a d β δ := by
  obtain ⟨F, h, h₀, h₁⟩ := h
  exact ⟨F, h.of_le hj, h₀, h₁⟩

/-! ## Changing marking -/

lemma Lit.remark (h : Lit W K e B A) (hm : MapsTo β A A') :
    Lit (W.remark β) K e B A' := by
  refine ⟨h.1, fun p hp hl => ?_⟩
  obtain ⟨q, l, hq, hs, ha⟩ := h.2 p hp hl
  exact ⟨q, l, hq, hs, hm ha⟩

lemma Land.remark (h : Land W K k a d β δ) :
    Land (W.remark β) K k a d id δ := by
  obtain ⟨F, h, h₀, h₁⟩ := h
  refine ⟨F, ⟨h.maps, h.phys, h.cd, h.immersion, h.ruled, h.germ⟩,
    ⟨h₀.cd, ?_, h₀.eqn, h₀.sign⟩, ⟨h₁.face, h₁.sign, h₁.cut⟩⟩
  intro x
  exact ⟨(h₀.space x).cd, (h₀.space x).posDef, (h₀.space x).phys⟩

end Basic

/-! ## Transport and concatenation -/

/-- Transport through copies of pieces. Concatenation of markers matched on a cut. -/
class API : Prop where
  restrict {M : Mfd 4} {W : Wall M} {K L k p q} :
    Link W K p q → W.Around k K →
    (∀ x ∈ K, W.h.Causal K x q.base → x ∈ L) → Link W L p q
  of_sheet {M : Mfd 4} {W : Wall M} {K k}
      (hK : W.Around k K) (F : cyl → M) (x : sph 2)
      (maps : ∀ t ∈ Icc 0 1, F (t, x) ∈ K)
      (phys : ∀ t ∈ Ico 0 1, 0 < W.Ω (F (t, x)))
      (cd : ∀ t ∈ Icc 0 1, CdAt cyl M 2 F (t, x))
      (inj : ∀ t ∈ Icc 0 1, Function.Injective (fun v => jac cyl M F (t, x) *ᵥ v))
      (null : ∀ t ∈ Icc 0 1, ∀ v, bil (W.h.mat (F (t, x))) (dot F (t, x))
        (jac cyl M F (t, x) *ᵥ v) = 0)
      (germ : ∀ t ∈ Ioo 0 1, ∀ᶠ y in 𝓝 (t, x), ∀ v,
        bil (W.h.mat (F y)) (dot F y) (jac cyl M F y *ᵥ v) = 0)
      (future : W.h.causal (F (0, x)) (dot F (0, x))) :
    Link W K ⟨F (0, x), dot F (0, x)⟩ ⟨F (1, x), dot F (1, x)⟩

  copy_feed {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {e B a X} :
    Feed W K e B a X → W.Copy W' k K i → MapsTo i K L →
    Feed W' L (i ∘ e) B (i ∘ a) X
  copy_across {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {a X b Y} :
    Across W K a X b Y → W.Copy W' k K i → MapsTo i K L →
    Across W' L (i ∘ a) X (i ∘ b) Y
  copy_shine {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {a X A} :
    Shine W K a X A → W.Copy W' k K i → MapsTo i K L →
    Shine W' L (i ∘ a) X A
  copy_lit {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {e B A} :
    Lit W K e B A → W.Copy W' k K i → MapsTo i K L →
    Lit W' L (i ∘ e) B A
  copy_sail {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {a d b d'} :
    Sail W K k a d b d' → W.Copy W' k K i → MapsTo i K L →
    Sail W' L k (i ∘ a) d (i ∘ b) d'
  copy_land {M N : Mfd 4} {W : Wall M} {W' : Wall N} {K L k} {i : M → N} {a d β δ} :
    Land W K k a d β δ → W.Copy W' k K i → MapsTo i K L →
    Land W' L k (i ∘ a) d β δ

  feed_across {M : Mfd 4} {W : Wall M} {K k e B a X b Y} :
    Feed W K e B a X → Across W K a X b Y → W.Around k K → Feed W K e B b Y
  feed_shine {M : Mfd 4} {W : Wall M} {K k e B a X A} :
    Feed W K e B a X → Shine W K a X A → W.Around k K → Lit W K e B A
  sail_sail {M : Mfd 4} {W : Wall M} {K k a d b d' c d''} :
    Sail W K k a d b d' → Sail W K k b d' c d'' → W.Around k K → k ≠ ∞ →
    Sail W K k a d c d''
  sail_land {M : Mfd 4} {W : Wall M} {K k a d b d' β δ} :
    Sail W K k a d b d' → Land W K k b d' β δ → W.Around k K → k ≠ ∞ →
    Land W K k a d β δ

alias Link.restrict := API.restrict
alias Link.of_sheet := API.of_sheet
alias Feed.copy := API.copy_feed
alias Across.copy := API.copy_across
alias Shine.copy := API.copy_shine
alias Lit.copy := API.copy_lit
alias Sail.copy := API.copy_sail
alias Land.copy := API.copy_land
alias Feed.across := API.feed_across
alias Feed.shine := API.feed_shine
alias Sail.trans := API.sail_sail
alias Sail.land := API.sail_land

lemma continuous_seam (s μ : ℝ) : Continuous (seam s μ) :=
  continuous_const.tx ((continuous_const.sub (continuous_const.mul continuous_fst)).smul
    (continuous_subtype_val.comp continuous_snd))

end Ray

/-! ## Concatenating across a splice -/

namespace Piece.Paste

open Ray

variable {P Q R : Piece} {k : ℕ∞ω} {D : Port}
  {f : V 4 → P.M} {g : V 4 → Q.M} {i : P.M → R.M} {j : Q.M → R.M}
  (h : P.Paste Q R k D f g i j)
  {s μ : ℝ}

include h

private lemma maps_left : MapsTo i P.K R.K :=
  fun _ hx => h.core.symm ▸ Or.inl (mem_image_of_mem i hx)

private lemma maps_right : MapsTo j Q.K R.K :=
  fun _ hx => h.core.symm ▸ Or.inr (mem_image_of_mem j hx)

private lemma seam_germ {x : cyl} (hx : seam s μ x ∈ D.S) :
    j ∘ g ∘ seam s μ =ᶠ[𝓝 x] i ∘ f ∘ seam s μ :=
  (h.germ _ hx).symm.comp_tendsto (continuous_seam s μ).continuousAt

variable [Ray.API]
  {e : V 3 → P.M} {B : Set (V 3)} {X Y : Set Stamp} {A : Set cyl}
  {a : cyl → P.M} {b : cyl → Q.M} {d d' d'' δ : sph 2 → ℝ} {β : cyl → cyl}

private lemma feed_right (h₁ : Feed P.W P.K e B (f ∘ seam s μ) X)
    (hm : OnSeam s μ X D.S) :
    Feed R.W R.K (i ∘ e) B (j ∘ g ∘ seam s μ) X :=
  (h₁.copy h.left h.maps_left).congr (fun _ _ => rfl) fun z hz => h.seam_germ (hm z hz)

/-- Propagate rays through the next leg of the splice. -/
lemma feed (h₁ : Feed P.W P.K e B (f ∘ seam s μ) X)
    (h₂ : Across Q.W Q.K (g ∘ seam s μ) X b Y)
    (hm : OnSeam s μ X D.S) :
    Feed R.W R.K (i ∘ e) B (j ∘ b) Y :=
  (h.feed_right h₁ hm).across (h₂.copy h.right h.maps_right) h.ok.around

/-- Propagate rays from the launch disk all the way to the wall. -/
lemma lit (h₁ : Feed P.W P.K e B (f ∘ seam s μ) X)
    (h₂ : Shine Q.W Q.K (g ∘ seam s μ) X A)
    (hm : OnSeam s μ X D.S) :
    Lit R.W R.K (i ∘ e) B A :=
  (h.feed_right h₁ hm).shine (h₂.copy h.right h.maps_right) h.ok.around

private lemma sail_right (h₁ : Sail P.W P.K k a d (f ∘ seam s μ) d')
    (hm : OnCut s μ d' D.S) :
    Sail R.W R.K k (i ∘ a) d (j ∘ g ∘ seam s μ) d' :=
  (h₁.copy h.left h.maps_left).congr (fun _ => .rfl) fun x => h.seam_germ (hm x)

/-- Splice to propagate the null sheet. -/
lemma sail (h₁ : Sail P.W P.K k a d (f ∘ seam s μ) d')
    (h₂ : Sail Q.W Q.K k (g ∘ seam s μ) d' b d'')
    (hm : OnCut s μ d' D.S) (hk : k ≠ ∞) :
    Sail R.W R.K k (i ∘ a) d (j ∘ b) d'' :=
  (h.sail_right h₁ hm).trans (h₂.copy h.right h.maps_right) h.ok.around hk

/-- Splice to get the full null sheet, from the section to the wall cut. -/
lemma land (h₁ : Sail P.W P.K k a d (f ∘ seam s μ) d')
    (h₂ : Land Q.W Q.K k (g ∘ seam s μ) d' β δ)
    (hm : OnCut s μ d' D.S) (hk : k ≠ ∞) :
    Land R.W R.K k (i ∘ a) d β δ :=
  (h.sail_right h₁ hm).land (h₂.copy h.right h.maps_right) h.ok.around hk

end Piece.Paste

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
