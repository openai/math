module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionTranslation
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# A criterion for scalar operators from translation
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Groups

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

variable {Γ : Subgroup (GL k ℂ)} {A B D K : Submodule ℂ (k → ℂ)}

section

variable {p : Matrix n k ℂ} {ρ : Γ →* GL n ℂ}
  (hs : Function.Surjective ⇑p.mulVecLin)
  (r : ∀ g, p * g.val.val = (ρ g).val * p)

include hs r

lemma SimpleSocle.absolute_quotient (L : SimpleSocle Γ p.mulVecLin.ker D) :
    SimpleSocle ρ.range ⊥ (D.map p.mulVecLin) where
  lt := by
    rw [← Submodule.comap_lt_comap_iff_of_surjective hs, Submodule.comap_bot,
      Submodule.comap_map_eq_self L.lt.le]
    exact L.lt
  base := fun _ _ => matStable_bot
  head := by
    rintro _ ⟨g,rfl⟩
    exact (L.head _ g.prop).map (r g)
  grabs := by
    intro S st h
    rw [← Submodule.comap_lt_comap_iff_of_surjective hs, Submodule.comap_bot] at h
    rw [Submodule.map_le_iff_le_comap]
    refine L.grabs (fun g hg => ?_) h
    exact (st _ ⟨⟨g,hg⟩,rfl⟩).comap (r ⟨g,hg⟩)
  width := by
    intro v
    obtain ⟨w,rfl⟩ := hs v
    have : (ℂ ∙ w).map p.mulVecLin = ℂ ∙ (p.mulVecLin w) := by
      rw [Submodule.map_span, Set.image_singleton]
    rw [sup_bot_eq, ← this, LinearMap.map_le_map_iff]
    exact L.width w

lemma Scales.quotient (sc : Scales Γ D) : Scales ρ.range (D.map p.mulVecLin) := by
  rintro _ ⟨g,rfl⟩
  obtain ⟨a,ha,d⟩ := sc _ g.prop
  refine ⟨a,ha,fun v => ?_⟩
  obtain ⟨w,rfl⟩ := hs v
  refine ⟨_,d w,?_⟩
  rw [map_sub, map_smul, mulVecLin_apply, msq_mulVec (r g)]
  rfl

omit hs in
lemma tested_quotient {T} (t : T ∈ tested Γ A B)
    {U : Matrix n n ℂ} (u : p * T = U * p) :
    U ∈ tested ρ.range (A.map p.mulVecLin) (B.map p.mulVecLin) := by
  rintro _ ⟨g,rfl⟩ v hv
  rw [msq_glSub_map (r g)] at hv ⊢
  obtain ⟨w,hw,rfl⟩ := hv
  exact ⟨_,mem_tested.mp t _ g.prop _ hw,msq_mulVec u w⟩

end

lemma SimpleSocle.detect (L : SimpleSocle Γ K D) (sc : Scales Γ D)
    (ab : A ≤ B) (kb : K ≤ B) (db : ¬ D ≤ B) (ad : ¬ A ≤ D)
    {T} (stable : MatStable T K) (t : T ∈ tested Γ A B) :
    ∃ c : ℂ, ∀ v ∈ A, T *ᵥ v - c • v ∈ K := by
  obtain ⟨p,_,hs,e⟩ :=
    (definedOver_complex (K : Set (k → ℂ))).exists_msurj_ker (Fintype.card_fin _).symm
  rw [← e] at L kb stable ⊢
  obtain ⟨ρ,r⟩ := exists_desc_gl Γ.subtype hs (fun g => L.base _ g.prop)
  obtain ⟨U,u⟩ := (matStable_ker_iff_exists hs).mp stable
  have tt := tested_quotient (ρ := ρ) r t u
  obtain ⟨c,hc⟩ := (L.absolute_quotient hs r).absolute (sc.quotient hs r) (Submodule.map_mono ab)
    (by rwa [LinearMap.map_le_map_iff, sup_eq_left.mpr kb])
    (by rwa [LinearMap.map_le_map_iff, sup_eq_left.mpr L.lt.le]) tt
  refine ⟨c,fun v hv => ?_⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, mulVecLin_apply, msq_mulVec u, sub_eq_zero]
  exact hc _ ⟨_,hv,rfl⟩

lemma SimpleSocle.scan (L : SimpleSocle Γ K D) (sc : Scales Γ D)
    (ab : A ≤ B) (kb : K ≤ B) (db : ¬ D ≤ B)
    {T} (stable : MatStable T K) (t : T ∈ tested Γ A B)
    {β : Matrix n k ℂ} (bd : D ≤ β.mulVecLin.ker)
    (epi : A.map β.mulVecLin = ⊤)
    {S : Matrix n n ℂ} (desc : β * T = S * β) :
    ∃ c : ℂ, S = c • (1 : Matrix n n ℂ) := by
  by_cases ad : A ≤ D
  · refine ⟨0, ext_of_mulVec_single fun i => ?_⟩
    have : ∀ v : n → ℂ, v = 0 := by
      intro v
      have : v ∈ A.map β.mulVecLin := by rw [epi]; trivial
      obtain ⟨w,hw,rfl⟩ := this
      exact bd (ad hw)
    exact (this _).trans (this _).symm
  obtain ⟨c,hc⟩ := L.detect sc ab kb db ad stable t
  have test (v) : S *ᵥ v = (c • (1 : Matrix n n ℂ)) *ᵥ v := by
    have : v ∈ A.map β.mulVecLin := by rw [epi]; trivial
    obtain ⟨w,hw,rfl⟩ := this
    have r := bd (L.lt.le (hc w hw))
    rw [LinearMap.mem_ker, map_sub, map_smul, mulVecLin_apply, msq_mulVec desc,
      sub_eq_zero] at r
    rw [smul_mulVec, one_mulVec]
    exact r
  exact ⟨c, ext_of_mulVec_single fun _ => test _⟩
