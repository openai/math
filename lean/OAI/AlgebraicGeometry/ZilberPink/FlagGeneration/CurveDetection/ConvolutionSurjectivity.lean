module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionBlockRelations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility

/-!
# The convolution detector is surjective on every submodule visible modulo K
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Groups

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

/-- Largest stable submodule. -/
def intersection (Γ : Subgroup (GL k ℂ)) (S : Submodule ℂ (k → ℂ)) :=
  ⨅ g : Γ, S.comap g.val.val.mulVecLin

lemma mem_intersection {Γ : Subgroup (GL k ℂ)} {S v} :
    v ∈ intersection Γ S ↔ ∀ g ∈ Γ, g.val *ᵥ v ∈ S := by
  simp only [intersection, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply,
    Subtype.forall]

lemma intersection_le (Γ : Subgroup (GL k ℂ)) (S) : intersection Γ S ≤ S := by
  intro v hv
  simpa using mem_intersection.mp hv 1 Γ.one_mem

lemma stable_intersection (Γ : Subgroup (GL k ℂ)) (S) :
    Stable Γ (intersection Γ S) := by
  intro g hg v hv
  rw [mem_intersection] at hv ⊢
  intro h hh
  rw [mulVec_mulVec, ← Units.val_mul]
  exact hv _ (Γ.mul_mem hh hg)

variable {G : Type} [Group G]

namespace ConvolutionData

variable {Γ : Subgroup (GL k ℂ)} {K : Submodule ℂ (k → ℂ)}
  {L : G →* GL (n ⊕ k) ℂ}
  {V : G →* GL n ℂ} {W : G →* GL k ℂ}
  {Z A : Subgroup G} {x y : G}
  (m : ConvolutionData Γ K L V W Z A x y)

include m

lemma irr (S : Submodule ℂ (n → ℂ))
    (s : ∀ z ∈ Z, MatStable (V z).val S) : S = ⊥ ∨ S = ⊤ := by
  refine irreducible_span (fun z : Z => (V z).val) ?_ S (fun z _ h => s z.val z.prop h)
  have : Set.range (fun z : Z => (V z).val) = (fun z => (V z).val) '' (Z : Set G) :=
    Set.image_eq_range (fun z => (V z).val) (Z : Set G) |>.symm
  rw [this, m.shines]

lemma orbit_top (S : Submodule ℂ (n → ℂ)) {v} (hv : v ≠ 0)
    (h : ∀ z ∈ Z, (V z).val *ᵥ v ∈ S) : S = ⊤ := by
  have : v ∈ intersection (Z.map V) S := by
    rw [mem_intersection]
    rintro _ ⟨z,hz,rfl⟩
    exact h _ hz
  rcases m.irr (intersection (Z.map V) S) (fun z hz =>
    stable_intersection _ _ _ ⟨z,hz,rfl⟩) with e | e
  · rw [e] at this
    exact (hv this).elim
  · exact top_unique (e.ge.trans (intersection_le _ _))

/-- For R image of D on S, all A-shifts on lifts with X vanishing
have X in R. -/
lemma enters {S} (s : Stable Γ S) {u} (hus : rear n k u ∈ S) (hu : m.X u = 0) :
    ∀ a ∈ A, m.X ((L a).val *ᵥ u) ∈ S.map m.D := by
  let T := S.comap (rear n k) ⊓ (S.map m.D).comap m.X
  have mem {v} : v ∈ T ↔ rear n k v ∈ S ∧ m.X v ∈ S.map m.D := .rfl
  have t : ∀ a ∈ A, MatStable (L a).val T := by
    apply m.sy.stable
    · intro v hv
      rw [mem, m.rear_mul]; rw [mem] at hv
      refine ⟨s _ (m.acts _) hv.1, ?_⟩
      have : m.X ((L y).val *ᵥ v) - m.X v ∈ S.map m.D := by
        rw [← map_sub, ← diff_apply, m.X_Y]
        exact ⟨_,hv.1,rfl⟩
      exact (Submodule.sub_mem_iff_left _ hv.2).mp this
    · intro a ha c v hv
      rw [mem, m.rear_mul]; rw [mem] at hv
      refine ⟨s _ (m.acts _) hv.1, ?_⟩
      obtain ⟨r,hr⟩ := m.scalar a ha
      rw [m.X_comm c, hr, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ hv.2
  have : u ∈ T := mem.mpr ⟨hus, by rw [hu]; exact Submodule.zero_mem _⟩
  exact fun a ha => (t a ha this).2

/-- We produce p projecting outside K, all of whose translates
by Z have X in the desired image. -/
lemma sailing {S} (s : Stable Γ S) (sk : ¬ S ≤ K) :
    ∃ p, rear n k p ∉ K ∧ ∀ z ∈ Z, m.X ((L z).val *ᵥ p) ∈ S.map m.D := by
  change ¬ ∀ ⦃w⦄, w ∈ S → w ∈ K at sk
  push Not at sk
  obtain ⟨w,hw,wk⟩ := sk
  obtain ⟨u, rfl', hu⟩ := m.lift_X w
  subst w
  obtain ⟨d,hd,dn,dw⟩ := m.dia
  refine ⟨(L d).val *ᵥ u + u, ?_, ?_⟩
  · rw [map_add, m.rear_mul, dw, Units.val_one, one_mulVec, ← two_smul ℂ,
      Submodule.smul_mem_iff _ (by norm_num : (2 : ℂ) ≠ 0)]
    exact wk
  · intro z hz
    let v := (L z⁻¹).val *ᵥ u
    have : rear n k (u - v) = 0 := by unfold v; rw [map_sub, m.rear_vert (Z.inv_mem hz), sub_self]
    obtain ⟨t,ht⟩ := exists_fore this
    have eq : (L d).val *ᵥ u + u = (L d).val *ᵥ v + v := by
      rw [← sub_eq_zero, add_sub_add_comm, ← mulVec_sub, ← ht, m.mul_fore,
        dn, neg_mulVec, one_mulVec, map_neg, neg_add_cancel]
    have zv : (L z).val *ᵥ v = u := by unfold v; rw [map_inv, gl_mulVec_inv_cancel]
    rw [eq, mulVec_add, zv, map_add, hu, add_zero]
    unfold v
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← map_mul, ← Units.val_mul, ← map_mul]
    exact m.enters s hw hu _ (m.normal.conj_mem d hd z)

lemma onto {S} (s : Stable Γ S) (sk : ¬ S ≤ K) : S.map m.D = ⊤ := by
  obtain ⟨p,pk,hp⟩ := m.sailing s sk
  have : ¬ ∀ z ∈ Z, (L z).val *ᵥ p = p :=
    fun h => pk ((m.fixed _).mpr ⟨_,rfl,h⟩)
  push Not at this
  obtain ⟨z,hz,ne⟩ := this
  obtain ⟨t,ht⟩ := exists_fore (v := (L z).val *ᵥ p - p)
    (by rw [map_sub, m.rear_vert hz, sub_self])
  have tn : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact ne (sub_eq_zero.mp ht.symm)
  apply m.orbit_top _ tn
  intro a ha
  rw [← Submodule.smul_mem_iff _ (by norm_num : (-2 : ℂ) ≠ 0), ← m.X_fore,
    ← m.mul_fore, ht, mulVec_sub, map_sub, mulVec_mulVec, ← Units.val_mul, ← map_mul]
  exact Submodule.sub_mem _ (hp _ (Z.mul_mem ha hz)) (hp a ha)

end ConvolutionData

omit [DecidableEq n] in
lemma line_zero (hn : 2 ≤ Fintype.card n)
    (v : n → ℂ) (h : ℂ ∙ v = ⊥ ∨ ℂ ∙ v = ⊤) : v = 0 := by
  rcases h with h|h
  · exact Submodule.span_singleton_eq_bot.mp h
  by_contra e
  have h' : Module.finrank ℂ (ℂ ∙ v) = 1 := finrank_span_singleton e
  rw [h, finrank_top, Module.finrank_fintype_fun_eq_card] at h'
  omega

namespace ConvolutionData

variable {Γ : Subgroup (GL k ℂ)} {K : Submodule ℂ (k → ℂ)}
  {L : G →* GL (n ⊕ k) ℂ}
  {V : G →* GL n ℂ} {W : G →* GL k ℂ}
  {Z A : Subgroup G} {x y : G}
  (m : ConvolutionData Γ K L V W Z A x y)

include m

lemma fix_zero (hn : 2 ≤ Fintype.card n)
    (u) (hu : rear n k u = 0)
    (fixed : ∀ z ∈ Z, Commute z y → (L z).val *ᵥ u = u) :
    u = 0 := by
  obtain ⟨v,rfl⟩ := exists_fore hu
  rw [← map_zero (fore n k)]
  apply congrArg
  apply line_zero hn
  apply m.irr
  apply m.sx.stable
  · rw [matStable_span_singleton_iff, m.x_neg, neg_mulVec, one_mulVec]
    exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  · intro z hz c
    have h := fixed z hz c
    rw [m.mul_fore, (fore_injective n k).eq_iff] at h
    rw [matStable_span_singleton_iff, h]
    exact Submodule.mem_span_singleton_self _

lemma ker (hn : 2 ≤ Fintype.card n) (w) : m.D w = 0 ↔ diff (W y) w ∈ K := by
  let v := diff (L y) (aft n k w)
  have e : rear n k v = diff (W y) w := m.rear_diff y _
  change m.X v = 0 ↔ _
  rw [← (fore_injective n k).eq_iff, m.fore_X, map_zero,
    diff_apply, sub_eq_zero, m.fixed]
  constructor
  · intro h
    exact ⟨v,e,m.sx.fixed _ _ h fun z hz c => m.fix_Y hz c _⟩
  · rintro ⟨u,eu,f⟩
    have : v - u = 0 := by
      refine m.fix_zero hn _ (by rw [map_sub, e, eu, sub_self]) fun z hz c => ?_
      unfold v
      rw [mulVec_sub, f _ hz, m.fix_Y hz c]
    rw [sub_eq_zero.mp this]
    exact f _ m.xm
