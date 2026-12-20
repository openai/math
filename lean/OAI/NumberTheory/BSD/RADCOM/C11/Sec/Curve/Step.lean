module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Curve.Move

/-!
# Boosting along a twist step

A step H→G with finite divisor D induces a mono of section codes with
image the kernel of evaluations at D, and preserving evaluation images at
each other site. Hence cuts can be moved up and down. Lift the scalar
multiplication via generators, and use vanishing generators to cover the
kernel.

Also: finite omission by moving exceptional sites, and monotonicity
of test loss under boosting.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Sheet SectCode AG OAI.NumberTheory.HeckeWeil.AR
open Ob Hom

variable {C : Sheet} {V : C.Ob}

section scalar

variable {K : Type} [Field K] [C.Linear K] {X Y Z : C.Ob}

lemma hom_smul_comp (a : K) (g : Y.Hom Z) (f : X.Hom Y) :
    (a • g) ⊚ₜ f = a • (g ⊚ₜ f) :=
  Hom.ext (Arr.smul_comp ..)

lemma hom_comp_smul (g : Y.Hom Z) (a : K) (f : X.Hom Y) :
    g ⊚ₜ (a • f) = a • (g ⊚ₜ f) :=
  Hom.ext (Arr.comp_smul ..)

lemma smul_arr_map_le (a : K) (f : X.Hom Y) (U) :
    (a • f).arr.map U ≤ f.arr.map U := by
  rw [arr_smul, ← Arr.sca_comp a f.on.tgt, Arr.map_comp]
  exact Arr.map_le_iff.mpr fun _ hx ↦ sca_mem (by wt) a hx

lemma smul_arr_map {a : K} (ha : a ≠ 0) (f : X.Hom Y) (U) :
    (a • f).arr.map U = f.arr.map U :=
  le_antisymm (smul_arr_map_le ..) (by
    simpa only [inv_smul_smul₀ ha] using smul_arr_map_le a⁻¹ (a • f) U)

variable {T T' W : Type} {s : SectCode V T} {s' : SectCode V T'}
  {B : (W → K) →ₐ[K] V.End} {ρ : T → V.End} {ρ' : T' → V.End}
  {D : W → Submodule K (T → K)}
  {D' : W → Submodule K (T' → K)}

lemma smul_post_gen {u g} (hg : s.Gen B ρ u g) (t) (a : K) :
    (a • s.eval t) ⊚ₜ g = ρ t * B (fun w ↦ a * u w t) := by
  rw [hom_smul_comp, hg t, ← mul_smul_comm, ← map_smul]
  rfl

/-- Lift multiplication-and-pullback whenever pointwise possible.
Applies also to deck character maps. -/
lemma lift_smul (hs : s.IsModel B ρ D) (hs' : s'.IsModel B ρ' D')
    (e : T' → T) (u : T' → K)
    (hρ : ∀ t, ρ (e t) = ρ' t)
    (h : ∀ w v, v ∈ D w → u * (v ∘ e) ∈ D' w) :
    ∃ f, ∀ t, s'.eval t ⊚ₜ f = u t • s.eval (e t) := by
  apply hs.lift
  intro v hv g hg
  obtain ⟨k,hk⟩ := hs'.generate _ (fun w ↦ h w _ (hv w))
  exact ⟨k, fun t ↦ by rw [smul_post_gen hg, hk t, hρ]; rfl⟩

end scalar

namespace SectCode

variable {T : Type}

/-- A comparison by sections vanishing at D. -/
structure Boost (s s' : SectCode V T) (D : Finset T) (f : s.obj.Hom s'.obj) : Prop where
  mono : f.arr.Mono
  via_le : s'.via D ⊥ ≤ f.arr.im
  on (X) {t} (ht : t ∈ D) : s'.valAt (f.arr.map X) t = ⊥
  off (X) {t} (ht : t ∉ D) : s'.valAt (f.arr.map X) t = s.valAt X t

variable {s s' : SectCode V T} {D : Finset T} {f : s.obj.Hom s'.obj}

lemma Boost.le (h : s.Boost s' D f) (X) (t) : s'.valAt (f.arr.map X) t ≤ s.valAt X t := by
  by_cases ht : t ∈ D
  · exact (h.on X ht).trans_le bot_le
  · exact (h.off X ht).le

variable [C.Length] [C.Complete]

lemma Boost.map_le_via (h : s.Boost s' D f) (X) :
    f.arr.map X ≤ s'.via D ⊥ :=
  (via_iff (by wt)).mpr fun _ ht ↦ (h.on X ht).le

lemma Boost.image (h : s.Boost s' D f) : f.arr.im = s'.via D ⊥ :=
  le_antisymm (h.map_le_via _) h.via_le

end SectCode

namespace Grid

variable {I Λ : Type} [Fintype I] [Finite Λ]
  [C.Linear KB] [CodeFacts] [C.Reg] [C.Length] [C.Complete]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  {H G : Twist} {D : Finset Γ}

local notation "S" => g.sec A x

theorem step_boost (h : H.Step G D) :
    ∃ f, (S H).Boost (S G) D f := by
  have hs := g.sec_model A x H
  have hs' := g.sec_model A x G
  obtain ⟨u,hu,hz⟩ := h.code
  have el (w) : A.curveLine x 0 G.L w = (G.L - H.L) + A.curveLine x 0 H.L w := by
    simp [Atlas.curveLine, ← add_assoc]
  obtain ⟨f,hf⟩ := lift_smul hs hs' (fun t ↦ t) u (fun _ ↦ rfl)
    (fun w v hv ↦ by rw [Atlas.curveCode, el]; exact code_mul hu hv)
  have ev X t : (S G).valAt (f.arr.map X) t = (u t • (S H).eval t).arr.map X := by
    rw [← hf, arr_comp, Arr.map_comp]; rfl
  have off X {t} (ht : t ∉ D) : (S G).valAt (f.arr.map X) t = (S H).valAt X t :=
    (ev X t).trans (smul_arr_map (mt (hz t).mp ht) _ _)
  refine ⟨f, ?_, ?_, ?_, off⟩
  · apply mono_of_eval_map (g.curve_detects_of_infinite A x 0 H.isTwist D.finite_toSet.infinite_compl)
    exact fun t ht ↦ ⟨t, fun X ↦ off X ht⟩
  · apply hs'.via_bot_le D.finite_toSet
    intro v hv hv0 k hk
    have card : (D.card : ℤ) = G.deg - H.deg := by rw [h.deg]; omega
    have dv w : ∃ r ∈ A.curveCode x 0 H.L w, u * r = v w :=
      CodeFacts.code_div (G.isTwist.sub H.isTwist) card hu hz
        (by rw [← el]; exact hv w) (hv0 w)
    choose r hr er using dv
    obtain ⟨l,hl⟩ := hs.generate r hr
    have eq : k = f ⊚ₜ l := by
      apply hs'.eval_ext
      intro t
      have eq : (fun w ↦ v w t) = (fun w ↦ u t * r w t) :=
        funext fun w ↦ congrFun (er w).symm t
      rw [hk t, ← comp_assoc, hf, smul_post_gen hl, eq]
    rw [eq, arr_comp, Arr.im_comp]
    exact f.arr.map_le_im _
  · intro X t ht
    rw [ev, (hz t).mpr ht, zero_smul]
    simp

variable {X : C.Cut}

/-- Cut transfer up. -/
theorem step_cut (h : H.Step G D) (hX : X ≤ (S H).obj.full) :
    ∃ X', X' ≤ (S G).obj.full ∧ len X' = len X ∧
      (∀ t, (S G).valAt X' t ≤ (S H).valAt X t) ∧
      (∀ t ∈ D, (S G).valAt X' t = ⊥) ∧
      (∀ t ∉ D, (S G).valAt X' t = (S H).valAt X t) := by
  obtain ⟨f,hf⟩ := g.step_boost A x h
  exact ⟨f.arr.map X, by wt, hf.mono.len_map (by wt), hf.le X,
    fun _ ht ↦ hf.on _ ht, fun _ ht ↦ hf.off _ ht⟩

/-- Cut transfer down, for sections vanishing along D. -/
theorem step_divide (h : H.Step G D) (hX : X ≤ (S G).via D ⊥) :
    ∃ X', X' ≤ (S H).obj.full ∧ len X' = len X ∧
      (∀ t ∉ D, (S H).valAt X' t = (S G).valAt X t) := by
  obtain ⟨f,hf⟩ := g.step_boost A x h
  have eq := Arr.map_comap_of_le (hX.trans hf.via_le)
  exact ⟨f.arr.comap X, by wt, by rw [← hf.mono.len_map (by wt), eq],
    fun t ht ↦ by rw [← hf.off _ ht, eq]⟩

/-- Downward transfer after imposing zero along D. -/
theorem step_cost (h : H.Step G D) (hX : X ≤ (S G).obj.full) :
    ∃ X', X' ≤ (S H).obj.full ∧
      len X ≤ len X' + ∑ t ∈ D, len ((S G).valAt X t) ∧
      (∀ t ∉ D, (S H).valAt X' t ≤ (S G).valAt X t) := by
  obtain ⟨Y,hY,l,off⟩ := g.step_divide A x h (inf_le_right (a := X))
  refine ⟨Y,hY,?_,fun t ht ↦ (off t ht).trans_le ((S G).valAt_mono inf_le_left t)⟩
  rw [l, add_comm, ← sub_le_iff_le_add]
  exact (S G).via_cost_bot_le D hX

/-- Boost, preserving eval at one site. -/
theorem boost_cut (h : H.deg + 2 ≤ G.deg) (hX : X ≤ (S H).obj.full) (t : Γ) :
    ∃ X', X' ≤ (S G).obj.full ∧ len X' = len X ∧
      (∀ u, (S G).valAt X' u ≤ (S H).valAt X u) ∧
      (S G).valAt X' t = (S H).valAt X t := by
  obtain ⟨_,hd,ht⟩ := Twist.step_miss h t
  obtain ⟨X',hx,l,le,-,eq⟩ := g.step_cut A x hd hX
  exact ⟨X',hx,l,le,eq t ht⟩

theorem boost_via (h : H.deg + 2 ≤ G.deg) (J Y) :
    len ((S H).via J Y) ≤ len ((S G).via J Y) := by
  obtain ⟨X,hX,l,le,-⟩ := g.boost_cut A x h ((S H).via_le_full J Y) 0
  rw [← l]
  exact len_mono ((via_iff hX).mpr fun t ht ↦ (le t).trans ((S H).valAt_via_le _ _ ht))

/-- Rank gain on boosting: in addition to the input rank, get evaluation
rank per site in T, by choosing which sites to vanish on. -/
theorem boost_harvest (T : Finset Γ) (h : H.deg + T.card + 2 ≤ G.deg)
    (hX : X ≤ (S H).obj.full) :
    ∃ Y, Y ≤ (S G).obj.full ∧
      len X + ∑ t ∈ T, len ((S H).valAt X t) ≤ len Y ∧
      (∀ t, (S G).valAt Y t ≤ (S H).valAt X t) := by
  classical
  let Y := (S G).tests (fun t ↦ t) ((S H).valAt X)
  have hy := ((S G).le_tests_iff ..).mp (le_refl Y)
  refine ⟨Y,hy.1,?_,hy.2⟩
  let Z := (S G).via T ⊥
  have l : len X ≤ len (Y ⊓ Z) := by
    obtain ⟨_,hs,ht⟩ := Twist.step_contains T h
    obtain ⟨W,hw,l,le,on,-⟩ := g.step_cut A x hs hX
    rw [← l]
    exact len_mono (le_inf (((S G).le_tests_iff ..).mpr ⟨hw,le⟩)
      ((via_iff hw).mpr fun t h ↦ (on t (ht h)).le))
  rw [← le_sub_iff_add_le']
  refine le_trans (b := gap Y Z) ?_ (sub_le_sub_left l _)
  apply (S G).via_cost_ge T hy.1
  intro t _
  have c := Finset.card_le_card (Finset.erase_subset t T)
  obtain ⟨_,hs,he,ht⟩ := Twist.step_except (H := H) (G := G) (T.erase t)
    (by omega) (Finset.notMem_erase t T)
  obtain ⟨W,hw,-,le,on,off⟩ := g.step_cut A x hs hX
  refine ⟨W, ((S G).le_tests_iff ..).mpr ⟨hw,le⟩, ?_,
    fun u hu ne ↦ (on u (he (Finset.mem_erase.mpr ⟨ne.symm,hu⟩))).le⟩
  simp [off t ht, gap]

/-- Finite omission. If a section space evaluates into Y except perhaps
at finitely many sites, it evaluates into Y everywhere. Indeed a gap at
one site would propagate after arbitrary translation to a fixed higher
twist. At that higher twist, by continuity in increasing test sets,
the cost of finishing to test through Y when a large finite set of tests
is already imposed goes to zero. We can translate to avoid any such set
and propagate without losing any gap, proving the claim. -/
theorem omission (H : Twist) (hX : X ≤ (S H).obj.full) {Y} (D : Finset Γ)
    (h : ∀ t ∉ D, (S H).valAt X t ≤ Y) :
    X ≤ (S H).through Y := by
  classical
  let G := Twist.std (H.deg + 2)
  refine (through_iff hX).mpr fun t ↦ gap_eq_zero.mp (le_antisymm ?_ (gap_nonneg ..))
  apply ge_of_tendsto' ((S G).tendsto_loss Y V.full)
  intro T
  obtain ⟨b,hb⟩ := (D.finite_toSet.image2 (· - ·) T.finite_toSet).exists_notMem
  obtain ⟨X₁,h₁,-,e₁⟩ := g.move_cut A x H b hX
  obtain ⟨X₂,h₂,-,le,e₂⟩ := g.boost_cut A x (G := G) (by simp [G]) h₁ (-b + t)
  have hT : X₂ ≤ (S G).pass T Y V.full := by
    rw [pass_full]
    refine (via_iff h₂).mpr fun u hu ↦ (le u).trans ((e₁ u).trans_le (h _ fun hd ↦ ?_))
    exact hb ⟨b+u,hd,u,hu,add_sub_cancel_right b u⟩
  rw [e₁, add_neg_cancel_left] at e₂
  rw [← e₂]
  refine le_trans ?_ ((S G).le_loss _ hT)
  exact (gap_mono le_rfl ((S G).map_through Y _)).trans (Arr.gap_map_le ..)

theorem boost_faith {f} (hf : (S H).Boost (S G) D f) (Y X) (hX : X ≤ (S H).obj.full) :
    f.arr.map X ≤ (S G).through Y ↔ X ≤ (S H).through Y := by
  rw [through_iff (by wt)]
  exact ⟨fun h ↦ g.omission A x H hX D fun t ht ↦ (hf.off _ ht).symm.trans_le (h t),
    fun h t ↦ (hf.le X t).trans ((through_iff hX).mp h t)⟩

theorem step_loss {J K : Set Γ} (h : H.Step G D) (hK : K ⊆ J ∪ (D : Set Γ)) (Y Z) :
    (S H).loss J Y Z ≤ (S G).loss K Y Z := by
  obtain ⟨f,hf⟩ := g.step_boost A x h
  rw [loss, ← gap_through_map (g.boost_faith A x hf Y) ((S H).pass_le_full ..)]
  apply (S G).le_loss K
  refine ((S G).le_pass_iff ..).mpr
    ⟨by wt, fun t ↦ (hf.le _ t).trans ((S H).pass_le ..), fun t ht ↦ ?_⟩
  rcases hK ht with hj|hd
  · exact (hf.le _ t).trans ((S H).pass_at J Y Z hj)
  · exact (hf.on _ hd).trans_le bot_le

theorem boost_loss (h : H.deg + 2 ≤ G.deg) (J Y Z) :
    (S H).loss J Y Z ≤ (S G).loss J Y Z := by
  obtain ⟨_,hs⟩ := Twist.exists_step h
  exact g.step_loss A x hs Set.subset_union_left Y Z

end Grid
end OAI.NumberTheory.BSD.RADCOM.C11
