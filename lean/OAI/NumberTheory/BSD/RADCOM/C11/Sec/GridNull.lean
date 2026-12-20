module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.Selector.Length

/-!
# Null sets for grid actions

`g.ae` is the filter of joint events acting as identity. (Not necessarily
countably complete.) Agreement eventually suffices for equality under
`g.B`. Exceptional fibers of infinite-image characters are null.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid

open Sheet C11EC Set Filter

variable {C : Sheet} [C.Linear KB] {V : C.Ob} {I Λ : Type}
  (g : Grid V I Λ)

theorem iso_σ (a) : (g.σ a).arr.Iso := by
  have h : ((g.σ (-a)).arr ⊚ (g.σ a).arr).Mono := by
    rw [← Ob.Hom.arr_mul, g.σ_neg_mul, Ob.Hom.arr_one]
    exact V.mono_id
  have k : ((g.σ a).arr ⊚ (g.σ (-a)).arr).Epi := by
    rw [← Ob.Hom.arr_mul, g.σ_mul_neg, Ob.Hom.arr_one]
    exact V.epi_id
  exact ⟨h.of_comp, k.of_comp⟩

def ae : Filter (GridBase I Λ) where
  sets := {s | g.mask s = 1}
  univ_sets := g.mask.event_univ
  sets_of_superset {s t} hs h := by
    change g.mask s = 1 at hs
    change g.mask t = 1
    simpa only [hs, one_mul] using g.mask.mul_of_subset h
  inter_sets {s t} hs ht := by
    change g.mask s = 1 at hs
    change g.mask t = 1 at ht
    change g.mask (s ∩ t) = 1
    rw [g.mask.event_inter, hs, ht, one_mul]

theorem mem_ae {s} : s ∈ g.ae ↔ g.mask s = 1 := Iff.rfl

theorem compl_mem_ae {s} : sᶜ ∈ g.ae ↔ g.mask s = 0 := by
  rw [mem_ae, g.mask.event_compl, sub_eq_self]

theorem B_mask_mul (s f) : g.mask s * g.B f = g.B (s.indicator f) :=
  Selector.ofPi_mul _ _ _

theorem B_eq_of_ae {u v} (h : u =ᶠ[g.ae] v) : g.B u = g.B v := by
  let s := {w | u w = v w}
  have hs : g.mask s = 1 := h
  have ht : s.indicator u = s.indicator v := indicator_congr fun _ he ↦ he
  simpa only [← g.B_mask_mul, hs, one_mul] using congrArg (fun f ↦ g.B f) ht

theorem B_eq_iff_ae {u v} : g.B u = g.B v ↔ u =ᶠ[g.ae] v := by
  refine ⟨fun h ↦ ?_, g.B_eq_of_ae⟩
  let s := {w | u w = v w}
  suffices g.mask sᶜ = 0 from show s ∈ g.ae by
    rw [← compl_compl s]
    exact g.compl_mem_ae.mpr this
  let t := fun w ↦ (u w - v w)⁻¹
  have ht : (sᶜ.indicator 1 : GridBase I Λ → KB) = (u - v) * t := by
    funext w
    by_cases e : u w = v w
    · simp [s, e]
    · simp [s, e, t, sub_ne_zero.mpr e]
  rw [mask_apply, ht, map_mul, map_sub, h, sub_self, zero_mul]

theorem σ_mul_mask (a s) :
    g.σ a * g.mask s = g.mask ((fun w ↦ (w.1, w.2 - a)) ⁻¹' s) * g.σ a := by
  rw [mask_apply, mask_apply, σ_mul_B]
  rfl

open OAI.NumberTheory.HeckeWeil.AR

variable [C.Length]

theorem len_mask_preimage (a s) :
    len (g.mask.cut ((fun w ↦ (w.1, w.2 - a)) ⁻¹' s)) = len (g.mask.cut s) := by
  rw [Selector.cut, Selector.cut, Arr.len_im, Arr.len_im,
    ← (g.iso_σ a).epi.len_comp (by simp)]
  rw [← Ob.Hom.arr_mul, ← g.σ_mul_mask, Ob.Hom.arr_mul]
  exact (g.iso_σ a).mono.len_comp (by simp)

variable [C.Ranked]

theorem compl_mem_ae_of_disjoint {ι : Type*} [Infinite ι] (a : ι → I → Γ) {s}
    (h : Pairwise fun i j ↦ Disjoint ((fun w : GridBase I Λ ↦ (w.1, w.2 - a i)) ⁻¹' s)
      ((fun w : GridBase I Λ ↦ (w.1, w.2 - a j)) ⁻¹' s)) :
    sᶜ ∈ g.ae :=
  g.compl_mem_ae.mpr (g.mask.event_eq_zero_of_infinite
    (f := fun i ↦ (fun w ↦ (w.1, w.2 - a i)) ⁻¹' s)
    h (fun _ ↦ (g.len_mask_preimage _ _).ge))

theorem ae_apply_ne {D : Type*} [AddCommGroup D] [Infinite D]
    (F : (I → Γ) →+ D) (hF : Function.Surjective F) (d : D) :
    ∀ᶠ w in g.ae, F w.2 ≠ d := by
  choose a ha using hF
  change {w : GridBase I Λ | F w.2 = d}ᶜ ∈ g.ae
  apply g.compl_mem_ae_of_disjoint a
  intro i j h
  refine disjoint_left.mpr ?_
  intro w hi hj
  change F (w.2 - a i) = d at hi
  change F (w.2 - a j) = d at hj
  rw [map_sub, ha] at hi hj
  exact h (sub_right_inj.mp (hi.trans hj.symm))

theorem ae_two_ne (i : I) : ∀ᶠ w in g.ae, (2 : ℕ) • w.2 i ≠ 0 := by
  refine (g.ae_apply_ne ((nsmulAddMonoidHom 2).comp (Pi.evalAddMonoidHom (fun _ ↦ Γ) i)) ?_ 0 : _)
  intro x
  obtain ⟨y, hy⟩ := Γ.nsmul_surjective (n := 2) (by decide) x
  exact ⟨fun _ ↦ y, hy⟩

theorem ae_distinct {i j : I} (h : i ≠ j) :
    ∀ᶠ w in g.ae, w.2 i ≠ w.2 j ∧ w.2 i ≠ -w.2 j := by
  classical
  have h₁ : ∀ᶠ w in g.ae, w.2 i - w.2 j ≠ 0 := by
    refine (g.ae_apply_ne
      (Pi.evalAddMonoidHom (fun _ ↦ Γ) i - Pi.evalAddMonoidHom (fun _ ↦ Γ) j) ?_ 0 : _)
    intro x
    refine ⟨Pi.single i x, ?_⟩
    simp [h.symm]
  have h₂ : ∀ᶠ w in g.ae, w.2 i + w.2 j ≠ 0 := by
    refine (g.ae_apply_ne
      (Pi.evalAddMonoidHom (fun _ ↦ Γ) i + Pi.evalAddMonoidHom (fun _ ↦ Γ) j) ?_ 0 : _)
    intro x
    refine ⟨Pi.single i x, ?_⟩
    simp [h.symm]
  filter_upwards [h₁, h₂] with _ h1 h2
  exact ⟨sub_ne_zero.mp h1, fun e ↦ h2 (by rw [e, neg_add_cancel])⟩

theorem B_eq_of_avoid_collision [Finite I] (u v : GridBase I Λ → KB)
    (h : ∀ w : GridBase I Λ, (∀ i, (2 : ℕ) • w.2 i ≠ 0) →
      (∀ i j, i ≠ j → w.2 i ≠ w.2 j ∧ w.2 i ≠ -w.2 j) → u w = v w) :
    g.B u = g.B v := by
  have h₁ : ∀ᶠ w in g.ae, ∀ i, (2 : ℕ) • w.2 i ≠ 0 :=
    eventually_all.mpr g.ae_two_ne
  have h₂ : ∀ᶠ w in g.ae, ∀ i j, i ≠ j → w.2 i ≠ w.2 j ∧ w.2 i ≠ -w.2 j :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦
      eventually_all.mpr fun hij ↦ g.ae_distinct hij
  exact g.B_eq_of_ae ((h₁.and h₂).mono fun w hw ↦ h w hw.1 hw.2)

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
