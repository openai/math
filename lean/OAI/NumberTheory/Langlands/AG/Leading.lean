module

public import OAI.NumberTheory.Langlands.AG.Parts

/-!
# Invertibility from the leading part
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
variable {G : ℤ → Submodule ℚ M} {H : ℤ → Submodule ℚ N} {f : M →ₗ[ℚ] N} {d : ℤ}

lemma SplitGrading.bounded (s : SplitGrading G) (x : M) (m : ℤ) :
    ∃ n : ℕ, x ∈ gradeLE G (m+n) := by
  induction x using s.inductionOn with
  | homog i x hx =>
      exact ⟨(i-m).toNat, gradeLE_mono _ (by omega) (grade_le G i hx)⟩
  | add x y hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,Submodule.add_mem _ (gradeLE_mono _ (by omega) ha)
        (gradeLE_mono _ (by omega) hb)⟩

lemma gradeLE_eq_bot (G : ℤ → Submodule ℚ M) {m : ℤ} (h : ∀ i ≤ m, G i = ⊥) :
    gradeLE G m = ⊥ := by
  refine bot_unique (Submodule.span_le.mpr ?_)
  rintro x ⟨i,l,hx⟩
  rwa [h _ l] at hx

lemma FiltMap.injective (hf : FiltMap G H d f) (s : SplitGrading G) (t : SplitGrading H)
    (h : Function.Injective (gradePart G H d f)) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr ?_
  intro x hx
  apply s.ext
  intro i
  obtain ⟨n,hn⟩ := s.bounded x (i-1)
  rw [map_zero]
  induction n with
  | zero => exact s.le_iff.mp hn i (by omega)
  | succ n ih =>
    have e : gradeProj G (i-1+n.succ) x = 0 :=
      h (by rw [map_zero, hf.leading s t hn,hx,map_zero])
    apply ih
    simpa only [e,sub_zero,show i-1+n.succ-1=i-1+n by omega] using s.lower hn

lemma FiltMap.surjective (hf : FiltMap G H d f) (s : SplitGrading G) (t : SplitGrading H)
    (h : Function.Surjective (gradePart G H d f)) {m : ℤ} (hl : gradeLE H m = ⊥) :
    Function.Surjective f := by
  intro y
  obtain ⟨n,hn⟩ := t.bounded y m
  induction n generalizing y with
  | zero => simp [hl] at hn; exact ⟨0,by simp [hn]⟩
  | succ n ih =>
    let i : ℤ := m + n.succ
    obtain ⟨a,ha⟩ := h y
    let b := gradeProj G (i+d) a
    have hb : b ∈ G (i+d) := s.proj_mem _ _
    have fb : f b ∈ gradeLE H i := by
      simpa only [add_sub_cancel_right] using hf (grade_le _ _ hb)
    have e : gradeProj H i (y - f b) = 0 := by
      rw [map_sub, sub_eq_zero]
      have e := (s.deg_part t d f).map_proj s t (i+d) a
      rw [s.part _ _ _ hb,ha,add_sub_cancel_right] at e
      exact e.symm
    have lower := t.lower (Submodule.sub_mem (gradeLE H i) hn fb)
    rw [e,sub_zero,show i-1=m+n by dsimp [i]; omega] at lower
    obtain ⟨c,hc⟩ := ih _ lower
    exact ⟨c + b, by rw [map_add,hc,sub_add_cancel]⟩

lemma FiltMap.bijective (hf : FiltMap G H d f) (s : SplitGrading G) (t : SplitGrading H)
    (h : Function.Bijective (gradePart G H d f)) {m : ℤ} (hl : gradeLE H m = ⊥) :
    Function.Bijective f :=
  ⟨hf.injective s t h.1,hf.surjective s t h.2 hl⟩

end OAI.NumberTheory.Langlands.AG
