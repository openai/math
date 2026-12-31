module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sys.Extension
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Win.Plateau

/-!
# Extending against a boundary by local shrinks

The local patch at one leaf, following the "Extension by subdivision"
lemma (Synthetic II).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

namespace Win
variable {w v : Win} {a b h : ℝ}

/-- A change supported on a short interval is localized to a short window. -/
lemma local_split (hp : 0 < h) (vw : v ≤ w) (ab : b - a ≤ h/2)
    (sup : ∀ t, v t < w t → a ≤ t ∧ t ≤ b) :
    ∃ r p, w.Split v r p ∧ r.Short h := by
  have d : 0 < h/16 := by positivity
  let f := plateau (a-h/16) (b+h/16) 1 d
  have high t (l : a-h/16 ≤ t) (r : t ≤ b+h/16) : f t = 1 :=
    plateau_eq d zero_le_one l r
  let clip (u : Win) := u.times f.f f.nonneg f.smooth
  have clipped (u : Win) t : u t * f t ≤ u t :=
    mul_le_of_le_one_right (u.nonneg _) (plateau_le d zero_le_one t)
  have one t (h : v t < w t) : f t = 1 := by
    obtain ⟨l,r⟩ := sup _ h
    exact high t (by linarith) (by linarith)
  refine ⟨clip w, clip v, ⟨?_, ?_, h/16, d, ?_⟩, ?_⟩
  · intro t
    rcases (vw t).eq_or_lt with e|lt
    · rw [e]
      exact (max_eq_left (clipped w t)).symm
    simp [clip, one _ lt, lt.le]
  · intro t
    rcases (vw t).eq_or_lt with e|lt
    · simp [clip, e, clipped]
    simp [clip, one _ lt, lt.le]
  · intro s t hs ht
    obtain ⟨l,r⟩ := sup s (hs.trans_le (clipped w s))
    by_contra! small
    rw [Real.dist_eq, abs_lt] at small
    have p := high t (by linarith) (by linarith)
    exact (vw t).not_gt (by simpa [clip,p] using ht)
  · obtain ⟨l,r,g,s⟩ : f.Short h := short_plateau d (by linarith)
    exact ⟨l,r,g, fun t p ↦ s t (pos_of_mul_pos_right p (w.nonneg t))⟩

lemma shrink_induction (hp : 0 < h) (P : Win → Win → Prop)
    (trans : ∀ w v u, v ≤ w → u ≤ v → P w v → P v u → P w u)
    (loc : ∀ w v r p, w.Split v r p → r.Short h → P w v) :
    ∀ w v, v ≤ w → P w v := by
  let d := h/16
  have dp : 0 < d := by unfold d; positivity
  suffices aux : ∀ n : ℕ, ∀ w v a b, v ≤ w → b - a ≤ n*d →
      (∀ t, v t < w t → a ≤ t ∧ t ≤ b) → P w v by
    intro w v vw
    obtain ⟨a,ha⟩ := IsCompact.bddBelow w.compact
    obtain ⟨b,hb⟩ := IsCompact.bddAbove w.compact
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
    apply aux n w v a b vw ((div_le_iff₀ dp).mp hn.le)
    intro t ht
    have mem := subset_tsupport w.f ((v.nonneg t).trans_lt ht).ne'
    exact ⟨ha mem, hb mem⟩
  intro n
  induction n with
  | zero =>
    intro w v a b vw len sup
    obtain ⟨r,p,s,l⟩ := local_split hp vw (by push_cast at len; linarith) sup
    exact loc w v r p s l
  | succ n ih =>
    intro w v a b vw len sup
    obtain ⟨l,r,p,s,left,right⟩ := (w.diff v vw).split_at (a + 3*d) dp
    have eq t : w t - v t = max (l t) (r t) := s.top t
    have vu : v ≤ v+l := fun t ↦ le_add_of_nonneg_right (l.nonneg t)
    have uw : v+l ≤ w := fun t ↦ by
      rw [add_apply]
      linarith [eq t, le_max_left (l t) (r t)]
    refine trans _ _ _ uw vu ?_ ?_
    · apply ih w (v+l) (a+3*d - 2*d) b uw (by push_cast at len; linarith)
      intro t ht
      refine ⟨right _ ?_, (sup t ((vu t).trans_lt ht)).2⟩
      have big : l t < w t - v t := by rw [add_apply] at ht; linarith
      rw [eq] at big
      exact (l.nonneg t).trans_lt ((lt_max_iff.mp big).resolve_left (lt_irrefl _))
    · have small := local_split hp vu (a := a) (b := a + 3*d + 2*d) (by unfold d; linarith)
          (fun t ht ↦ ⟨(sup t (ht.trans_le (uw t))).1,
            left _ (by rw [add_apply] at ht; linarith)⟩)
      obtain ⟨_,_,spl,sh⟩ := small
      exact loc _ _ _ _ spl sh

end Win

@[expose] public section
open Function

namespace Sys
variable {R : Type} [Ring R] {X : Sys R Area} {A B S T : Area}

/-- Any section on the intersection of A with a boundary T
can be filled in on A. -/
def Fills (X : Sys R Area) (A T : Area) : Prop :=
  Surjective (X.res (inf_le_left (a := A) (b := T)))

lemma fills_iff (h : A ⊓ S = A ⊓ T) : X.Fills A S ↔ X.Fills A T :=
  congrArg
    (fun U : { U : Area // U ≤ A } ↦ Surjective (X.res U.property))
    (show (⟨A ⊓ S, inf_le_left⟩ : { U : Area // U ≤ A }) =
      ⟨A ⊓ T, inf_le_left⟩ from Subtype.ext h)
    |>.to_iff

lemma fills_of_le (h : A ≤ T) : X.Fills A T :=
  (X.bijective_res _ (le_inf le_rfl h)).2

lemma Fills.patch (ha : X.Fills A (T ⊔ B)) (hb : X.Fills B T)
    (p : B ≤ A) (xs : X.Sheaf) : X.Fills A T := by
  intro x
  let openT : A ⊓ T ≤ A ⊓ (T ⊔ B) := inf_le_inf le_rfl le_sup_left
  let openB : B ≤ A ⊓ (T ⊔ B) := le_inf p le_sup_right
  let ov : B ⊓ T ≤ A ⊓ T := inf_le_inf p le_rfl
  obtain ⟨y,compat⟩ := hb (X.res ov x)
  have cover : A ⊓ (T ⊔ B) ≤ A ⊓ T ⊔ B := by
    rw [inf_sup_left]
    exact sup_le_sup le_rfl inf_le_right
  have overlap : (A ⊓ T) ⊓ B ≤ B ⊓ T := le_inf inf_le_right (inf_le_left.trans inf_le_right)
  obtain ⟨z,⟨e,-⟩,-⟩ :=
    xs.pulls openT openB ov inf_le_left cover overlap x y compat.symm
  obtain ⟨w,rfl⟩ := ha z
  exact ⟨w, by simpa only [res_res] using e⟩

/-- Relative shrink extension on one distinguished edge. -/
lemma fill_long (xs : X.Sheaf) {h : ℝ} (hp : 0 < h)
    (F : Win → Area) (mono : Monotone F)
    (cuts : ∀ w v r p, Win.Split w v r p →
      F w ≤ F v ⊔ F r ∧ F r ⊓ F v = F p)
    (ih : ∀ w v, v ≤ w → w.Short h → X.Fills (F w) (T ⊔ F v)) :
    ∀ w v, v ≤ w → X.Fills (F w) (T ⊔ F v) := by
  refine Win.shrink_induction hp (fun w v ↦ X.Fills (F w) (T ⊔ F v)) ?_ ?_
  · intro w v u hv hu a b
    refine Fills.patch ?_ b (mono hv) xs
    rwa [sup_assoc, sup_eq_right.mpr (mono hu)]
  · intro w v r p cut hr
    obtain ⟨cov,ov⟩ := cuts w v r p cut
    refine Fills.patch (B := F r)
      (fills_of_le (cov.trans (sup_le_sup le_sup_right le_rfl))) ?_ (mono cut.r_le) xs
    exact (fills_iff (by rw [inf_sup_left, inf_sup_left, ov, inf_eq_right.mpr
      (mono cut.le_r)])).mp (ih r p cut.le_r hr)

end Sys

end
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
