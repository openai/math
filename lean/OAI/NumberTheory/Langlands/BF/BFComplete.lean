module

public import OAI.NumberTheory.Langlands.BF.BFBound
public import Mathlib.Order.Filter.Basic

/-!
# Completeness for the filtration on bounded arrows

No length completeness needed in this argument. We express
completeness by saying: if for each requested precision, some
ball of that precision eventually contains the given family,
there is a common center for all precisions.
-/

public section

namespace OAI.NumberTheory.Langlands.BF

open scoped Ac
open Filter BL

variable {C : Ac} [Abel C] [Tau C]
variable {A B : FB C} {f g : Mor (bd C A) (bd C B)} {t : ℝ}

theorem Bound.sub (hf : Bound f t) (hg : Bound g t) : Bound (f-g) t :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem bound_win (u : Mor A B) (d : ℝ) :
    Bound ((bd C).map u) (-d) ↔ (win d).map u = 0 := by
  rw [bound_iff]
  constructor
  · intro h
    refine Mor.ext fun y => ?_
    obtain ⟨x,hx,rfl⟩ := exists_residue y
    rw [map_residue u d hx, Mor.zero_apply]
    exact ((baseLayer B d).ker (map_base u hx)).mpr (h x hx)
  · intro h x hx
    apply ((baseLayer B d).ker (map_base u hx)).mp
    change residue d (Tube.map u x) = 0
    rw [← map_residue u d hx, h, Mor.zero_apply]

theorem bound_win_sub (u v : Mor A B) (d : ℝ) :
    Bound ((bd C).map u - (bd C).map v) (-d) ↔ (win d).map u = (win d).map v := by
  rw [← AF.map_sub, bound_win, AF.map_sub, sub_eq_zero]

theorem bound_integral (hf : Bound f 0) : ∃ u, (bd C).map u = f :=
  ⟨hf.lift, by simp [hf.bd_lift]⟩

theorem eq_zero_of_bound (h : ∀ t, Bound f t) : f = 0 := by
  obtain ⟨u,rfl⟩ := bound_integral (h 0)
  rw [← (bd C).map_zero]
  congr 1
  exact FB.ext fun d => by rw [AF.map_zero]; exact (bound_win u d).mp (h _)

theorem complete {ι : Type*} (l : Filter ι) [l.NeBot]
    (s : ι → Mor (bd C A) (bd C B))
    (h : ∀ t, ∃ f, ∀ᶠ i in l, Bound (s i - f) t) :
    ∃ f, ∀ t, ∀ᶠ i in l, Bound (s i - f) t := by
  classical
  obtain ⟨z,hz⟩ := h 0
  have hex (i : ι) : ∃ u, Bound (s i - z) 0 → (bd C).map u = s i - z := by
    by_cases hi : Bound (s i - z) 0
    · exact (bound_integral hi).imp (fun _ h _ => h)
    · exact ⟨0, fun h => (hi h).elim⟩
  choose u hu using hex
  have hd (d : ℝ) : ∃ v, ∀ᶠ i in l, (win d).map (u i) = v := by
    obtain ⟨y,hy⟩ := h (-d)
    obtain ⟨j,hj,kj⟩ := (hz.and hy).exists
    refine ⟨(win d).map (u j), (hz.and hy).mono ?_⟩
    rintro i ⟨hi,ki⟩
    rw [← bound_win_sub, hu i hi, hu j hj]
    simpa using ki.sub kj
  choose v hv using hd
  let g : Mor A B := FB.mkMor v (by
    intro d e he
    obtain ⟨i,hi,ki⟩ := ((hv d).and (hv e)).exists
    rw [← hi, ← ki]
    exact down_nat (u i) he)
  refine ⟨z + (bd C).map g, fun t => (hz.and (hv (-t))).mono ?_⟩
  rintro i ⟨hi,ki⟩
  rw [← sub_sub, ← hu i hi, ← neg_neg t, bound_win_sub]
  exact ki

end OAI.NumberTheory.Langlands.BF
