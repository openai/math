module

public import OAI.NumberTheory.Langlands.Bose.Route
import OAI.NumberTheory.Langlands.Bose.Forest.ForestLimit

/-!
# Two-path coverage

A route supplies one additive path for each choice of a tap per edge.
Their maximum profile covers the route profile. Apply forest insertion
to all such paths from the two routes together.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Route

open Tensor Forest

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A]
  {σ : Stage Space K} {s : Back Space K A} {x : Sheet Space A} {y : A}
  {C D : Route}

private def paths (C : Route) (j : ∀ i, (C.f i).I) : Fan Space :=
  ⟨C.I, fun i => (C.f i).e (j i)⟩

private theorem has_path (h : C.Has σ s x y) (j) :
    Forest.Path (paths C j) σ 0 s x y := by
  obtain ⟨u, sum, k⟩ := h
  exact ⟨u, sum, (fun _ ne => (ne rfl).elim), fun i => k i _ ((C.f i).mem (j i))⟩

private theorem hit (C : Route) (z) : ∃ j, C.prof z ≤ low (paths C j) z := by
  choose j hj using fun i => (C.f i).exists_index z
  obtain ⟨i, hi⟩ := bottleneck (paths C j) z
  exact ⟨j, hi.symm ▸ (C.prof_le i z).trans_eq (hj i)⟩

/-- Two routes cover an added fan up to max of route profiles. -/
public theorem two (hd : σ.Euclidean)
    (cv : C.Has σ s x y) (dv : D.Has σ s x y)
    {F : Fan Space} (hl : F.prof 0 < max (C.prof 0) (D.prof 0)) :
    Pays σ.p s x (F.sheet σ.b y) (excess σ.b F.prof (C.prof ⊔ D.prof)) := by
  classical
  let P := Sum.elim (paths C) (paths D)
  have le : C.prof ⊔ D.prof ≤ profile P := by
    intro z
    obtain ⟨j, hj⟩ := hit C z
    obtain ⟨k, hk⟩ := hit D z
    exact max_le (hj.trans (le_profile P (.inl j) z)) (hk.trans (le_profile P (.inr k) z))
  have lt : F.prof 0 < profile P 0 := hl.trans_le (le _)
  have h := Forest.insert (P := P) (.zero _) hd
    (Sum.forall.mpr ⟨has_path cv, has_path dv⟩) (fun _ => lt)
  rw [cutNu_zero] at h
  exact h.mono (excess_le _ ⟨F.pl, Forest.pl P, lt⟩
    ⟨F.pl, C.pl.max D.pl, hl⟩ (delta_le le_rfl le))

end OAI.NumberTheory.Langlands.Bose.Route
