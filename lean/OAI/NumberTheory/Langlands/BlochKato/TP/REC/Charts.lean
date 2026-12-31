module

public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Step
public import OAI.NumberTheory.Langlands.BlochKato.TP.REC.Classify

/-!
# Transport on incidence and width growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open Studio Fabric.Op

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {K L : Set D} {a b c r s t r' s' : D} {J : Type}
  {C : AddSubmonoid D}

variable {d e d' e' z : ℕ → D} {M : Set D}

lemma restrict_trans (h : F.Covers K L) (k : F.Covers L M) (u : Port F J K d) :
    restrict k (restrict h u) = restrict (h.trans k) u := by
  apply Subtype.ext
  funext n j
  have eq : (k.map (d n)).comp (h.map _) = (h.trans k).map _ := by
    ext x
    exact h.map_trans k (d n) x
  rw [restrict_val, restrict_val, restrict_val, ← LinearMap.comp_apply,
    ← DC.Hom.comp_H, eq]

lemma restrict_inc (h : F.Covers K L) (u : Port F J ∅ d) :
    restrict h (inc F K u) = inc F L u :=
  restrict_trans _ _ _

lemma restrict_grow (h : F.Covers K L) (p : Climb d d') (u : Port F J K d) :
    restrict h (grow p u) = grow p (restrict h u) :=
  Subtype.ext (funext fun n => funext fun _ => cov_up h (p.le n) _)

lemma inc_grow (K : Set D) (p : Climb d d') (u : Port F J ∅ d) :
    inc F K (grow p u) = grow p (inc F K u) :=
  restrict_grow _ _ _

variable [Fintype J] {f : Mat F J K r}

lemma Step.grow
    (p : Climb d d') (q : Climb e e')
    (tr : ∀ n m b, d n + b ≤ e m → d' n + b ≤ e' m)
    {u : Port F J K d} {v : Port F J K e}
    (h : Step C f u v) :
    Step C f (grow p u) (grow q v) := by
  intro m
  obtain ⟨n,_,g,w,k,h⟩ := h m
  refine ⟨n,_,g,tr _ _ _ w,k,?_⟩
  change mh _ _ _ (fun j => (F.up K (p.le n)).H 1 (u.val n j)) =
    (fun j => (F.up K (q.le m)).H 1 (v.val m j))
  rw [mh_pre, ← h, mh_post]

lemma same_assoc (C : AddSubmonoid D)
    (h : Mat F J K t) (g : Mat F J K s) (f : Mat F J K r) :
    Same C (mcomp h (mcomp g f)) (mcomp (mcomp h g) f) := by
  rw [mcomp_assoc]
  exact Same.pay _ _ (by rw [add_assoc, sub_self]; exact C.zero_mem)

variable [DecidableEq J]

lemma triangle_same (f : Mat F J K r) (g : Mat F J K s)
    (g' : Mat F J K s') (h : Mat F J K t)
    (tri : Same C (mcomp g' f) h)
    (flip : Same C (mcomp g g') (mid F K J)) :
    Same C (mcomp g h) f := by
  refine ((Same.refl g).comp tri.symm).trans ((same_assoc ..).trans ?_)
  refine (flip.comp (Same.refl f)).trans ?_
  rw [mid_mcomp]
  exact (Same.pay _ _ (by simp)).symm

lemma Step.back
    (anti : Antitone d) (anti' : Antitone e) (strong : Strong C F K)
    {u : Port F J K d} {v : Port F J K e}
    (h : Step C f u v) {g : Mat F J K s}
    (feasible : Feasible C g e d)
    (flip : Same C (mcomp g f) (mid F K J)) :
    Step C g v u := by
  obtain ⟨w, hw⟩ := feasible.step anti' strong v
  have eq : w = u := Step.unique anti strong ((hw.comp h).same flip) (Step.id _)
  exact eq ▸ hw

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
