module

public import OAI.NumberTheory.Langlands.BlochKato.Window
public import OAI.NumberTheory.Langlands.BlochKato.Section.Covariant
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Valid.SunRay
import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.FilmSun
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
import OAI.NumberTheory.Langlands.ConeContraction
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Covariance tracks solar images, interactions and views
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Scope

open Combinatorics.Langlands

variable {L W : Type} [CompleteLattice L] [Ranked L] [Lattice W]
  [RoomAPI] {R : Scope L W} (h : R.Valid)
  {G : Type} [Group G] [MulAction G L] [MulAction G W]

namespace Induces

open Langlands

variable [a : MulAction G R.Room] (c : R.Covariant G) (k : R.Induces G a)

include k

omit [RoomAPI] [MulAction G L] in
theorem continuous (g : G) : Continuous (g • · : R.Room → R.Room) :=
  (isometry_iff_dist_eq.mpr (k.dist_smul g)).continuous

include h c

theorem base (g : G) (t) : g • (shift 0 t : R.Room) = shift 0 t := by
  rw [← h.fm.pt_base, k.smul_pt]
  exact congrArg R.pt ((c g).base t)

theorem rankAction : RankAction G R.Room := by
  constructor
  · intro g
    have f (x y : R.Room) : g • (x ⊓ y) = g • x ⊓ g • y := by
      have ci := (BTMetric.lipschitz_inf (X := R.Room)).continuous
      refine (isClosed_eq ((k.continuous g).comp ci)
        (ci.comp (((k.continuous g).comp continuous_fst).prodMk
          ((k.continuous g).comp continuous_snd)))).closure_subset_iff.mpr ?_
          ((h.fm.dense_pt.prod h.fm.dense_pt) (x,y))
      rintro ⟨_,_⟩ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
      dsimp only [Function.comp_apply, Function.comp_def]
      simp only [Set.mem_ofPred]
      rw [← h.fm.pt_inf hu hv, k.smul_pt, k.smul_pt, k.smul_pt]
      exact (congrArg R.pt ((c g).inf u v)).trans
        (h.fm.pt_inf ((c g).sees hu) ((c g).sees hv))
    intro x y hxy
    exact le_of_inf_eq (by rw [← f, inf_eq_left.mpr hxy])
  · intro g x
    refine h.fm.dense_pt.induction ?_ (isClosed_eq
      (BTMetric.continuous_rk.comp (k.continuous g)) BTMetric.continuous_rk) x
    rintro _ ⟨u,hu,rfl⟩
    rw [k.smul_pt, h.fm.rk_pt hu, h.fm.rk_pt ((c g).sees hu)]
    exact (c g).height hu

variable [CutOK L] [RankAction G L] [SunAPI]

theorem strip (g : G) (a b x) :
    g • h.prism.strip a b x = h.prism.strip a b (g • x) := by
  rcases lt_or_ge a b with lt|ge
  · let := Ranked.metricSpace L
    refine h.dense.induction ?_
      (isClosed_eq ((k.continuous g).comp (h.cont_strip lt))
        ((h.cont_strip lt).comp (RankAction.isometry L g).continuous)) x
    intro x hx
    rw [h.prism_strip lt.le hx, k.smul_pt, h.prism_strip lt.le ((c g).good hx)]
    exact congrArg R.pt ((c g).strip ..)
  · rw [Prism.strip_le_case _ ge, Prism.strip_le_case _ ge, k.base h c]

variable [ActsOnScores G]

theorem sun_le (g : G) (x : Score2 L) :
    R.sun (g • x) ≤ g • R.sun x := by
  have := k.rankAction h c
  refine (h.sends _).le fun a b => ?_
  rw [Score2.toScore_smul, Score.ge_smul,
    ← k.strip h c, ← k.base h c g a, ← RankAction.sup]
  exact RankAction.mono g ((h.sends x).strip_le a b)

theorem sun (g : G) (x : Score2 L) :
    R.sun (g • x) = g • R.sun x := by
  have := k.rankAction h c
  refine le_antisymm (k.sun_le h c ..) ?_
  simpa using RankAction.mono g (k.sun_le h c g⁻¹ (g • x))

omit [ActsOnScores G] in
theorem color (g : G) (w) (x) :
    g • (R.color w x).val.val = (R.color w (g • x)).val.val := by
  simpa only [Prism.strip_eq_shift _ (w := w) (sub_zero w.val), shift_zero, h.rect_prism]
    using k.strip h c g 0 w.val x

theorem dist_view (g : G) (w) (x y : Score2 L) :
    dist (R.view w (g • x)) (R.view w (g • y)) =
      dist (R.view w x) (R.view w y) := by
  have := k.rankAction h c
  have e : (R.view w (g • x)).pairLaw (R.view w (g • y)) =
      (R.view w x).pairLaw (R.view w y) := by
    refine Score.pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
    simp only [Score.pairLaw_real_Ici_prod_Ici, (h.vf w).ge, Score2.toScore_smul, Score.ge_smul]
    rw [← mul_right_inj' w.prop.ne', BTWin.len_eq, BTWin.len_eq]
    simp only [Weight.val_inf, RankIcc.val_inf,
      ← k.color h c, ← RankAction.inf, RankAction.rk_smul]
  rw [Score2.dist_eq, Score2.dist_eq, Score.d2, Score.d2, e]

theorem tracks : R.Tracks G where
  pt g u := (k.smul_pt ..).symm
  sun := k.sun h c
  J g x p := by
    refine tendsto_nhds_unique (h.J_lim _ _) ((h.J_lim _ _).congr (fun t => ?_))
    have e : dilate t (g • x) = g • dilate t x :=
      ((Score2.isometry_smul g).dilate (Score2.smul_zero g) t x).symm
    rw [e, k.sun h c, pairing, pairing]
    conv_rhs => rw [← k.smul_zero g]
    simp only [k.dist_smul]
  dist_view := k.dist_view h c

end Induces

include h in
theorem Valid.tracks [CutOK L] [RankAction G L] [SunAPI] [ActsOnScores G] [ActionAPI]
    (c : R.Covariant G) :
    letI := R.liftAction G
    R.Tracks G :=
  letI := R.liftAction G
  (h.induced G c.invariant).tracks h c

end Section.Scope

end OAI.NumberTheory.Langlands.BlochKato
