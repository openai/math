module

public import OAI.NumberTheory.Langlands.AG.SectionCut
public import OAI.NumberTheory.Langlands.AG.PB.Twist

/-!
# Upgrading Euler normalization from rank one

Split off a line quotient. Euler of a bundle has an expression in terms of
Euler of subbundle and quotient bundle, by formal properties of orientations.
Hence for purposes of the normalization the only specific geometry of cuts
needed as input is rank one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC Grass Op ZeroEuler

variable {k : Type} [Field k]

namespace PB

section geometry

variable {X : Space k} {E F G : QC X}
    {i : E ⟶ F} {p : F ⟶ G}

lemma total_pb (h : Short i p) :
    IsPullback E.totalProj (totalMap i) (z G) (totalMap p) := by
  refine isPullback_of_app ?_ ?_ ?_
  · exact Space.hom_ext fun _ x => congrArg (Sigma.mk _) (((h _).2.1 _).mpr ⟨x.2,rfl⟩).symm
  · rintro A ⟨x,v⟩ ⟨y,w⟩ _ e
    obtain ⟨rfl,e⟩ := Sigma.mk.inj e
    exact congrArg (Sigma.mk _) ((h _).1 e.eq)
  · rintro A x ⟨y,v⟩ e
    obtain ⟨rfl,e⟩ := Sigma.mk.inj e
    obtain ⟨w,rfl⟩ := ((h x).2.1 _).mp e.eq.symm
    exact ⟨⟨x,w⟩, rfl, rfl⟩

lemma zero_total (i : E ⟶ F) :
    z E ≫ totalMap i = z F :=
  Space.hom_ext fun _ x => congrArg (Sigma.mk _) (i.app_zero x)

private lemma zero_iso (he : E.HasRank 0) : IsIso (z E) := by
  refine ⟨E.totalProj, rfl, Space.hom_ext fun _ x => ?_⟩
  have := (he x.1).subsingleton
  exact congrArg (Sigma.mk x.1) (Subsingleton.elim (0 : E.obj x.1) x.2)

end geometry

variable [ChowBM k] [Biv (Space k)] [Orientation k]

variable (k) in
/-- Euler normalization at one rank, universally. -/
def EulerRank (n : ℕ) : Prop :=
  ∀ ⦃X : Space k⦄ ⦃E : QC X⦄, E.HasRank n →
    ∀ s : E.Sec, (euler s).overall = chern E n

variable [FlatAPI k] [TotalChowAPI k] [ProperCancel (Space k)]
  {X Y : Space k} {E F G : QC X} {m n r : ℕ}

private lemma overall_base_euler (he : E.HasRank n) (s : E.Sec) (f : Y ⟶ X) :
    A.pull f (euler s).overall = (euler (s.pull f)).overall := by
  rw [overall_euler he, overall_euler (he.pull f), overall_pull he,
    ← A.pull_comp, ← A.pull_comp]
  rfl

omit [ProperCancel (Space k)] in
lemma factor_zeroEuler (ft : FlatTotal k)
    (he : E.HasRank n) (hf : F.HasRank m) (hg : G.HasRank r)
    {i : E ⟶ F} {p : F ⟶ G} (h : Short i p) :
    ((zeroEuler G).base (total_pb h)).thenAs (zeroEuler E) (zero_total i) =
      zeroEuler F := by
  obtain ⟨d, hp⟩ := ft hf hg (g := p) (fun _ x => (h x).2.2)
  apply hf.bsmooth.strong.cancel (rep hf) (QC.Sec.toTotal_proj 0)
  rw [← assoc _ _ _ hf.bsmooth.rep ((rep hg).base (total_pb h)) (rep he)
    (show totalMap i ≫ _ = E.totalProj from rfl) (QC.Sec.toTotal_proj 0),
    cut (p := F.totalProj) hg hp (total_pb h) rfl, then_zeroEuler he, then_zeroEuler hf]

variable [ChernAPI k]

lemma EulerRank.overall (h : EulerRank k n) (he : E.HasRank n) :
    (zeroEuler E).overall = A.pull E.totalProj (chern E n) :=
  (overall_taut he).symm.trans
    ((h (he.pull _) E.taut).trans (chern_pull he.isBundle _ n))

private lemma rank_zero : EulerRank k 0 := by
  intro X E he s
  apply top_euler he
  rw [chern_zero he.isBundle, map_one]
  have := zero_iso he
  have eq : zeroEuler E = flatOp (z E) := by
    apply he.bsmooth.strong.cancel (rep he) (QC.Sec.toTotal_proj 0)
    rw [then_zeroEuler he, flatOp_thenAs he.bsmooth.flat (BSmooth.iso _).flat,
      flatOp_id]
  rw [eq, flatOp_iso]
  apply A.ext
  intro T _ u x
  obtain ⟨_,_,_,t⟩ := obtain_pb (z E) u
  rw [map_one, A.cap_apply, overall, post_act _ (ZeroEuler.proper he) (.id _) _ t
    (Category.comp_id _) t, BEquiv.push_op]
  rfl

private lemma step (ft : FlatTotal k) (L : Line X)
    (he : E.HasRank n) (hf : F.HasRank (n+1))
    {i : E ⟶ F} {p : F ⟶ L.sheaf} (h : Short i p)
    (hr : EulerRank k n) (hl : EulerRank k 1) (s : F.Sec) :
    (euler s).overall = chern F (n+1) := by
  have ae : (zeroEuler E).overall =
      A.pull (totalMap i) (A.pull F.totalProj (chern E n)) := by
    rw [← A.pull_comp]
    exact hr.overall he
  apply top_euler hf
  rw [← factor_zeroEuler ft he hf L.isLine h,
    overall_thenAs _ _ ((ZeroEuler.proper L.isLine).base (total_pb h)) (ZeroEuler.proper he) ae,
    ← pull_overall _ (ZeroEuler.proper L.isLine) (total_pb h), hl.overall L.isLine,
    ← A.pull_comp, chern_top L he hf.isBundle h, map_mul]
  exact mul_comm _ _

lemma rank_all (split : Split k) (ft : FlatTotal k) (hl : EulerRank k 1) (n : ℕ) :
    EulerRank k n := by
  induction n with
  | zero => exact rank_zero
  | succ n ih =>
    intro X E he s
    apply split he
    rw [overall_base_euler he, ← chern_pull he.isBundle]
    exact step (n := n) ft (ProjB.O1 E) (Grass.hasRank_K 1 he)
      (he.pull _) (short_grass E 1) ih hl _

lemma eulerAPI (split : Split k) (ft : FlatTotal k) (hl : EulerRank k 1) :
    EulerAPI k where
  top he := rank_all split ft hl _ he

end PB
end OAI.NumberTheory.Langlands.AG
