module

public import OAI.NumberTheory.Langlands.AG.EulerBase
public import OAI.NumberTheory.Langlands.AG.PB.Quotient

/-!
# Grassmann section cut as an operational identity

Globally normalize a section cut on Grassmann bundles (used to normalize
the diagonal in the projective bundle theorem).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC.Sec Op

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [FlatAPI k] [TotalChowAPI k]
variable {X Y Z T : Space k}

open QC Grass

namespace ZeroEuler

variable {E : QC X} {n : ℕ}

omit [ChowBM k] [Biv (Space k)] [Orientation k] [FlatAPI k] [TotalChowAPI k] in
private lemma total_iso {F : QC X} (e : E ≅ F) : IsIso (totalMap e.hom) := by
  refine ⟨totalMap e.inv, ?_, ?_⟩
  · exact Space.hom_ext fun _ x => congrArg (Sigma.mk _) (inv_hom_app e _ x.2)
  · exact Space.hom_ext fun _ x => congrArg (Sigma.mk _) (hom_inv_app e _ x.2)

lemma unit_iso (he : E.HasRank n) {r l m t : ℕ} {F : QC Y} (hF : F.HasRank t)
    {d : X ⟶ Y} {p : Y ⟶ X} {s : F.Sec}
    {f : T ⟶ Y} {a : X ⟶ T}
    (hp : BFlat p r) (w : d ≫ p = 𝟙 X)
    (sq : IsPullback d d (z F) s.toTotal)
    (hf : BSmooth f l) (ha : a ≫ f = d)
    (e : (QC.pull f).obj F ≅ (QC.pull (f ≫ p)).obj E)
    (hb : BFlat (totalLift (f ≫ p) ((s.pull f).map e.hom)) m) :
    (flatOp p).thenAs ((zeroEuler F).base sq) w = Op.unit X := by
  obtain ⟨Z, g, i, u⟩ := obtain_pb d f
  have eg : i ≫ f ≫ p = g := by
    rw [← Category.assoc, ← u.w, Category.assoc, w, Category.comp_id]
  subst g
  obtain ⟨a', ha', -⟩ := u.exists_lift (𝟙 X) a (by rw [ha, Category.id_comp])
  let G := (QC.pull f).obj F
  let j := (s.pull f).toTotal
  have left : IsPullback i i (z G) j := by
    refine .of_right ?_ ?_ (zero_pullback f F)
    · change IsPullback (i ≫ f) _ _ (f ≫ s.toTotal)
      rw [← u.w]
      exact u.paste_horiz sq
    · apply (isPullback_total f F).hom_ext
      · change (i ≫ f) ≫ z F = i ≫ f ≫ s.toTotal
        rw [← u.w]
        exact (u.paste_horiz sq).w
      · rfl
  let k' : G.total ⟶ E.total := totalMap e.hom ≫ totalPull (f ≫ p) E
  have c : IsPullback k' G.totalProj E.totalProj (f ≫ p) := by
    have := total_iso e
    have h : IsPullback (totalMap e.hom) G.totalProj _ (𝟙 T) :=
      IsPullback.of_horiz_isIso (f := QC.totalProj _) ⟨rfl⟩
    exact h.paste_horiz (isPullback_total (f ≫ p) E)
  have right : IsPullback (f ≫ p) (z G) (z E) k' := by
    refine .of_bot (.id_vert _) ?_ c
    exact Space.hom_ext fun _ x => congrArg (Sigma.mk _) (e.hom.app_zero x).symm
  apply unit_after he hp w hf u ha' (b := j ≫ k') hb rfl (left.paste_horiz right)
  rw [← base_base _ right left, base he c right, ← pull hF f, base_base, base_base]
  simp only [u.w]
  rfl

end ZeroEuler

namespace PB

open ZeroEuler

variable (k) in
/-- Flatness of total-space maps on surjections of bundles. -/
def FlatTotal : Prop :=
  ∀ ⦃X : Space k⦄ ⦃M N : QC X⦄ ⦃m n : ℕ⦄ ⦃g : M ⟶ N⦄,
    M.HasRank m → N.HasRank n → Surjective g → ∃ d, BFlat (totalMap g) d

lemma section_cut (so : SurjOpen k) (ft : FlatTotal k)
    (E R : Bund X) (L : QC X)
    {m n r t : ℕ} (he : E.obj.HasRank m) (hr : R.obj.HasRank n) (hL : L.HasRank r)
    (p : E.obj ⟶ L) (hp : Surjective p) (i : R.obj ⟶ E.obj)
    (hi : ∀ ⦃A⦄ (x : X A), Function.Injective (i.app x))
    (h : ∀ ⦃A⦄ (x : X A), Function.Exact (i.app x) (p.app x))
    (hπ : BFlat (π E.obj r) t) :
    (flatOp (π E.obj r)).thenAs
        ((zeroEuler (cutBundle E R r)).base (section_pb E R L hL p hp i h))
        (show sectionMap E L hL p hp ≫ π E.obj r = 𝟙 X from rfl) =
      Op.unit X := by
  have hc : (cutBundle E R r).HasRank (n*r) :=
    HasRank.homObj (hr.pull _) (hasRank_Q _ _)
  have h₁ : (homObj R L).HasRank (n*r) := HasRank.homObj hr hL
  have h₂ : (homObj E L).HasRank (m*r) := HasRank.homObj he hL
  have h₃ : (target E L r).HasRank (r*r) :=
    HasRank.homObj (hasRank_Q _ _) (hL.pull _)
  obtain ⟨T, j, hj, ho, hs, a, ha⟩ := torsor E L hL p hp so
  obtain ⟨e, eq⟩ := compare E R L hL i j hs
  obtain ⟨d, hd⟩ := ft h₂ h₁ (restriction_surjective E R L hL p hp i hi h)
  have hf : BSmooth (back E L j) _ := hj.bsmooth.comp h₃.bsmooth
  refine unit_iso (m := 0+d) (s := sigma E R i r) h₁ hc hπ rfl _ hf ha e ?_
  rw [eq]
  exact ho.bsmooth.flat.comp hd

end PB
end OAI.NumberTheory.Langlands.AG
