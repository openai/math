module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Tuple
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Key
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Reindex

/-!
# Theta coordinates along a mirror
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

open ED

section

variable {X Y : Space k} (L : QC.Line X) (M : QC.Line Y)
    {ι : Type} {R : CommAlgCat.{0} k}

lemma tuple_map (e : X ≅ Y) (h : L.cls = Pic.pull e.hom M.cls)
    (x : X R) (u : ι → R) : Tuple L x u → Tuple M (e.hom.app x) u := by
  obtain ⟨d⟩ := (L.cls_eq_iff (M.pull e.hom)).mp h
  rintro ⟨b, f, rfl⟩
  exact change_vec (M := M) e d b f

lemma tuple_iso (e : X ≅ Y) (h : L.cls = Pic.pull e.hom M.cls)
    (x : X R) (u : ι → R) : Tuple L x u ↔ Tuple M (e.hom.app x) u := by
  have h' : M.cls = Pic.pull e.inv L.cls := by
    rw [h, ← Pic.pull_comp, e.inv_hom_id]
    rfl
  refine ⟨tuple_map L M e h x u, fun ht => ?_⟩
  rw [← Space.inv_hom_app e x]
  exact tuple_map M L e.symm h' _ _ ht

end

namespace Key

variable [Curve] [OriginData] [Algebra K0 k] [Algebra K0 l]
    {σ : l ≃+* k} (w : Key σ) {R S : CommAlgCat.{0} k}

lemma line :
    (L2 k).cls = Pic.pull w.iso.hom ((L2 l).baseChange σ.toRingHom).cls := by
  obtain ⟨e⟩ := w.mirrors.line
  exact QC.Line.cls_eq (L := L2 k)
    (M := ((L2 l).baseChange σ.toRingHom).pull w.iso.hom) (QC.tensorIso e e)

lemma tuple_L2 (x : Ek k R) {ι : Type} (u : ι → R) :
    Tuple (L2 k) x u ↔ Tuple (L2 l) (w.app R x) u :=
  (tuple_iso _ _ w.iso w.line x u).trans (tuple_baseChange σ (L2 l) _ u)

lemma theta_coord [CurveLaw] (f : R ⟶ S) (p : RPt R) (u) :
    (BillAtom.theta k).Coord f p u ↔
      (BillAtom.theta l).Coord (restrictMap σ.toRingHom f) (w.pi R p) u := by
  erw [theta_coord_iff, theta_coord_iff]
  constructor
  · rintro ⟨x,rfl,t⟩
    refine ⟨w.app R x, (w.pi_of x).symm, ?_⟩
    rw [← w.natural]
    exact (w.tuple_L2 _ u).mp t
  · rintro ⟨y,hy,t⟩
    obtain ⟨x,rfl⟩ := (w.app R).surjective y
    rw [← w.natural] at t
    exact ⟨x, (w.pi R).injective ((w.pi_of x).trans hy), (w.tuple_L2 _ u).mpr t⟩

end Key

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
