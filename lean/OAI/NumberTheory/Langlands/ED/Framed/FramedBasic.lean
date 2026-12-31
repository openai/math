module

public import OAI.NumberTheory.Langlands.ED.FramedLaw

/-! # Naturality of the point of a frame -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG Division LineData QC.Line.Frame

namespace Framed

variable [Curve] [OriginData] [LineData] [Division] [Realize]
variable {k : Type} [Field k] [Algebra K0 k] {R : Type} [CommRing R] [Algebra k R]
variable {d : Type} [Fintype d]
variable {S : Type} [CommRing S] [Algebra k S]

lemma Matches.map {p : Framed k d R} {x b} (h : p.Matches x b)
    (f : R →ₐ[k] S) (φ : overK0 k R ⟶ overK0 k S) (hφ : ∀ r, φ r = f r)
    {y} (hy : (TE d).map φ x = y) :
    (p.map f).Matches y (fun W => (b W).map φ hy) := by
  intro W V a
  rw [eval_map, entry_map, hφ, h]

lemma point_map' [FramedLaw] (p : Framed k d R) (f : R →ₐ[k] S)
    (φ : overK0 k R ⟶ overK0 k S) (hφ : ∀ r, φ r = f r) :
    (p.map f).point = (TE d).map φ p.point :=
  (p.point_matches.choose_spec.map f φ hφ rfl).point

lemma point_map [FramedLaw] (p : Framed k d R) (f : R →ₐ[k] S) :
    (p.map f).point =
      (TE d).map (restrictMap (algebraMap K0 k) (CommAlgCat.ofHom f)) p.point :=
  point_map' _ _ _ (fun _ => rfl)

lemma Matches.of_pull {e : Type} [Fintype e] {p : Framed k d R} {x b} (h : p.Matches x b)
    (T : Matrix e d GaussRat) (q : Framed k e R)
    (hq : ∀ {W V : Width e} (a : Division.Arrow W V), q.eval a = p.eval (Division.pull T a)) :
    ∃ c, q.Matches ((TE.change T).app x) c := by
  let c (W : Width e) : ((L W).pull (TE.change T)).Frame x :=
    (b (W.pull T)).transport (pullIso T W).symm
  refine ⟨fun W => (c W).unpull _, ?_⟩
  intro W V a
  rw [hq, h, realize_pull]
  rfl

lemma point_of_pull [FramedLaw] {e : Type} [Fintype e] (p : Framed k d R)
    (T : Matrix e d GaussRat) (q : Framed k e R)
    (hq : ∀ {W V : Width e} (a : Division.Arrow W V), q.eval a = p.eval (Division.pull T a)) :
    q.point = (TE.change T).app p.point :=
  (p.point_matches.choose_spec.of_pull T q hq).choose_spec.point

end Framed

end OAI.NumberTheory.Langlands.ED
