module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictCompare
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Review
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.ReviewFiber
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.IntegralCrown
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Crown.CrownTools
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Zero

/-! # Integral base change -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function NumberTheory.Langlands.AG Space Site

variable [Concrete] [AffineSpreadLaw]

section

variable {X Y : Spc} [IsScheme Y] {f : X ⟶ Y} (hf : IntegralMap f)
  (A : Sh etale X) (q : etale.Pt Y)
include hf

private lemma fiber (n) : Bijective (A.fiber f q n) := by
  obtain ⟨L⟩ := StrictLocalization.exists_model (K := q.F) q.x
  apply L.fiber q A hf.affine.qcqsMap (pb.isPullback ..)
  exact StrictLocal.integral_compare L.q (hf.pb_snd _) (pb.isPullback ..) _ _

private lemma higher (i) :
    Subsingleton ((A.image f (i+1)).pt q) :=
  ⟨fun _ _ => (fiber hf A q _).1
    (((StrictLocal.geometric_crown (K := q.F) (hf.pb_snd q.x)).vanishes
      (A.pull (pb.fst f q.x)) i).allEq ..)⟩

private lemma detect (x y : (A.image f 0).pt q)
    (h : ∀ p e, A.reviewAt f p e x = A.reviewAt f p e y) :
    x = y := by
  let B := A.pull (pb.fst f q.x)
  obtain ⟨s,hs⟩ := B.enter_bijective.2 (A.fiber f q 0 x)
  obtain ⟨t,ht⟩ := B.enter_bijective.2 (A.fiber f q 0 y)
  suffices s = t from (fiber hf A q _).1 (by rw [← hs, ← ht, this])
  apply Crown.detect_all B
  intro z
  obtain ⟨a⟩ := (probe_point q.probe).1
  obtain ⟨g,⟨hg,hz⟩,-⟩ := StrictLocal.geometric_sections (K := q.F) (hf.pb_snd q.x) a z
  let p := g ≫ pb.fst _ _
  have e : p ≫ f = q.x := by
    rw [Category.assoc, pb.condition, ← Category.assoc, hg]; rfl
  have eg : pb.lift p (𝟙 _) e = g := pb.hom_ext rfl hg.symm
  refine ⟨⟨_,pb.lift p (𝟙 _) e⟩,?_,?_⟩
  · rw [eg, Pt.loc_eq (S := etale) ⟨_,g⟩ a]; exact hz
  · exact (A.reviewAt_fiber f q p e x s hs.symm).symm.trans
      ((h _ _).trans (A.reviewAt_fiber f q p e y t ht.symm))

private lemma interpolate {ι : Type 1} [Finite ι]
    (p : ι → etale.Pt X) (inj : Injective p) (e : ∀ i, (p i).map f = q) :
    Surjective (fun x i => A.reviewAt f (p i) (e i) x) := by
  obtain ⟨w,rfl⟩ : ∃ w : ι → {v // v ≫ f = q.x}, (fun i => Pt.mk _ (w i).val) = p := by
    choose w h using fun i => (q.bijective_fromLift f).2 ⟨p i,e i⟩
    exact ⟨w,funext fun i => congrArg Subtype.val (h i)⟩
  let r (i) : etale.Pt (pb f q.x) :=
    ⟨_,pb.lift (w i).1 (𝟙 _) (w i).2⟩
  have inj' : Injective (fun i => (r i).loc) := by
    intro i j h
    obtain ⟨a⟩ := (probe_point q.probe).1
    have hx : (r i).x = (r j).x :=
      (StrictLocal.geometric_sections (K := q.F) (hf.pb_snd _) a (r i).loc).unique
        ⟨rfl, ((r i).loc_eq a).symm⟩ ⟨rfl, (h.trans ((r j).loc_eq a)).symm⟩
    exact inj (congrArg (Pt.mk q.probe) (congrArg (· ≫ pb.fst _ _) hx))
  intro z
  let B := A.pull (pb.fst f q.x)
  obtain ⟨s,hs⟩ := (StrictLocal.geometric_crown (K := q.F)
    (hf.pb_snd _)).interpolate B r (fun _ => trivial) inj' z
  obtain ⟨x,hx⟩ := (fiber hf A q _).2 (B.enter s)
  exact ⟨x, funext fun i => (A.reviewAt_fiber f q _ (w i).2 x s hx).trans (hs i)⟩

end

public theorem integralBC : IntegralBC where
  integral h A q := fiber h A q
  higher h A i q := higher h A q i
  detect h A := detect h A _ _ _
  interpolate h A := interpolate h A _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
