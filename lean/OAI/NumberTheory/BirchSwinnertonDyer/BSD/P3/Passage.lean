module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Fold.FoldAdd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Omit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Range

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex SharedCat

variable {ι : Type*} [LinearOrder ι]
  {C : Type*} [Category* C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

variable {X Y : Finset ι ⥤ C}
  {A : Set ι} {d : ℤ} {J K : Finset ι}

/-- Projecting from bigger blocks preserves below-top cohomology. -/
def Omit (A : Set ι) (d : ℤ) (X : Finset ι ⥤ C) : Prop :=
  ∀ {J K : Finset ι} (h : J ⊆ K), (↑K : Set ι) ⊆ A → ∀ (i : ℤ), i < J.card + d →
    IsIso (homologyMap ((faceRes d h).app X) i)

omit [Abelian C] in
lemma isIso_iff_square {a b c d : C}
    {f : a ⟶ b} {g : a ⟶ c} {u : b ⟶ d} {v : c ⟶ d}
    [IsIso u] [IsIso g] (h : f ≫ u = g ≫ v) : IsIso f ↔ IsIso v := by
  constructor
  · intro _
    have : IsIso (g ≫ v) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left g v
  · intro _
    have : IsIso (f ≫ u) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right f u

lemma isIso_iff_larger_block
    (hX : Omit A d X) (hY : Omit A d Y) (h : J ⊆ K) (hK : (↑K : Set ι) ⊆ A)
    (f : X ⟶ Y) (i : ℤ) (hi : i < J.card + d) :
    IsIso (homologyMap ((faceCochain d J).map f) i) ↔
      IsIso (homologyMap ((faceCochain d K).map f) i) := by
  have := hX h hK i hi
  have := hY h hK i hi
  exact (isIso_iff_square (homologyMap_square ((faceRes d h).naturality f) i)).symm

end BSD.P3.Range

namespace BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Limits Stars SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n m : Node} {live : Set ℝ}
    {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    {F : C ⥤ D}

structure Venue.Rich (P : Venue live C n) : Prop where
  subdivision (M) : Subdivision (P.plain M)
  shrink (M) : AcyclicShrink (P.plain M)
  plump (M) : ∃ bw, PlumpTest (P.plain M) bw

namespace Venue.Rich

variable {P : Venue live C n} (v : P.Rich)
include v

lemma narrow (h : m ≤ n) : (P.narrowTo h).Rich where
  subdivision M := (v.subdivision M).restrict (Node.ok_mono h)
  shrink M := (v.shrink M).restrict (Node.ok_mono h)
  plump M := by
    obtain ⟨bw, k⟩ := v.plump M
    refine ⟨bw, fun J e he => k { e with good := fun s hs => (e.good s hs).mono h } he⟩

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [HasLimitsOfSize.{0, 0} D]

lemma fold (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (X : Transport n) : Nonempty (Fold F (X.system P)) :=
  Fold.nonempty ((X.subdivision P (v.subdivision _)).post F)

variable [AB5StarOfSize.{0, 0} D]

lemma omission (X : Transport n) {bw}
    (f : Fold F (X.system P)) (insert : AcyclicInsert (X.system P) (Real.log 2) bw) :
    Range.Omit live (-1) f.faces := by
  have k : Stable (X.system P) (n.base live) (Real.log 2) bw :=
    ⟨n.stage _, X.regular P (v.shrink _) (v.subdivision _), insert⟩
  intro J K e hK i hi
  exact f.limit.isIso_faceRes_H (k.post F) _ e hK i hi

lemma omission_station (X : Station n) (f : Fold F (X.transport.system P)) :
    Range.Omit live (-1) f.faces := by
  obtain ⟨bw, k⟩ := v.plump X.A
  exact v.omission _ f (X.insert_trim P (v.subdivision _) k _)

lemma omission_sharded (X : Transport n) {z} (h : X.Sharded z)
    (f : Fold F (X.system P)) :
    Range.Omit live (-1) f.faces := by
  obtain ⟨bw, k⟩ := v.plump X.A
  exact v.omission _ f (h.insert P (v.subdivision _) k _)


lemma cube (X : Transport n) {z} (h : X.Sharded z) (f : Fold F (X.system P))
    (B J : Finset ℝ) (hne : B.Nonempty) (hdj : Disjoint B J)
    (hB : (↑B : Set ℝ) ⊆ live) (hJ : (↑J : Set ℝ) ⊆ live)
    (i : ℤ) (hi : i < J.card) :
    ((cubeFr J).cochain
      ((show Monotone (fun s : Subsets J => B ∪ s.val)
          from fun _ _ g => Finset.union_subset_union le_rfl g).functor ⋙ f.faces)).ExactAt i := by
  obtain ⟨bw, k⟩ := v.plump X.A
  have u : Stable (X.system P) (n.base live) (Real.log 2) (fun i => bw i * z) :=
    ⟨n.stage _, X.regular P (v.shrink _) (v.subdivision _),
      h.insert P (v.subdivision _) k _⟩
  exact f.limit.cube_exact (u.post F) B J hne hdj hB hJ i hi

end Venue.Rich

namespace Transport.Hom

variable {X Y Z : Transport n} (f : X.Hom Y) (g : Y.Hom Z) (t : X.Hom Z)
  (P : Venue live C n)

/-- With no change of venue. -/
abbrev send : X.system P ⟶ Y.system P := f.systemMap (.refl P)

lemma send_comp (h : ∀ (B : Finset ℝ) i, i ∈ B → ∀ x,
    f.coeff B i x ≫ g.coeff B i x = t.coeff B i x) :
    f.send P ≫ g.send P = t.send P := by
  have e : (Venue.Flow.refl P).trans (.refl P) = .refl P :=
    Venue.Flow.ext (fun _ _ => Category.id_comp _)
  have w := f.trans_systemMap g (.refl P) (.refl P)
  rw [e] at w
  exact w.symm.trans ((f.trans g).systemMap_ext _ _ h)

lemma send_isIso (a : n.Site live) (c : Y.A ⟶ X.A)
    (l : ∀ x, f.coeff a.val.face a.val.root x ≫ c =
      X.turn a.val.face a.val.root a.val.root x)
    (r : ∀ x, Y.turn a.val.face a.val.root a.val.root x ≫ c ≫
        f.coeff a.val.face a.val.root x = Y.turn a.val.face a.val.root a.val.root x) :
    IsIso ((f.send P).app a) := by
  have k := f.slot P le_rfl a _ (.const c)
    (d := X.turn a.val.face a.val.root a.val.root) r
    (fun x => by rw [← Category.assoc, l]; exact X.idem a.val.root_mem x)
  exact k.isIso

end Transport.Hom

/-- Compose face arrows with cohomology on J. -/
abbrev collect (J : Finset ℝ) (z : ℤ) : (Finset ℝ ⥤ D) ⥤ D :=
  faceCochain (-1) J ⋙ HomologicalComplex.homologyFunctor D _ z

end BSD.P3.Raw

end OAI.NumberTheory.BirchSwinnertonDyer
