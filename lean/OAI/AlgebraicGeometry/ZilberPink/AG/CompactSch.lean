module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Relative SNC compactification over projective targets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence Limits

lemma compactify_over {k : Type} [Field k] [CharZero k] {A B : SchFT k}
    (f : A ⟶ B) (h : Smooth A.π) (q : IsQuasiProjective A.π) (p : IsProjective B.π) :
    ∃ (T : SchFT k) (u : A ⟶ T) (g : T ⟶ B)
        (n : ℕ) (D : Fin n → T.X.IdealSheafData),
      IsProjective T.π ∧ _root_.AlgebraicGeometry.IsReduced T.X ∧
      IsOpenImmersion u.hom ∧ u ≫ g = f ∧
      T.π.SNC D ∧ (∀ y : T.X, y ∈ range u.hom ↔ ∀ i, y ∉ (D i).support) := by
  have : IsQuasiProjective (f.hom ≫ B.π) := by rwa [f.over]
  obtain ⟨I,_,j,_⟩ := (IsQuasiProjective.of_comp f.hom B.π).embedding
  let p' : B.X ⨯ PSpace I ⟶ _ := prod.fst ≫ B.π
  have hp : IsProjective p' := by unfold p'; infer_instance
  have := hp.isQuasiProjective p'
  have e : prod.lift f.hom j ≫ p' = A.π := by
    unfold p'
    rw [← Category.assoc,prod.lift_fst,f.over]
  have := Resolution.assemblyStep
  obtain ⟨M,a,r⟩ := Resolution.resolve (prod.lift f.hom j) p' (by rwa [e])
  have hpM := r.projective_comp hp
  have := hpM.isProper M.π
  have : IsSFT M.π := {}
  let T : SchFT k := ⟨M.Y,M.π⟩
  let u : A ⟶ T := ⟨M.j,M.over.trans e⟩
  let g : T ⟶ B := ⟨a ≫ prod.fst,by rw [Category.assoc]; exact r.over⟩
  refine ⟨T,u,g,_,M.V,hpM,Smooth.isReduced M.π,M.openImm,?_,M.snc,M.range⟩
  apply SFT.Hom.ext
  change M.j ≫ a ≫ prod.fst = f.hom
  rw [← Category.assoc,r.comm,prod.lift_fst]

end OAI.AlgebraicGeometry.ZilberPink.AG
