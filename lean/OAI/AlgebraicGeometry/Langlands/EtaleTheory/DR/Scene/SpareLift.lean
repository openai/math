module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene.Printed
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Forms.Coproduct

/-! # Adjoining an extra affine factor to the excision certificate -/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene

open CategoryTheory NumberTheory.Langlands.AG TensorProduct

variable {K : Type} [Field K] {V X Y : Over (spec K)}

abbrev coef (a : Die V) : Algebra K a.Ω :=
  ((Forms.C a.f).comp a.f).toAlgebra' (fun _ => Forms.C_comm _ _)

lemma bar_smul (a : Die V) (b : Die X) (g : X ⟶ V) (r : K) (x) :
    a.bar b g (a.f r • x) = b.f r • a.bar b g x := by
  rw [Forms.map_form_smul, Die.over]

variable (a : Die V)

lemma prod_eq (b : Die X) (c : Die Y) {i : Y ⟶ V} {j : Y ⟶ X}
    (sq : IsPullback i.left j.left V.hom X.hom) :
    letI := coef a; letI := coef b
    ∃ e : a.Ω ⊗[K] b.Ω ≃+ c.Ω, ∀ m x, e (m ⊗ₜ x) = a.bar c i m * b.bar c j x := by
  let := coef a
  let := coef b
  let := coef c
  let := a.f.toAlgebra
  let := b.f.toAlgebra
  let := c.f.toAlgebra
  let := (a.res c i).toAlgebra
  let := (b.res c j).toAlgebra
  have : IsScalarTower K a.A c.A := .of_algebraMap_eq (fun r => (a.over c i r).symm)
  have : IsScalarTower K b.A c.A := .of_algebraMap_eq (fun r => (b.over c j r).symm)
  have : IsScalarTower K a.A a.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K b.A b.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsPushout K a.A b.A c.A :=
    CommRingCat.isPushout_iff_isPushout.mp (a.pushout b.toPlot c.toPlot _ _ _ _ sq)
  let e := (Algebra.IsPushout.equiv K a.A b.A c.A).toRingEquiv
  have he m x : e (m ⊗ₜ x) = a.res c i m * b.res c j x :=
    Algebra.IsPushout.equiv_tmul K a.A b.A c.A _ _
  obtain ⟨L,hL⟩ := Forms.decode (Forms.D_const a.f) (Forms.D_const b.f)
    _ _ _ e he (fun r => (b.over c j r).symm) (a.allows c i) (b.allows c j)
  let m : a.Ω →ₗ[K] c.Ω := { a.bar c i with map_smul' := bar_smul a c i }
  let x : b.Ω →ₗ[K] c.Ω := { b.bar c j with map_smul' := bar_smul b c j }
  let F := TensorProduct.lift (((LinearMap.mul K c.Ω).compl₂ x).comp m)
  have k : Function.Bijective F := by
    constructor
    · refine Function.LeftInverse.injective (g := L) fun t => ?_
      induction t with
      | add _ _ m n => rw [map_add,map_add,m,n]
      | tmul => exact hL ..
    · exact Forms.prod_span (a.allows c i) (b.allows c j) e he
        F.toAddMonoidHom.range (fun m x => ⟨m ⊗ₜ x,rfl⟩)
  exact ⟨AddEquiv.ofBijective F k,fun _ _ => rfl⟩

def sparePad {p : Y ⟶ V} {f : Y ⟶ X} (w : IsPullback p.left f.left V.hom X.hom)
    (s : Stretch f) :
    letI := coef a
    Pad K a.Ω s.a.Ω s.a'.Ω :=
  letI := coef a
  { act r := .mk' (fun x => s.a.f r • x) (fun _ _ => smul_add ..)
    add m := .mk' (fun x => a.bar s.a' (s.q' ≫ p) m * s.a.bar s.a' s.g x) (by
      intros; rw [map_add, mul_add])
    ok := by
      have u := s.pb.paste_horiz w
      rw [Over.w] at u
      let := coef s.a
      exact ⟨inferInstance, fun _ _ => rfl, prod_eq a s.a s.a' (i:=s.q' ≫ p) u⟩ }

public lemma Printed.spare {S : Scene X} {T : Scene Y} (h : Printed S)
    {p : Y ⟶ V} {f : Y ⟶ X} (w : IsPullback p.left f.left V.hom X.hom)
    (v : IsAffine V.left) (c : Cart S T f) (y : IsAffine Y.left) : Printed T := by
  obtain ⟨a⟩ := Die.exists_of v
  let := coef a
  have : Module.Free K a.Ω := Module.Free.of_divisionRing _ _
  have : Module.Flat K a.Ω := Module.Flat.of_free
  refine Roller.printed ⟨sparePad a w,?_⟩ c h y
  intro s t i i' l r u
  refine ⟨bar_smul s.a t.a i, fun m x => ?_⟩
  change s.a'.bar t.a' i' (a.bar s.a' (s.q' ≫ p) m * s.a.bar s.a' s.g x) =
    a.bar t.a' (t.q' ≫ p) m * t.a.bar t.a' t.g (s.a.bar t.a i x)
  rw [map_mul,Die.bar_bar,←Category.assoc,r,Die.bar_bar,u,Die.bar_bar]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
