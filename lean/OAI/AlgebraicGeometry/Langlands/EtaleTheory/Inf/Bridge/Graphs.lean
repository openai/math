module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge.Return
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-!
# One graph via the projective line
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge

open CategoryTheory NumberTheory.Langlands.AG Space QC ProjSpace

variable {R Ω : Type} [CommRing R] [Field Ω]

def liftA (x : R →+* Ω) (a : Ω) (i : Bool) :
    ProjSpace.Chart (spec R) i (.of ℤ Ω) :=
  ⟨(sp x).app (𝟙 _),fun _ ↦ a⟩

def mark (x : R →+* Ω) (a : Ω) (i : Bool) :=
  (chart _ i).app (liftA x a i)

lemma frame_ext {X : Spc} {A : CommAlgCat.{0} ℤ} {p q : ProjSpace X Bool A}
    (h : p.base = q.base)
    (v : (O1 X Bool).Frame p) (w : (O1 X Bool).Frame q)
    (e : A ≃ₗ[A] A)
    (hw : ∀ j, e (v.coeff ((coord X j).eval p)) = w.coeff ((coord X j).eval q)) :
    p = q :=
  point_ext_frame h ⟨v.coeffL.trans e⟩ w hw

lemma chart_ext {X : Spc} {A : CommAlgCat.{0} ℤ}
    (p : ProjSpace.Chart X true A) (q : ProjSpace.Chart X false A)
    (h : p.1 = q.1) (e : A ≃ₗ[A] A)
    (hp : e (p.2 ⟨false,by decide⟩) = 1)
    (hq : e 1 = q.2 ⟨true,by decide⟩) :
    (chart X true).app p = (chart X false).app q := by
  refine frame_ext (p := (chart X true).app p) (q := (chart X false).app q)
    h (ProjSpace.Chart.frame p) (ProjSpace.Chart.frame q) e ?_
  intro j
  cases j <;> rw [ProjSpace.Chart.coeff_frame_self,ProjSpace.Chart.coeff_frame_ne _ (by decide)]
  exact hp
  exact hq

lemma swap (x : R →+* Ω) (a : Ω) (ha : a ≠ 0) :
    mark x a⁻¹ true = mark x a false := by
  let A := CommAlgCat.of ℤ Ω
  let mul : A ≃ₗ[A] A :=
    { toFun := fun z ↦ z*a
      invFun := fun z ↦ z*a⁻¹
      left_inv := fun z ↦ show z*a*a⁻¹ = z from mul_inv_cancel_right₀ ha z
      right_inv := fun z ↦ show z*a⁻¹*a = z from inv_mul_cancel_right₀ ha z
      map_add' := fun _ _ ↦ add_mul ..
      map_smul' := fun _ _ ↦ mul_assoc .. }
  exact chart_ext (liftA x a⁻¹ true) (liftA x a false) rfl mul
    (inv_mul_cancel₀ ha) (one_mul _)

lemma liftA_value (x : R →+* Ω) (a : Ω) (i : Bool) :
    a ∈ zone (ofPoint (liftA x a i)) := by
  let j : {j // j ≠ i} := ⟨!i, by cases i <;> decide⟩
  refine ⟨AffSpace.coord _ j,?_⟩
  change (AffSpace.coord _ j).eval ((ofPoint (liftA x a i)).app (𝟙 _)) = _
  rw [ofPoint_id]
  rfl

lemma cover (F : GeoFld) (X : Spc) (t : spec F ⟶ ProjSpace X Bool) :
    ∃ i v, v ≫ chart X i = t := by
  let e : (spec F).Pt ≃ₜ PrimeSpectrum F := ptSpec _
  obtain ⟨i,h⟩ := cover_chart X (ptMap t (e.symm default))
  refine ⟨i,(openImm_chart X i).exists_lift t ?_⟩
  rintro _ ⟨p,rfl⟩
  rwa [show p = e.symm default from e.injective (Subsingleton.elim _ _)]

lemma proper (X : Spc) : Proper (π X Bool) :=
  Grass.Build.proper (free_hasRank X Bool).isBundle.isFinite _

def exampleY (x : R →+* Ω) (a : Ω) : Model x :=
  ⟨_,π _ Bool,properChart (proper _),ofPoint (mark x a false), by
    rw [ofPoint_comp]; exact ofPoint_app_id (sp x)⟩

public lemma graphs (x : R →+* Ω) : Graphs x := by
  intro a
  by_cases ha : a = 0
  · subst a
    refine ⟨.self _ _,fun _ t ↦ ⟨.self _ _,⟨t,rfl⟩,fun b h ↦ .inl ?_⟩⟩
    obtain rfl := Finset.mem_singleton.mp h
    exact Subring.zero_mem _
  refine ⟨exampleY x a,fun F t ↦ ?_⟩
  obtain ⟨i,v,e⟩ := cover F _ t
  let b := if i then a⁻¹ else a
  have eq : mark x b i = mark x a false := by
    cases i
    · rfl
    · exact swap x a ha
  refine ⟨⟨_,_,zarChart (openImm_chart _ i),ofPoint (liftA x b i),
    (ofPoint_comp ..).trans (congrArg ofPoint eq)⟩,⟨v,e⟩,fun c h ↦ ?_⟩
  rw [Finset.mem_singleton.mp h]
  cases i
  · exact .inl (liftA_value ..)
  · exact .inr (liftA_value ..)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.Bridge
