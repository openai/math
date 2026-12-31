module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.CutExact
public import OAI.NumberTheory.Langlands.AG.QC.Line.PowIso
import OAI.NumberTheory.Langlands.AG.ProjSpace.Frame
import OAI.NumberTheory.Langlands.AG.Sections

/-!
# Cutting by a hyperplane

Standard hyperplane as the cut by a regular section, and lifting sections
of twists.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace ProjSpace

open QC

variable {k : Type} [CommRing k] (X : Space k) (n : ℕ)

def truncate : free X (Fin (n + 1)) ⟶ free X (Fin n) :=
  freeLift (Fin.cases 0 (freeGen X))

def insert : free X (Fin n) ⟶ free X (Fin (n + 1)) :=
  freeLift (fun i => freeGen X i.succ)

variable {A : CommAlgCat.{0} k}

lemma truncate_zero (x : X A) :
    (truncate X n).app x ((freeGen X 0).eval x) = 0 := by
  rw [truncate,freeLift_app,Fin.cases_zero]
  rfl

lemma truncate_succ (x : X A) (i : Fin n) :
    (truncate X n).app x ((freeGen X i.succ).eval x) = (freeGen X i).eval x := by
  rw [truncate,freeLift_app,Fin.cases_succ]

lemma insert_app (x : X A) (i : Fin n) :
    (insert X n).app x ((freeGen X i).eval x) = (freeGen X i.succ).eval x :=
  freeLift_app _ _ _

lemma truncate_surj : Surjective (truncate X n) := by
  intro A x m
  have : (truncate X n).appL x ∘ₗ (insert X n).appL x = LinearMap.id :=
    (freeBasis _ x).ext (fun i => by
      rw [freeBasis_apply,LinearMap.comp_apply,Hom.appL_apply,Hom.appL_apply,
        insert_app,truncate_succ]; rfl)
  exact ⟨_, LinearMap.congr_fun this m⟩

/-- Hyperplane inserting a zero coordinate at the start. -/
def hyper : ProjSpace X (Fin n) ⟶ ProjSpace X (Fin (n + 1)) :=
  Grass.pre 1 (truncate_surj X n)

lemma hyper_π : hyper X n ≫ π _ _ = π _ _ := rfl

lemma hyper_closed [Grass.API] : ClosedImm (hyper X n) :=
  Grass.closedImm_pre ..

abbrev O (d : ℤ) : QC (ProjSpace X (Fin n)) :=
  ((O1 X (Fin n)).pow d).sheaf

abbrev first : (O1 X (Fin (n + 1))).sheaf.Sec := coord X 0

def hyperIso :
    (pull (hyper X n)).obj (O1 X _).sheaf ≅ (O1 X _).sheaf :=
  Grass.preIso ..

lemma hyper_range (x : ProjSpace X (Fin (n + 1)) A) :
    x ∈ Set.range (hyper X n).app ↔ (first X n).eval x = 0 := by
  rw [hyper, Grass.mem_range_pre, ← Grass.ker_q]
  constructor
  · intro h
    exact h (show ((freeGen X 0).eval x.base) ∈ _ from truncate_zero X n x.base)
  · intro h
    let q : ((free X (Fin (n + 1))).obj x.base) →ₗ[A] (O1 X _).sheaf.obj x :=
      (Grass.q _ _).appL x
    have : q ∘ₗ (insert X n).appL x.base ∘ₗ (truncate X n).appL x.base = q := by
      refine (freeBasis _ x.base).ext (Fin.cases ?_ (fun i => ?_))
      · rw [LinearMap.comp_apply,LinearMap.comp_apply,freeBasis_apply,
          show (truncate X n).appL _ _ = 0 from truncate_zero .., map_zero,map_zero]
        exact h.symm
      · rw [LinearMap.comp_apply,LinearMap.comp_apply,freeBasis_apply,
          Hom.appL_apply,Hom.appL_apply,truncate_succ,insert_app]
    intro v (hv : (truncate X n).appL _ v = 0)
    change q v = 0
    rw [← this,LinearMap.comp_apply,LinearMap.comp_apply,hv,map_zero,map_zero]

lemma hyperIso_coord (i : Fin n) :
    ((coord X i.succ).pull (hyper X n)).map (hyperIso X n).hom = coord X i := by
  refine Sec.ext fun A x => ?_
  have h := congrArg (fun g => Hom.app g x ((freeGen X i.succ).eval x.base))
    (Grass.preIso_hom (r := 1) (truncate_surj X n))
  change _ = (Grass.q _ _).app x ((truncate X n).app x.base _) at h
  rw [truncate_succ] at h
  exact h

/-- Each coordinate section is regular. -/
lemma regular {ι : Type} (i : ι) : (O1 X ι).Regular (coord X i) := by
  classical
  intro A _ x
  obtain ⟨e⟩ := Line.Frame.nonempty (O1 X ι) x
  obtain ⟨j,hj⟩ := isUnit_coords e
  by_cases h : j = i
  · subst j
    exact ⟨A,𝟙 _,x,e,(ProjSpace X ι).map_id _,hj.isRegular⟩
  let B := CommAlgCat.of k (Polynomial A)
  let φ : A ⟶ B := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Polynomial A))
  let ψ : B ⟶ A := CommAlgCat.ofHom ((Polynomial.aeval (coords e i)).restrictScalars k)
  have eψ (r : A) : ψ (φ r) = r :=
    (Polynomial.aeval (coords e i)).commutes r
  have eφψ : φ ≫ ψ = 𝟙 A := by ext; exact eψ _
  let v : ι → B := fun l => if l = i then Polynomial.X else φ (coords e l)
  have hj' : IsUnit (v j) := by
    rw [show v j = φ (coords e j) from ite_eq_right h]
    exact hj.map φ.hom
  obtain ⟨y,d,hb,hd⟩ := exists_coords (X.map φ x.base) v
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j,rfl⟩) hj')
  refine ⟨B,ψ,y,d,?_,?_⟩
  · have hb' : X.map ψ y.base = x.base := by rw [hb, ← X.map_comp,eφψ,X.map_id]
    apply point_ext_coords hb' (e := d.map ψ rfl) (e' := e)
    funext l
    rw [coords_map,hd]
    unfold v
    split
    · subst l
      exact Polynomial.aeval_X _
    · exact eψ _
  · change IsRegular (coords d i)
    rw [hd, show v i = Polynomial.X from ite_eq_left rfl]
    exact Polynomial.isRegular_X

def hyperPowIso (d : ℤ) :
    (pull (hyper X n)).obj (O X (n+1) d) ≅ O X n d :=
  ((O1 X _).pull (hyper X n)).powIso (O1 X _) (hyperIso X n) d

/-- Sections lift from the hyperplane in all relevant degrees over an affine. -/
lemma sections_lift (f : X ⟶ Spec A) [IsIso f] (hn : 0 < n)
    (d : ℤ) (hd : -(n : ℤ) < d)
    (s : ((pull (hyper X n)).obj (O X (n+1) d)).Sec) :
    ∃ t : (O X (n+1) d).Sec, t.pull (hyper X n) = s := by
  have inj : Function.Injective (Sec.map (hyperPowIso X n d).hom) := by
    intro _ _ e
    simpa only [← Sec.map_comp,Iso.hom_inv_id,Sec.map_id] using
      congrArg (Sec.map (hyperPowIso X n d).inv) e
  rcases lt_or_ge d 0 with h|h
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have : Subsingleton (O X n d).Sec := sec_subsingleton_of_neg h
    exact ⟨0,inj (Subsingleton.elim _ _)⟩
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le h
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨p,hp⟩ := (evalPolyOverLinear_bijective (Fin n) f d).surjective
    (s.map (hyperPowIso X n d).hom)
  refine ⟨(O1 X _).evalPolyOver (π X _ ≫ f) (fun i : Fin n => coord X i.succ) _ p.2, inj ?_⟩
  erw [← hp, Line.pull_evalPolyOver]
  erw [Line.map_powIso_evalPolyOver]
  erw [← Category.assoc,hyper_π, funext (hyperIso_coord X n)]
  rfl

end ProjSpace
end OAI.NumberTheory.Langlands.AG
