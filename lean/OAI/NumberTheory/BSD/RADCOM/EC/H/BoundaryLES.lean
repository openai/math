module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Comparison
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Boundary
public import OAI.NumberTheory.BSD.RADCOM.EC.H.LES

/-!
# Construction of boundary maps and long exact sequence
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}


namespace Cech

variable (V : Bundle X m) (T : κ → X.Sub)

/-- Comparison from cohomology of a Čech complex (avoiding the
`HC` wrapper). -/
def compare (n : ℕ) : (complex V T).H n →ₗ[A] V.H n :=
  (toH V T n).comp (equiv V T n).symm.toLinearMap

def cls (n : ℕ) : (complex V T).Z n →ₗ[A] V.H n :=
  (toH V T n).comp (cl V T n)

variable {T}

lemma compare_bijective (h : Atlas T) (n : ℕ) : Bijective (compare V T n) :=
  (toH_bijective V h n).comp (equiv V T n).symm.bijective

variable {V} {n : ℕ}

lemma compare_cl (z : (complex V T).Z n) :
    compare V T n ((complex V T).cl n z) = cls V T n z := rfl

variable [X.Admissible]

lemma cls_ref (h : BasicCover T) {S : ι → X.Sub} (k : BasicCover S)
    {g : ι → κ} (r : Refines S T g) (z : (complex V T).Z n) :
    cls V S n ((cxRef V r).z n z) = cls V T n z := by
  rw [cls,LinearMap.comp_apply,←ref_cl,toH_ref h k]; rfl

lemma cls_map (h : BasicCover T) {P : Bundle X p} {a : Matrix p m X.Fn}
    (ha : a ∈ V.hom P) (z : (complex V T).Z n) :
    cls P T n ((cxMap T ha).z n z) = Bundle.Hmap ha n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←map_cl,toH_map h]; rfl

lemma cls_pull [Y.Admissible] (h : BasicCover T) (u : Y ⟶ X) (z : (complex V T).Z n) :
    cls _ _ n ((cxPull V T u).z n z) = V.Hpull u n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←pull_cl,toH_pull h]; rfl

lemma cls_base (h : BasicCover T) (φ : A →+* B) (z : (complex V T).Z n) :
    cls _ _ n ((cxBase V T φ).z n z) = V.Hbase φ n (cls V T n z) := by
  rw [cls,LinearMap.comp_apply,←base_cl,toH_base h]; rfl

end Cech

namespace Bundle

open Cech
variable {V : Bundle X m} {P : Bundle X p} {a : Matrix p m X.Fn}
variable {W : ι → Space A} {Q : ∀ i, Bundle (W i) q} {b : ∀ i, Matrix q p (W i).Fn}
variable {ha : a ∈ V.hom P} {u : ∀ i, W i ⟶ X}
  {hb : ∀ i, b i ∈ (P.pull (u i)).hom (Q i)}
variable {T : κ → X.Sub} {n : ℕ}

namespace ChartSESFamily

lemma admissible (e : ChartSESFamily ha u hb) [X.Admissible] (i) :
    (W i).Admissible :=
  (e.affine i).admissible

lemma ses (e : ChartSESFamily ha u hb) (h : Atlas T) :
    Cx.SES (cxMap T ha) (Cx.piMap (fun i => cxPre (u i) (hb i) T)) where
  inj n := by
    intro x y hxy
    funext w
    apply e.injective (chart_meet h w)
    exact congrFun hxy w
  ex n z := by
    constructor
    · intro hz
      have k (w : Word κ (n+1)) : ΓpreFamilyOn u hb (meet T w) (z w) = 0 :=
        funext fun i => congrFun (congrFun hz i) w
      choose y hy using fun w => (e.exact (chart_meet h w) _).mp (k w)
      exact ⟨y,funext hy⟩
    · rintro ⟨y,rfl⟩
      funext i w
      exact congrFun ((e.exact (chart_meet h w) (ΓmapOn ha _ (y w))).mpr ⟨_,rfl⟩) i
  surj n z := by
    choose y hy using fun w => e.surjective (chart_meet h w) (fun i => z i w)
    exact ⟨y,funext fun i => funext fun w => congrFun (hy w) i⟩

lemma exists_les (e : ChartSESFamily ha u hb) (h : Atlas T) :
    ∃ δ, LES (Hmap ha) (HpreFamily u hb) δ ∧
      ∀ n x y, BoundaryOn ha u hb T x y ↔ δ n x = y := by
  have := h.admissible
  have ad := e.admissible
  refine (e.ses h).pi_les (Hmap ha) (HpreFamily u hb)
    (compare V T) (compare P T) (fun i => compare (Q i) _)
    (compare_bijective _ h) (compare_bijective _ h)
    (fun i => compare_bijective _ (atlas_pull h (e.affine i))) ?_ ?_
    (fun n => cls _ _ n) (fun i n => cls _ _ n)
    (fun _ _ => compare_cl _) (fun _ _ _ => compare_cl _)
  · intro n x
    obtain ⟨z,rfl⟩ := (complex V T).cl_surj n x
    rw [Cx.Map.h_cl,compare_cl,compare_cl,cls_map h.toBasicCover]
  · intro i n y
    obtain ⟨z,rfl⟩ := (complex P T).cl_surj n y
    rw [Cx.Map.h_cl,compare_cl,compare_cl]
    change Hmap (hb i) n (P.Hpull (u i) n (cls _ _ _ z)) = _
    rw [←cls_pull h.toBasicCover,←cls_map (basic_pull h.toBasicCover _)]
    rfl

lemma unique_on (e : ChartSESFamily ha u hb) (h : Atlas T)
    {x : ∀ i, (Q i).H n} {y y'}
    (k : BoundaryOn ha u hb T x y) (k' : BoundaryOn ha u hb T x y') : y = y' := by
  obtain ⟨_,_,δ⟩ := e.exists_les h
  exact ((δ n x y).mp k).symm.trans ((δ n x y').mp k')

end ChartSESFamily

lemma read_pre {Y : Space A} {D : Bundle Y q} {b : Matrix q p Y.Fn}
    (u : Y ⟶ X) (hb : b ∈ (P.pull u).hom D)
    (d : (complex P T).obj n) (w : Word κ (n+1)) {R} (x : Y R)
    (hx : meet (Cech.pull T u) w x) :
    read ((cxPre u hb T).f n d) w x hx =
      b.map (Fn.eval x) * read d w (u x) hx :=
  read_map ((cxPull P T u).f n d) w x hx hb

variable {x : ∀ i, (Q i).H n} {y : V.H (n+1)}
variable [X.Admissible]

lemma BoundaryOn.ref [∀ i, (W i).Admissible]
    (k : BoundaryOn ha u hb T x y)
    {ρ : Type} {S : ρ → X.Sub} {g : ρ → κ}
    (hT : BasicCover T) (hS : BasicCover S) (r : Refines S T g) :
    BoundaryOn ha u hb S x y := by
  obtain ⟨c,d,z,hd,hc,hx,hy⟩ := k
  refine ⟨(cxRef V r).z _ c, (cxRef P r).f _ d,
    fun i => (cxRef _ (r.pull (u i))).z _ (z i), ?_, ?_,
    fun i => (cls_ref (basic_pull hT _) (basic_pull hS _) _ _).trans (hx i),
    (cls_ref hT hS _ _).trans hy⟩
  · intro i
    rw [Cx.Map.z_val,←hd]
    exact cochain_ext fun _ _ _ _ => by rw [read_pre,read_ref,read_ref,read_pre]
  · rw [Cx.Map.z_val,Cx.Map.commute,←hc]
    exact cochain_ext fun _ _ _ _ => by rw [read_map,read_ref,read_ref,read_map]

namespace ChartSESFamily

lemma unique (e : ChartSESFamily ha u hb) (h : Atlas T)
    {y'} (k : BoundaryOn ha u hb T x y) (k' : BoundaryFamily ha u hb x y') : y = y' := by
  have := e.admissible
  obtain ⟨ρ,S,hS,k'⟩ := k'
  have a := h.inf hS
  exact e.unique_on a
    (k.ref h.toBasicCover a.toBasicCover (g := Prod.fst) (fun _ => inf_le_left))
    (k'.ref hS a.toBasicCover (g := Prod.snd) (fun _ => inf_le_right))

private lemma spec (e : ChartSESFamily ha u hb) (h : Atlas T) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) ∧
      (∀ n, RepresentsBoundary ha u hb n (boundaryFamily ha u hb n)) ∧
      (∀ n x y, BoundaryOn ha u hb T x y ↔ boundaryFamily ha u hb n x = y) := by
  obtain ⟨δ,les,hδ⟩ := e.exists_les h
  have hrep (n) : RepresentsBoundary ha u hb n (δ n) := by
    intro x y
    exact ⟨fun k => e.unique h ((hδ n x _).mpr rfl) k,
      fun eq => ⟨_,T,h.toBasicCover,(hδ n x y).mpr eq⟩⟩
  have eq : boundaryFamily ha u hb = δ := by
    funext n
    exact LinearMap.ext fun x =>
      ((boundaryModel ha u hb n).rep ⟨_,hrep n⟩ x _).mp ((hrep n x _).mpr rfl)
  exact eq.symm ▸ And.intro les ⟨hrep,hδ⟩

lemma les_core (e : ChartSESFamily ha u hb) :
    LES (Hmap ha) (HpreFamily u hb) (boundaryFamily ha u hb) :=
  (e.spec (atlas_fam X)).1

lemma family_iff (e : ChartSESFamily ha u hb) :
    BoundaryFamily ha u hb x y ↔ boundaryFamily ha u hb n x = y :=
  (e.spec (atlas_fam X)).2.1 n x y

lemma on_iff (e : ChartSESFamily ha u hb) (h : Atlas T) :
    BoundaryOn ha u hb T x y ↔ boundaryFamily ha u hb n x = y :=
  (e.spec h).2.2 n x y

end ChartSESFamily
end Bundle
end OAI.NumberTheory.BSD.RADCOM.AG
