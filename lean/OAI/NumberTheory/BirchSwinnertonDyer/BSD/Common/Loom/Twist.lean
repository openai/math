module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Loom.Warps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

/-! The estimates for twists, given a finite map to the projective line. -/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.Loom

open Ctx Sch

variable {R S : Type} [CommRing R] [CommRing S] {X : Sch R}
variable {C : Ctx X} {w : C.Code}
variable {Y : Sch R}

open Polynomial Filter

/-- Restriction to the locus t ≠ 0 on an affine. -/
lemma on_localization [X.Aff] (u : Y ⟶ X) (t : X.Func)
    (hinj : ∀ {S} [CommRing S] (f : R →+* S), Function.Injective (u.app f))
    (h : ∀ {S} [CommRing S] {f : R →+* S} (x : X.pt f),
      x ∈ Set.range (u.app f) ↔ IsUnit (X.eval x t))
    (ho : Orbital (walk t)) :
    Y.Aff ∧ Shore (walk t) (walk (u.pullFun t)) u.pullFun.toLinearMap := by
  let L := Localization.Away t
  let i := algebraMap X.Func L
  let x := X.map i rfl X.gpt
  have ex : X.eval x = i := by simp [x,Sch.eval_map]
  obtain ⟨y,ey⟩ := (h x).mpr (by rw [ex]; exact IsLocalization.Away.algebraMap_isUnit t)
  have test (T : Type) [CommRing T] (b : R →+* T) (j : L →+* T) (e) :
      X.eval (u.app b (Y.map j e y)) = j.comp i := by
    rw [u.naturality, ey, Sch.eval_map, ex]


  have a : Univ y := by
    rw [univ_iff]
    intro T _ b
    constructor
    · rintro ⟨j,hj⟩ ⟨k,hk⟩ e
      change Y.map _ _ _ = Y.map _ _ _ at e
      refine Subtype.ext (IsLocalization.ringHom_ext (.powers t) ?_)
      change j.comp i = k.comp i
      rw [← test _ b j hj, ← test _ b k hk,e]
    · intro v
      let j : L →+* T := IsLocalization.Away.lift t ((h _).mp ⟨v,rfl⟩)
      have eq : j.comp i = X.eval (u.app _ v) :=
        RingHom.ext fun _ => IsLocalization.Away.lift_eq t ((h _).mp ⟨v,rfl⟩) _
      refine ⟨⟨j,by rw [← RingHom.comp_assoc, eq, Sch.eval_over]⟩, hinj _ (Sch.eval_injective ?_)⟩
      exact (test _ b j _).trans eq
  have res (s : X.Func) : Y.eval y (u.pullFun s) = i s := by
    rw [Sch.eval_pullFun, ey, ex]
  refine ⟨a.aff,ho,(fun _ => map_mul u.pullFun _ _),?_,?_⟩
  · intro s hs
    obtain ⟨n,e⟩ := IsLocalization.Away.exists_of_eq t (show i s = i 0 by
      rw [← res, map_zero]
      rw [AlgHom.toLinearMap_apply] at hs
      rw [hs,map_zero])
    refine eventually_atTop.mpr ⟨n,fun m hm => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, m=k+n := ⟨m-n,by omega⟩
    simp [walk, pow_add, e]

  · intro z
    obtain ⟨n,s,e⟩ := IsLocalization.Away.surj t (Y.eval y z)
    change _ * i t ^ n = i s at e
    refine eventually_atTop.mpr ⟨n,fun m hm => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, m=k+n := ⟨m-n,by omega⟩
    refine ⟨t^k*s,a.bijective.1 ?_⟩
    rw [AlgHom.toLinearMap_apply,res,map_mul,map_pow, ← e]
    simp only [walk, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply,
      map_mul,map_pow,res]
    rw [pow_add]
    ac_rfl

namespace Twist

abbrev base (R : Type) [CommRing R] (i : Bool) := (PS.coord R i).basicOpen

variable (R) (i : Bool)

def star : (base R i).obj.pts (Polynomial R) :=
  PS.ChartPt.of (fun j => if j=i then 1 else Polynomial.X) (by simp)

abbrev z {S : Type} [CommRing S] {f : R →+* S} (x : (base R i).obj.pt f) : S :=
  PS.ChartPt.z (i := i) x (!i)

lemma star_eq {f : R →+* S} (j : Polynomial R →+* S) (h : j.comp (algebraMap R _) = f)
    (x : (base R i).obj.pt f) :
    (base R i).obj.map j h (star R i) = x ↔ j Polynomial.X = z R i x := by
  have e : z R i ((base R i).obj.map j h (star R i)) = j Polynomial.X := by
    change ((PS.ChartPt.map (i := i) _ j).z _) = _
    simp [star]

  rw [← e]
  refine ⟨congrArg _,fun ee => PS.ChartPt.ext (i := i) fun k hk => ?_⟩
  obtain rfl : k = !i := by cases k <;> cases i <;> simp_all
  exact ee

lemma sun : Univ (star R i) := by
  rw [univ_iff]
  intro S _ f
  constructor
  · rintro ⟨j,hj⟩ ⟨k,hk⟩ h
    refine Subtype.ext (Polynomial.ringHom_ext ?_ ?_)
    · exact fun r => DFunLike.congr_fun (hj.trans hk.symm) r
    · exact ((star_eq R i j hj _).mp h).trans ((star_eq R i k hk _).mp rfl).symm
  · intro x
    refine ⟨⟨eval₂RingHom f (z R i x), RingHom.ext (fun _ => eval₂_C ..)⟩, ?_⟩
    exact (star_eq ..).mpr (eval₂_X ..)

def equator : (base R i).obj.Func :=
  (sun R i).algEquiv.symm Polynomial.X

lemma read_eq {f : R →+* S} (x : (base R i).obj.pt f) :
    (base R i).obj.eval x (equator R i) = z R i x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ((univ_iff.mp (sun R i)) f).2 x
  rw [Sch.eval_map_apply, equator, ← Univ.algEquiv_apply (sun R i), AlgEquiv.apply_symm_apply]
  exact (star_eq ..).mp rfl


variable {R i}
variable (u : X ⟶ PS R Bool)

abbrev arm (i : Bool) := (base R i).pull u
abbrev chart (i : Bool) := (base R i).restrict u
abbrev heart := arm u false ⊓ arm u true

lemma joint {f : R →+* S} (x : X.pt f) (i : Bool) :
    (heart u).contains x ↔ (arm u i).contains x ∧ (arm u (!i)).contains x := by
  cases i <;> simp [heart,and_comm]

abbrev link (i : Bool) : (heart u).obj ⟶ (arm u i).obj :=
  OpenSub.inclusion (by cases i <;> simp [heart])

def t (i : Bool) := (chart u i).pullFun (equator R i)


variable (hu : IsFinite u.scheme.left)
include hu

lemma arm_result (i : Bool) :
    (arm u i).obj.Aff ∧ Orbital (walk (t u i)) := by
  have hf : IsFinite (chart u i).scheme.left :=
    MorphismProperty.of_isPullback ((base R i).restrict_square u).scheme hu
  have := (sun R i).aff
  have := Sch.Aff.scheme (base R i).obj
  have : (arm u i).obj.Aff := ⟨isAffine_of_isAffineHom (chart u i).scheme.left⟩
  refine ⟨this, orbital_algebra
    ((chart u i).pullFun.comp (sun R i).algEquiv.symm.toAlgHom) ?_⟩
  exact RingHom.Finite.comp
    ((IsFinite.SpecMap_iff _).mp ((Sch.prop_pullFun _ _).mp hf))
    (RingHom.Finite.of_surjective _ (sun R i).algEquiv.symm.surjective)

lemma heart_result (i : Bool) :
    (heart u).obj.Aff ∧ Shore (walk (t u i)) (walk ((link u i).pullFun (t u i)))
      (link u i).pullFun.toLinearMap := by
  obtain ⟨ha,ho⟩ := arm_result u hu i
  refine on_localization _ _ (fun _ _ _ h => Subtype.ext (congrArg (fun x => x.val) h)) ?_ ho
  intro S _ f x
  rw [t,Sch.eval_pullFun,read_eq]
  let z : PS.ChartPt i S := (chart u i).app f x
  rw [← show ((arm u (!i)).contains x.val) ↔ IsUnit _ from z.coords.inChart_iff (!i)]
  exact ⟨by rintro ⟨y,rfl⟩; exact ((joint u _ i).mp y.2).2,
    fun h => ⟨⟨x.val,(joint u _ i).mpr ⟨x.2,h⟩⟩,rfl⟩⟩

omit hu in
lemma pair :
    (link u false).pullFun (t u false) * (link u true).pullFun (t u true) = 1 := by
  refine Sch.func_ext fun {S} _ {f} x => ?_
  let z (i : Bool) : PS.ChartPt i S := (chart u i).app _ ((link u i).app _ x)
  rw [map_mul,map_one,Sch.eval_pullFun,Sch.eval_pullFun,t,t,Sch.eval_pullFun,Sch.eval_pullFun,
    read_eq,read_eq]
  exact ((z false).coords.cross (z true).coords true false).trans (by simp)

def gate : Gate X where
  arm := arm u
  heart := heart u
  meet := rfl
  cov := ⟨inferInstance, inferInstance, fun x => by
    obtain ⟨_ | _,h⟩ := PS.Point.exists_inChart (u.app _ x)
    · exact .inl ⟨⟨x,h⟩,rfl⟩
    · exact .inr ⟨⟨x,h⟩,rfl⟩⟩
  arm_aff i := (arm_result u hu i).1
  heart_aff := (heart_result u hu false).1

def shuttle : Shuttle (gate u hu) where
  t := t u
  unit := pair u
  shore i := (heart_result u hu i).2

abbrev hyper := (PS.hyperplane R Bool).pull u
abbrev signpost (i : Bool) := (PS.coord R i).pull u

omit hu in
lemma images (r : C.Recipe (hyper u)) (p : X.Arg) (s : C p) :
    PS.Point.Coords (u.app _ p.x) (fun i => Ctx.read s (r.ink (signpost u i))) :=
  PS.Point.coords_frame _ (r.app s)

omit hu in
lemma ratio (r : C.Recipe (hyper u)) (i : Bool) :
    C.rinse (heart u).ι (r.ink (signpost u (!i))) =
      (C.pull (heart u).ι).oil ((link u i).pullFun (t u i)) *
      C.rinse (heart u).ι (r.ink (signpost u i)) := by
  apply Palette.ext
  intro p s
  let z : PS.ChartPt i p := (chart u i).app _ ((link u i).app _ p.x)
  rw [map_mul,read_oil, Arg.eval, Sch.eval_pullFun,t,Sch.eval_pullFun,read_eq]
  exact ((z.z_self ▸ one_mul _ : _ = _).symm).trans
    (z.coords.cross (images u r (p.push (heart u).ι) s) i (!i))

def lamp (r : C.Recipe (hyper u)) : Lamp (shuttle u hu) r.weight where
  x i := r.ink (signpost u i)
  tone _ := r.tone _
  unit i := isUnit_of_read _ fun {p} s =>
    ((images u r (p.push (arm u i).ι) s).inChart_iff i).mp p.x.property
  ratio := ratio u r

end Twist

end BSD.Common.Loom

end OAI.NumberTheory.BirchSwinnertonDyer
