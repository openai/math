module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelFun

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen

open Common Plate CategoryTheory AlgebraicGeometry MvPolynomial Wall

variable {d : ℕ} {S K : Type} [CommRing S] [Field K]
variable (p : Specimen d ℂ)

namespace LevelSet

def level : box ℂ (d+1) ⟶ box ℂ 1 where
  app a x _ := eval₂ a x p.Q
  naturality f h x := funext fun _ => (evaluate _ x f h).symm

def unit : Sch.trivial ℂ ⟶ box ℂ 1 where
  app _ _ _ := 1
  naturality f _ _ := funext fun _ => (map_one f).symm

@[instance_reducible]
def space : Sch ℂ where
  pt a := {x // eval₂ a x p.Q = 1}
  map f h x := ⟨fun i => f (x.val i), by rw [← evaluate _ _ _ h,x.property,map_one]⟩
  representable := by
    refine SchemeModel.of_bijective (Sch.fiberProd (level p) unit)
      (fun _ x => ⟨(x.val,⟨⟩),funext fun _ => x.property⟩) (fun _ _ _ => rfl) ?_
    intro S _ f
    constructor
    · intro x y e
      exact Subtype.ext (congrArg (fun z => z.val.1) e)
    · rintro ⟨⟨x,_⟩,h⟩; exact ⟨⟨x,congrFun h 0⟩,rfl⟩

def tuple : space p ⟶ box ℂ (d+1) where
  app _ := Subtype.val
  naturality _ _ _ := rfl

theorem exhibits : Exhibits (p.Q - 1) (tuple p) where
  inj _ := Subtype.val_injective
  range := by
    intros; rw [eval₂_sub,eval₂_one,sub_eq_zero]
    exact ⟨by rintro ⟨x,rfl⟩; exact x.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩

variable {a : ℂ →+* S}

theorem eval (x : (space p).pt a) : MvPolynomial.eval x.1 (p.bc a).Q = 1 := by
  rw [bc_Q,eval_map,x.property]

theorem euler (x : (space p).pt a) :
    ∑ j, x.val j * eval₂ a x.val (pderiv j p.Q) = (branchDegree d : S) := by
  have e := (p.bc a).eval_euler x.val
  rw [eval p x,mul_one,bc_Q] at e
  simpa only [pderiv_map,eval_map] using e

theorem branch_unit (d : ℕ) (a : ℂ →+* S) : IsUnit (branchDegree d : S) := by
  rw [← map_natCast a]
  exact (Nat.cast_ne_zero.mpr (branchDegree_pos d).ne').isUnit.map _

theorem span (x : (space p).pt a) : Ideal.span (Set.range x.val) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _ ?_ (branch_unit d a)
  rw [← euler p x]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j,rfl⟩)

theorem smooth : SmoothOfRelativeDimension d (space p).scheme.hom := by
  apply smooth_of_fresh; intro K _ a x
  obtain ⟨i,hi⟩ : ∃ i, eval₂ a x.val (pderiv i p.Q) ≠ 0 := by
    by_contra! h
    exact (branch_unit d a).ne_zero (by rw [← euler p x]; simp [h])
  exact (exhibits p).fresh (i := i) x (by simpa)

end LevelSet

open LevelSet

/-- Cone slice $Q(x)=1$. -/
@[instance_reducible]
def T : QP ℂ :=
  .ofAffine (space p) (exhibits p).affine
    (by have := smooth p; exact SmoothOfRelativeDimension.smooth d _)

theorem T_dim : p.T.Dim d := smooth p

instance : IsAffine p.T.space.scheme.left := (exhibits p).affine

/-- Tuple map. -/
def rays : p.T ⟶ QP.affine ℂ (Fin (d+1)) := ⟨tuple p⟩

theorem rays_closed : IsClosedImmersion p.rays.hom.scheme.left := (exhibits p).closed

variable {a : ℂ →+* S}

def shoot (x : p.T.space.pt a) : p.Y.pt a :=
  YPoint.ofCoords (p.bc a) x.val 1 (span p x) (by rw [LevelSet.eval p x,one_pow])

theorem coords_shoot (x : p.T.space.pt a) : (p.shoot x).Coords x.val 1 :=
  YPoint.coords_of (p.bc a) _ _ (span p x) (by rw [LevelSet.eval p x,one_pow])

variable {p} (h : p.Good)

/-- The map $(x,1)$ from the cone slice. -/
def Good.cover : p.T ⟶ h.Y where
  hom :=
   { app := fun _ => shoot p
     naturality := fun f e x => (coords_shoot p _).unique (by
       have t := (coords_shoot p x).map_Y (p := p) f e
       rw [map_one] at t
       exact t) }

theorem Good.coords_cover (x : p.T.space.pt a) :
    (h.cover.hom.app a x).Coords x.val 1 := p.coords_shoot x

variable (p) (ζ : ℂ)

theorem spin_mem (hz : ζ ^ branchDegree d = 1) (x : p.T.space.pt a) :
    eval₂ a ((a ζ) • x.val) p.Q = 1 := by
  rw [← eval_map,←bc_Q,eval_scale (p.bc a).homog,← map_pow,hz,LevelSet.eval p x]
  simp

def spin (hz : ζ ^ branchDegree d = 1) : p.T ⟶ p.T where
  hom :=
   { app := fun _ x => ⟨_,p.spin_mem ζ hz x⟩
     naturality := by
       rintro S T _ _ a _ f rfl x
       exact Subtype.ext (funext fun i => (map_mul f (a ζ) (x.val i)).symm) }

variable {ζ}

theorem branch_root (hz : ζ^(d+1) = -1) : ζ ^ branchDegree d = 1 := by
  simp [branchDegree,pow_add,hz]

variable {p} in
theorem Good.spin_cover (hz : ζ ^ (d+1) = -1) :
    p.spin ζ (branch_root hz) ≫ h.cover = h.cover ≫ h.deck := by
  apply QP.hom_ext
  ext S _ a x : 2
  apply (h.coords_cover ((p.spin ζ _).hom.app a x)).unique
  have hu : IsUnit (a ζ) := by
    refine IsUnit.map a (isUnit_iff_ne_zero.mpr ?_)
    intro e
    simp [e] at hz
  have c := (h.coords_cover x).turn.scale hu.unit
  rw [IsUnit.unit_spec,← map_pow,hz,map_neg,map_one,neg_mul_neg,one_mul] at c
  exact c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
