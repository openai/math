module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Cost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss


open Flat
open scoped Classical

variable {P Q I J d : Type}

/-- Formats for finite arrays agree. -/
def Format.asH (F : Format P I) : H.Format P I where
  agrees := F.agrees
  equivalence := F.equivalence
  sep := F.sep
  exists_mix s i j := by
    obtain ⟨k,h⟩ := F.splice (fun p => if p ∈ s then i else j) ⟨i⟩
    exact ⟨k,fun p hp => by simpa [hp] using h p, fun p hp => by simpa [hp] using h p⟩
  finite i j := F.finite_support.subset fun _ hp h => hp (h i j)

/-- Convert back -/
def Format.ofH [Finite I] (F : H.Format P I) : Format P I where
  finite := inferInstance
  agrees := F.agrees
  equivalence := F.equivalence
  sep := F.sep
  splice f _ := by
    obtain ⟨i,hi⟩ := F.surject F.finite_support (fun x => F.coord _ (f x))
    refine ⟨i,fun x => ?_⟩
    by_cases hx : x ∈ F.support
    · exact F.coord_eq.mp (congrFun hi ⟨x,hx⟩)
    · exact F.on_support x hx _ _
  finite_support := F.finite_support

namespace Format

variable (F : Format P I)

@[simp] theorem asH_agrees : F.asH.agrees = F.agrees := rfl
@[simp] theorem asH_on {s} : F.asH.On s ↔ F.On s := F.asH.on_iff
@[simp] theorem asH_prod (G : Format P J) : (F.prod G).asH = F.asH.prod G.asH := rfl
@[simp] theorem asH_map (f : P → Q) : (F.map f).asH = F.asH.map f := rfl
@[simp] theorem asH_leg [Finite I] (x : P) : (leg x I).asH = H.Format.leg x I := rfl

@[simp] theorem asH_pi {L : Type} [Finite L] (x : L → P)
    {ι : L → Type} [∀ l, Finite (ι l)] :
    (pi (ι := ι) x).asH = H.Format.legs x := rfl

@[simp] theorem ofH_asH [Finite I] : ofH F.asH = F := rfl
@[simp] theorem asH_ofH [Finite I] (F : H.Format P I) : (ofH F).asH = F := rfl

end Format

/-- Identify the tripods. -/
def Tripod.asH : Tripod → H.Tripod
  | none => 0
  | some (i,r) => ⟨i,r,r.2.le,fun e => (r.2.ne' e).elim⟩

@[simp] theorem Tripod.asH_rad (x : Tripod) : x.asH.rad = x.rad := by cases x <;> rfl

@[simp] theorem Tripod.asH_zero : Tripod.asH 0 = 0 := rfl

@[simp] theorem Tripod.asH_ray (i r) : (ray i r).asH = H.Tripod.ray i r := by
  unfold ray H.Tripod.ray
  split <;> rfl

open WithLp

/-- Place along a base axis. -/
def axisPlace (e : H.Axis) (x : Point d) : H.Space H.Base d :=
  toLp 2 (x.1 • (e : H.Base),toLp 2 fun i => (x.2 i).asH)

section
variable (v : H.Axis)
@[simp] theorem axisPlace_fst (x : Point d) : (axisPlace v x).fst = x.1 • (v : H.Base) := rfl
@[simp] theorem axisPlace_snd (x : Point d) (i : d) : (axisPlace v x).snd i = (x.2 i).asH := rfl

@[simp] theorem axisPlace_zero : axisPlace (d := d) v 0 = 0 := by ext <;> simp
@[simp] theorem axisPlace_e : axisPlace (d := d) v e = H.Space.ofBase d v.val := by
  ext <;> simp [e]

theorem axisPlace_mirror (x : Point d) :
    axisPlace v (mirror x) = H.Space.map (v.val - ·) (axisPlace v x) := by
  refine H.Space.ext ?_ rfl
  simp [mirror, sub_smul]
end

variable {K : Type} [Field K]

/-- Read the scalar program in multiplicative units -/
def axisVal (v : H.Axis) (p : TF (H.Space H.Base d) K) : SVal d :=
  fun _ F a =>
    have := F.finite
    wbExp (p.on (F.asH.map (axisPlace v)) (fun i => ↑(a i)))

theorem axisVal_eq (v : H.Axis) (p : TF (H.Space H.Base d) K)
    [Finite I] (F : Format (Point d) I) (a : I → ℚ) :
    axisVal v p F a =
      wbExp (p.on (F.asH.map (axisPlace v)) (fun i => ↑(a i))) := rfl

/-- Mirror invariance. -/
theorem axisVal_reversed (v : H.Axis) (p : TF (H.Space H.Base d) K)
    (h : ∀ g : H.Base → H.Base, Isometry g → p.Invariant (H.Space.map g)) :
    @reversed d (axisVal v p) = axisVal v p := by
  funext I F a
  have := F.finite
  let g := (v.val - ·)
  have he : (F.map mirror).asH.map (axisPlace v) =
      (F.asH.map (axisPlace v)).map (H.Space.map g) := by
    simp [H.Format.map_map, axisPlace_mirror, g]
  rw [reversed, axisVal_eq, axisVal_eq, he]
  have hg : Isometry g := Isometry.of_dist_eq fun x y => dist_sub_left ..
  exact congrArg (fun z => (wbExp z : ℝ)) (h g hg (Ten.of _ _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
