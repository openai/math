module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Saturation

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Common MvPolynomial CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {ι : Type} {d n : ℕ}

/-! Evaluate homogeneous polynomials on projective space. We arrange strict base change
in polynomial-law form by strictifying the section family pointwise. -/
namespace PolyLaw

theorem exists_pre (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :
    ∃ s : ((PS.hyperplane R ι)^n).Section,
      ∀ {S : Type} [CommRing S] {f : R →+* S} (u : (PS.hyperplane R ι).Total f),
        u.read s = eval₂ f (fun i => u.coord (PS.coord R i)) p :=
  LineBundle.realizes (PS.coord R) p hp

def pre (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) :=
  (exists_pre p hp).choose

theorem read_pre (p : MvPolynomial ι R) (hp : p.IsHomogeneous n) {f : R →+* S}
    (u : (PS.hyperplane R ι).Total f) :
    u.read (pre p hp) = eval₂ f (fun i => u.coord (PS.coord R i)) p :=
  (exists_pre p hp).choose_spec _

variable (p : ∀ {S : Type}, [CommRing S] → (R →+* S) → MvPolynomial ι S)
  (hp : ∀ {S : Type} [CommRing S] (f : R →+* S), (p f).IsHomogeneous n)
  (h : ∀ {S : Type} [CommRing S] (f : R →+* S), p f = MvPolynomial.map f (p (.id R)))

include h in
theorem bc_pre (f : R →+* S) :
    pre (p f) (hp f) = (pre (p (.id R)) (hp _)).bc f := by
  refine LineBundle.Section.ext_read ?_
  intro T _ _ g u
  rw [read_pre]
  let v : (PS.hyperplane R ι).Total (g.comp f) := u
  change _ = v.read (pre (p (.id R)) (hp _))
  rw [read_pre, h f, eval₂_map]
  rfl

@[instance_reducible]
def strictSection (_h : ∀ {S : Type} [CommRing S] (f : R →+* S),
    p f = MvPolynomial.map f (p (.id R))) :
    ((PS.hyperplane R ι)^n).Section where
  app {S} _ {f} x := (pre (p f) (hp f)).app (f := .id S) x
  naturality {S T} _ _ {f g} _ _ i hi e := by
    rw [bc_pre p hp _h f, bc_pre p hp _h g]
    exact (pre (p (.id R)) (hp _)).naturality i hi e

theorem read_strict {f : R →+* S} (u : (PS.hyperplane R ι).Total f) :
    u.read (strictSection p hp h) = eval (fun i => u.coord (PS.coord R i)) (p f) := by
  let v : (PS.hyperplane S ι).Total (.id S) := u
  change v.read (pre (p f) (hp _)) = _
  rw [read_pre]
  rfl

end PolyLaw

abbrev canopyPS (d : ℕ) (R : Type) [CommRing R] := PS R (Fin (d+1))
abbrev canopyH (d : ℕ) (R : Type) [CommRing R] := PS.hyperplane R (Fin (d+1))
abbrev canopy (d : ℕ) (R : Type) [CommRing R] : LineBundle (canopyPS d R) := canopyH d R ^ (d+1)

namespace Specimen

def sectionQ (p : Specimen d R) : (canopyH d R ^ branchDegree d).Section :=
  PolyLaw.strictSection (fun f => (p.bc f).Q) (fun _ => homog _) (fun f => p.bc_Q f)

variable {f : R →+* S}

theorem read_sectionQ (p : Specimen d R) (u : (canopyH d R).Total f) :
    u.read p.sectionQ = eval (fun i => u.coord (PS.coord R i)) (p.bc f).Q :=
  PolyLaw.read_strict (fun f => (p.bc f).Q) (fun _ => homog _) (fun f => p.bc_Q f) u

def branch (p : Specimen d R) : (canopy d R * canopy d R).Section :=
  (LineBundle.Iso.powAdd (canopyH d R) (d+1) (d+1)).symm.sections p.sectionQ

theorem coord_branch (p : Specimen d R) (u : (canopyH d R).Total f) :
    ((u.frame.pow (d+1)).mul (u.frame.pow (d+1))).coord (p.branch.app u.point) =
      eval (fun i => u.coord (PS.coord R i)) (p.bc f).Q := by
  rw [← read_sectionQ]
  change _ = (u.frame.pow ((d+1)+(d+1))).coord _
  rw [← u.frame.map_powAdd (d+1) (d+1)]
  let z := p.sectionQ.app u.point
  let e := LineMod.powAdd ((canopyH d R).fiber u.point) (d+1) (d+1)
  let v := (u.frame.pow (d+1)).mul (u.frame.pow (d+1))
  change v.coord (e.symm z) = (v.map e).coord z
  simpa using (v.coord_map e (e.symm z)).symm

/-!
Double cover. To keep definitional equality cheap after strict base change,
we express both the point functor and its action using only the coefficients at
the test rings. It is still definitionally the standard double cover.
-/

def YPoint (p : Specimen d R) := (canopy d R).doublePt p.branch (.id R)

def YPoint.map {p : Specimen d R} {q : Specimen d S}
    (i : R →+* S) (h : p.bc i = q) (z : p.YPoint) : q.YPoint :=
  let t := (canopy d R).mapDouble p.branch (g := i) i rfl z
  ⟨t.point,t.root.val, by subst q; exact t.root.sq⟩

def YPoint.turn {p : Specimen d R} (z : p.YPoint) : p.YPoint := ⟨z.point, -z.root⟩

@[instance_reducible]
def Y (p : Specimen d R) : Sch R where
  pt a := (p.bc a).YPoint
  map i h := YPoint.map i (by rw [bc_bc,h])
  representable := (canopy d R).double_representable p.branch

def proj (p : Specimen d R) : p.Y ⟶ canopyPS d R where
  app _ z := z.point
  naturality _ _ _ := rfl

@[instance_reducible]
def flip (p : Specimen d R) : p.Y ⟶ p.Y where
  app _ := YPoint.turn
  naturality i h z := ((canopy d R).doubleFlip p.branch).naturality i h z

theorem flip_squared (p : Specimen d R) : p.flip ≫ p.flip = 𝟙 p.Y :=
  (canopy d R).doubleFlip_squared p.branch

theorem flip_proj (p : Specimen d R) : p.flip ≫ p.proj = p.proj := rfl

theorem bc_Y (p : Specimen d R) (f : R →+* S) : (p.bc f).Y = p.Y.bc f := by
  with_reducible_and_instances rfl

theorem bc_flip (p : Specimen d R) (f : R →+* S) : (p.bc f).flip = p.flip.bc f := by
  with_reducible_and_instances rfl

end Specimen
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
