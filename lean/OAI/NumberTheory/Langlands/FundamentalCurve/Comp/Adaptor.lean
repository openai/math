module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Quote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
public import OAI.NumberTheory.Langlands.IsoA.MapFlag

/-! Generic relabelling that lifts integrally. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

structure Adaptor (A B : R.Bundle) extends IsoA A.gen B.gen where
  integral : A.Integral B hom
  integral_inv : B.Integral A inv

namespace Adaptor
variable {A B C D : R.Bundle}

def id (A : R.Bundle) : Adaptor A A :=
  ⟨.refl _,A.integral_aid,A.integral_aid⟩

variable (i : Adaptor A B)

def symm : Adaptor B A := ⟨i.toIsoA.symm,i.integral_inv,i.integral⟩

def trans (j : Adaptor B C) : Adaptor A C :=
  ⟨i.toIsoA.trans j.toIsoA,i.integral.seq j.integral,j.integral_inv.seq i.integral_inv⟩

def tensor (j : Adaptor C D) : Adaptor (A.tensor C) (B.tensor D) :=
  ⟨i.toIsoA.tensor j.toIsoA,i.integral.tensor j.integral,i.integral_inv.tensor j.integral_inv⟩

def assoc (A B C : R.Bundle) : Adaptor ((A.tensor B).tensor C) (A.tensor (B.tensor C)) :=
  ⟨tAssoc ..,⟨_,Bundle.map_tAssoc_hom ..⟩,⟨_,Bundle.map_tAssoc_inv ..⟩⟩

def braid (A B : R.Bundle) : Adaptor (A.tensor B) (B.tensor A) :=
  ⟨tBraid ..,⟨_,Bundle.map_tBraid_hom ..⟩,⟨_,Bundle.map_tBraid_inv ..⟩⟩

def lift : IsoA A.obj B.obj := i.integral.liftIso i.integral_inv

theorem lifts : A.map B i.lift.hom = i.hom := i.integral.map_lift

include i in
theorem rank : B.rank = A.rank := (R.rank_iso i.toIsoA).symm

theorem d (x) : B.d (i.hom.push x) = A.d x := by
  rw [← i.lifts]
  exact A.d_push B (A.satMono_of_isIso B i.lift.hom_isIso) x

theorem rational (x) : B.Rational (i.hom.push x) ↔ A.Rational x := by
  rw [← i.lifts]
  exact A.rational_push_iff B i.lift.hom_monic x

theorem clear (x) : B.Clear (i.hom.push x) ↔ A.Clear x := by rw [Bundle.Clear, d]; rfl

variable {v : R.Place}

theorem sp (s : Specialization v) [s.Good] (a b x) :
    s.sp a b B (i.hom.push x) =
    ((v.reduce a b).map i.lift.hom).push (s.sp a b A x) := by
  rw [←i.lifts]
  exact (s.push_sp_monic a b A B (f := i.lift.hom)
    ((v.reduce ..).iso i.lift).hom_monic x).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Adaptor
