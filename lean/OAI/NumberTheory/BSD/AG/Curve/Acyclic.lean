module
public import OAI.NumberTheory.BSD.AG.Curve.Degree
public import OAI.NumberTheory.BSD.AG.Coh.Clean
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import OAI.NumberTheory.BSD.AG.End.FLF

/-!
# Positive degree

The package on the relative curve over a good base ring:

* CBC hypothesis (clean coresolutions).
* Constant positive degree lines are ample and clean (in particular
  acyclic, with sections finite projective commuting with arbitrary
  base change).
* Their sections are finite locally free with rank the degree.
* Constant degree at least 2 gives global generation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits.EC (Geo)
open scoped Ring

variable {E : Geo} {A B : Type} [CommRing A] [CommRing B]

theorem cartOver_bc (E : Geo) (f : A →+* B) :
    (bc E (Spec.map f)).CartOver f := (cart_bc E _).flip

class AcyclicAPI : Prop where
  cbc (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    CBC A (Curve.over E (Spec A))
  ample {E : Geo} {A : Type} [CommRing A] [Smooth E A]
      {L : Line (Curve.over E (Spec A))} {d : ℤ} (h : HasDegree L d) (hd : 0 < d) :
    L.Ample
  clean {E : Geo} {A : Type} [CommRing A] [Smooth E A]
      {L : Line (Curve.over E (Spec A))} {d : ℤ} (h : HasDegree L d) (hd : 0 < d) :
    L.Clean A
  flf {E : Geo} {A : Type} [CommRing A] [Smooth E A]
      {L : Line (Curve.over E (Spec A))} {d : ℤ} (h : HasDegree L d) (hd : 0 < d) :
    FLF A L.Γ d.toNat
  generated {E : Geo} {A : Type} [CommRing A] [Smooth E A]
      {L : Line (Curve.over E (Spec A))} {d : ℤ} (h : HasDegree L d) (hd : 2 ≤ d) :
    L.Generated

variable [AcyclicAPI]

theorem cbc (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    CBC A (Curve.over E (Spec A)) :=
  AcyclicAPI.cbc E A

namespace HasDegree

variable [Smooth E A] {L : Line (Curve.over E (Spec A))} {d : ℤ}

theorem ample (h : HasDegree L d) (hd : 0 < d) : L.Ample :=
  AcyclicAPI.ample h hd

theorem clean (h : HasDegree L d) (hd : 0 < d) : L.Clean A :=
  AcyclicAPI.clean h hd

theorem flf (h : HasDegree L d) (hd : 0 < d) : FLF A L.Γ d.toNat :=
  AcyclicAPI.flf h hd

theorem flf_nat {n : ℕ} (h : HasDegree L n) (hn : 0 < n) : FLF A L.Γ n := by
  simpa using h.flf (by omega)

theorem generated (h : HasDegree L d) (hd : 2 ≤ d) : L.Generated :=
  AcyclicAPI.generated h hd

theorem acyclic (h : HasDegree L d) (hd : 0 < d) : L.Acyclic :=
  (h.clean hd).acyclic

end HasDegree

variable [RRAPI]

theorem theta_ample (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    (θOver E (Spec A)).Ample :=
  (HasDegree.theta E _).ample (by decide)

theorem theta_clean (E : Geo) (A : Type) [CommRing A] [Smooth E A] :
    (θOver E (Spec A)).Clean A :=
  (HasDegree.theta E _).clean (by decide)

theorem theta_clean_nsmul (E : Geo) (A : Type) [CommRing A] [Smooth E A] {n : ℕ} (hn : 0 < n) :
    (n • θOver E (Spec A)).Clean A :=
  ((HasDegree.theta E _).nsmul n).clean (by omega)

variable {K : Type} [Field K] [Smooth E K] {L : Line (Curve.over E (Spec K))}

theorem ample_of_pos (h : 0 < degree L) : L.Ample :=
  (HasDegree.field L).ample h

theorem clean_of_pos (h : 0 < degree L) : L.Clean K :=
  (HasDegree.field L).clean h

theorem acyclic_of_pos (h : 0 < degree L) : L.Acyclic :=
  (HasDegree.field L).acyclic h

end OAI.NumberTheory.BSD.AG.Curve
