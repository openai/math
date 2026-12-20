module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Subsys

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Sheet.Arr Sheet.Ob
namespace WallRep

/-- A subsystem with determinant shape after one-ray shift, clean
against at least one positive wall step on this ray. In use
these are packet kernels, at a fixed depth `t`. -/
structure Strip {J : Type} {C : Sheet} (W : WallRep C J)
    (D : WallDom) (ℓ : C.LocLen) (s : Finset ℕ) (c : ℝ)
    (U : HMat ℕ → C.Cut) (r : Wall J) (t : ℝ) :
    Prop extends W.Subsys D U where
  step : D.Step r
  pos : 0 < r.t
  comap {A} : D.Valid A → (W.d r A).comap (U (A + r.wt)) = U A
  len {A} : D.Valid A → ℓ (U A) = c * ((A - t • r.v.sq).restr s).detP

end WallRep

open WallDom

class WallTheory : Prop extends WallDetTheory where
  strip_cover {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {U : HMat ℕ → C.Cut} {r : Wall J} {t : ℝ}
      [ℓ.Strict] [Nontrivial J] [C.Reg] [C.Coker]
      (b : W.Strip D ℓ s c U r t)
      (h : W.IsDet D ℓ s c) (d : D.On s) :
      (W.sub U).Cover D
  strip_markCover {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {U : HMat ℕ → C.Cut} {r : Wall J} {t : ℝ}
      [ℓ.Strict] [Nontrivial J] [C.Reg] [C.Coker]
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [T.BasicLaws]
      (b : W.Strip D ℓ s c U r t)
      (h : W.IsDet D ℓ s c) (d : D.On s)
      (pc : D.MarkClosed P) (ps : D.MarkSteps P)
      (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) (st : m.Stable D P U) :
      (W.sub U).MarkCover D P (m.sub U)
  detect {J : Type} {C : Sheet} {W : WallRep C J} {D : WallDom} {ℓ : C.LocLen}
      {s : Finset ℕ} {c : ℝ} {U : HMat ℕ → C.Cut} {r : Wall J} {t : ℝ}
      [ℓ.Strict] [Nontrivial J] [C.Reg] [C.Coker]
      {T : Tower} {P : HMat ℕ → Prop} {m : MarkMap T C} [T.BasicLaws]
      {A H : HMat ℕ} {x y : T.A}
      (b : W.Strip D ℓ s c U r t)
      (h : W.IsDet D ℓ s c) (d : D.On s)
      (pc : D.MarkClosed P) (ps : D.MarkSteps P)
      (ml : W.MarkLaws D P m) (mc : W.MarkCover D P m) (st : m.Stable D P U)
      (hA : D.Valid A) (hH : P H) (hS : H.Step) (hp : T.Pencil H x y) :
      (m H A x).comap (U (A + H)) ⊓ (m H A y).comap (U (A + H)) = U A
  of_mono {J : Type} [Nontrivial J] {C : Sheet} [C.Length] [C.Ranked] [C.Coker]
      {s : Finset ℕ} {rw : Bool} {W V : WallRep C J} {c a : ℝ} {f : HMat ℕ → C.Arr}
      (j : V.Hom (axes s rw) W f)
      (mono : ∀ ⦃A⦄, (axes s rw).Valid A → (f A).Mono)
      (h : W.IsStd s rw c) (t : V.Typed (axes s rw))
      (rk : ∀ ⦃A⦄, (axes s rw).Valid A → (V.X A).rk = a * (A.restr s).detP) :
      V.IsStd s rw a
  markCover_of_mono
      {J : Type} [Nontrivial J] {C : Sheet} [C.Length] [C.Ranked] [C.Coker]
      {s : Finset ℕ} {rw : Bool} {W V : WallRep C J} {c a : ℝ} {f : HMat ℕ → C.Arr}
      {T : Tower} {P : HMat ℕ → Prop} {m n : MarkMap T C} [T.BasicLaws]
      (j : V.Hom (axes s rw) W f)
      (mono : ∀ ⦃A⦄, (axes s rw).Valid A → (f A).Mono)
      (h : W.IsStd s rw c) (g : V.IsStd s rw a)
      (pc : (axes s rw).MarkClosed P) (ps : (axes s rw).MarkSteps P)
      (ml : W.MarkLaws (axes s rw) P m) (mc : W.MarkCover (axes s rw) P m)
      (t : V.MarkTyped (axes s rw) P n) (i : n.Intertwine (axes s rw) P m f) :
      V.MarkCover (axes s rw) P n
  triangle_of_mono {C : Sheet} [C.Length] [C.Ranked] [C.Coker]
      {s : Finset ℕ} {rw : Bool} {W V : WallRep C ℤ} {c a : ℝ} {f : HMat ℕ → C.Arr}
      (j : V.Hom (axes s rw) W f)
      (mono : ∀ ⦃A⦄, (axes s rw).Valid A → (f A).Mono)
      (h : W.IsStd s rw c) (g : V.IsStd s rw a)
      (tr : W.Triangle s) :
      V.Triangle s

namespace WallRep

alias Strip.cover := WallTheory.strip_cover
alias Strip.markCover := WallTheory.strip_markCover
alias Strip.detect := WallTheory.detect

alias Hom.isStd_of_mono := WallTheory.of_mono
alias Hom.markCover_of_mono := WallTheory.markCover_of_mono
alias Hom.triangle_of_mono := WallTheory.triangle_of_mono

end WallRep
end OAI.NumberTheory.BSD.RADCOM
