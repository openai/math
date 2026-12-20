module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic

/-!
# Realization and lane ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP


variable {C D : Sheet} {Q : Shape} {r : Rep Q C} {e : Rep Q D} {F : C.Map D}

/-- Literal agreement on generators. -/
def Realizes (F : C.Map D) (r : Rep Q C) (e : Rep Q D) : Prop := r.map F = e

theorem Realizes.ob (h : Realizes F r e) (x) : F.ob (r.ob x) = e.ob x :=
  congrArg (fun p => p.ob x) h

theorem Realizes.arr (h : Realizes F r e) {x y} (a : Q.Edge x y) : F.arr (r.arr a) = e.arr a :=
  congrArg (fun p => p.arr a) h

theorem realization [C.Length] [C.Reg] [D.Length] [D.Ranked] [D.Ab]
    (free : Free e r) (valid : e.Valid) :
    ∃ (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.LengthPreserving),
      Realizes F r e := by
  obtain ⟨F,_,_,ev,rk⟩ := free.extend valid 1 (fun _ => (one_mul _).symm)
  exact ⟨F,inferInstance,inferInstance,.of_rk (fun S _ => (rk S).trans (one_mul _)),ev⟩

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace State

variable {d : State W P E} {c : ℝ} {M : Meter W}

theorem play_rk (l : M.Q.Lane) :
    ((d.play M).ob l).rk = (d.ob (Lane.dev l.1)).rk * (M.coeff.ob l.2).rk :=
  (W.ract P).rk_star _ _

theorem Windows.rk (h : d.Windows c) {s A} (hA : (WallDom.rat s).Valid A) :
    (d.ob (-HMat.diagId s + A)).rk = c * (A.restr s).detP :=
  (h.basic s).wall.rk hA

theorem Windows.rk_zero (h : d.Windows c) : (d.ob 0).rk = c := by
  simpa using h.rk (WallDom.valid_diagId {0} false)

theorem Windows.play_zero [Monoid M.S.Lane] (h : d.Windows c) :
    ∃ l, ((d.play M).ob l).rk = 0 := by
  let i := M.g.symm (0,0)
  let s : Finset ℕ := {i}
  have sub : (↑s : Set ℕ) ⊆ M.g.base := by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    change (M.g i).2 = 0
    simp [i]
  have on : (-HMat.diagId s).On (M.g.floorArity s).axes := by
    rw [Grid.floorArity_axes sub]
    exact (HMat.on_diagId s).neg
  have e : (d.ob (-HMat.diagId s)).rk = 0 := by
    have : Nonempty ↥s := ⟨⟨i,Finset.mem_singleton_self i⟩⟩
    simpa using h.rk (WallDom.valid_zero s false)
  refine ⟨(⟨_,_,(Width.diag s).neg,on⟩,1),?_⟩
  rw [play_rk,e,zero_mul]

theorem Windows.play_one [Monoid M.S.Lane] (h : d.Windows c) (one : M.coeff.ob 1 = 1) :
    ((d.play M).ob 1).rk = c := by
  rw [play_rk]
  change (d.ob 0).rk * (M.coeff.ob 1).rk = _
  rw [h.rk_zero,one,Ob.rk_one,mul_one]

end State
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
