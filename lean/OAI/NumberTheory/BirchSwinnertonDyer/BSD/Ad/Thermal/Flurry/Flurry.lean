module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Relay.Relay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Flash

/-!
# Finite flash powers fit the relay
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal

open _root_.Matrix Matrix Ladder
open scoped _root_.Matrix

namespace Flurry

abbrev night : Triple := ((0,0),1)
abbrev day : Triple := ((1,1),0)

def strike : Square Triple := single day night 1

theorem strike_zero : strike * strike = 0 := by
  simp [strike,show night ≠ day by decide]

theorem strike_smooth : Smooth strike 1 := by
  constructor
  · simp [Raising,weight,bracket,strike,sub_mul,mul_sub]
  · simp [strike,Triple,Hot]

theorem strike_single : (Fock.bit.pair Fock.bit).Gr 2 (single day.1 night.1 1) := by
  have e := Fock.bit_full.pair Fock.bit_full
  obtain ⟨a,h,k⟩ := e.col day.1
  convert h using 1
  · rfl
  ext x y; symm
  rw [single_apply]
  by_cases hy : night.1 = y
  · subst y
    refine (k x).trans ?_
    simp [eq_comm]
  rw [_root_.ite_eq_right (fun h => hy h.2)]
  by_contra ne
  have hx : (Fock.bit.pair Fock.bit).deg x ≤ 2 := (Fock.bit.pair Fock.bit).deg_le x
  rw [h.raises ne] at hx
  change (y.1 : Fin 2).val + (y.2 : Fin 2).val + 2 ≤ 2 at hx
  exact hy (Prod.ext (Fin.ext (by change 0 = _; omega)) (Fin.ext (by change 0 = _; omega)))

def spark : Strike Hot Bit :=
  ⟨Fock.bit.pair Fock.bit,Fock.bit_full.pair Fock.bit_full,by change 0 < 2; decide,.refl _⟩

@[instance_reducible] def unit : Hammer Hot Bit 1 where
  s := spark
  size := rfl
  E := strike
  smooth := strike_smooth
  emits o a := by
    have e : spark.block strike o a =
        if (0:Bit)=o ∧ (1:Bit)=a then single day.1 night.1 1 else 0 := by
      change (Matrix.of (fun x y : Hot => strike (x,o) (y,a))) =
        if (0:Bit)=o ∧ (1:Bit)=a then (single day.1 night.1 1 : Square Hot) else 0
      change Bit at o a
      ext; split <;> simp [strike,single,day,night] <;> grind
    rw [e]; split
    · exact strike_single
    · exact .zero _

theorem climb_unit (z : ℂ) : climb unit.E 1 z = (flash z).mat := by
  rw [climb_one,flash,mat_tx]
  ext; simp [unit,strike,day,night,single]

theorem finite {n} (p : 0 < n) :
    ∃ h : Hammer (Fin n → Hot) (Fin n → Bit) n,
      ∀ z x y, climb h.E n z x y =
        ∏ i, (flash z).mat (x.1 i,x.2 i) (y.1 i,y.2 i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨unit.rename (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _),?_⟩
      intro z x y
      rw [Fin.prod_univ_one,Hammer.rename]
      change climb (unit.E.submatrix _ _) _ _ _ _ = _
      rw [climb_rename,climb_unit]
      rfl
    | succ n =>
      obtain ⟨h,e⟩ := ih (by omega)
      refine ⟨(unit.pair h).rename (Fin.consEquiv _).symm (Fin.consEquiv _).symm, ?_⟩
      intro z x y
      change climb (((meet unit.E h.E).submatrix _ _).submatrix _ _) _ _ _ _ = _
      rw [climb_rename,climb_rename,climb_meet (E:=unit.E) strike_zero h.rung_stop,climb_unit,
        submatrix_apply,submatrix_apply,kroneckerMap_apply,e]
      conv_rhs => rw [Fin.prod_univ_succ]
      rfl

variable {J X O : Type} [Fintype J] [Fintype X] [Fintype O] [Nonempty J]
variable [Nonempty X] [Nonempty O] [DecidableEq X] [DecidableEq O]

open Real in
theorem switch_bound (W : Foundry) (sharp : W.P.Sharp)
    (e : X ≃ (J → Hot)) (d : O ≃ (J → Bit)) (M : Relay.Tbl X O ℂ)
    (hm : ∀ x y, M x y = ∏ i, (flash (exp (-(2*W.t)))).mat
      (e x.1 i,d x.2 i) (e y.1 i,d y.2 i)) :
    let n := Fintype.card J
    W.P.vol (Relay.rack X O W.y) (Relay.switch M) ≤
      2*n * (128*W.y^2/W.h * exp (-W.p/(2*W.y))) + W.h/2 * log 2 +
      W.lam * log (n+2) + W.lam * (4 * √n * exp (-W.t)) := by
  let k := Fintype.equivFin J
  obtain ⟨h,b⟩ := finite (Fintype.card_pos (α:=J))
  let h' := h.rename (e.trans (Equiv.arrowCongr k (.refl _)))
    (d.trans (Equiv.arrowCongr k (.refl _)))
  have u : M = climb h'.E (Fintype.card J) (exp (-(2*W.t))) := by
    ext x y
    change M x y = climb (h.E.submatrix _ _) (Fintype.card J) _ _ _
    rw [hm,climb_rename,submatrix_apply,b]
    exact (Equiv.prod_comp k.symm _).symm
  rw [u]
  exact Relay.bound h' W sharp

end Flurry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
