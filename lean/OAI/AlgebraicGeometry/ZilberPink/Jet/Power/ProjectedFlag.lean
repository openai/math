module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Layout
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Visible flags projected to laboratory glass
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise
namespace PowerFrame
open Availability

open OrderBound FlagInterpolation
variable {T J W Y : Type}
variable (e : Layout T J W Y)
variable [Fintype T] [Fintype J] [Fintype W] [Fintype Y]
  [DecidableEq T] [DecidableEq J] [DecidableEq W] [DecidableEq Y]

section
variable {F : Type} [Field F]

/-- Page visibility. -/
structure Lit (L n r : ℕ) (S : ModuleFlag F T) (z : W → F) (y : Y → F) : Prop where
  hit : ∃ b, powerTerm e b z y ∈ S (L+n)
  view : ∃ U : Submodule F (W → F), Module.finrank F U ≤ r ∧
    ∀ b w, powerTerm e b w y ∈ S (L+1) → w ∈ U

variable {e} {L n r : ℕ} {S : ModuleFlag F T} {z : W → F} {y : Y → F}

omit [DecidableEq T] in
lemma Lit.retract (l : Lit e L n r S z y) (g : S.Good) :
    ∃ R : Matrix W (W ⊕ J × Y) F,
      R * matInl W (J × Y) F = 1 ∧
      Module.finrank F ((S (L+1)).map (R * valve e y).mulVecLin) ≤ r := by
  have i : Function.Injective (matInl W (J × Y) F).mulVec := by
    intro a b eq
    rw [matInl_mulVec, matInl_mulVec] at eq
    exact congrArg (· ∘ Sum.inl) eq
  obtain ⟨R,left,v⟩ := ModuleFlag.retract (g.map (valve_surj e y)) i
  obtain ⟨U,s,h⟩ := l.view
  refine ⟨R,left,le_trans (Submodule.finrank_mono ?_) s⟩
  rintro w ⟨x,hx,eq⟩
  obtain ⟨a,ha,m⟩ := ModuleFlag.mem_comap.mp
    (v (L+1) (x := w)
      ⟨_, ⟨x,hx,rfl⟩, (mulVec_mulVec ..).trans eq⟩)
  obtain ⟨b,rfl⟩ := valve_preimage e _ _ _ m
  exact h b _ ha

variable [M : World] [Arith M] {k : ★ ℝ}

lemma mist_huge (g : Huge k) : Huge (OrderBound.ScaleError k) :=
  (g.rpow_of_st (by rw [show (1:★ ℝ) / 2 = ((1/2:ℚ) : ★ ℝ) by norm_num, st_ratCast]; norm_num)).exp

lemma Lit.glass [Giant k] (l : Lit e L n r S z y) (g : S.Good)
    (f : F →+* ★ ℂ) (soft : ∀ a, Availability.Holds (Soft k) (f a))
    {A : GL W (★ ℂ)} {B : GL Y (★ ℂ)}
    {p : W → ★ ℤ} {v : Y → ★ ℤ}
    (cA : Both (Soft k) A) (cB : Both (Soft k) B)
    (Ap : A.val *ᵥ (f ∘ z) = zComplex ∘ p)
    (Bv : B.val *ᵥ (f ∘ y) = zComplex ∘ v)
    (cp : ∀ i, Availability.Holds (Cost k L) (zReal (p i)))
    (cv : ∀ i, Availability.Holds (Cost k L) (zReal (v i))) :
    FlagMaps k L n r J
      (push (slotData e A B).val (S.vecScale f)) (valve e v) (replicateCol Unit p) := by
  have : Giant (OrderBound.ScaleError k) := ⟨mist_huge Giant.huge⟩
  constructor
  · rw [valve_map]
    exact valve_cost e cv
  · obtain ⟨R,a,b⟩ := l.retract g
    let C := frame J A B
    refine ⟨A.val * R.map f * C⁻¹.val, ?_, ?_, ?_⟩
    · have prod : C⁻¹.val * matInl W _ (★ ℂ) = matInl W (J × Y) (★ ℂ) * A⁻¹.val := by
        calc
          _ = C⁻¹.val * (matInl W (J × Y) (★ ℂ) * A.val) * A⁻¹.val := by
            simp [Matrix.mul_assoc]
          _ = _ := by
            rw [← frame_inl A B]
            unfold C
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [Matrix.mul_assoc, prod, ← Matrix.mul_assoc, Matrix.mul_assoc A.val,
        ← map_matInl f, ← Matrix.map_mul,a,Matrix.map_one f (map_zero _) (map_one _),
        Matrix.mul_one,Units.mul_inv]
    · have c : Both (Soft k) C := cA.sum (.tens (Both.one (p := Soft k)) cB)
      exact (cA.val.mul (show MaxEntry (Soft k) (R.map f) from fun _ _ => soft _)).mul c.back
    · let dim := fun U : Submodule (★ ℂ) (W → ★ ℂ) => Module.finrank (★ ℂ) U
      change dim (push _ (push _ _) _) ≤ _
      rw [← push_mul,Matrix.mul_assoc,valve_map, ← slotData_valve e A B Bv]
      change dim (push (A.val * R.map f * C⁻¹.val *
        (C.val * valve e (f ∘ y))) _ _) ≤ _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹.val, Units.inv_mul, Matrix.one_mul,
        ← valve_map, Matrix.mul_assoc, ← Matrix.map_mul, push_mul]
      exact le_trans (Submodule.finrank_map_le ..)
        ((congrArg (fun U : Submodule (★ ℂ) (W → ★ ℂ) => Module.finrank (★ ℂ) U)
          (vecSpan_map f (S (L+1)) (R * valve e y)).symm).trans (finrank_vecSpan ..) |>.trans_le b)
  · obtain ⟨q,h⟩ := l.hit
    let col := fromRows (1 : Matrix Unit Unit (★ ℂ)) (replicateCol Unit (f ∘ q))
    refine ⟨pump e p v, col,valve_pump .., matFst_mul_rows .., ?_, ?_, ?_⟩
    · rw [pump_map]; exact pump_cost e cv cp
    · exact MaxEntry.one.fromRows (fun _ _ => soft _)
    · have one : (pump e p v).map zComplex *ᵥ (col *ᵥ 1) ∈
          push (slotData e A B).val (S.vecScale f) (L+n) := by
        refine ⟨_,mem_vecSpan_of_mem f h,?_⟩
        change _ *ᵥ (f ∘ powerTerm e q z y) = _
        have unit {I : Type} (u : I → ★ ℂ) : replicateCol Unit u *ᵥ 1 = u := by
          ext i; simp [mulVec,dotProduct]
        unfold col
        rw [powerTerm_map,slotData_powerTerm,Ap,Bv,pump_map,fromRows_mulVec,
          one_mulVec,unit,pump_use,unit]
      intro x
      rw [show x = x () • (1 : Unit → ★ ℂ) from funext (fun _ => (mul_one _).symm),
        mulVec_smul,mulVec_smul]
      exact Submodule.smul_mem _ _ one

lemma shifts (e : Layout T J W Y) [BandRules M] {v : Y → ★ ℤ}
    (A : GL W (★ ℤ_[2])) (B : GL Y (★ ℤ_[2]))
    (h : B.val *ᵥ (stone ∘ v) = stone ∘ v) :
    Shifts (valve e v) (slotData e A B) A := by
  refine ⟨_,?_,frame_inl A B⟩
  rw [valve_map]
  exact slotData_valve e A B h

end

end PowerFrame
end OAI.AlgebraicGeometry.ZilberPink.Jet
