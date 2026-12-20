module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Simulation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Charge
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Block

/-!
# Simulating carpet rank
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

open OAI.NumberTheory.HeckeWeil.AR

theorem PreservesLen.isometry [C.Length] (v : P.PreservesLen F) (A) :
    Isometry (fun x : P.Cut A => F.cut x) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [Cut.dist_eq, RankLat.dist_eq_d1]
  unfold PreservesLen at v
  simp only [d1, gap, ← F.cut_inf, v]

theorem PreservesLen.complete [C.Length] [C.Ranked] (v : P.PreservesLen F)
    (h : F.Simulation) : C.Complete := by
  apply Complete.ofFiber
  intro X
  obtain ⟨A,rfl⟩ := h.obj_bij.2 X
  have e : Set.range (fun x : P.Cut A => F.cut x) = Set.Iic (F.obj A).full := by
    ext U
    constructor
    · rintro ⟨x,rfl⟩; exact F.cut_full x
    · exact fun hu => h.cut_surj hu
  rw [← e]
  exact (v.isometry A).isUniformInducing.isComplete_range

theorem simulateRank (P : Carpet S) :
    ∃ (C : Sheet) (_ : C.Length) (F : P.toSeed.Display C),
      F.Simulation ∧ F.obj S.zero = 0 ∧ P.PreservesLen F ∧ C.Complete := by
  obtain ⟨C,F,h,z,-⟩ := P.weakPB.exists_simulation S.zero
    (by rw [← P.map_id ⊤, S.id_zero, P.map_zero])
  let v : P.toSeed.Value := {
    val := len
    modular := len_val
    nullity := fun f x => by rw [P.len_map, sub_add_cancel]
  }
  obtain ⟨L,_,e⟩ := h.exists_length v (fun _ => strictMono_len)
  have p : P.PreservesLen F := fun {A} => e A
  exact ⟨C,L,F,h,z,p,p.complete h⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
