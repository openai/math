module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Single
import OAI.NumberTheory.Langlands.Medium
import OAI.NumberTheory.Langlands.RankHomScore

/-! # The scalar survey (construction) -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open scoped Ac

namespace Series
variable {C : Ac}

def single (X : C) : Series Unit X X :=
  ⟨(bipro.singleton (fun _ => X) ()).symm⟩

lemma single_proj (X : C) (i : Unit) : (single X).proj i = aid X := by
  cases i
  change bipro.incl (fun _ => X) () ≫ₐ bipro.proj _ () = _
  simp

lemma single_map_up {D : Ac} [Abel D] [Measured D] (F : AF C D) (X : C) (A) :
    ((single X).map F).up A = A := by
  apply Sb.ext
  intro x
  simp_rw [mem_up,proj_map,single_proj,F.map_aid]
  simp
end Series

namespace Machine

open Pave Mixed

variable {o : OrdFrame} {T : PlaceTower} (M : Machine o T)
  (F : GField) (m : o.Axes) (W : o.Width)

lemma extend_refl {m l : o.Axes} (A : Mat F m l) : extend le_rfl A = A := by
  funext n
  ext
  simp [extend,GField.incl]

def diagonal : M.Album (le_refl F) where
  I := Unit
  card := by simp
  copy _ _ := .single _
  row _ _ := by rw [Series.single_proj,Series.single_proj,extend_refl];simp
  refine_slot _ := by rw [Series.single_map_up,refineSlot_refl]

def simple : Survey M F m W 0 := fun _ => {
  K := F
  inc := le_rfl
  album := M.diagonal F
  site := ℕ
  b := fun c => {
    P := {
      rect := fun d => M.slot F m W (d.profile c)
      jet := fun _ => Fin.elim0
    }
    site := fun i => i.elim0
    opp := Fin.elim0
  }
}

variable {F m W M} {n : ℕ}

local notation "P" => M.simple F m W n

lemma simple_up (x) : (P).up x = x := Series.single_map_up M.gen _ _

lemma simple_copy (f) : (P).up.mapScore f = f :=
  Score.ext (funext fun _ => simple_up _)

lemma simple_rect (c d) :
    ((P).reg c).rect d = (P).up (M.slot F m W (d.profile c)) := (simple_up _).symm

variable (hr : (M.reed F m W).Valid (m.r F) W.w)
include hr

lemma simple_bench (c) : ((P).b c).Valid (W.w * F.d) where
  toRectOK := hr.toMorphP.rect c
  sites := inferInstanceAs (Nontrivial ℕ)
  jet_one _ i := i.elim0
  jet_mono _ _ _ i := i.elim0
  jet_direct _ i := i.elim0
  inj i := i.elim0
  spare i := i.elim0
  rank_le_tile _ _ _ := by simp [Pavement.tile]

lemma simple_eq (c) {d} (hd : d.Good (W.w * F.d)) (s r) :
    (P).simplex c d s r = (M.reed F m W).ramp (d.profile c) := by
  rw [Subsingleton.elim r 0]
  exact ((simple_bench (n := n) hr c).single hr (P).up _ (fun _ _ => simple_rect ..) hd s).trans
    (simple_copy _)

end Machine
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
