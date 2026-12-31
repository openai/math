module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Ticker

/-!
The screen, ambient embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make

open scoped Ac
open Cloud Wires

open Filter bip
open scoped Topology
variable [Serre.Available.{0}] [Brew]

variable {B : Cloud} {D : DiskChart}

variable [B.Central] {P : Pod B D} {a : Band D}
variable {I : Type} {U : UFrame I}
local notation "bb" => fun _ : I => B
local notation "E" => U.brew bb

variable {X Y Z : (U.brew fun _ => B).N} {d : ℝ}
local notation "K0" => Choir.dewning P a U
local notation "aa" => fun _ : I => a.g.brew (fun _ => B)
local notation "A" => U.brew aa

variable [ExtensionKit.{0, 0}]

namespace Hall
variable (M : Hall P a U)
local notation "λ₀" => M.room.mm
local notation "L" => M.room.extn

local notation "F" => Choir.F K0
local notation "hat" => mark a

open Wires.MatMap.Extension

open Wires.MatMap

lemma app_wr (f : M.W.Mat X Y) (Z : (E).N) :
    (λ₀).app (M.runner.active.wr f Z) = (A).R.active.wr ((λ₀).app f) (F Z) := by
  apply (A).W.coeff_ext
  intro t
  rw [← (L).arr_coeff, Running.coeff_wr, Running.coeff_wr, ← (L).arr_coeff]
  exact M.arr_wr _ _

lemma app_move (m : (E).S.Move) (f : M.W.Mat X Y) :
    (λ₀).app (M.runner.stored.move m f) = (A).R.stored.move (hat m) ((λ₀).app f) := by
  apply (A).W.coeff_ext
  intro t
  rw [← (L).arr_coeff, Running.coeff_move, Running.coeff_move, ← (L).arr_coeff]
  exact M.arr_mv _ _

lemma app_wl (Z : (E).N) (f : M.W.Mat X Y) :
    (λ₀).app (M.runner.active.wl Z f) = (A).R.active.wl (F Z) ((λ₀).app f) := by
  simp only [Active.wl, app_seq, app_wire, app_wr]
  rfl

lemma supports {f : M.W.Mat X Y} {r}
    (h : (A).R.stored.Supports (flag a r) ((λ₀).app f)) :
    M.runner.stored.Supports r f := by
  intro m n e
  apply M.room.injective
  rw [app_move, app_move]
  exact h (mark_agree _ e)

lemma handles : M.runner.HasHandles := by
  intro r hr
  obtain ⟨Z, hZ, w, h⟩ := M.liver hr
  refine ⟨Z, hZ, w, M.supports h.supports, M.room.injective ?_, fun f => M.supports ?_⟩
  · rw [app_seq, app_aid]
    exact h.invol
  · simp only [app_seq, app_wl, app_wr, flag_compl]
    exact h.release _

/-- The rich running cloud on haze. -/
@[instance_reducible]
def stage : Cloud where
  N := (E).N
  C := M.C
  S := (E).S
  W := M.W
  R := M.runner
  handles := M.handles

instance : M.stage.Central where
  toTau := M.scalars.toTau
  tau_range' := M.scalars.tau_range'
  tau_ker' := M.scalars.tau_ker'
  wr' d s X Y := M.arr_inj <|
    (M.arr_wr _ _).trans (by erw [M.scalars.arr_tau, M.scalars.arr_tau]; exact Central.wr' ..)
  move' d s m X := M.arr_inj <|
    (M.arr_mv _ _).trans (by erw [M.scalars.arr_tau]; exact Central.move' ..)

variable [Blend]
local notation "T" => U.tint B a.g

omit [B.Central] [ExtensionKit] in
lemma mul_hom (X Y : (E).N) :
    ((T).F.mul X Y).hom = aid ((T).F X ⊗ₒ (T).F Y) := rfl

def over : EmbOver M.stage A (T).F where
  mat := (λ₀).app
  mat_wire := (λ₀).app_wire
  mat_seq := (λ₀).app_seq
  mat_add := (λ₀).app_add
  mat_rk f d := (M.room.scales d f).trans (mul_one _)
  wr_square f Z := by
    erw [mul_hom, AF.map_aid, Mor.seq_aid, mul_hom, AF.map_aid, Mor.aid_seq]
    exact (M.app_wr f Z).symm

@[instance_reducible]
def liftUp : Emb M.stage A := M.over.emb

lemma lift_move (m : (E).S.Move) : M.liftUp.Move m (hat m) :=
  fun _ _ f => M.app_move m f

lemma lift_central : M.liftUp.Central := by
  intro s X
  apply (A).W.coeff_ext
  intro t
  rw [Wires.coeff_scalar]
  erw [← (L).arr_coeff, M.stage.W.coeff_scalar]
  exact M.scalars.arr_tau ..

lemma lift_sub (p : Sb (M.W.eval d X)) : M.liftUp.sub p = (L).sub p :=
  ((L).sub_unique M.liftUp.extended p).symm

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
