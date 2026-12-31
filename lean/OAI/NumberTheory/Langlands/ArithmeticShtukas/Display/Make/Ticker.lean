module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Ambient
public import OAI.NumberTheory.Langlands.Wires.Ticks
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.GraphSquare

/-!
Running the hall.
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
local notation "J" => M.W.eval d
local notation "Act" => Running.activeAt (Cloud.R A) d
local notation "StoreAt" => Running.storedAt (Cloud.R A) d
local notation "hat" => mark a

open Wires.MatMap.Extension
local notation "L0" => AF.seq F (Wires.eval (Cloud.W A) d)

omit [ExtensionKit] in
lemma graph (f : Mor (J X) (J Y)) : (L).sub ((J).graphSb f) = (L0).graphSb ((L).arr f) :=
  (L).sub_graph_seq (.id _) f

omit [ExtensionKit] in
lemma fog_arr (f : Mor (J X) (J Y)) :
    ∃ g : Panel P U (bip X Y) d, g.fog a = (L0).graphSb ((L).arr f) := by
  rw [← M.graph]
  exact M.has _

lemma mg (f : Mor (J X) (J Y)) (m : (A).S.Move) :
    (A).R.moveSb m ((L0).graphSb ((L).arr f)) =
      (L0).graphSb ((StoreAt).move m ((L).arr f)) := by
  rw [← (A).R.moveEx_arr]
  exact ((A).R.moveEx m).sub_graph_seq (F) _

lemma mv (m : (E).S.Move) (f : Mor (J X) (J Y)) :
    ∃ g, (L).arr g = (StoreAt).move (hat m) ((L).arr f) := by
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  obtain ⟨p, hp⟩ := M.fog_arr f
  refine (M.room.arr_iff _).mp ⟨p.move m, ?_⟩
  exact (p.fog_move a m).trans (by rw [hp, M.mg]; rfl)

private lemma cylg (f : Mor (J X) (J Y)) (Z : (E).N) :
    (A).R.cyl (F Z) ((L0).graphSb ((L).arr f)) =
      ((tRight Z).seq (L0)).graphSb ((Act).wr ((L).arr f) (F Z)) := by
  have e : (Act).wr ((L).arr f) (F Z) =
      ((A).R.whiskEx (F Z)).arr ((L).arr f) := ((A).R.whiskEx_arr ..).symm
  rw [e]
  exact ((A).R.whiskEx (F Z)).sub_graph_seq (F) _

lemma whisk (f : Mor (J X) (J Y)) (Z : (E).N) :
    ∃ g : Mor (J (X ⊗ₒ Z)) (J (Y ⊗ₒ Z)), (L).arr g = (Act).wr ((L).arr f) (F Z) := by
  obtain ⟨p, hp⟩ := M.fog_arr f
  refine (M.room.arr_iff _).mp ⟨(p.cyl Z).pull ((tRight Z).bipIso X Y).inv, ?_⟩
  apply ((K0).value_pull ..).trans
  rw [show (K0).value _ = _ from p.fog_cyl a Z, hp, M.cylg]
  rw [AF.graphSb_as_ker, AF.graphSb_as_ker, ← Mor.ker_seq, Mor.seq_sub,
    AF.seq_map (tRight Z), AF.seq_map (tRight Z), ← Mor.seq_assoc, ← AF.map_seq,
    AF.bipIso_inv_fst, ← AF.map_seq, AF.bipIso_inv_snd]

def move (m : (E).S.Move) (f : Mor (J X) (J Y)) : Mor (J X) (J Y) :=
  (M.mv m f).choose

lemma arr_move (m : (E).S.Move) (f : Mor (J X) (J Y)) :
    (L).arr (M.move m f) = (StoreAt).move (hat m) ((L).arr f) := (M.mv m f).choose_spec

def rub (f : Mor (J X) (J Y)) (Z : (E).N) : Mor (J (X ⊗ₒ Z)) (J (Y ⊗ₒ Z)) :=
  (M.whisk f Z).choose

lemma arr_rub (f : Mor (J X) (J Y)) (Z : (E).N) :
    (L).arr (M.rub f Z) = (Act).wr ((L).arr f) (F Z) := (M.whisk f Z).choose_spec

variable (d) in
def active : Active (J) where
  wr := M.rub
  wr_seq f g Y := M.arr_inj (by rw [arr_seq, arr_rub, arr_rub, arr_rub, arr_seq, Active.wr_seq])
  wr_add f g Y := M.arr_inj (by rw [arr_add, arr_rub, arr_rub, arr_rub, arr_add, Active.wr_add])
  wr_passive f Y := M.arr_inj (by rw [arr_rub, arr_eval, arr_eval, Active.wr_passive]; rfl)
  wr_natural f g := M.arr_inj (by
    simp only [arr_seq, arr_rub, arr_eval]
    exact (Act).wr_natural _ ((F).map g))
  wr_unit f := M.arr_inj (by
    simp only [arr_seq, arr_rub, arr_eval]
    exact (Act).wr_unit _)
  wr_assoc f Y Z := M.arr_inj (by
    simp only [arr_seq, arr_rub, arr_eval]
    exact (Act).wr_assoc _ (F Y) (F Z))

lemma arr_wr (f : Mor (J X) (J Y)) (Z : (E).N) :
    (L).arr ((M.active d).wr f Z) = (Act).wr ((L).arr f) (F Z) :=
  M.arr_rub ..

lemma arr_wl (Z : (E).N) (f : Mor (J X) (J Y)) :
    (L).arr ((M.active d).wl Z f) = (Act).wl (F Z) ((L).arr f) := by
  simp only [Active.wl, arr_seq, arr_wr, arr_eval]
  rfl

local notation "ι" => tUnit (Cloud.N E)

lemma co_support {w : M.W.Mat X Y} {r}
    (h : (A).R.stored.Supports (flag a r) ((λ₀).app w))
    {m n} (e : (E).S.Agree r m n) :
    M.move m (M.W.coeff w d) = M.move n (M.W.coeff w d) := by
  apply M.arr_inj
  rw [arr_move, arr_move, arr_coeff]
  exact (A).R.supports_coeff h d (mark_agree a e)

lemma co_induce {m} {w : M.W.Mat ι ι}
    (h : (A).R.stored.Induces (hat m) ((λ₀).app w)) (f : Mor (J X) (J Y)) :
    (M.active d).wr f ι ≫ₐ (M.active d).wl Y (M.W.coeff w d) =
      (M.active d).wl X (M.W.coeff w d) ≫ₐ (M.active d).wr (M.move m f) ι := by
  obtain ⟨g, rfl⟩ := M.W.X_coeff_surj f
  apply M.arr_inj
  simp only [arr_seq, arr_wr, arr_wl, arr_move, arr_coeff, ← Running.coeff_move,
    ← Running.coeff_wr, ← Running.coeff_wl, ← Wires.coeff_seq, h ((λ₀).app g)]

variable (d) in
def stored : Stored (E).S (M.active d) where
  move m := M.move m
  move_one f := M.arr_inj (by rw [arr_move, mark_one, Stored.move_one])
  move_mul m n := fun f => M.arr_inj (by rw [arr_move, arr_move, arr_move, mark_mul, Stored.move_mul])
  move_passive m := fun f => M.arr_inj (by rw [arr_move, arr_eval, Stored.move_passive])
  move_seq m := fun f g => M.arr_inj (by rw [arr_move, arr_seq, arr_seq, arr_move, arr_move,
    Stored.move_seq])
  move_add m := fun f g => M.arr_inj (by rw [arr_move, arr_add, arr_add, arr_move, arr_move,
    Stored.move_add])
  move_wr m := fun f Z => M.arr_inj (by rw [arr_move, arr_wr, arr_wr, arr_move, Stored.move_wr])
  exists_tiny' f := by
    obtain ⟨p, h⟩ := M.fog_arr f
    obtain ⟨r, hr, e⟩ := p.fog_tiny a
    refine ⟨r, hr, fun g => M.arr_inj ?_⟩
    rw [arr_move, arr_move, ← (L0).graphSb_inj, ← M.mg, ← M.mg, ← h]
    exact e g
  commute_move hd := fun f g => by
    apply M.arr_inj
    simp only [arr_seq, arr_wr, arr_wl, arr_move]
    exact (StoreAt).commute_move (mark_apart a hd) _ _
  inner' ht := fun hm => by
    obtain ⟨w, s, i⟩ := M.heart ht hm
    exact ⟨(M.W.win d).iso w, fun e => M.co_support s e, fun f => M.co_induce i f⟩

lemma arr_mv (m : (E).S.Move) (f : Mor (J X) (J Y)) :
    (L).arr ((M.stored d).move m f) = (StoreAt).move (hat m) ((L).arr f) :=
  M.arr_move ..

def ticks : M.W.Ticks (E).S where
  activeAt := M.active
  storedAt := M.stored
  rank_unit := (E).R.rank_unit
  rank_tensor := (E).R.rank_tensor
  rk_wr f Z := by
    rw [← M.arr_rk, arr_wr, (A).R.rk_wr, Choir.rank_dewning, arr_rk]
    rfl
  wr_ok f Z := by
    intro d e h
    apply M.arr_inj
    simp only [arr_seq, arr_down, arr_wr, arr_coeff, ← Running.coeff_wr]
    exact (A).W.coeff_down ..
  move_ok m := fun f => by
    intro d e h
    apply M.arr_inj
    simp only [arr_seq, arr_down, arr_mv, arr_coeff, ← Running.coeff_move]
    exact (A).W.coeff_down ..

lemma inner : M.ticks.Inner := by
  intro r hr m hm
  obtain ⟨w, s, i⟩ := M.heart hr hm
  refine ⟨w, fun _ _ e => M.W.coeff_ext fun d => M.co_support s e, ?_⟩
  intro X Y f
  apply M.W.coeff_ext
  intro d
  rw [Wires.coeff_seq, Wires.coeff_seq]
  exact M.co_induce i _

def runner : M.W.Running (E).S := M.ticks.mkRunning M.inner

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
