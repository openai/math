module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Stage
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.UFrame.BlendWindow
import OAI.NumberTheory.Langlands.UFrame.BlendNat
import OAI.NumberTheory.Langlands.GraphSquare

/-!
Guests landing in haze automatically lift to the stage.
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

variable {X Y : (U.brew fun _ => B).N} {d : ℝ}
variable {H : Cloud}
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
local notation "L0" => AF.seq F (Wires.eval (Cloud.W A) d)

variable [Blend]
local notation "T" => U.tint B a.g

open Wires.MatMap

structure Guest (M : Hall P a U) (H : Cloud) where
  R : TFun H.N M.stage.N
  into : EmbOver H A (R.seq (T).F)
  lands {d : ℝ} {X : H.N} (p : Sb (H.W.eval d X)) :
    (K0).haze.Mem (X := R X) (into.emb.sub p)

namespace Guest
variable {M} (g : Guest M H) {x y : H.N}
local notation "e" => g.into.emb

lemma lands_arr (m : Mor (H.W.eval d x) (H.W.eval d y)) :
    (K0).haze.Arr (X := g.R x) (Y := g.R y) ((e).arr m) := by
  obtain ⟨p, h⟩ := g.lands ((H.W.eval d).graphSb m)
  have t : (K0).value p = (g.R.toAF.seq (L0)).graphSb ((e).arr m) :=
    h.trans ((e).extended.sub_graph_seq (.id _) m)
  refine ⟨p.pull (g.R.bipIso x y).inv, ?_⟩
  rw [Choir.value_pull, t, AF.graphSb_as_ker, AF.graphSb_as_ker, ← Mor.ker_seq, Mor.seq_sub,
    AF.seq_map g.R.toAF, AF.seq_map g.R.toAF, ← Mor.seq_assoc, ← AF.map_seq,
    AF.bipIso_inv_fst, ← AF.map_seq, AF.bipIso_inv_snd]

lemma through (w : H.W.Mat x y) :
    ∃ m : M.W.Mat (g.R x) (g.R y), (λ₀).app m = (e).mat w := by
  apply (M.room.through_iff _).mp
  intro d
  rw [← (e).arr_coeff]
  exact g.lands_arr _

def inlay (w : H.W.Mat x y) : M.W.Mat (g.R x) (g.R y) := (g.through w).choose

lemma inlay_map (w : H.W.Mat x y) : (λ₀).app (g.inlay w) = (e).mat w :=
  (g.through w).choose_spec

lemma cube (w : H.W.Mat x y) (z : H.N) :
    M.runner.active.wr (g.inlay w) (g.R z) ≫ₐ M.W.wire.map (g.R.mul y z).hom =
      M.W.wire.map (g.R.mul x z).hom ≫ₐ g.inlay (H.R.active.wr w z) := by
  apply M.room.injective
  rw [app_seq, app_seq, app_wire, app_wire, app_wr, inlay_map, inlay_map]
  have t (b) : ((e).F.mul b z).hom = (F).map (g.R.mul b z).hom := by
    change ((T).F.mul _ _).hom ≫ₐ _ = _
    rw [mul_hom, Mor.aid_seq]
    rfl
  have h := (e).wr_square w z
  rw [t y, t x] at h
  exact h

lemma mat_rk (w : H.W.Mat x y) (d) :
    (len M.C).rk (M.W.coeff (g.inlay w) d) = (len H.C).rk (H.W.coeff w d) := by
  rw [← M.arr_rk, arr_coeff, inlay_map]
  exact (e).mat_rk ..

def enter : EmbOver H M.stage g.R where
  mat := g.inlay
  mat_wire f := M.room.injective (by rw [inlay_map, Emb.mat_wire]; exact ((λ₀).app_wire (g.R.map f)).symm)
  mat_seq f h := M.room.injective (by rw [app_seq, inlay_map, inlay_map, inlay_map, Emb.mat_seq])
  mat_add f h := M.room.injective (by rw [app_add, inlay_map, inlay_map, inlay_map, Emb.mat_add])
  wr_square := g.cube
  mat_rk := g.mat_rk

lemma sub_enter (p : Sb (H.W.eval d x)) :
    (L).sub (g.enter.emb.sub p) = (e).sub p := by
  obtain ⟨y, w, rfl⟩ := H.W.X_range_surj p
  rw [Emb.sub_range, Emb.sub_range, Emb.arr_coeff, Emb.arr_coeff]
  change (L).sub (M.W.coeff (g.inlay w) d).range = _
  rw [sub_range, arr_coeff, inlay_map]

lemma central [H.Central] (h : (e).Central) : g.enter.emb.Central := by
  intro s X
  exact M.room.injective
    (((g.inlay_map _).trans (h s X)).trans (M.lift_central s (g.R X)).symm)

lemma move {m n} (h : (e).Move m (hat n)) : g.enter.emb.Move m n := by
  intro X Y f
  apply M.room.injective
  exact (g.inlay_map _).trans ((h f).trans (by rw [← g.inlay_map]; exact (M.app_move ..).symm))

end Guest

lemma tint_lands (p : Sb ((E).W.eval d X)) :
    (K0).haze.Mem (X := X) ((T).sub p) := by
  obtain ⟨q, rfl⟩ := U.bsub_surjective bb d X p
  choose y m h using fun i => B.W.X_range_surj (q i)
  refine ⟨⟨fun i => Form.image d (.const (m i))⟩, ?_⟩
  rw [Choir.value, U.tint_bsub]
  refine congrArg _ (funext fun i => ?_)
  dsimp only
  rw [Form.val_image, ← h, Emb.sub_range, Emb.arr_coeff]
  rfl

@[instance_reducible]
def tintGuest : Guest M E where
  R := .id _
  into := ((Emb.id E).seq (T)).over
  lands p := by
    erw [(Emb.id E).seq_sub (T) p, Emb.id_sub]
    exact tint_lands p

def staticOver : EmbOver E M.stage (.id _) :=
  M.tintGuest.enter

@[instance_reducible]
def steady := M.staticOver.emb

lemma steady_central : M.steady.Central :=
  M.tintGuest.central ((Emb.id_central).seq (U.tint_central _ _))

lemma steady_move (m : (E).S.Move) : M.steady.Move m m := by
  obtain ⟨m, rfl⟩ := U.cls_surjective m
  exact M.tintGuest.move ((Emb.id_move _).seq (U.tint_move B a.g m))

lemma steady_mat (f : (E).W.Mat X Y) : (λ₀).app (M.steady.mat f) = (T).mat f :=
  M.tintGuest.inlay_map _

end Hall

variable [Blend]
variable {J : Type} {V : UFrame J} (M : Hall P a U) (N : Hall P a V)
variable (r : V.Reindex U)

namespace Panel

def idx (f : Panel P U X d) : Panel P V ((r.brook bb).F X) d :=
  ⟨fun j => f.cell (r j)⟩

omit [ExtensionKit] in
lemma Level.idx {f : Panel P U X d} (h : f.Level a) : (Panel.idx r f).Level a := by
  obtain ⟨k, tk, hk⟩ := level_iff.mp h
  exact level_iff.mpr ⟨_, tk.comp r.tendsto, r.tendsto.eventually hk⟩

lemma idx_fog (f : Panel P U X d) :
    (r.brook aa).sub (f.fog a) = (f.idx r).fog a :=
  r.brook_bsub ..

end Panel

namespace Hall

@[instance_reducible]
def bridgeGuest : N.Guest M.stage where
  R := (r.brook bb).F
  into := (M.liftUp.seq (r.brook aa)).over
  lands p := by
    erw [M.liftUp.seq_sub (r.brook aa) p, M.lift_sub]
    obtain ⟨f, h⟩ := M.has p
    rw [← h, Panel.idx_fog]
    exact ⟨_, rfl⟩

def bridge : EmbOver M.stage N.stage (r.brook bb).F :=
  (M.bridgeGuest N r).enter

lemma bridge_sub (p : Sb (M.W.eval d X)) :
    N.room.extn.sub ((M.bridge N r).emb.sub p) =
      (r.brook aa).sub (M.room.extn.sub p) := by
  refine ((M.bridgeGuest N r).sub_enter _).trans ?_
  erw [M.liftUp.seq_sub (r.brook aa) p, M.lift_sub]

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make
