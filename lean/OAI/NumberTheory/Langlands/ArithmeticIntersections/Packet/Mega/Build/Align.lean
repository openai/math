module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ArrayUL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Template
import OAI.NumberTheory.Langlands.CutsGap

/-! # Aligning representatives on the two sides -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Filter

open Topology

variable {R : Arith} {W : Wires R} {I : Type} {a b : Mat}

abbrev Family (W : Wires R) (I : Type) (a : Mat) :=
  (k : Idx I) → (obj W k).arrayPP.pred a

def read (O : Outcome W) (k : Idx I) : (obj W k).arrayPP.Hom O.space :=
  O.put k.2.e

def Align (O : Outcome W) (U : UFrame I) (x : I → O.space.pred a) (y : Family W I a) :
    Prop :=
  ∀ᶠ k in (frame U).f, read O k (y k) = x k.1

variable {O : Outcome W} {U : UFrame I}

theorem Bears.align {c : I → Chip W a} {y : Family W I a} (h : Bears U c y)
    (O : Outcome W) : Align O U (fun i => (c i).put O) y := by
  filter_upwards [h] with k hk
  obtain ⟨h, hk⟩ := hk
  rw [hk]
  exact (O.put_port (Spot.into h) k.2.e _).trans (by rw [Spot.pull_into]; rfl)

namespace Align

theorem top (O : Outcome W) (U : UFrame I) (a : Mat) :
    Align O U (fun _ => (⊤ : O.space.pred a)) (fun _ => ⊤) :=
  Eventually.of_forall fun k => (read O k).app_top

theorem bot (O : Outcome W) (U : UFrame I) (a : Mat) :
    Align O U (fun _ => (⊥ : O.space.pred a)) (fun _ => ⊥) :=
  Eventually.of_forall fun k => (read O k).app_bot

variable {x x' : I → O.space.pred a} {y y' : Family W I a}

theorem sup (h : Align O U x y) (h' : Align O U x' y') :
    Align O U (fun i => x i ⊔ x' i) (fun k => y k ⊔ y' k) := by
  filter_upwards [h,h'] with k hk hk'
  rw [RawPP.Hom.app_sup, hk, hk']

theorem inf (h : Align O U x y) (h' : Align O U x' y') :
    Align O U (fun i => x i ⊓ x' i) (fun k => y k ⊓ y' k) := by
  filter_upwards [h,h'] with k hk hk'
  rw [RawPP.Hom.app_inf, hk, hk']

theorem map (h : Align O U x y) (f : Mor a b) :
    Align O U (fun i => O.space.map f (x i))
      (fun k => (obj W k).arrayPP.map f (y k)) := by
  filter_upwards [h] with k hk
  rw [RawPP.Hom.app_map, hk]

theorem pre (h : Align O U x y) (f : Mor b a) :
    Align O U (fun i => O.space.pre f (x i))
      (fun k => (obj W k).arrayPP.pre f (y k)) := by
  filter_upwards [h] with k hk
  rw [RawPP.Hom.app_pre, hk]

end Align

variable {S : Arith}
variable {T : Space}
variable (Q : Space.UL U (fun _ => O.space) T)
variable (hw : ∀ t, (W.bundle t).rank = 1)
variable {B : S.Bundle}
  (L : Arith.Bundle.ArrayUL (frame U) (obj W) B)

theorem exists_align (O : Outcome W) (Q : Space.UL U (fun _ => O.space) T)
    [U.CI] (p : T.pred a) : ∃ x y, Q.cls x = p ∧ Align O U x y := by
  obtain ⟨c,hc⟩ := exists_chip O Q p
  obtain ⟨y,hy⟩ := exists_bears U c
  exact ⟨_,_,hc,hy.align O⟩

include hw

theorem len_read (O : Outcome W) (k : Idx I) (x : (obj W k).arrayPP.pred a) :
    O.space.len (read O k x) = (obj W k).arrayRank x := by
  rw [read, O.len_put]
  change _ / _ = _
  rw [W.rank_obj hw, div_one]

theorem Align.len {x : I → O.space.pred a} {y : Family W I a} (h : Align O U x y) :
    B.arrayRank (L.cls y) = T.len (Q.cls x) := by
  apply tendsto_nhds_unique (L.tendsto_len y)
  apply ((Q.tendsto_len x).comp (U.prodFst secondary).tendsto).congr'
  filter_upwards [h] with k hk
  exact (congrArg (fun p => O.space.len p) hk.symm).trans (len_read hw O k _)

variable {x x' : I → O.space.pred a} {y y' : Family W I a}

theorem Align.same (h : Align O U x y) (h' : Align O U x' y')
    (he : Q.cls x = Q.cls x') : L.cls y = L.cls y' := by
  apply B.arrayRank_strict.dist_eq_zero.mp
  unfold RawPP.Length.dist
  rw [← L.cls_sup, ← L.cls_inf, (h.sup h').len Q hw L, (h.inf h').len Q hw L,
      Q.cls_sup, Q.cls_inf, he, sup_idem, inf_idem, sub_self]

variable [U.CI]
variable (O)

theorem exists_image (p : T.pred a) :
    ∃ q, ∀ x y, Align O U x y → Q.cls x = p → q = L.cls y := by
  obtain ⟨x,y,hp,h⟩ := exists_align O Q p
  exact ⟨_, fun x' y' h' hp' => h.same Q hw L h' (hp.trans hp'.symm)⟩

def image (p : T.pred a) : B.arrayPP.pred a :=
  (exists_image O Q hw L p).choose

variable {O} in
theorem Align.image_eq (h : Align O U x y) :
    image O Q hw L (Q.cls x) = L.cls y :=
  (exists_image O Q hw L _).choose_spec _ _ h rfl

/-- The aligned representation. -/
def rep : T.Hom B.arrayPP where
  app := image O Q hw L
  app_top {_} := by rw [← Q.cls_top, (Align.top O U _).image_eq Q hw L, L.cls_top]
  app_bot {_} := by rw [← Q.cls_bot, (Align.bot O U _).image_eq Q hw L, L.cls_bot]
  app_sup p p' := by
    obtain ⟨x,y,rfl,h⟩ := exists_align O Q p
    obtain ⟨x',y',rfl,h'⟩ := exists_align O Q p'
    rw [← Q.cls_sup, (h.sup h').image_eq Q hw L, h.image_eq Q hw L, h'.image_eq Q hw L,
      L.cls_sup]
  app_inf p p' := by
    obtain ⟨x,y,rfl,h⟩ := exists_align O Q p
    obtain ⟨x',y',rfl,h'⟩ := exists_align O Q p'
    rw [← Q.cls_inf, (h.inf h').image_eq Q hw L, h.image_eq Q hw L, h'.image_eq Q hw L,
      L.cls_inf]
  app_map f p := by
    obtain ⟨x,y,rfl,h⟩ := exists_align O Q p
    rw [← Q.cls_map, (h.map f).image_eq Q hw L, h.image_eq Q hw L, L.cls_map]
  app_pre f p := by
    obtain ⟨x,y,rfl,h⟩ := exists_align O Q p
    rw [← Q.cls_pre, (h.pre f).image_eq Q hw L, h.image_eq Q hw L, L.cls_pre]

variable {O} in
theorem Align.rep_eq (h : Align O U x y) :
    rep O Q hw L (Q.cls x) = L.cls y :=
  h.image_eq Q hw L

theorem rank_rep (p : T.pred a) :
    B.arrayRank (rep O Q hw L p) = T.len p := by
  obtain ⟨x,y,rfl,h⟩ := exists_align O Q p
  rw [h.rep_eq Q hw L, h.len Q hw L]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
