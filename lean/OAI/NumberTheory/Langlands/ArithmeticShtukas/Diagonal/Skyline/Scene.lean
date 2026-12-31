module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Echo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline.Reach

/-!
# Pulling the reference weather back along the echo map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline

open Filter
open scoped Ac Topology

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {σ : SpoolData K}
  {G H : Stock K S} {t : Tie G H} {O : Orchestra σ G H} {s : Stage σ S}
variable (p : s.Score O.motif)

/-- Proposed specialization on cuts in score stage via column realization. -/
def fixedCut (d : ℝ) {X} (a : Sb (G.F X)) : Sb (s.D.W.eval d (s.root X)) :=
  (s.D.W.coeff (p.fixed (O.col a)) d).range

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew]
variable {B : Cloud} {F : TFun K B.N} {w : Weather G H B F}
  {v : O.motif.Voice B F}

structure Scene (t : Tie G H) (w : Weather G H B F) (v : O.motif.Voice B F) : Prop where
  tie : t.Laws
  clear : w.Clear t
  long : w.Long
  laws : O.Laws t
  sings : O.Sings w v

variable (z : Scene t w v)

local notation "diag" => s.U.bdiag B
local notation "C" => s.U.brew (fun _ => B)
local notation "e" => Cloud.EmbOver.emb (echo p (fun _ => v))
local notation "di" => F.seq (Cloud.Emb.F diag)
local notation "ei" => s.root.seq (Cloud.Emb.F e)

omit [Wires.ExtensionKit.{0,0}] in
theorem ref_mat {X Y} (f : O.Arrow X Y) :
    (e).mat (p.fixed f) = (diag).mat (v.play f) :=
  echo_mat p (fun _ => v) (s.root X) (s.root Y) (fun _ => f)

include z in
theorem ref_cut (d : ℝ) {X} (a : Sb (G.F X)) :
    (e).sub (fixedCut p d a) = (diag).sub (w.cut d a) := by
  rw [fixedCut, ← z.sings.col, (diag).sub_range, (diag).arr_coeff,
    (e).sub_range, (e).arr_coeff, ref_mat]

omit [Wires.ExtensionKit.{0,0}] in
theorem ref_mul (X Y : K) : ((di).mul X Y).hom = ((ei).mul X Y).hom := by
  apply s.U.spool_ext (fun _ => B.wireMass)
  intro i
  change aid _ ≫ₐ (F.mul X Y).hom = (F.mul X Y).hom ≫ₐ F.map (aid _)
  rw [AF.map_aid, Mor.seq_aid, Mor.aid_seq]

section
variable {d : ℝ} (hd : 0 < d)

def refView (s : Stage σ S) : ((B.R.port hd).pull F).Emb
    (((s.U.brew fun _ => B).R.port hd).pull (F.seq (s.U.bdiag B).F)) :=
  view F (s.U.bdiag B) hd _ rfl fun _ _ => rfl

def echoView (v : O.motif.Voice B F) : ((s.D.R.port hd).pull s.root).Emb
    (((C).R.port hd).pull di) :=
  view s.root (echo p (fun _ => v)).emb hd _ rfl fun {X} Y a => by
    rw [← ref_mul p (v := v) X Y]
    rfl

end

def skyWeather (z : Scene t w v) : Weather G H s.D s.root where
  sp {d} hd := reachSpec (echoView p hd v) (fun a => fixedCut p d a)
    ((refView hd s).spec.comp (w.sp hd)) fun a =>
      (ref_cut p z d a).trans (congrArg (diag).sub (w.cut_eq hd a))
  hor {d} hd := reachEmb (echoView p hd v) (fun a => fixedCut p d (t.inc.sb a))
    ((refView hd s).comp (w.hor hd)) fun a =>
      (ref_cut p z d (t.inc.sb a)).trans
        (congrArg (diag).sub (z.clear.laws.horizontal hd a).symm)

theorem sky_cut (d : ℝ) {X} (a : Sb (G.F X)) :
    (skyWeather p z).cut d a = fixedCut p d a := by
  by_cases hd : 0 < d
  · exact (skyWeather p z).cut_eq hd a
  · apply (e).sub_injective
    rw [ref_cut p z, Weather.cut, dite_eq_right hd, Weather.cut, dite_eq_right hd,
      (e).sub_bot, (diag).sub_bot]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Skyline
