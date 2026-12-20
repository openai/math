module

public import OAI.NumberTheory.EllipticRank.ANG.Mask.Flight
public import OAI.NumberTheory.EllipticRank.ANG.Paint.Fuel
public import OAI.NumberTheory.EllipticRank.Gate.Drum.Return

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

namespace Flight
variable (F : Flight t)

open Drum

open LEX LEX.Env LEX.Env.Trace

variable {r : Shard} {P : Source A r}

abbrev crate (P : Source A r) :=
  piSt (fun _ : Fin (len t) => Kit.st P.desk)

abbrev tray (P : Source A r) : (space t).lex.Seat (crate P) := ⟨0⟩
abbrev tank (r : Shard) : (space t).lex.Seat (fuel (space t) F.problem r.label) := ⟨1⟩

variable (P)

abbrev letter (i : r.label) (x : Fin (len t)) (u : (space t).Ω) :=
  P.x ((tray P).sym u x) i

def f : (space t).Ω → X F.problem r.label t.Lane t.k :=
  fun u i a x => letter P i x u a

abbrev trace0 := start {(tray P).root}

abbrev τ := (trace0 P).enlarge {(F.tank r).root}
abbrev test := Env.tap (tray P).sym + Env.tap (F.tank r).sym

lemma apart : (F.tank r).root ≠ (tray P).root := fun e => Nat.noConfusion (congrArg Root.index e)

lemma new : (F.tank r).root ∉ (trace0 P).roots := by simpa using F.apart P

lemma good_test : (F.τ P).Good (F.test P) :=
  (F.tank r).add_good ((tray P).good 0) (F.new P) 0

lemma left : (F.τ P).Live (F.test P) (tray P).sym := .le Flow.Test.fst_le
lemma right : (F.τ P).Live (F.test P) (F.tank r).sym := .le Flow.Test.snd_le

lemma typed : XTyped (F.f P) :=
  fun i a x => ((hue_pi _ (fun _ : Fin (len t) => Kit.st P.desk) x _).mpr (P.hue i a)).seat (tray P)

lemma clear [WAPI] (h : t.House) (i : r.label) (x : Fin (len t)) :
    Clear (Src t) A.sku 0 (Real.exp 0) (letter P i x) := by
  let z (_ : Fin (len t)) := Kit.st P.desk
  have c := (P.costume i).carry _ (carry_pi h.estate.traffic z x)
  refine Clear.seat h.estate.traffic (tray P) ((hue_pi _ z x (fun u => P.x u i)).mpr ?_) c.lit c.fits
  have rec' (u) := recover (by unfold room; positivity) ((P.costume i).fit.1 u)
  refine Hue.pi fun j => (P.hue i j).by_eq fun u v e => ?_
  calc
    _ = _ := (rec' u j).symm
    _ = _ := (congrArg ZMod.valMinAbs e).trans (rec' v j)

lemma ht : (∑ root ∈ (F.τ P).roots, root.ht) ≤ len t * P.desk.ht := by
  simp only [τ,trace0, start_enlarge]
  rw [Finset.union_comm,Finset.singleton_union]
  change (∑ root ∈ ({(F.tank r).root,(tray P).root} : Finset _), root.ht) ≤ _
  rw [Finset.sum_insert (Finset.mem_singleton.not.mpr (F.apart P)),Finset.sum_singleton,
    (tray P).ht,(F.tank r).ht,Env.ht,Env.ht,(fuel_open (space t) F.problem r.label).height, zero_div, zero_add]
  change _ / (1:ℝ) ≤ _
  rw [div_one]
  have k := Reel.ht_pi (fun _ : Fin (len t) => (Kit.st P.desk).ready)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at k
  rw [Kit.ht_eq P.desk]
  exact k

lemma live_f : (trace0 P).Live (Env.tap (tray P).sym) (F.f P) :=
  Live.map (f := (tray P).sym) .refl fun u i a x => (P.x (u x) i a : t.R)

lemma input : len t * P.desk.e ≤ (trace0 P).H (Env.tap (tray P).sym) (F.f P) := by
  have j (u v) (e : F.f P u = F.f P v) : (tray P).sym u = (tray P).sym v := by
    funext x
    apply P.inj
    funext i a
    exact congrFun (congrFun (congrFun e i) a) x
  apply le_trans _ (((tray P).good 0).H_mono (F.live_f P) j)
  rw [H_self,Env.rate]
  have e := Reel.H_tuple (fun _ : Fin (len t) => (Kit.st P.desk).ready.roll) (fun _ => id)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  change _ ≤ _ * ((1:ℝ)/1)
  rw [div_one,mul_one]
  rw [Kit.e_eq P.desk]
  exact e.ge

abbrev out0 := output F.problem (F.f P) (F.tank r).sym

abbrev m := Huge.m t.toDial F.Z
abbrev shards (r : Shard) : Shard := {label := r.label × Fin F.m}

def out (u) (j : (F.shards r).label) (i) := F.out0 P u j.1 i j.2

lemma live_out : (F.τ P).Live (F.test P) (F.out P) :=
  (output_live (F.typed P) (fuel_typed _) ((F.live_f P).enlarge_left _ _) (F.right P)).map
    fun g (j : (F.shards r).label) i => g j.1 i j.2

lemma transfer [WAPI] (h : t.House) :
    len t * P.desk.e ≤ (F.τ P).H (F.test P) (F.out P) +
      t.s^5 * (Nat.card r.label * len t) := by
  apply (F.input P).trans
  apply (liftH (h.spirit _ _) F.ready (small t) (F.tank r) (F.typed P) ((tray P).good 0)
    (F.live_f P) (F.new P)).trans
  refine add_le_add ((F.good_test P).H_mono (F.live_out P) fun _ _ e => ?_) (F.fee r)
  funext i a z
  exact congrFun (congrFun e (i,z)) a

end Flight
end Mask
end OAI.NumberTheory.EllipticRank.ANG
