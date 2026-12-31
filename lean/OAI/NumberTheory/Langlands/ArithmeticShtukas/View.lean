module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Venue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.FrameVoice

/-!
# BP: specializing windows as a Lease.Screen
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

namespace Gauss.CineCut

open CategoryTheory.Langlands

open LatticeModifications EN

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)
variable {A B : Lab K} {d e : ℝ}

include g in
/-- The positive-width additive pairing has additive rank. -/
lemma pair_measure {I : Type} (U : Ultrafilter I) (x : CineCut R I A d)
    (y : CineCut R I B e) (hd : 0 < d) (he : 0 < e) :
    (x.pair y hd he).size U = x.size U + y.size U := by
  rw [size_frame U (add_pos hd he), size_frame U hd, size_frame U he, frame_pair U g]
  have p := (((venue g).hold (A := A) (y.frame U)).rk_sub (x.frame U) 0)
  have q := (((venue g).keep (A := A) (B := B) 0).rk_sub (y.frame U) 0)
  rw [← p, ← q, venue_pair_zero, sub_add_sub_cancel]

end Gauss.CineCut

open EN LatticeModifications Display Showroom Gauss _root_.Filter
open scoped _root_.Topology

namespace Timbral

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}] [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes}
variable {d : Place.Actual B p} (t : Timbral d) (a : Band (chart p)) (m : Cabin)

open Low
variable {A D : Lab B.K} {e c : ℝ}
local notation "T" => t.scene a m
local notation "L" => Stage.door (Scene.act T)
local notation "pit" => (m.V.prod a.g)

variable {t} (h : t.Valid) (g : d.vocal.Good) (z : a.Ends m.J)

local notation "W" => washer a m h z

structure Views (x : Cellar d a m A e) (y : CabinCut d m A e) : Prop where
  source : t.Ticketed a m x
  eq (he : 0 < e) : (W).wash he (t.splice a m x) = t.flick a m y

namespace Views

variable {a m h z}
variable {x : Cellar d a m A e} {y : CabinCut d m A e}
variable (k : Views a m h z x y)
include k

lemma size (he : 0 < e) : x.size (pit).ultra = y.size m.V.ultra := by
  rw [t.size_double, t.size_single a, ← k.eq he]
  exact ((W).size (k.source he)).symm

lemma mono (he : 0 < e) {x' y'} (k' : Views a m h z x' y') :
    CineCut.loss (pit).ultra x x' = 0 → CineCut.loss m.V.ultra y y' = 0 := by
  rw [t.loss_double, t.loss_single a, ← k.eq he, ← k'.eq he, gap_eq_zero, gap_eq_zero]
  exact (W).mono (k.source he) (k'.source he)

lemma lower (he : 0 < e) (le : e ≤ c) : Views a m h z (x.lower le) (y.lower le) := by
  refine ⟨(lower_ticket he le).mpr k.source, fun _ => ?_⟩
  rw [splice_lower, flick_lower, (W).up_push (k.source he), k.eq he]
  rfl

lemma raise (he : 0 < e) (le : e ≤ c) : Views a m h z (x.raise le) (y.raise le) := by
  refine ⟨(raise_ticket he le).mpr k.source, fun _ => ?_⟩
  rw [splice_raise, flick_raise, (W).down_pull (k.source he), k.eq he]
  rfl

omit k in
private lemma turn_wash (he : 0 < e) {X Y : (t.actor a m).N}
    (f : IsoA X Y) {u : (T).act.Cut e X} (hu : (L).On he u) :
    (W).wash he (((eval (T).act.F e).map f.hom).push u) =
      ((eval (T).ends.F e).map f.hom).push ((W).wash he u) := by
  symm
  apply eq_of_le_of_rk_ge ((W).inc f.hom hu (hu.push f.hom) le_rfl)
  apply le_of_eq
  exact ((W).size (hu.push f.hom)).trans <|
    ((len _).sb_push_monic ((eval (T).act.F e).iso f).hom_monic u).trans <|
    ((W).size hu).symm.trans <|
    ((len _).sb_push_monic ((eval (T).ends.F e).iso f).hom_monic ((W).wash he u)).symm

lemma move (he : 0 < e) (f : Lab.Gate A D) : Views a m h z (x.move f) (y.move f) := by
  refine ⟨k.source.move f, fun _ => ?_⟩
  rw [splice_move, flick_move, turn_wash he _ (k.source he), k.eq he]

lemma box_le (he : 0 < e) {x' : Cellar d a m D e} {y'} (k' : Views a m h z x' y') :
    t.flick a m (y.box y') ≤ (W).wash he (t.splice a m (x.box x')) := by
  rw [splice_box _ _ _ _ _ he, flick_box _ _ _ _ _ he,
    turn_wash he _ ((k.source he).rectangle (k'.source he)),
    ← k.eq he, ← k'.eq he]
  apply Mor.push_mono
  have h := (W).rectangle_le (k.source he) (k'.source he)
  simpa using h

include g in
lemma pair [BFSingAPI d.R.C] (he : 0 < e) (hc : 0 < c)
    {x' : Cellar d a m D c} {y'} (k' : Views a m h z x' y') :
    Views a m h z (x.pair x' he hc) (y.pair y' he hc) := by
  have b := k.raise he (le_add_of_nonneg_right hc.le)
  have b' := k'.raise hc (le_add_of_nonneg_left he.le)
  have s : t.Ticketed a m (x.pair x' he hc) := b.source.box b'.source
  refine ⟨s, fun hd => ?_⟩
  symm
  apply eq_of_le_of_rk_ge
  · exact b.box_le hd b'
  rw [← t.size_single]
  apply le_of_eq
  refine ((W).size (s hd)).trans ((t.size_double ..).symm.trans ?_)
  rw [CineCut.pair_measure g, CineCut.pair_measure g, k.size he, k'.size hc]

end Views

def pitScreen [BFSingAPI d.R.C] :
    (pitLease a m h g).Screen m.V.ultra where
  sp := Views a m h z
  source k := k.source
  target {A e x} he hx := by
    obtain ⟨y, hy⟩ := (T).single.onto ((W).wash he (t.splice a m x))
    exact ⟨y, hx, fun _ => hy.symm⟩
  size he k := k.size he
  mono he k k' := k.mono he k'
  still S he := by
    obtain ⟨k, e⟩ := t.rewind a m h he (CineCut.still _ S)
    exact ⟨k, fun _ => e z⟩
  lower he le k := k.lower he le
  raise he le k := k.raise he le
  move he f k := k.move he f
  pair he hc k k' := k.pair g he hc k'

end Timbral
end OAI.NumberTheory.Langlands.ArithmeticShtukas
