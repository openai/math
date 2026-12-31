module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Site
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Perch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bill
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Sheets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Codec
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.Needle

import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Comparison
import OAI.NumberTheory.Langlands.BlochKato.TP.FusionDefs
import all OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Bill

/-!
# The prefix geometry at adiabatic scale
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

open Horizontal Gait
open scoped Classical

/-- A swift horizon for a given active axis. -/
structure Horizon (A : Aura K) (S : Finset (Place ℚ)) (_ : Batch) where
  x : ℕ
  k : ℕ → ℕ
  fast : swift k
  valid : (A.D.baseline S).Valid
  width : A.b x = 1

namespace Horizon

variable {A : Aura K} {S : Finset (Place ℚ)} {I : Batch} (c : Horizon A S I)
local notation "d₀" => Cadre.baseline A.D S

abbrev site (n : ℕ) : Site A.D S :=
  ⟨c.x, c.k n, c.valid, c.width⟩

abbrev stripe := (d₀).stripe I c.k
abbrev page := (d₀).Page I c.x c.k
abbrev bill := (d₀).bill I c.x c.k

def day : HB I := pace I c.k ^ 10
def h := c.day + 1
def depth (v : Place ℚ) := c.day + if v = firstPlace S then 1 else 0
def q (v : Place ℚ) : HD I K := pun c.x v (c.depth v)
abbrev roost (v : Place ℚ) : HD I K := perch c.x Y.berth v c.h
def room := (d₀).spend c.x c.stripe
def rise (v) := c.room + c.roost v
def kernel (v) := c.rise v - c.q v

lemma neat : (d₀).Neat c.stripe := (d₀).neat_stripe I c.fast

lemma day_nn : 0 ≤ c.day := pow_nonneg (zero_le_one.trans (c.fast.one_le_pace I)) _

lemma h_one : 1 ≤ c.h := le_add_of_nonneg_left c.day_nn

lemma roof : ∃ n : ℕ, c.h ≤ HB.natScale ^ (n + 1) := by
  simpa only [h, day, map_one, add_comm (1 : HB I)] using Desk.roof I c.fast 1

lemma depth_nn (v) : 0 ≤ c.depth v := add_nonneg c.day_nn (by split <;> simp)

lemma depth_le (v) : c.depth v ≤ c.h := add_le_add le_rfl (by split <;> simp)

lemma q_nn (v) : 0 ≤ c.q v := pun_nonneg (c.depth_nn v)

lemma shallow (v) : c.q v ≤ pun c.x v c.h := pun_mono (c.depth_le v)

lemma room_nn : 0 ≤ c.room := (d₀).spend_nonneg c.x c.neat.1

lemma roost_nn (v) : 0 ≤ c.roost v := perch_nonneg c.h_one

private lemma start :
    (d₀).start I c.x = -pun c.x (firstPlace S) 1 := by
  have wd : (d₀).width c.x = 1 := by
    change A.b c.x + Pole.width ((0 : ℕ →₀ Pole K) c.x) = 1
    simp [c.width]
  have base : (d₀).base I = 0 := map_zero (REC.charge I)
  rw [Desk.start, base, zero_sub, Desk.head_eq_tag, wd, map_one]

lemma start_low : (d₀).start I c.x ≤ 0 := by
  rw [c.start]
  exact neg_nonpos.mpr (pun_nonneg zero_le_one)

lemma room_eq : c.room = c.page - (d₀).start I c.x := ((d₀).Pad_fee ..).symm

lemma page_le (v) : c.page ≤ c.rise v := by
  refine le_trans ?_ (le_add_of_nonneg_right (c.roost_nn v))
  rw [c.room_eq]
  simpa using sub_le_sub_left (c.start_low) c.page

lemma fee : -c.bill = ∑ v ∈ S, c.q v := by
  have eq (v) : c.q v = pun c.x v c.day + if v = firstPlace S then pun c.x v 1 else 0 := by
    unfold q pun depth
    rw [HP.tag_add, map_add]
    split
    · rfl
    · rw [HP.tag_zero, map_zero]
  simp only [eq]
  rw [bill, Desk.bill, Desk.leaf, c.start, c.fast.stripe,
    Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (c.site 0).first,
    sum_pun, neg_sub, sub_neg_eq_add]
  rfl

lemma covered : -badge S c.x c.h ≤ c.bill := by
  rw [neg_le, c.fee, ← sum_pun]
  exact Finset.sum_le_sum (fun v _ => c.shallow v)

/-! ## Trace shapes -/

lemma day_draw : Draw c.day (fun n _ => days (c.k n)) := (c.fast.draw_pace I).pow 10

lemma h_draw : Draw c.h (fun n _ => (c.site n).h) := c.day_draw.add HB.draw_one

lemma q_draw (v) :
    Draw (c.q v) (fun n _ => rect (Finsupp.single c.x ((c.site n).cut v))) := by
  have d : Draw (c.depth v) (fun n _ => (c.site n).depth v) := by
    unfold depth Site.depth
    by_cases hv : v = firstPlace S
    · simp only [ite_eq_left hv]; exact c.day_draw.add HB.draw_one
    · simp only [ite_eq_right hv]; exact c.day_draw.add draw_zero
  simpa only [q, pun, map_smul, Site.cut, Y.badge, rect_single] using
    (d.tag (K := K) (fun _ _ => v)).mark c.x

lemma room_draw : Draw c.room (fun n _ => rect (c.site n).room) := by
  simp only [Site.room, rect_single]
  exact (d₀).draw_spend c.x ((d₀).draw_stripe I c.fast)

lemma roost_tab (v) :
    A.Tableau (c.roost v) (fun n _ => rect ((c.site n).perch v)) := by
  simp only [Site.perch_tack]
  exact A.perch_table c.h_one c.h_draw

private lemma add_room {t : HD I K} (hi : (A.hbar I).High t) : (A.hbar I).High (c.room + t) := by
  rw [add_comm]
  exact hi.add (A.P.hbar_ok fun j => (A.D.pos j).le) c.room_nn (Bar.null_mark _ _ _)

lemma rise_tab (v) :
    A.Tableau (c.rise v)
      (fun n _ => rect ((c.site n).room + (c.site n).perch v)) where
  rect := add_zero _
  high := c.add_room (c.roost_tab v).high
  draw := by simp only [map_add]; exact c.room_draw.add (c.roost_tab v).draw

lemma kernel_tab (v) :
    A.Tableau (c.kernel v) (fun n _ => rect ((c.site n).kernel v)) where
  rect := by simp [kernel, (c.rise_tab v).rect, q, pun]
  high := by
    rw [kernel, rise, add_sub_assoc]
    exact c.add_room (A.perch_high_gap c.width (c.depth_le v))
  draw := by
    simp only [Site.kernel, map_sub]
    exact (c.rise_tab v).draw.sub (c.q_draw v)

/-! ## Page criterion for reading a needle -/

variable {R : Type} [Ring R] {F : Fabric R (HD I K)} (al : F.Aligned (A.hbed I))

def Reads (pivot : Place ℚ → HB I → F.A) (y : F.A) : Prop :=
  ∀ v ∈ S, y - (pivot v c.h - pivot (firstPlace S) 1) ∈ F.W (c.kernel v)

private lemma disj {v w : Place ℚ} {a b : HB I} (h : v ≠ w) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HP.tag (K := K) (fun _ _ => v) a ⊓ HP.tag (fun _ _ => w) b = 0 := by
  simpa [HP.stamp] using HP.tag_inf_stamp (K := K) (fun _ _ => v) {w}
    (.of_forall fun _ _ => by simpa) ha hb

include al

private lemma apart (v w) (h : v ≠ w) : F.CRT (c.q v) (c.q w) :=
  al.covered c.x (disj h (c.depth_nn v) (c.depth_nn w))

private lemma crt (v) (mv : v ∈ S) : F.CRT (c.q v) (c.rise v) := by
  unfold rise room Desk.spend roost perch pun
  rw [← map_add]
  apply al.covered
  apply Fuses.inf_add_zero
  · apply disj _ (c.depth_nn v)
    · simpa using HP.width_mono c.neat.1
    · rintro rfl
      exact (d₀).spare mv
  · exact disj (Y.berth_ne v) (c.depth_nn v) (sub_nonneg.mpr c.h_one)

lemma read {n : Needle F S Y.berth c.x} (k : n.Fits)
    {y : F.W c.page} (read : c.Reads (fun v h => (n.pivot v h).val) y) :
    (F.up ∅ c.covered).H 1 (n.tail c.h) =
      (d₀).codec F c.x c.stripe y := by
  let root : F.W 0 := ⟨_, F.W_mono (by simp [perch, pun]) (n.pivot (firstPlace S) 1).property⟩
  have fr : (d₀).Framed F := ⟨c.valid, A.P, al⟩
  exact compare_tail k c.h_one root c.start_low c.room_eq c.room_nn
    _ c.fee c.shallow (c.apart al) (c.crt al) (fr.pairs c.neat y) read c.covered

end Horizon

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
