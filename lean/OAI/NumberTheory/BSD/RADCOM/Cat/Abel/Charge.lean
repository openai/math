module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Universal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Build
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.SES
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Extending charges

Compute the charge of a window as the difference on numerator
and denominator. Rank-nullity via tests proves well-definedness
and additivity.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C D : Sheet} {I J K T S : Tile C} {a b c s : C.Arr}
variable {j : C.Map D} [j.PP]
variable {A : Window j I} {B : Window j J} {L : Window j K}
variable {f g : D.Arr} {x y z : D.El}

variable (q : C.Charge)

lemma Window.charge {r : D.Charge} (pres : j.Preserves q r) (A : Window j I) :
    r.obj A.obj = q I.hi - q I.lo := by
  rw [A.valid.charge_obj, A.eq_hi, A.eq_lo, pres A.dom I.bound, pres A.dom I.low]

lemma Test.balance [j.Reflects] (h : Test A B f T a b)
    (cov : a.map T.hi = I.hi) :
    q I.hi - q (kerCore T J a b) = q (imCore T J b) - q J.lo := by
  have ha : T.hi ≤ a.src.full := h.left.on.src ▸ T.bound
  have e : nullCut T J b ⊓ a.ker = T.hi ⊓ a.ker := by
    apply le_antisymm (inf_le_inf_right _ (null_hi ..))
    exact le_inf (le_trans (inf_le_inf_left _ (a.comap_mono bot_le)) h.compat) inf_le_right
  rw [imCore, ← q.gap_eq_sup, q.gap_map b (h.right.on.src ▸ T.bound),
    ← cov, kerCore, q.map_eq_gap ha, q.map_eq_gap ((null_hi ..).trans ha)]
  unfold Charge.gap
  rw [e, sub_sub_sub_cancel_right]
  rfl

variable [D.Ab] [j.Embeds]

lemma weight_eq (A : Window j I) (B : Window j J) (eq : A.obj = B.obj) :
    q I.hi - q I.lo = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B (f := A.obj.id) ⟨rfl,eq⟩
  have e := h.balance q cov
  rw [(h.mono_iff cov).mp (mono_id _), (h.epi_iff cov).mp (epi_id _)] at e
  exact e

lemma weight_add (A : Window j I) (B : Window j J) (L : Window j K)
    (hf : f :ₒ A.obj ⟶ B.obj) (hg : g :ₒ B.obj ⟶ L.obj) (ex : ShortExact f g) :
    (q I.hi - q I.lo) + (q K.hi - q K.lo) = q J.hi - q J.lo := by
  obtain ⟨_,_,_,h,cov⟩ := has_test A B hf
  obtain ⟨_,_,_,k,cov'⟩ := has_test B L hg
  have u := h.balance q cov
  have v := k.balance q cov'
  rw [(h.mono_iff cov).mp ex.mono, h.exact_core cov k cov' ex.toExact] at u
  rw [(k.epi_iff cov').mp ex.epi] at v
  rw [u, ← v, add_comm, sub_add_sub_cancel]

variable [j.Spans]

variable (j)

lemma weight_charge :
    ∃ r : D.Charge, ∀ I, ∀ A : Window j I, r.obj A.obj = q I.hi - q I.lo := by
  choose i w hw using has_window j
  let d (X : D.Ob) := q (i X).hi - q (i X).lo
  have add (f g : D.Arr) (ex : ShortExact f g) :
      d f.src + d g.tgt = d g.src :=
    weight_add q (w f.src) (w g.src) (w g.tgt)
      ⟨(hw _).symm, ex.mid.trans (hw _).symm⟩ ⟨(hw _).symm, (hw _).symm⟩ ex
  refine ⟨Charge.ofSES d add, fun I A => ?_⟩
  rw [Charge.ofSES_obj]
  exact weight_eq q (w A.obj) A (hw A.obj)

lemma charge : ∃! r : D.Charge, j.Preserves q r := by
  obtain ⟨r,h⟩ := weight_charge j q
  refine ⟨r, ?_, ?_⟩
  · intro X U d hu
    let A : Window j (.sub X U hu) := .canon d
    have e := h _ A
    rw [A.valid.charge_obj, A.eq_hi, A.eq_lo] at e
    change r (j.cut U) - r (j.cut ⊥) = q U - q ⊥ at e
    simpa only [j.cut_bot, Charge.zero, sub_zero] using e
  · intro s hs
    apply Charge.ext_obj
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    exact (A.charge q hs).trans (h I A).symm

open OAI.NumberTheory.HeckeWeil.AR

variable [C.Length]

lemma length : ∃ (_ : D.Length), j.LengthPreserving := by
  obtain ⟨r, hr⟩ := (charge j (Length.charge C)).exists
  have mono : Monotone r := by
    apply r.mono_of_nonneg
    intro X
    obtain ⟨I,A,rfl⟩ := has_window j X
    rw [A.charge _ hr]
    exact sub_nonneg.mpr (len_mono I.led)
  let := r.toLength mono
  exact ⟨inferInstance, Map.lengthPreserving_iff.mpr hr⟩

variable [D.Length] [j.LengthPreserving]

include j

lemma ranked [C.Ranked] : D.Ranked := by
  apply Ranked.ofPos
  intro X h
  obtain ⟨I,A,rfl⟩ := has_window j X
  rw [A.valid.rk_obj, A.eq_hi, A.eq_lo, j.len_cut A.dom I.bound, j.len_cut A.dom I.low]
  apply sub_pos.mpr
  apply Ranked.strict
  refine lt_of_le_of_ne I.led ?_
  intro eq
  apply h
  apply (A.valid.pull_inj le_rfl bot_le).mp
  rw [A.valid.pull_full, Slice.pull_bot, A.eq_hi, A.eq_lo, eq]

open Set

lemma complete [C.Complete] : D.Complete := by
  let := ranked j
  apply Complete.ofFiber
  intro X
  obtain ⟨I,A,rfl⟩ := has_window j X
  let p (U : Icc I.lo I.hi) := A.push (j.cut U.val)
  have back (U) : A.pull (p U) = j.cut U.val :=
    A.valid.pull_push (A.eq_lo ▸ j.cut_mono U.property.1) (A.eq_hi ▸ j.cut_mono U.property.2)
  have le (U) : p U ≤ A.obj.full := A.valid.push_le _
  have iso : Isometry p := by
    apply Isometry.of_dist_eq
    intro U V
    rw [← A.valid.dist_pull (le U) (le V), back, back]
    exact j.dist_cut A.dom (U.property.2.trans I.bound) (V.property.2.trans I.bound)
  have onto : range p = Iic A.obj.full := by
    ext Z
    constructor
    · rintro ⟨U,rfl⟩
      exact le U
    · intro hz
      obtain ⟨U,hu,e⟩ := Map.CutSurj.cut_surj _ A.dom _ (A.eq_host ▸ A.valid.pull_le Z)
      have lo := Map.Reflects.le_of A.dom I.low hu (e.symm ▸ A.pull_lo Z)
      have hi := Map.Reflects.le_of A.dom hu I.bound (e.symm ▸ A.pull_hi Z)
      exact ⟨⟨U,lo,hi⟩, (congrArg A.push e).trans (A.valid.push_pull hz)⟩
  let := (Cut.isComplete_Icc I.lo I.hi).completeSpace_coe
  rw [← onto]
  exact iso.isUniformInducing.isComplete_range

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
