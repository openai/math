module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Eco.Breeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas

/-!
# Box prices and activation across a critical width

Regularity of the augmented forest and RR vanishing imply that the slot augmented by
a new edge (or pin) matches the old box. Meanwhile we have restriction to that slot
from a box with the new axis activated, as soon as the propagation pin there lies
under the chosen depth. This is how we get an exact interpolation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute

open P2 SharedCat
open scoped Cut Classical ENNReal

variable {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
variable [Fintype I]

namespace Eco
open Subobject
-- allowing uniform ambient assumptions

variable [LinearOrder I] [LengthInf C] [SubobjectComplete C]
variable [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
variable {P Q : Box I p} {D E : T I p}
variable {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c)

abbrev stat (X : Sh I (T I p) C) := (LocalLen.gauge C).slotStat (RΓ X)

include h

omit h in
lemma agrees {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
    [Fintype I] [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c) (P : Box I p) :
    (stat X).Agrees P.active.toFinsetᶜ P.pins
      (c * ∏ i ∈ P.active.toFinset, mass (P.d i).1) := by
  have aux (l : List I) (n : l.Nodup) :
      (stat X).Agrees l.toFinsetᶜ (l.map fun i => pin i (P.d i))
        (c * ∏ i ∈ l.toFinset, mass (P.d i).1) := by
    induction l with
    | nil => simpa [stat] using h.price.agrees
    | cons i l ih =>
      obtain ⟨hi,n⟩ := List.nodup_cons.mp n
      have ih := (ih n).root (i := i) (by simp [hi]) (stamp (P.d i))
      have e : (insert i l.toFinset)ᶜ = l.toFinsetᶜ.erase i := by ext; simp
      rw [List.toFinset_cons,e,Finset.prod_insert (by simp [hi]),mul_comm (mass _), ← mul_assoc]
      simp [stamp] at ih; exact ih
  simpa [Row.pins,Row.members] using aux _ (Finset.nodup_toList P.active.toFinset)

lemma length (hd : Good P.active D) :
    elen ((book X).obj P D) = ENNReal.ofReal (c * ∏ i, P.rate D i) := by
  have n : D.seam.NullOn (P.active.toFinsetᶜ : Finset I) := fun i hi j _ => by
    have : i ∉ P.active := by simpa using hi
    simp [hd.seam this]
  have b := ((h.agrees P).at_null n (fun i hi => by
    have : i ∉ P.active := by simpa using hi
    rw [hd.width this]; exact hd.nn this)).betti
  have f : elen ((book X).obj P D) ≠ ∞ := h.price.ok_slot (h.pins P) D
  rw [← ENNReal.ofReal_toReal f]
  congr 1
  refine ((h.price.len_slot (h.pins P) D).trans b).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_prod_compl P.active.toFinset (P.rate D)]
  congr 1
  refine congrArg₂ _ (Finset.prod_congr rfl fun i hi => ?_) (Finset.prod_congr rfl fun i hi => ?_)
  · simp [Box.rate, show i ∈ P.active by simpa using hi]
  · have : i ∉ P.active := by simpa using hi
    simp [Box.rate,this,hd.width this]

variable {e : Cut (T I p)} {i : I}

omit h in
lemma sends_step {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
    [Fintype I] [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {P : Box I p} {X : Sh I (T I p) C} {e : Cut (T I p)} : Sends X P (e :: P.pins) :=
  fun _ he => QSlot.killed X (List.mem_cons_of_mem _ he)

lemma critical (hd : Good P.active D) (hi : i ∉ P.active)
    (a : QSlot.Regular X (e :: P.pins))
    (s : ∀ j ∉ P.active, ∀ k ∉ P.active, e.1.seam j k = 0)
    (w : wid D i = e.1.width i) :
    IsIso ((sends_step (X := X) (e := e) (P := P)).folio D).res := by
  have z : (stat X).Vanishes P.pins (D-e.1) := by
    refine (h.agrees P).vanishes_null (i := i) ?_ (by simpa) (by simp [hd.width hi,w])
    intro j hj k hk
    have jn : j ∉ P.active := by simpa using hj
    simp [hd.seam jn,s j jn k (by simpa using hk)]
  rw [Folio.Sends.res_of_nat _ (QSlot.π (QSlot X P.pins) [e])]
  · apply a.head.iso_sections
    · exact LocalLen.gauge_faithful (h.price.ok_slot a.tail _)
        ((h.price.len_slot a.tail _).trans (z 0))
    · exact LocalLen.gauge_faithful (h.price.ok_cohom_slot a.tail _ 1)
        ((h.price.len_cohom_slot a.tail _ _).trans (z 1))
  · change _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp]; rfl

omit h in
private lemma interp {C : Type*} [Category* C] [Abelian C] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (w : IsIso (f ≫ g)) :
    Interpolates f (kernelSubobject g) := by
  constructor
  · rw [← kernel_comp, kernel_eq_bot_iff]; infer_instance
  · rw [sup_comm, ← pull_push, ← Subobject.image_comp,
        image_eq_top_iff.mpr inferInstance,pull_top]

lemma wake (r : Wake i P Q) (hd : Good P.active D)
    (he : Internal Q.active e) (hf : MarkedForest (e :: P.pins))
    (s : ∀ j ∉ P.active, ∀ k ∉ P.active, e.1.seam j k = 0)
    (w : wid D i = e.1.width i)
    (hk : QSlot.Killed (QSlot X (e :: P.pins)) (pin i (Q.d i))) :
    Interpolates ((book X).res r.le D) ((book X).ideal Q D e) := by
  have k : Sends X Q (e :: P.pins) := by
    intro f m
    obtain ⟨j,hj,rfl⟩ := Q.mem_pins.mp m
    rcases r.axes.le hj with rfl | hj
    · exact hk
    rw [r.old hj]
    exact sends_step _ (P.pin_mem hj)
  have hg : kernelSubobject (k.folio D).res = (book X).ideal Q D e := by
    refine ((h.reads (hd.move r.le) (h.regular hf)
      (List.forall_mem_cons.mpr ⟨he,fun _ m => (P.internal m).grow r.le.1⟩) k).2).trans ?_
    refine le_antisymm (iSup₂_le fun f m => ?_) (le_iSup₂_of_le _ List.mem_cons_self le_rfl)
    rcases List.mem_cons.mp m with rfl | m
    · exact le_rfl
    rw [zero_ideal (of_pins r.le _ m)]
    exact bot_le
  rw [← hg]
  apply interp
  change IsIso (((of_pins r.le).folio D).res ≫ (k.folio D).res)
  rw [Folio.Sends.res_comp]
  exact h.critical hd r.fresh (h.regular hf) s w

lemma wake_pin (r : Wake i P Q) (hd : Good P.active D)
    (w : wid D i = mass (Q.d i).1) :
    IsIso ((book X).res r.le D) := by
  let e := pin i (Q.d i)
  have hf : MarkedForest (e :: P.pins) :=
    ((P.oriented 0).cons (i := i) (.mark ⟨stamp _,rfl⟩) (by simpa using r.fresh)).forest
  have t := h.wake r hd (.pin r.mem) hf (by simp)
    (by simp [w]) (QSlot.killed _ List.mem_cons_self)
  have := t.mono
  have : Epi ((book X).res r.le D) := by
    rw [← image_eq_top_iff, ← top_le_iff]
    simpa [zero_ideal (QSlot.killed X (Q.pin_mem r.mem))] using t.covers
  exact isIso_of_mono_of_epi _

omit h in
lemma propagate {I : Type} {p : Nat.Primes} {C : Type*} [Category* C] [Abelian C]
    [Fintype I] [LinearOrder I] [LengthInf C] [SubobjectComplete C]
    [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
    {X : Sh I (T I p) C} {c : ℝ} (h : Eco X c) {i : I}
    {ps} {j : I} {F : Cut Seam} {f g : Stop p}
    (n : i ≠ j) (hc : F.1.Compact) (side : SideF F.1 f.1 g.1)
    (s : seamCut i j F ∈ ps)
    (hk : QSlot.Killed (QSlot X ps) (pin j f)) :
    QSlot.Killed (QSlot X ps) (pin i g) := by
  apply (h.bonus.killed_pair h.sheaf (side.rule n hc)).res
  simp only [List.forall_mem_cons]
  exact ⟨QSlot.killed _ s, hk, by simp⟩

lemma wake_edge (r : Wake i P Q) {j} (hj : j ∈ P.active)
    {F : Cut Seam} {g : Stop p}
    (hd : Good P.active D) (hc : F.1.Compact) (w : wid D i = F.1.mu)
    (side : SideF F.1 (P.d j).1 g.1) (hg : g ≤ Q.d i) :
    Interpolates ((book X).res r.le D) ((book X).ideal Q D (seamCut i j F)) := by
  have n := r.ne hj
  apply h.wake r hd (.edge r.mem (r.le.1 hj))
  · exact ((P.oriented (fun k => if k=i then 1 else 0)).cons (i := i)
      (.edge j (by simp [n.symm]) ⟨_,.of_edge hc,rfl⟩) (by simpa using r.fresh)).forest
  · intro k hk l hl
    simp [SeamTuple.pair_apply,(ne_of_mem_of_not_mem hj hk).symm,
      (ne_of_mem_of_not_mem hj hl).symm]
  · exact w.trans (Twist.width_pair_left (P := RefinedPole p) n F.1).symm
  · exact (h.propagate n hc side List.mem_cons_self
      (sends_step _ (P.pin_mem hj))).mono (pin_mono hg)

lemma sound : Sound (book X) c where
  nn := h.nn
  length := h.length
  press_epi a d := (h.press a d).1
  press_kernel a d := (h.press a d).2
  pad_iso {P D} _ _ hi hr _ := by
    rw [book.up]
    exact h.pad_iso hr (h.pins P) (QSlot.killed _ (P.pin_mem hi)) D
  crt hi n := h.crt hi n
  triangle n hi hj e w :=
    h.by_rule (.pin hi) (.pin hj) (.edge hi hj) (w.rule n e)
  side n hi hj e w :=
    h.by_rule (.edge hi hj) (.pin hj) (.pin hi) (w.rule n e)
  edge ij ik jk hi hj hk e f g w :=
    h.by_rule (.edge hi hk) (.edge hj hk) (.edge hi hj) (triangle ij ik jk e f g w)
  wake_pin := h.wake_pin
  wake_edge a hj := h.wake_edge a hj

end Eco
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
