module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.StageRight

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open DeskTheory
namespace Production
variable (P : Production) {B : P.Shape} (x : P.Ore B)

/-- A single Desk with symbols of x. -/
abbrev Row := Desk P.theater.P (P.floor x).Ω

/-- This row carries all parts of its physical floor. -/
def Attends (d : P.Row x) :=
  ∀ i, ((P.floor x).desk i).2.Carries id d ((P.floor x).sym i)

namespace Panel
variable {P} {S : P.Shape} (F : P.Panel S)

/-- Swab of colors on the physical floor. -/
abbrev Swab := F.T → (P.floor x).Ω → P.Chord P.shard

/-- Array of colors produced by a listener (`voiced` replays its signal in the box
 situation; see `Headset`). -/
def dye (f : B.Hom S) : F.Swab x :=
  fun j t => P.sing (F.voiced x f t j)

variable {x}

/-- Branch matrix action on arrays. -/
def belt (A : P.Col) (c : F.Swab x) : F.Swab x :=
  fun j t => P.play A (c j t)

variable [PrismAPI]

/-- Subgroup of silent color arrays (at a desk and stamp). -/
def wash (d : P.Row x) (s : Stamp) : AddSubgroup (F.Swab x) where
  carrier := {c | ∀ j, (P.shade s).check d (c j)}
  zero_mem' _ := (P.shade s).zero
  add_mem' ha hb _ := (P.shade s).add (ha _) (hb _)
  neg_mem' ha _ := (P.shade s).neg (ha _)

lemma wash_mono (d : P.Row x) {s t} (h : t ≤ s) : F.wash d s ≤ F.wash d t :=
  fun _ a j => P.shade_mono h (a j)

lemma belt_clean {d : P.Row x} {s c} (h : c ∈ F.wash d s) (A) :
    F.belt A c ∈ F.wash d s :=
  fun j => P.shade_play s A (h j)

lemma dye_clean {d : P.Row x} {f : B.Hom S} (h : d.Vanish (P.hear x f)) (s) :
    F.dye x f ∈ F.wash d s :=
  fun j => (P.shade s).vanish (h.comp fun y => P.sing (F.replay y j))

/-- The stripe: on occurrence of ticket and attending desk, the output color equals
 the prescribed linear combination of input colors, modulo silence. -/
lemma paints {k g} {l : Flyer P.toScenery}
    (m : Projects x (F.lot k) g)
    (stamp : l.Print (P.item k).sku P.tix) (cover : P.Curtained)
    {d} (ready : P.Attends x d) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      ∑ i, F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g)) ∈
        F.wash d l.s := by
  intro j
  obtain ⟨i,s,h,u,b⟩ := F.active m stamp cover j
  convert (P.shade l.s).carry u.flicker ((ready i).comp (fun a => l.flicker (s a))) using 1
  funext t
  simp only [dye,belt,Pi.sub_apply,Finset.sum_apply,b]
  rfl

lemma paints_one {k g} {l : Flyer P.toScenery}
    (m : Projects x (F.lot k) g)
    (stamp : l.Print (P.item k).sku P.tix) (cover : P.Curtained)
    {d} (ready : P.Attends x d)
    (i) (other : ∀ j ≠ i, F.dye x ((F.spool (.inl j)).comp g) ∈ F.wash d l.s) :
    F.dye x ((F.spool (.inr 0)).comp g) -
      F.belt (l.A i) (F.dye x ((F.spool (.inl i)).comp g)) ∈ F.wash d l.s := by
  classical
  have h := F.paints m stamp cover ready
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_eq_sub_sub] at h

  have step {a b} (h : a-b ∈ F.wash d l.s) (k : b ∈ F.wash d l.s) :
      a ∈ F.wash d l.s := by simpa using (F.wash d l.s).add_mem h k
  apply step h
  exact (F.wash d l.s).sum_mem fun j hj => F.belt_clean (other j (Finset.mem_erase.mp hj).1) _
