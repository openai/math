module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye.Flash
import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.NumberTheory.Langlands.BiproDefs

/-! # Kit algebra for interpolation -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye

open scoped Ac
open Measurements Template Reel BLine Set

variable {p : ℕ} [Fact p.Prime] {D : Ac.{0}} [Tensor D]
variable {E : CameraEye p D} {T : StudyOf p} {U : Region p}
variable {g g' : E.Flash} {A B C : Space D}

lemma Good.canvas (h : E.Good) : E.canvas.Valid :=
  h.lawful.valid

lemma Good.port (h : E.Good) (g : E.Flash) : E.ok g.port := by
  change E.ok (E.I.obj g.W)
  generalize g.W = W
  obtain ⟨s,l⟩ := W
  induction s with
  | one => exact h.canvas.unit
  | leaf => exact h.tuned.compatible.good (l ())
  | pair _ _ i j => exact h.canvas.tensor (i (fun x => l (.inl x))) (j (fun x => l (.inr x)))

namespace Kit

variable {k : Kit g A}

lemma Valid.mono (h : k.Valid T U) {V} (i : V ⊆ U) : k.Valid T V where
  __ := h
  shows := h.shows.mono i
  harmonic x := (h.harmonic x).mono i
  informed := h.informed.mono i

lemma Valid.available (h : k.Valid T U) {z} (hz : pt z ∈ U) : (k.ink z).Nonempty :=
  (h.shows.nonempty hz).image _

@[instance_reducible] def post (k : Kit g A) (m : Mat A B) : Kit g B :=
  { k with foot := fun i j => ∑ a, k.foot i a ≫ₐ m a j }

lemma Valid.post (h : k.Valid T U) (m : Mat A B) : (k.post m).Valid T U where
  __ := h

lemma fan_post (k : Kit g A) (m : Mat A B) (u) :
    (k.post m).fan u = k.fan u ≫ₛ m := by
  funext i j
  change k.toPort i ≫ₐ k.flag i u ≫ₐ _ = ∑ a, (k.toPort i ≫ₐ _ ≫ₐ _) ≫ₐ _
  simp [post, Mor.seq_sum]


lemma apron_post (k : Kit g A) (m : Mat A B) (z u) :
    (k.post m).apron z u = (k.apron z u).post m := by rw [apron, fan_post]; rfl

lemma ink_post (k : Kit g A) (m : Mat A B) (z) :
    (k.post m).ink z = (·.post m) '' k.ink z := by
  simp only [ink, image_image, ← apron_post]

@[instance_reducible] def shift (k : Kit g A) (t : Ground p → ℝ) : Kit g A :=
  { k with score := fun z x => k.score z x + t z }

lemma Valid.shift (h : k.Valid T U) {t} (ht : HarmOn U t) : (k.shift t).Valid T U where
  __ := h
  harmonic i := (h.harmonic i).add ht

lemma ink_shift (k : Kit g A) (t z) :
    (k.shift t).ink z = (·.shift (t z)) '' k.ink z :=
  by rw [ink, ink, image_image]; rfl

/-- Freeze the evaluated frame. -/
@[instance_reducible] def still (k : Kit g A) (y : Ground p) (m : Mor g.port g.port) :
    Kit g A :=
  { k with
    state := fun _ => k.state y
    score := fun _ => k.score y
    color := fun _ => false
    foot := fun i j => k.flag i m ≫ₐ k.foot i j }

lemma Valid.still (h : k.Valid T U) (p : E.Good) (y m) : (k.still y m).Valid T U where
  __ := h
  harmonic _ := harmOn_const _
  informed := .const p.tuned.law (k.state y).val

lemma ink_still (k : Kit g A) (y m z) :
    (k.still y m).ink z ⊆ {k.apron y m} := by
  rintro _ ⟨u,-,rfl⟩
  have eq : (k.still y m).fan u = k.fan m := by
    funext i j
    change k.toPort i ≫ₐ aid _ ≫ₐ k.flag i m ≫ₐ k.foot i j =
      k.toPort i ≫ₐ k.flag i m ≫ₐ k.foot i j
    simp
  rw [mem_singleton_iff, apron, eq]
  exact rfl

end Kit

@[instance_reducible] def Flash.prod (g g' : E.Flash) : E.Flash where
  W := g.W.pair g'.W
  prints := g.prints.pair g'.prints

namespace Kit

/-- Product. Intended when both inputs are active (all colors true). -/
@[instance_reducible] def prod (k : Kit g A) (l : Kit g' B) :
    Kit (g.prod g') (A * B) where
  X := k.X * l.X
  state z := (k.panel z).state.pull Prod.fst ⊔ (l.panel z).state.pull Prod.snd
  score z i := k.score z i.1 + l.score z i.2
  color _ := true
  toPort i := k.toPort i.1 ⊗ₐ l.toPort i.2
  back i := k.back i.1 ⊗ₐ l.back i.2
  foot i j := k.foot i.1 j.1 ⊗ₐ l.foot i.2 j.2


variable {k : Kit g A} {l : Kit g' B}

def stamp (k : Kit g A) (z : Ground p) : State E.q.data k.X.abc := (k.panel z).state

lemma Valid.informed_panel (h : k.Valid T U) :
    E.cash.Informed T U (fun z => (k.stamp z).val) := by
  refine h.informed.congr fun z _ => ?_
  have : k.stamp z = k.state z :=
    Panel.state_of (K := E.canvas) _ _ _
  rw [this]

lemma Valid.prod [Literal.Helpers] (h : k.Valid T U) (j : l.Valid T U) (p : E.Good) :
    (k.prod l).Valid T U where
  shows := .pair h.shows j.shows
  ok := p.canvas.tensor h.ok j.ok
  cheap i := by
    have := p.canvas.mul h.ok j.ok (p.port g) (p.port g') (h.cheap i.1) (j.cheap i.2)
    rw [zero_add] at this
    exact this
  cheap' i := by
    have := p.canvas.mul (p.port g) (p.port g') h.ok j.ok (h.cheap' i.1) (j.cheap' i.2)
    rw [zero_add] at this
    exact this
  retract i := by
    change k.back i.1 ⊗ₐ l.back i.2 ≫ₐ k.toPort i.1 ⊗ₐ l.toPort i.2 = aid _
    rw [tMap_seq_tMap, h.retract, j.retract]
    simp
  harmonic i := (h.harmonic i.1).add (j.harmonic i.2)
  informed := (h.informed_panel.pull p.tuned.law (Prod.fst : _ × l.X.abc → _)).mul
    (j.informed_panel.pull p.tuned.law Prod.snd) p.tuned.law


lemma ink_prod (h : k.Active) (j : l.Active) (z) :
    (k.prod l).ink z ⊆ image2 Apron.tensor (k.ink z) (l.ink z) := by
  rintro _ ⟨-, ⟨x,hx,y,hy,rfl⟩, rfl⟩
  refine ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, ?_⟩
  have e : (k.prod l).fan (x ⊗ₐ y) = k.fan x ⊗ₛ l.fan y := by
    funext i a
    change k.toPort i.1 ⊗ₐ l.toPort i.2 ≫ₐ x ⊗ₐ y ≫ₐ
      k.foot i.1 a.1 ⊗ₐ l.foot i.2 a.2 =
      (k.toPort i.1 ≫ₐ k.flag i.1 x ≫ₐ _) ⊗ₐ (l.toPort i.2 ≫ₐ l.flag i.2 y ≫ₐ _)
    rw [tMap_seq_tMap, tMap_seq_tMap, flag, ite_eq_left (h _), flag, ite_eq_left (j _)]
  symm
  rw [apron, e]
  rfl

end Kit
def Known (E : CameraEye p D) (T : StudyOf p) (U : Region p) {L : Type} [Finite L]
    (y : Ground p → State E.q.data L) :=
  E.cash.Informed T U (fun z => (y z).val)

namespace Known

variable {L M : Type} [Finite L] [Finite M] (e : E.Good)
variable {x y : Ground p → State E.q.data L} {z : Ground p → State E.q.data M}
include e

lemma const (t : State E.q.data L) : E.Known T U (fun _ => t) :=
  Reserve.Informed.const e.tuned.law t.val

lemma pull (h : E.Known T U x) (r : M → L) :
    E.Known T U (fun a => (x a).pull r) :=
  Reserve.Informed.pull h e.tuned.law r

variable [Literal.Helpers]

lemma sup (h : E.Known T U x) (j : E.Known T U y) :
    E.Known T U (fun a => x a ⊔ y a) :=
  Reserve.Informed.mul h j e.tuned.law

lemma iSup {I : Type} [Finite I] {u : I → Ground p → State E.q.data L}
    (h : ∀ i, E.Known T U (u i)) : E.Known T U (fun a => ⨆ i, u i a) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, E.Known T U (fun a => ⨆ i ∈ s, u i a) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using const e (T := T) (U := U) (⊥ : State E.q.data L)
  | @insert i s _ ih =>
    simp only [Finset.iSup_insert]
    exact (h i).sup e ih

lemma paste (h : E.Known T U x) (j : E.Known T U z) (b) :
    E.Known T U (fun a => Mosaic.paste b (x a) (z a)) := by
  unfold Mosaic.paste
  exact sup e (sup e (const e _) (iSup e fun _ => pull e h _))
    (iSup e fun _ => pull e j _)

end Known

namespace Kit

@[instance_reducible] def combine (k l : Kit g A) : Kit g A where
  X := k.X.pad l.X
  state z := Mosaic.paste E.canvas.guard (k.stamp z) (l.stamp z)
  score z := Sum.elim (k.score z) (l.score z)
  color := Sum.elim k.color l.color
  toPort := Sum.elim (fun i => bip.fst ≫ₐ k.toPort i) (fun i => bip.snd ≫ₐ l.toPort i)
  back := Sum.elim (fun i => k.back i ≫ₐ bip.inl) (fun i => l.back i ≫ₐ bip.inr)
  foot := Sum.elim k.foot l.foot

lemma fan_combine (k l : Kit g A) (m) :
    (k.combine l).fan m = Mat.fst ≫ₛ k.fan m + Mat.snd ≫ₛ l.fan m := by
  funext i j
  rw [Mat.add_apply]
  cases i with
  | inl i =>
    rw [Mat.fst_seq_inl, Mat.snd_seq_inl, add_zero]
    exact Mor.seq_assoc _ (k.toPort i) (k.flag i m ≫ₐ k.foot i j)
  | inr i =>
    rw [Mat.fst_seq_inr, Mat.snd_seq_inr, zero_add]
    exact Mor.seq_assoc _ (l.toPort i) (l.flag i m ≫ₐ l.foot i j)


private lemma chain (e : E.Good) {X Y Z : D} (hx : E.ok X) (hy : E.ok Y) (hz : E.ok Z)
    {f : Mor X Y} {g : Mor Y Z} (hf : E.canvas.allows f 0) (hg : E.canvas.allows g 0) :
    E.canvas.allows (f ≫ₐ g) 0 := by
  simpa using e.canvas.seq hx hy hz hf hg

lemma Valid.combine [Literal.Helpers] {k l : Kit g A} (h : k.Valid T U) (j : l.Valid T U)
    (e : E.Good) : (k.combine l).Valid T U := by
  have q := e.canvas
  have og := e.port g
  have o := q.bip_ok h.ok j.ok
  refine ⟨h.shows,o,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact chain e o h.ok og (q.fst h.ok j.ok) (h.cheap i)
    · exact chain e o j.ok og (q.snd h.ok j.ok) (j.cheap i)
  · rintro (i|i)
    · exact chain e og h.ok o (h.cheap' i) (q.inl h.ok j.ok)
    · exact chain e og j.ok o (j.cheap' i) (q.inr h.ok j.ok)
  · rintro (i|i)
    · change (k.back i ≫ₐ bip.inl) ≫ₐ bip.fst ≫ₐ k.toPort i = _
      simpa using h.retract i
    · change (l.back i ≫ₐ bip.inr) ≫ₐ bip.snd ≫ₐ l.toPort i = _
      simpa using j.retract i
  · rintro (i|i)
    · exact h.harmonic i
    · exact j.harmonic i
  · exact Known.paste e h.informed_panel j.informed_panel E.canvas.guard

lemma ink_sum (k : Kit g A) (l : Kit g B) (a : Mat A C) (b : Mat B C) (z) :
    ((k.post a).combine (l.post b)).ink z ⊆
      image2 (fun x y => Apron.sum x y a b) (k.ink z) (l.ink z) := by
  rintro _ ⟨m,hm,rfl⟩
  refine ⟨_, ⟨m,hm,rfl⟩, _, ⟨m,hm,rfl⟩, ?_⟩
  symm
  rw [apron, fan_combine, fan_post, fan_post]
  rfl

end Kit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.CameraEye
