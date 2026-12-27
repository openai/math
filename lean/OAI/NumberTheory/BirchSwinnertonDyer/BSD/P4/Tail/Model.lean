module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Sys.Complete

/-!
# Models and delay

We say a morphism between pro objects with given models "lifts" when
it comes from a map of systems (necessarily unique).

Here `Delay M N f d` means an **attained** delay: `f` takes depth h
to depth h+d for all sufficiently large h. A strict delay estimate
can be expressed as `∀ d < D, Delay M N f d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail

open _root_.CategoryTheory CategoryTheory Limits Opposite Filter
open BSD.SharedCat

universe v u

variable {C : Type u} [Category.{v} C]
  [HasCofilteredLimitsOfSize.{v,v} C]

open Sys (run)

/-- A strict complete system representing a given pro object. -/
structure Model (X : Pro C) where
  sys : Sys C
  good : sys.Good
  iso : run.obj sys ≅ X

variable {X Y Z : Pro C} {f : X ⟶ Y} {g : Y ⟶ Z}
  (M : Model X) (N : Model Y) (P : Model Z)

namespace Model

/-- A particular map of systems realizes `f`. -/
def Tracks (f : X ⟶ Y) (u : M.sys ⟶ N.sys) : Prop :=
  run.map u ≫ N.iso.hom = M.iso.hom ≫ f

/-- A map lifts to the models. -/
def Lifts (f : X ⟶ Y) : Prop :=
  ∃ u, Tracks M N f u

variable {M N P}
variable {u : M.sys ⟶ N.sys} {w : N.sys ⟶ P.sys}

@[reassoc]
lemma Tracks.comm (h : Tracks M N f u) : run.map u ≫ N.iso.hom = M.iso.hom ≫ f := h

lemma Tracks.lifts (h : Tracks M N f u) : Lifts M N f := ⟨_, h⟩

lemma Tracks.id (M : Model X) : Tracks M M (𝟙 X) (𝟙 _) := by
  simp [Tracks]

lemma Tracks.comp (h : Tracks M N f u) (k : Tracks N P g w) :
    Tracks M P (f ≫ g) (u ≫ w) := by
  unfold Tracks
  rw [run.map_comp, Category.assoc, k.comm, h.comm_assoc]

lemma Tracks.eq [Abelian C] {u' : M.sys ⟶ N.sys}
    (h : Tracks M N f u) (k : Tracks M N f u') : u = u' :=
  N.good.strict.run_ext (by rw [← cancel_mono N.iso.hom, h.comm, k.comm])

lemma Tracks.eq_of [Abelian C] {u' : M.sys ⟶ N.sys} {f' : X ⟶ Y}
    (h : Tracks M N f u) (k : Tracks M N f' u') (p : f = f') : u = u' :=
  h.eq (p.symm ▸ k)

/-- The lift. -/
def Lifts.map (h : Lifts M N f) : M.sys ⟶ N.sys := h.choose

lemma Lifts.tracks (h : Lifts M N f) : Tracks M N f h.map := h.choose_spec

lemma Lifts.id (M : Model X) : Lifts M M (𝟙 X) := (Tracks.id M).lifts

lemma Lifts.comp (h : Lifts M N f) (k : Lifts N P g) : Lifts M P (f ≫ g) :=
  (h.tracks.comp k.tracks).lifts

lemma Lifts.weaken {M' : Model X} {N' : Model Y} (h : Lifts M N f)
    (a : Lifts M' M (𝟙 _)) (b : Lifts N N' (𝟙 _)) : Lifts M' N' f := by
  simpa using (a.comp h).comp b

variable (M)

/-- Projections to levels. -/
def π (h : ℝ) : X ⟶ Pro.const.obj (M.sys.level h) :=
  M.iso.inv ≫ M.sys.π h

@[reassoc]
lemma π_trans {h k : ℝ} (p : h ≤ k) :
    M.π k ≫ Pro.const.map (M.sys.trans p) = M.π h := by
  rw [π, Category.assoc, Sys.π_trans]
  rfl

variable {M}

lemma lifts_of_level (r : ∀ h, M.sys.level h ⟶ N.sys.level h)
    (hn : Sys.EventuallyNatural r)
    (e : ∀ᶠ h in atTop, f ≫ N.π h = M.π h ≫ Pro.const.map (r h)) :
    Lifts M N f := by
  refine ⟨Sys.hom r hn, ?_⟩
  rw [Tracks, ← Iso.eq_comp_inv]
  apply Sys.ext_π
  filter_upwards [Sys.run_π (Sys.hom r hn), Sys.rep_hom r hn, e] with h a b c
  rw [a, b, Category.assoc, Category.assoc, ← π, c, π,
    Category.assoc, Iso.hom_inv_id_assoc]

variable [Abelian C] (M)

/-- Shift depth by d. -/
def shift (d : ℝ) : Model X where
  sys := (Sys.shift d).obj M.sys
  good := M.good.shift d
  iso := Sys.runShift d M.sys ≪≫ M.iso

lemma shift_π (d h : ℝ) : (M.shift d).π h = M.π (h+d) :=
  (Category.assoc _ _ _).trans (by erw [Sys.runShift_inv_π]; rfl)

variable {M} {a b c d : ℝ}

lemma Tracks.shift (h : Tracks M N f u) (d : ℝ) :
    Tracks (M.shift d) (N.shift d) f ((Sys.shift d).map u) := by
  change run.map ((Sys.shift d).map u) ≫ (Sys.runShift d N.sys).hom ≫ N.iso.hom =
    ((Sys.runShift d M.sys).hom ≫ M.iso.hom) ≫ f
  rw [Sys.runShift_naturality_assoc, h.comm, Category.assoc]

lemma Lifts.shift (h : Lifts M N f) (d : ℝ) :
    Lifts (M.shift d) (N.shift d) f :=
  (h.tracks.shift d).lifts

lemma Tracks.tr (M : Model X) (hd : 0 ≤ d) :
    Tracks (M.shift d) M (𝟙 X) (Sys.tr hd M.sys) := by
  change run.map (Sys.tr hd M.sys) ≫ M.iso.hom =
    ((Sys.runShift d M.sys).hom ≫ M.iso.hom) ≫ 𝟙 X
  rw [Sys.run_tr, Category.comp_id]

variable (M)

lemma lifts_self_shift (hd : d ≤ 0) : Lifts M (M.shift d) (𝟙 X) := by
  refine lifts_of_level (fun h => M.sys.trans (show h+d ≤ h from add_le_of_nonpos_right hd))
    (.of_forall fun h k p => ?_) (.of_forall fun h => ?_)
  · exact (M.sys.trans_trans _ p).trans
      (M.sys.trans_trans (add_le_add_left p d) (add_le_of_nonpos_right hd)).symm
  · rw [Category.id_comp, shift_π]
    exact (π_trans ..).symm

lemma lifts_two_one (h : c ≤ a+b) :
    Lifts ((M.shift b).shift a) (M.shift c) (𝟙 X) := by
  have e (i : ℝ) : i+c ≤ i+a+b := by rw [add_assoc]; exact add_le_add_right h _
  refine lifts_of_level (fun i => M.sys.trans (e i))
    (.of_forall fun i k p => ?_) (.of_forall fun i => ?_)
  · exact (M.sys.trans_trans (e i) (add_le_add_left (add_le_add_left p a) b)).trans
      (M.sys.trans_trans (add_le_add_left p c) (e k)).symm
  · rw [Category.id_comp, shift_π, shift_π, shift_π]
    exact (π_trans M (e i)).symm

lemma lifts_one_two (h : a+b ≤ c) :
    Lifts (M.shift c) ((M.shift b).shift a) (𝟙 X) := by
  have e (i : ℝ) : i+a+b ≤ i+c := by rw [add_assoc]; exact add_le_add_right h _
  refine lifts_of_level (fun i => M.sys.trans (e i))
    (.of_forall fun i k p => ?_) (.of_forall fun i => ?_)
  · exact (M.sys.trans_trans (e i) (add_le_add_left p c)).trans
      (M.sys.trans_trans (add_le_add_left (add_le_add_left p a) b) (e k)).symm
  · rw [Category.id_comp, shift_π, shift_π, shift_π]
    exact (π_trans M (e i)).symm

lemma lifts_shift_shift (h : b ≤ a) :
    Lifts (M.shift a) (M.shift b) (𝟙 X) := by
  simpa using ((M.shift a).lifts_self_shift (le_refl 0)).comp
    (M.lifts_two_one (c := b) (by rwa [zero_add]))

lemma lifts_shift_self (hd : 0 ≤ d) : Lifts (M.shift d) M (𝟙 X) :=
  (Tracks.tr M hd).lifts

variable (N)

/-- Delay (attained). -/
def Delay (f : X ⟶ Y) (d : ℝ) : Prop :=
  Lifts M (N.shift d) f

variable {M N}

lemma Delay.lifts (h : Delay M N f d) : Lifts M (N.shift d) f := h

lemma delay_zero_iff : Delay M N f 0 ↔ Lifts M N f :=
  ⟨fun h => h.lifts.weaken (Lifts.id M) (N.lifts_shift_self le_rfl),
   fun h => h.weaken (Lifts.id M) (N.lifts_self_shift le_rfl)⟩

lemma Delay.mono (h : Delay M N f d) (p : a ≤ d) : Delay M N f a :=
  h.lifts.weaken (Lifts.id M) (N.lifts_shift_shift p)

lemma Delay.lifts_shift (h : Delay M N f d) (p : b ≤ a+d) :
    Lifts (M.shift a) (N.shift b) f :=
  (h.lifts.shift a).weaken (Lifts.id _) (N.lifts_two_one p)

lemma Delay.comp (h : Delay M N f a) (k : Delay N P g b) :
    Delay M P (f ≫ g) (a+b) :=
  h.lifts.comp (k.lifts_shift le_rfl)

lemma Delay.id (M : Model X) : Delay M M (𝟙 X) 0 :=
  delay_zero_iff.mpr (Lifts.id M)

lemma Lifts.delay (h : Lifts M N f) : Delay M N f 0 :=
  delay_zero_iff.mpr h

lemma lifts_shift_iff :
    Lifts (M.shift a) (N.shift b) f ↔ Delay M N f (b-a) := by
  refine ⟨fun h => ?_, fun h => h.lifts_shift (by rw [add_sub_cancel])⟩
  refine (h.shift (-a)).weaken ?_ (N.lifts_two_one (by rw [sub_eq_neg_add]))
  simpa using (M.lifts_self_shift le_rfl).comp (M.lifts_one_two (a := -a) (by simp))

lemma delay_shift_target_iff :
    Delay M (N.shift b) f a ↔ Delay M N f (a+b) :=
  ⟨fun h => h.lifts.weaken (Lifts.id M) (N.lifts_two_one le_rfl),
   fun h => h.lifts.weaken (Lifts.id M) (N.lifts_one_two le_rfl)⟩

lemma delay_shift_source_iff :
    Delay (M.shift a) N f b ↔ Delay M N f (b-a) :=
  lifts_shift_iff

lemma Tracks.tr_factor (h : Tracks M N f u) (hd : 0 ≤ d) (s : Delay M N f d) :
    ∃ v, u = v ≫ Sys.tr hd N.sys :=
  ⟨_, h.eq_of (s.lifts.tracks.comp (Tracks.tr N hd)) (Category.comp_id _).symm⟩

lemma Lifts.zero (M : Model X) (N : Model Y) : Lifts M N 0 :=
  ⟨0, by simp [Tracks]⟩

lemma Delay.zero (M : Model X) (N : Model Y) (d : ℝ) : Delay M N 0 d :=
  Lifts.zero _ _

section Diagram

variable {J : Type*} [Category* J] {F : J ⥤ Pro C} (M : ∀ j, Model (F.obj j))

/-- A diagram in a pro category lifts to the given models if each arrow does. -/
def Liftable : Prop :=
  ∀ ⦃i j⦄ (f : i ⟶ j), Lifts (M i) (M j) (F.map f)

variable {M}

/-- Lift a diagram. -/
def Liftable.diagram (h : Liftable M) : J ⥤ Sys C where
  obj j := (M j).sys
  map f := (h f).map
  map_id _ := (h _).tracks.eq_of (Tracks.id _) (F.map_id _)
  map_comp f g := (h _).tracks.eq_of ((h f).tracks.comp (h g).tracks) (F.map_comp _ _)

lemma Liftable.tracks (h : Liftable M) {i j} (f : i ⟶ j) :
    Tracks (M i) (M j) (F.map f) (h.diagram.map f) :=
  (h f).tracks

/-- Running the lift gives back the original. -/
def Liftable.runIso (h : Liftable M) : h.diagram ⋙ run ≅ F :=
  NatIso.ofComponents (fun j => (M j).iso) fun f => (h f).tracks.comm

end Diagram

end Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail
