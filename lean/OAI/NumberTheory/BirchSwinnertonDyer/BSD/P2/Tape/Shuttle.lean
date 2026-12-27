module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Knot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
# Presenting a lattice
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2
open SharedCat H

variable {A : Arith}

namespace Tape

/-- A graph approximant (generically monic presentation of an integral
image). It carries not only its integral lattice, but also corresponding
cuts on each tape, by applying sections before taking the image.
Here the map is integral on whole ambient neutral and need not be
generically monic there. -/
structure Shuttle (T : Tape A) (F : Level) (X : A.C) where
  N : A.C
  neutral : Neutral N
  s : Cut N
  f : N ⟶ X
  core : T.Core F s
  rat : Rational s
  inj : s ⊓ pullCut f ⊥ = ⊥

attribute [instance] Shuttle.neutral

namespace Shuttle

variable {T : Tape A} {F E : Level} {X Y Z : A.C} (P : T.Shuttle F X)

/-- Presented lattice. -/
def web : Subobject X := (sat P.s).push P.f

/-- Presented lattice at a translate. -/
def thread (y : TimeAxis) : Subobject X := (sat (T.tr y P.s)).push P.f

/-- Cut presented in width w. -/
def strand (w : ℝ) : Cut (T.obj w ⊗ X) :=
  pushCut (_ ◁ P.f) (T.Γ w P.s)

lemma lift_web : liftCut P.web = pushCut P.f P.s := by
  rw [web, liftCut_push, P.rat.liftCut_sat]

lemma size_lift_web : size (liftCut P.web) = size P.s := by
  rw [P.lift_web, size_pushCut, P.inj, size_bot, sub_zero]

lemma iso_web :
    ∃ e : (sat P.s : A.C) ≅ P.web, e.hom ≫ P.web.arrow = (sat P.s).arrow ≫ P.f := by
  have : Mono ((sat P.s).arrow ≫ P.f) := by
    rw [← Subobject.kernel_eq_bot_iff, Subobject.kernel_comp]
    apply Subobject.push_injective (sat P.s).arrow
    rw [Subobject.push_pull, imageSubobject_mono, Subobject.mk_arrow, Subobject.push_bot,
      ← le_bot_iff, (saturated_bot _).le_iff, liftCut_bot, le_bot_iff,
      liftCut_inf, P.rat.liftCut_sat, ← pullCut_bot, P.inj]
  refine ⟨Subobject.isoOfMkEq ((sat P.s).arrow ≫ P.f) P.web ?_, by simp [Subobject.isoOfMkEq]⟩
  rw [← imageSubobject_mono]
  rfl

lemma subdeg_web : subdeg P.web = cutDeg P.s :=
  deg_iso P.iso_web.choose.symm

section Sections
variable [Neutral X] [Shifts A] [H.Good A] [T.Good]

lemma clear_strand (w : ℝ) : Clear (P.strand w) :=
  (P.core.clear_Γ w).push _

lemma size_strand (w : ℝ) : size (P.strand w) = H0 (P.web : A.C) w := by
  have bz (Y : A.C) [Neutral Y] : T.Γ w (⊥ : Cut Y) = ⊥ := by
    simp [T.Γ_of_clear (clear_bot Y), H.cylR]
  rw [strand, size_pushCut, ← bz X, ← (T.core_bot F).Γ_pull,
    ← P.core.Γ_inf ((T.core_bot F).pull _), P.inj, bz, size_bot, sub_zero, P.core.size_Γ,
    ← H0_iso P.iso_web.choose, P.rat.H0_sat]

/-- Translate. -/
def move (y : TimeAxis) : T.Shuttle F X where
  N := P.N
  neutral := P.neutral
  s := T.tr y P.s
  f := P.f
  core := P.core.tr_mem y
  rat := (P.core.rational_tr y).mpr P.rat
  inj := by
    have k := (clear_bot X).pull P.f
    rw [← T.tr_clear k y, ← P.core.tr_inf (T.core_clear _ k), P.inj,
      T.tr_clear (clear_bot _) y]

omit [Neutral X] in
@[simp] lemma thread_one : P.thread 1 = P.web := by rw [thread, P.core.tr_one]; rfl

lemma lift_thread (y : TimeAxis) : liftCut (P.thread y) = T.tr y (liftCut P.web) := by
  rw [P.lift_web, P.core.tr_push]
  exact (P.move y).lift_web

lemma subdeg_thread (y : TimeAxis) : subdeg (P.thread y) = y.R * subdeg P.web := by
  rw [P.subdeg_web, ← P.core.degree_tr P.rat]
  exact (P.move y).subdeg_web

end Sections

/-- Presenting an unprojected core cut. -/
def plain [Neutral X] {s : Cut X} (hs : T.Core F s) (rs : Rational s) :
    T.Shuttle F X where
  N := X
  neutral := inferInstance
  s := s
  f := 𝟙 X
  core := hs
  rat := rs
  inj := by rw [pullCut_id, inf_bot_eq]

section
variable [Neutral X] {s : Cut X} (hs : T.Core F s) (rs : Rational s)

lemma thread_plain (y : TimeAxis) : (plain hs rs).thread y = sat (T.tr y s) :=
  Subobject.push_id _

end

/-! ### Imposing another constraint

We take the pullback on the ambient neutrals (rather than using their
full product as ambient). Thus even before restricting to the new cut,
the maps to the common coordinate agree. -/

section
variable (j : X ⟶ Y) (Q : T.Shuttle F Y)

lemma fiber_inj :
    (pullCut (pullback.fst (P.f ≫ j) Q.f) P.s ⊓ pullCut (pullback.snd _ _) Q.s)
      ⊓ pullCut (pullback.fst _ _ ≫ P.f) ⊥ = ⊥ := by
  let a := pullback.fst (P.f ≫ j) Q.f
  let b := pullback.snd (P.f ≫ j) Q.f
  let z := (pullCut a P.s ⊓ pullCut b Q.s) ⊓ pullCut (a ≫ P.f) ⊥
  have za : z ≤ pullCut a ⊥ := by
    rw [← P.inj, pullCut_inf, ← pullCut_comp]
    exact inf_le_inf inf_le_left le_rfl
  have sq : IsPullback a b (P.f ≫ j) Q.f := .of_hasPullback ..
  have zb : z ≤ pullCut b ⊥ := by
    rw [← Q.inj, pullCut_inf, ← pullCut_comp, ← sq.w, pullCut_comp]
    exact le_inf (inf_le_of_left_le inf_le_right) (za.trans (pullCut_mono _ bot_le))
  change z = ⊥
  rw [pullCut, Subobject.pull_bot, Subobject.le_kernel_iff] at za zb
  rw [← Subobject.mk_arrow z, ← imageSubobject_mono, Subobject.image_eq_bot_iff]
  exact (sq.map A.η).hom_ext (za.trans zero_comp.symm) (zb.trans zero_comp.symm)

variable [Neutral Y] [Shifts A] [H.Good A] [T.Good]

/-- Impose the condition from Q on j's output. -/
def splice : T.Shuttle F X where
  N := pullback (P.f ≫ j) Q.f
  neutral := neutral_pullback ..
  s := pullCut (pullback.fst _ _) P.s ⊓ pullCut (pullback.snd _ _) Q.s
  f := pullback.fst _ _ ≫ P.f
  core := by
    have := neutral_pullback (P.f ≫ j) Q.f
    exact (P.core.pull _).inf (Q.core.pull _)
  rat := (P.rat.pull _).inf (Q.rat.pull _)
  inj := fiber_inj ..

end

section
variable [Shifts A] [H.Good A] [T.Good] [Neutral Y]
    (j : X ⟶ Y) (Q : T.Shuttle F Y)

/-- Evaluation rule for imposing a condition through a map. -/
private lemma chain {C : Type*} [Category* C] [Abelian C]
    {U B D M N : C} (a : U ⟶ B) (b : U ⟶ D) (f : B ⟶ M) (g : D ⟶ N) (k : M ⟶ N)
    (sq : IsPullback a b (f ≫ k) g)
    (s : Subobject B) (t : Subobject D) :
    (s.pull a ⊓ t.pull b).push (a ≫ f) = s.push f ⊓ (t.push g).pull k := by
  rw [inf_comm, Subobject.push_comp, Subobject.push_inf_pull,
    Subobject.push_pull_of_isPullback sq.flip, inf_comm, Subobject.pull_comp,
    Subobject.push_inf_pull]

lemma thread_splice (y : TimeAxis) :
    (P.splice j Q).thread y = P.thread y ⊓ (Q.thread y).pull j := by
  have := neutral_pullback (P.f ≫ j) Q.f
  have r := (P.core.rational_tr y).mpr P.rat
  have t := (Q.core.rational_tr y).mpr Q.rat
  simp only [thread, splice]
  rw [(P.core.pull _).tr_inf (Q.core.pull _), P.core.tr_pull, Q.core.tr_pull,
    (r.pull _).sat_inf (t.pull _), r.sat_pull, t.sat_pull]
  exact chain _ _ _ _ _ (.of_hasPullback ..) _ _

lemma web_splice :
    (P.splice j Q).web = P.web ⊓ Q.web.pull j := by
  simpa only [thread_one] using P.thread_splice j Q 1

end

/-- Comparison along a map of presentations. -/
def Link (Q : T.Shuttle F X) : Prop :=
  ∃ h : P.N ⟶ Q.N, h ≫ Q.f = P.f ∧ P.s ≤ pullCut h Q.s

lemma link_inj {Q : T.Shuttle F X} (h : P.N ⟶ Q.N) (eq : h ≫ Q.f = P.f) :
    P.s ⊓ pullCut h ⊥ = ⊥ := by
  apply le_bot_iff.mp
  refine (inf_le_inf le_rfl ?_).trans_eq P.inj
  rw [← eq, pullCut_comp]
  exact pullCut_mono _ bot_le

variable [Neutral X] [Shifts A] [H.Good A] [T.Good] (Q : T.Shuttle F X)

/-- Intersecting presented lattice conditions. -/
def meet := P.splice (𝟙 X) Q

lemma web_meet : (P.meet Q).web = P.web ⊓ Q.web := by
  rw [meet, web_splice, Subobject.pull_id]

lemma thread_meet (y : TimeAxis) :
    (P.meet Q).thread y = P.thread y ⊓ Q.thread y := by
  rw [meet, thread_splice, Subobject.pull_id]

lemma links : (P.meet Q).Link P ∧ (P.meet Q).Link Q :=
  ⟨⟨pullback.fst _ _, rfl, inf_le_left⟩,
   ⟨pullback.snd _ _, (pullback.condition (f := P.f ≫ 𝟙 _)).symm.trans (by
       simp only [meet, splice, Category.comp_id]), inf_le_right⟩⟩

end Shuttle

namespace Shuttle
variable [Shifts A] [H.Good A] (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X]

def blank : T.Shuttle F X := plain (T.core_top F) (rational_top X)

lemma thread_blank (y : TimeAxis) : (blank T F X).thread y = ⊤ := by
  rw [blank, thread_plain, T.tr_clear (clear_top X), sat_top]

end Shuttle
end Tape
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
