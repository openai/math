module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Safe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProjectiveOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Hot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Guarded cuts, raising isos and concentration
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short
open P2 SharedCat

open Log
open QSlot (inc)

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {P : Panel b I}

namespace Panel

/-- Universally, multiplication by this cut is invertible on the slot. -/
def Clears (P : Panel b I) (p : Cut (OTb b I)) : Prop :=
  ∀ (A : Arena b I) (d : A.T), IsIso (inc (A.slot P.cuts) (cutMap A.k p) d)

variable {p q : Cut (OTb b I)}

lemma Clears.isIso (h : P.Clears p) (A : Arena b I)
    {d e : A.T} (hle : d ≤ e) (he : e = d + A.k p.val) :
    IsIso ((A.slot P.cuts).map (homOfLE hle)) := by
  have he' : d = e - (cutMap A.k p).val := by simp [he]
  clear he
  subst d
  exact h A e

@[simp] lemma clears_zero (P : Panel b I) : P.Clears 0 := by
  intro A d
  rw [map_zero]
  have h (e) (he : e ≤ d) (eq : e = d) : IsIso ((A.slot P.cuts).map (homOfLE he)) := by
    subst e
    rw [show homOfLE he = 𝟙 d from rfl, CategoryTheory.Functor.map_id]
    infer_instance
  exact h _ _ (sub_zero d)

lemma Clears.add (h : P.Clears p) (h' : P.Clears q) : P.Clears (p+q) := by
  intro A d
  let e := d - (cutMap A.k (p+q)).val
  let c := e + A.k p.val
  have eq : d = c + A.k q.val := by simp [c,e,add_assoc]
  have h₁ : e ≤ c := le_add_of_nonneg_right (map_nonneg _ p.2)
  have h₂ : c ≤ d := (le_add_of_nonneg_right (map_nonneg A.k q.2)).trans eq.ge
  change IsIso ((A.slot P.cuts).map (homOfLE h₁ ≫ homOfLE h₂))
  have := h.isIso A h₁ rfl
  have := h'.isIso A h₂ eq
  rw [Functor.map_comp]
  infer_instance

lemma Clears.sum {ι : Type*} {s : Finset ι} {p : ι → Cut (OTb b I)}
    (h : ∀ i ∈ s, P.Clears (p i)) : P.Clears (∑ i ∈ s, p i) :=
  Finset.sum_induction p _ (fun _ _ => add) (clears_zero _) h

lemma Guard.clears (h : P.Guard p) (hp : P.Safe)
    (ha : ∀ (A : Arena b I), SlotAcyclic (RΓ A.X) [cutMap A.k p, cutMap A.k q]) :
    P.Clears q := by
  intro A
  have hg := (A.sheaf.killed_qslot_iff (hp A)).mp (h A)
  apply (A.sheaf.iso_qslot_iff (hp A)).mpr
  exact (A.sliced.sound (Classical.choice PoleSite.atlas_exists)).acyclic_of_guard
    (hp A).clean hg (ha A)

variable {V : Set I} {i : I}

lemma Guard.apart {g f : Cut (Ctrl b.u Pole)}
    (h : P.Guard (unaryCut i g)) (hp : P.Safe) (ha : apart g.val f.val) :
    P.Clears (unaryCut i f) :=
  h.clears hp fun A => A.sliced.cr i ha

private lemma heft_apart {u : α → ℝ} {v w : Place ℚ} (hne : v ≠ w)
    (s t : Ctrl u ℝ) : apart (heftPole u v s) (heftPole u w t) := by
  intro j
  rw [heftPole_apply, heftPole_apply]
  rintro (x|z)
  · by_cases hx : x.base = v
    · right; simp [Pole.atBase_inl,hx,hne]
    · left; simp [Pole.atBase_inl,hx]
  · left; simp

lemma Armed.heft (h : P.Armed V) (hp : P.Safe) (hi : i ∈ V) {w : Place ℚ}
    (hw : w ≠ .infinite ratInf) (s : Span b.u) :
    P.Clears (unaryCut i ⟨heftPole b.u w s, map_nonneg _ s.2⟩) := by
  obtain ⟨_,hg⟩ := h i hi
  rw [archMark_eq] at hg
  exact hg.apart hp (heft_apart hw.symm _ _)

lemma Armed.raise (h : P.Armed V) (hp : P.Safe) {v} (d : Dose b.u v) :
    P.Clears (d.raise V) := by
  classical
  let := Fintype.ofFinite I
  let p i := if i ∈ V then d.pin else 0
  have he : d.raise V = ∑ i, unaryCut i (p i) := by
    apply Subtype.ext
    rw [show (∑ i, unaryCut i (p i)).val = ∑ i, (Twist.unary i (p i).val : OTb b I)
        from map_sum Nonneg.coeAddMonoidHom (fun i => unaryCut i (p i)) _, Twist.sum_unary_eq]
    simp [Dose.raise,p,apply_ite]
  rw [he]
  apply Clears.sum
  intro i _
  unfold p
  split
  · exact h.heft hp ‹_› (by simp [Dose.place]) ⟨d.val,d.2.1⟩
  · have : (unaryCut i 0 : Cut (OTb b I)) = 0 := Subtype.ext (Twist.unary_zero _)
    simp [this]

end Panel

section
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C]
variable {T : Type*} [Category* T] {X : Sh I T C} {d e : T}

lemma slide (f : d ⟶ e) (hf : IsIso (X.map f)) (h : Concentrated X e) :
    Concentrated X d := by
  rw [concentrated_iff] at h ⊢
  let i : (RΓ X).obj d ≅ (RΓ X).obj e := (cech I).cochainFunctor.mapIso (asIso (X.map f))
  exact CochainComplex.isLE_of_iso i.symm 0

end

variable {A : Arena b I} {V : Set I} {m m' : Profile b.u I}
variable {x : OTb b I} {ps : List (Cut (OTb b I))} {v : α → ℝ}

namespace Arena

/-- Upper concentration margin known at the central slice. -/
def Centered (A : Arena b I) (m : Profile b.u I) :=
  ∀ x : OTb b I, x.WideWith m → Concentrated A.X (A.k x)

lemma Centered.mono (h : A.Centered m) (hle : m ≤ m') : A.Centered m' :=
  fun x hx => h x (hx.mono hle)

lemma Centered.corners (h : A.Centered m) (hh : Hot v ∅ x m ps) :
    Corners (ps.map (cutMap A.k)) (A.k x) (Concentrated A.X) := by
  induction ps generalizing x with
  | nil => simpa using h x hh.room.wide
  | cons p ps ih =>
    rw [List.map_cons,Corners.cons]
    exact ⟨ih hh.tail, by simpa using ih hh.sub⟩

lemma Centered.concentrated (h : A.Centered m) (hp : P.Safe) (ha : P.Armed V)
    (hh : Hot v V x m P.cuts) :
    Concentrated (A.slot P.cuts) (A.k x) := by
  have hh' : Hot b.u V x m P.cuts := by
    intro _ ht
    obtain ⟨c,h,h'⟩ := hh _ ht
    exact ⟨c, Air.of_wide h.wide,h'⟩
  obtain ⟨d,hd⟩ := (hh'.raise (fun _ => Small.refl _)).exists
  have he := map_add A.k x (d.raise V).val
  have hl : A.k x ≤ A.k (x + (d.raise V).val) :=
    A.k.monotone' (le_add_of_nonneg_right (d.raise V).2)
  apply slide (homOfLE hl) ((ha.raise hp d).isIso A hl he)
  exact (hp A).concentrated (h.corners hd)

end Arena

omit [LinearOrder I] in
lemma Room.auto {u : α → ℝ} (x : Tw u I) (m : Profile u I) :
    Room u Set.univ x m := by
  obtain ⟨c,hc⟩ := x.seam.exists_fits
  refine ⟨x.width - c, .of_wide ?_, fun _ h => (h trivial).elim⟩
  unfold Twist.WideWith Twist.BigOn
  simpa using hc

omit [LinearOrder I] in
lemma Hot.auto {u : α → ℝ} (x : Tw u I) (m : Profile u I) (ps) :
    Hot u Set.univ x m ps :=
  fun _ _ => Room.auto ..

end BSD.P4.Short

/-!
# Arena of a sensor
-/


open CategoryTheory Limits

namespace BSD.P4
open P2 SharedCat Short Log

variable {α I : Type} {b : Budget α} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {B : α → AxBlock ℝ I}

namespace Sonde
open P3
variable (s : Sonde R b B)

private def calibrate :
    GeoMap (Ctrl b.u Pole) (Ctrl b.u Seam) (RefinedPole s.p) Seam :=
  (GeoMap.eval Pole Seam b.u s.i).trans (.changePole Seam (ordinary _) (by simp))

lemma sliced (x : Wrd I) :
    Sliced (plate s).lin FrameRule (RΓ (s.sense.X x)) := by
  have ha : s.calibrate.PreservesApart :=
    fun _ _ h => RefinesPole.apart_ordinary (h _)
  have hg := s.calibrate.preservesFrameRule (I := I)
    ((PreservesSite.eval Pole b.u s.i).trans (PreservesSite.ordinary _))
  rintro ⟨y,l⟩
  let z : OTb b I := ⟨0, y.seam.const b.u⟩
  let d := y - s.calibrate.twist z
  have hd : d.Null := by
    intro i j
    change (y.seam i j - y.seam i j) ∈ _
    simp
  have hf := (s.sense.frame x l).translate_null hd
  refine ⟨(s.calibrate.tmap I).trans ((TMap.translate d).trans (LegTwist.slice l)), z,
    rfl, ?_, fun i => Ctrl.const b.u ((x.bias Letter.hi l + d.width) i),
    fun i => Ctrl.const b.u ((-x.bias Letter.lo l - d.width) i), ?_⟩
  · change (⟨s.calibrate.twist z + d,l⟩ : STw s.p I) = _
    simp [d]
  · exact hf.precomp s.calibrate ha hg rfl rfl

lemma arena_sheaf (x : Wrd I) : s.sense.rays.IsSheaf (s.sense.X x) :=
  (s.sense.isPMat x).toIsSheaf

/-- Sensor geometry has frame slices over ordinary twists. -/
@[instance_reducible] def arena (x : Wrd I) : Arena b I where
  T := STw s.p I
  W := ℝ
  U := Obj s.sense.P
  rays := s.sense.rays
  X := s.sense.X x
  sheaf := s.arena_sheaf x
  k := (plate s).lin
  sliced := s.sliced x

lemma centered {m : Profile b.u I} {x : Wrd I}
    (h : ∀ i, -(x.margin Letter.lo i) ≤ m i s.i) :
    (s.arena x).Centered m := by
  intro z hz
  exact (s.sense.frame x 0).toInertia.inZero
    ((hz.map s.calibrate).mono (by rw [WW.bias_zero]; exact h))

variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T] (D : Dial b I T)

omit [R.World] [Finite I] [LinearOrder I] in
lemma cut_plate (p : Cut (OTb b I)) :
    (s.tw D).cut (D.cut p) = (plate s).cut p :=
  Subtype.ext (congrArg (STw.ofTT s.p) (D.eval_plain s.i p.val))

omit [R.World] [Finite I] [LinearOrder I] in
lemma cuts_plate (P : Panel b I) :
    (P.cuts.map D.cut).map (s.tw D).cut = P.on s := by
  rw [List.map_map,P.on_eq]
  simp [Function.comp_def,cut_plate]

end Sonde

namespace Short.Panel

variable {P Q : Panel b I} {p : Cut (OTb b I)}

lemma Safe.regular (hp : P.Safe) (R : Realization) [R.World] (B : α → AxBlock ℝ I) :
    Regular R B P := by
  intro s a
  rw [P.on_eq]
  exact hp (s.arena a)

lemma Guard.killed (hg : P.Guard p) (s : Sonde R b B) :
    s.sense.Killed (P.on s) ((plate s).cut p) := by
  rw [P.on_eq]
  exact fun a => hg (s.arena a)

section
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]

lemma Safe.sonde_regular (hp : P.Safe) (s : Sonde R b B) (D : Dial b I T) (a) :
    QSlot.Regular (s.sense.X a) ((P.cuts.map D.cut).map (s.tw D).cut) := by
  rw [s.cuts_plate]
  exact hp.regular R B s a

lemma Guard.sonde_killed (hg : P.Guard p) (s : Sonde R b B) (D : Dial b I T) :
    s.sense.Killed ((P.cuts.map D.cut).map (s.tw D).cut) ((s.tw D).cut (D.cut p)) := by
  rw [s.cuts_plate,s.cut_plate]
  exact hg.killed s

end

variable {w : α → Wrd I} {V : Set I} {x : OTb b I} {m : Profile b.u I} {v : α → ℝ}

lemma Safe.lit (hp : P.Safe) (ha : P.Armed V) (hh : Hot v V x m P.cuts)
    (hm : ∀ i ∉ V, ∀ j, -((w j).margin Letter.lo i) ≤ m i j) :
    Lit R B w x P := by
  classical
  intro s
  rw [P.on_eq]
  let m' (i : I) :=
    if i ∈ V then Ctrl.const b.u (-((w s.i).margin Letter.lo i)) else m i
  have hc : (s.arena (w s.i)).Centered m' := by
    apply s.centered
    intro i
    unfold m'
    split
    · exact le_rfl
    · exact hm i ‹_› _
  exact hc.concentrated hp ha (hh.mono fun i hi => by simp [m',hi])

lemma Safe.lit_all (hp : P.Safe) (ha : P.Armed Set.univ) :
    Lit R B w x P :=
  hp.lit ha (Hot.auto x 0 _) fun _ hi => (hi trivial).elim

variable {y : OTb b I}

lemma step (hle : x ≤ y)
    (hk : ∀ p ∈ P.cuts, Q.Guard (p + ⟨y-x, sub_nonneg.mpr hle⟩)) :
    Step R B x P y Q := by
  refine ⟨hle, fun s a => ⟨sub_nonneg.mpr ((plate s).monotone hle), ?_⟩⟩
  intro p hp
  rw [P.on_eq] at hp
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  have h := (hk p hp').killed s a
  rw [map_add, show (plate s).cut ⟨y-x, sub_nonneg.mpr hle⟩ =
    ⟨plate s y - plate s x,sub_nonneg.mpr ((plate s).monotone hle)⟩ from Subtype.ext ((plate s).sub_apply y x).symm] at h
  exact h

lemma step_of_guard (hk : ∀ p ∈ P.cuts, Q.Guard p) :
    Step R B x P x Q :=
  step le_rfl fun _ hp => (hk _ hp).mono (le_add_of_nonneg_right (show 0 ≤ x - x from by simp))

lemma Guard.arrow_zero (hg : Q.Guard p) (h : Step R B x P y Q) (hle : x + p.val ≤ y) :
    h.arrow w = 0 :=
  h.arrow_eq_zero hg.killed hle _

lemma Clears.iso_arrow (hc : P.Clears p) (h : Step R B x P y P) (he : y = x + p.val) :
    IsIso (h.arrow w) := by
  refine (isIso_pi_iff _).mpr fun s => ?_
  have hi : IsIso (h.on s (w s.i)).hom := by
    rw [QSlot.Step.hom_eq_map]
    cases P
    exact hc.isIso (s.arena (w s.i)) ((plate s).monotone h.le) (by rw [he]; exact (plate s).add ..)
  exact inferInstanceAs (IsIso ((sections I _).map (h.on s (w s.i)).hom))

end Short.Panel
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
