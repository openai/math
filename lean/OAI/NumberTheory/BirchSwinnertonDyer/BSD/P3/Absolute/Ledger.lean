module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Axis/degree bookkeeping for absolute boxes

A `Row` designates some active axes (all others are spectators), with
depths. Changes include restrictions of depth and activation. A
`Ledger` records the section object for each row and twist and its maps
(changes of row and increases of twist). We can thus talk uniformly
about cuts and their image ideals, in finite boxes or completions, etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Absolute
open P2 SharedCat
open scoped Cut Classical
universe v u
variable {I : Type} {p : Nat.Primes}

abbrev T (I : Type) (p : Nat.Primes) := Twist I (RefinedPole p) Seam

abbrev Stop (p : Nat.Primes) := Cut (Duration p)

def markAt (i : I) : Duration p →+o T I p :=
  (Twist.unaryHom i).comp RefinedPole.ofDuration

def pin (i : I) (f : Stop p) : Cut (T I p) :=
  ⟨markAt i f, map_nonneg _ f.2⟩

@[simp] lemma coe_pin (i : I) (f : Stop p) :
    (pin i f : T I p) = Twist.unary i (RefinedPole.ofDuration f) := rfl

@[simp] lemma pin_zero (i : I) : pin i (0 : Stop p) = 0 :=
  Subtype.ext (map_zero (markAt i))

@[simp] lemma pin_add (i : I) (f g : Stop p) : pin i (f+g) = pin i f + pin i g :=
  Subtype.ext (map_add (markAt i) f.1 g.1)

lemma pin_mono {f g : Stop p} {i : I} (h : f ≤ g) : pin i f ≤ pin i g :=
  (markAt i).monotone' h

lemma edge_mono {E F : Cut Seam} {i j : I} (h : E ≤ F) :
    (seamCut i j E : Cut (T I p)) ≤ seamCut i j F :=
  Twist.pair_mono i j h

/-- Away padding on one axis. -/
def westPole : ℝ →+o RefinedPole p where
  toFun r := ⟨r • Pole.H, 0, by
    rintro _ ⟨x,(hx : x.base = _),rfl⟩
    simp [Pole.H, Pole.atBase_apply, hx]⟩
  map_zero' := RefinedPole.ext (zero_smul ..) rfl
  map_add' _ _ := RefinedPole.ext (add_smul ..) (add_zero _).symm
  monotone' _ _ h := ⟨smul_le_smul_of_nonneg_right h Pole.H_nonneg,le_rfl⟩

@[simp] lemma westPole_mass (r : ℝ) : mass (westPole r : RefinedPole p) = r := by
  rw [RefinedPole.mass_eq]; change mass (r • Pole.H) + mass (0 : Duration p) = _
  simp [Pole.width_smul]

def pad (i : I) : ℝ →+o T I p := (Twist.unaryHom i).comp westPole

lemma pad_apply (i : I) (r : ℝ) : (pad i r : T I p) = Twist.unary i (westPole r) := rfl

lemma pad_nonneg {r : ℝ} {i : I} (hr : 0 ≤ r) : 0 ≤ (pad i r : T I p) := map_nonneg _ hr

/-- Spectator (unary) width. -/
def wid (D : T I p) (i : I) : ℝ := mass (D.pole i)

@[simp] lemma wid_add (D E : T I p) (i : I) : wid (D+E) i = wid D i + wid E i := by simp [wid]
@[simp] lemma wid_sub (D E : T I p) (i : I) : wid (D-E) i = wid D i - wid E i := by simp [wid]
@[simp] lemma wid_pad (i j : I) (r : ℝ) : wid (pad i r : T I p) j = if j=i then r else 0 := by
  by_cases h : j=i <;> simp [wid,pad_apply,h]

structure Good (S : Set I) (D : T I p) : Prop where
  nn {i} : i ∉ S → 0 ≤ wid D i
  seam {i} : i ∉ S → ∀ j, D.seam i j = 0

structure Internal (S : Set I) (e : Cut (T I p)) : Prop where
  pole {i} : i ∉ S → e.1.pole i = 0
  seam {i} : i ∉ S → ∀ j, e.1.seam i j = 0

section
variable {D : T I p} {e f : Cut (T I p)} {S U : Set I} {i j : I}

namespace Internal

lemma zero : Internal S (0 : Cut (T I p)) :=
  ⟨fun _ => rfl,fun _ _ => rfl⟩

lemma add (he : Internal S e) (hf : Internal S f) : Internal S (e+f) :=
  ⟨fun h => by simp [he.pole h,hf.pole h],fun h _ => by simp [he.seam h,hf.seam h]⟩

lemma pin {a : Stop p} (hi : i ∈ S) : Internal S (pin i a) :=
  ⟨fun h => by simp [ne_of_mem_of_not_mem hi h |>.symm],fun _ _ => by simp⟩

lemma edge {E : Cut Seam} (hi : i ∈ S) (hj : j ∈ S) :
    Internal S (seamCut i j E : Cut (T I p)) :=
  ⟨fun _ => rfl,fun h _ => by simp [SeamTuple.pair_apply,
    (ne_of_mem_of_not_mem hi h).symm, (ne_of_mem_of_not_mem hj h).symm]⟩

lemma grow (he : Internal S e) (h : S ⊆ U) : Internal U e :=
  ⟨fun n => he.pole (mt (@h _) n), fun n => he.seam (mt (@h _) n)⟩

lemma wid_sub (he : Internal S e) (h : i ∉ S) : wid (D-e.1) i = wid D i := by
  simp [wid,he.pole h]

end Internal

lemma Good.grow (hd : Good S D) (h : S ⊆ U) : Good U D :=
  ⟨fun n => hd.nn (mt (@h _) n), fun n => hd.seam (mt (@h _) n)⟩

lemma Good.lower (hd : Good S D) (he : Internal S e) : Good S (D-e.1) :=
  ⟨fun h => by rw [he.wid_sub h]; exact hd.nn h,
   fun h _ => by simp [hd.seam h, he.seam h]⟩

lemma Good.pad (hd : Good S D) {r : ℝ} (hw : i ∉ S → 0 ≤ wid D i + r) :
    Good S (D + pad i r) := by
  refine ⟨fun {k} h => ?_,fun h _ => by simp [hd.seam h,pad_apply]⟩
  by_cases g : k=i
  · subst k; simpa using hw h
  · simpa [g] using hd.nn h
end

/-- Values off `active` do not matter. -/
@[ext] structure Row (I α : Type) where
  active : Set I
  d : I → α

abbrev Box (I : Type) (p : Nat.Primes) := Row I (Stop p)

variable {α : Type} [Preorder α]

instance : Preorder (Row I α) where
  le P Q := P.active ⊆ Q.active ∧ ∀ {i}, i ∈ P.active → Q.d i ≤ P.d i
  le_refl _ := ⟨Subset.rfl,fun _ => le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,fun hi => (k.2 (h.1 hi)).trans (h.2 hi)⟩

/-- Shrink depths keeping axes. -/
structure Press (P Q : Row I α) : Prop where
  axes : Q.active = P.active
  depth {i} : i ∈ P.active → Q.d i ≤ P.d i

structure Narrow (i : I) (P Q : Row I α) : Prop extends Press P Q where
  here : i ∈ P.active
  rest {j} : j ≠ i → j ∈ P.active → Q.d j = P.d j

/-- Activate one new axis. -/
structure Wake (i : I) (P Q : Row I α) : Prop where
  fresh : i ∉ P.active
  axes : Q.active = insert i P.active
  old {j} : j ∈ P.active → Q.d j = P.d j

variable {P Q R : Row I α} {i j : I} {D E F : T I p}

lemma Press.le (h : Press P Q) : P ≤ Q := ⟨h.axes.ge,h.depth⟩
lemma Press.refl (P : Row I α) : Press P P := ⟨rfl,fun _ => le_rfl⟩
lemma Press.trans (h : Press P Q) (k : Press Q R) : Press P R :=
  ⟨k.axes.trans h.axes,(h.le.trans k.le).2⟩

lemma Narrow.bound (h : Narrow i P Q) : Q.d i ≤ P.d i := h.depth h.here

omit [Preorder α] in
lemma Wake.mem (h : Wake i P Q) : i ∈ Q.active := by rw [h.axes]; exact mem_insert ..

omit [Preorder α] in
lemma Wake.ne (h : Wake i P Q) (hj : j ∈ P.active) : i ≠ j :=
  (ne_of_mem_of_not_mem hj h.fresh).symm

lemma Wake.le (h : Wake i P Q) : P ≤ Q :=
  ⟨h.axes.ge.trans' (subset_insert ..),fun m => (h.old m).le⟩

lemma Good.move (hd : Good P.active D) (h : P ≤ Q) : Good Q.active D :=
  hd.grow h.1

namespace Row

def set (P : Row I α) (i : I) (a : α) : Row I α :=
  ⟨P.active,Function.update P.d i a⟩

variable {a : α}

omit [Preorder α] in section

@[simp] lemma set_active : (P.set i a).active = P.active := rfl
@[simp] lemma set_d : (P.set i a).d i = a := by simp [set]
@[simp] lemma set_ne (h : j ≠ i) : (P.set i a).d j = P.d j := Function.update_of_ne h ..

end

lemma narrow_to (hi : i ∈ P.active) (h : a ≤ P.d i) : Narrow i P (P.set i a) := by
  refine ⟨⟨rfl,fun {k} _ => ?_⟩,hi,fun n _ => set_ne n⟩
  by_cases n : k=i
  · simpa [n] using h
  · exact (set_ne n).le

lemma narrow_from (hi : i ∈ P.active) (h : P.d i ≤ a) : Narrow i (P.set i a) P := by
  refine ⟨⟨rfl,fun {k} _ => ?_⟩,hi,fun n _ => (set_ne n).symm⟩
  by_cases n : k=i
  · simpa [n] using h
  · exact (set_ne n).ge

end Row

omit [Preorder α] in section

lemma Wake.set (h : Wake i P Q) (a) : Wake i P (Q.set i a) :=
  ⟨h.fresh,h.axes,fun m => (Row.set_ne (h.ne m).symm).trans (h.old m)⟩

lemma Wake.set₂ (h : Wake i P Q) (j a) : Wake i (P.set j a) (Q.set j a) := by
  refine ⟨h.fresh,h.axes,fun {k} m => ?_⟩
  by_cases n : k=j
  · simp [n]
  · simpa [n] using h.old m

end

structure Ledger (I : Type) (p : Nat.Primes) (α : Type) [Preorder α]
    (C : Type u) [Category.{v} C] where
  obj : Row I α → T I p → C
  tr {P Q : _} {D E : _} : P ≤ Q → D ≤ E → (obj P D ⟶ obj Q E)
  tr_id (P : _) (D : _) : tr (le_refl P) (le_refl D) = 𝟙 _
  tr_comp {P Q R : _} {D E F : _} (h : P ≤ Q) (d : D ≤ E) (k : Q ≤ R) (e : E ≤ F) :
    tr h d ≫ tr k e = tr (h.trans k) (d.trans e)

namespace Ledger
variable {C : Type u} [Category.{v} C] (B : Ledger I p α C)

attribute [simp] tr_id
attribute [reassoc] tr_comp

abbrev res (h : P ≤ Q) (D) := B.tr h (le_refl D)
abbrev up (P) (d : D ≤ E) := B.tr (le_refl P) d
abbrev inc (P) (D) (e : Cut (T I p)) := B.up P (show D-e.1 ≤ D from sub_le_self _ e.2)

lemma res_trans (h : P ≤ Q) (k : Q ≤ R) (D) :
    B.res (h.trans k) D = B.res h D ≫ B.res k D := by rw [tr_comp]

lemma tr_iso (h : P ≤ Q) (d : D ≤ E) (k : Q ≤ P) (e : E ≤ D) :
    IsIso (B.tr h d) :=
  ⟨B.tr k e,by rw [tr_comp,tr_id],by rw [tr_comp,tr_id]⟩

variable [Abelian C]

def ideal (P) (D) (e : Cut (T I p)) : Subobject (B.obj P D) := imageSubobject (B.inc P D e)

variable {e f : Cut (T I p)}

lemma image_inc : imageSubobject (B.inc P D e) = B.ideal P D e := rfl

lemma image_up (d : D ≤ E) (he : D = E-e.1) :
    imageSubobject (B.up P d) = B.ideal P E e := by cases he; rfl

@[simp] lemma ideal_zero : B.ideal P D 0 = ⊤ := by
  rw [← B.image_up (le_refl D) (by simp), up,tr_id]
  exact Subobject.image_eq_top_iff.mpr inferInstance

lemma anti (h : f ≤ e) : B.ideal P D e ≤ B.ideal P D f := by
  let t : D-e.1 ≤ D-f.1 := sub_le_sub_left (show f.1 ≤ e.1 from h) _
  rw [← B.image_inc, show B.inc P D e = B.up P t ≫ B.inc P D f by rw [tr_comp],
      Subobject.image_comp]
  exact Subobject.push_le_image _ _

lemma push_inc (P D e f) :
    (B.ideal P _ f).push (B.inc P D e) = B.ideal P D (e+f) := by
  rw [← B.image_inc, ← Subobject.image_comp, tr_comp]
  exact B.image_up _ (by simp [sub_sub])

omit [Abelian C] in
lemma tr_inc (h : P ≤ Q) (d : D ≤ E) (e : Cut (T I p)) :
    B.inc P D e ≫ B.tr h d = B.tr h (sub_le_sub_right d _) ≫ B.inc Q E e := by rw [tr_comp,tr_comp]

lemma push_ideal (h : P ≤ Q) (d : D ≤ E) (e : Cut (T I p)) :
    (B.ideal P D e).push (B.tr h d) =
      (imageSubobject (B.tr h (sub_le_sub_right d _))).push (B.inc Q E e) := by
  rw [← image_inc, ← Subobject.image_comp, tr_inc, Subobject.image_comp]

lemma forward (h : P ≤ Q) (d : D ≤ E) (e) :
    (B.ideal P D e).push (B.tr h d) ≤ B.ideal Q E e := by
  rw [push_ideal]
  exact Subobject.push_le_image _ _

lemma onto (h : P ≤ Q) (d : D ≤ E) (e : Cut (T I p))
    (hs : Epi (B.tr h (sub_le_sub_right d e.1))) :
    (B.ideal P D e).push (B.tr h d) = B.ideal Q E e := by
  rw [push_ideal, Subobject.image_eq_top_iff.mpr hs, Subobject.push_top, image_inc]

/-- Incidence inequality in all good degrees. -/
def Bound (P : Row I α) (a b c : Cut (T I p)) : Prop :=
  ∀ ⦃D⦄, Good P.active D → B.ideal P D c ≤ B.ideal P D a ⊔ B.ideal P D b

variable {B} {a b c : Cut (T I p)}

lemma Bound.add (h : B.Bound P a b c) (he : Internal P.active e) :
    B.Bound P (e+a) (e+b) (e+c) := by
  intro D hd
  rw [← push_inc, ← push_inc, ← push_inc, ← Subobject.push_sup]
  exact Subobject.push_mono _ (h (hd.lower he))

lemma Bound.crt (h : B.Bound P a b 0) (he : Internal P.active e) (hd : Good P.active D) :
    B.ideal P D e ≤ B.ideal P D (e+a) ⊔ B.ideal P D (e+b) := by
  simpa only [add_zero] using h.add he hd

end Ledger


section
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}

structure Interpolates (f : X ⟶ Y) (K : Subobject Y) : Prop where
  injects : K.pull f = ⊥
  covers : ⊤ ≤ imageSubobject f ⊔ K

namespace Interpolates
variable {f : X ⟶ Y} {K : Subobject Y}

lemma mono_iff : Mono (f ≫ K.proj) ↔ K.pull f = ⊥ := by
  rw [← Subobject.kernel_eq_bot_iff, ← Subobject.pull_bot, Subobject.pull_comp,
      Subobject.pull_proj_bot]

lemma epi_iff : Epi (f ≫ K.proj) ↔ ⊤ ≤ imageSubobject f ⊔ K := by
  rw [← Subobject.image_eq_top_iff, Subobject.image_comp, ← top_le_iff,
    ← Subobject.pull_le_pull_iff K.proj, Subobject.pull_top, Subobject.pull_push,
    ← Subobject.pull_bot, Subobject.pull_proj_bot]
  rw [sup_comm]

lemma iff_iso : Interpolates f K ↔ IsIso (f ≫ K.proj) := by
  constructor
  · intro h; have := mono_iff.mpr h.injects; have := epi_iff.mpr h.covers
    exact isIso_of_mono_of_epi _
  · intro h; exact ⟨mono_iff.mp inferInstance,epi_iff.mp inferInstance⟩

lemma mono (h : Interpolates f K) : Mono f :=
  Subobject.kernel_eq_bot_iff.mp (le_bot_iff.mp ((Subobject.kernel_le_pull f K).trans h.injects.le))

lemma compl (h : Interpolates f K) : IsCompl (imageSubobject f) K :=
  ⟨disjoint_iff.mpr (by rw [← Subobject.push_pull, h.injects, Subobject.push_bot]),
   codisjoint_iff.mpr (top_le_iff.mp h.covers)⟩

lemma reflect {S : Subobject X} {U : Subobject Y} (h : Interpolates f K)
    (hu : U ≤ S.push f ⊔ K) : (U ⊔ K).pull f ≤ S := by
  refine (Subobject.pull_mono f (sup_le hu le_sup_right)).trans ?_
  rw [sup_comm, Subobject.pull_sup_push, h.injects, bot_sup_eq]

end Interpolates
end
end BSD.P3.Absolute

end OAI.NumberTheory.BirchSwinnertonDyer
