module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
public import Mathlib.CategoryTheory.IsomorphismClasses
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian

/-!
# The split-retract calculus used in packing

Including specialization to tail SES and the cutting argument:
filter cut by several pieces with intermediate concentration,
obtain biproduct decomposition of the sections.

`Bunk C` is not K₀: keep actual isomorphisms, actual retracts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Time.Packing

def Bunk (C : Type*) [Category* C] := Quotient (isIsomorphicSetoid C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts Abelian.hasFiniteBiproducts
namespace Bunk
variable {C D : Type*} [Category* C] [Category* D]

def of (X : C) : Bunk C := Quotient.mk _ X

variable {X Y Z : C}

lemma iso (e : X ≅ Y) : of X = of Y := Quotient.sound ⟨e⟩

@[elab_as_elim, induction_eliminator]
lemma ind {p : Bunk C → Prop} (h : ∀ x : C, p (of x)) (x : Bunk C) : p x :=
  Quotient.inductionOn x h

def under : Bunk C → Bunk C → Prop := Quotient.lift₂ (fun x y => Nonempty (Retract x y)) (by
  rintro x y x' y' ⟨i⟩ ⟨j⟩
  exact propext ⟨fun ⟨r⟩ => ⟨(Retract.ofIso i.symm).trans (r.trans (Retract.ofIso j))⟩,
    fun ⟨r⟩ => ⟨(Retract.ofIso i).trans (r.trans (Retract.ofIso j.symm))⟩⟩)

instance : LE (Bunk C) := ⟨under⟩

lemma le_iff : of X ≤ of Y ↔ Nonempty (Retract X Y) := Iff.rfl

instance : Preorder (Bunk C) where
  le_refl := ind fun X => le_iff.mpr ⟨.refl X⟩
  le_trans := ind fun _ => ind fun _ => ind fun _ a b =>
    let ⟨r⟩ := le_iff.mp a
    let ⟨s⟩ := le_iff.mp b
    le_iff.mpr ⟨r.trans s⟩

lemma of_mono {f : X ⟶ Y} (h : IsSplitMono f) : of X ≤ of Y :=
  let ⟨⟨⟨r, e⟩⟩⟩ := h
  le_iff.mpr ⟨⟨f, r, e⟩⟩

lemma of_epi {f : Y ⟶ X} (h : IsSplitEpi f) : of X ≤ of Y :=
  let ⟨⟨⟨r, e⟩⟩⟩ := h
  le_iff.mpr ⟨⟨r, f, e⟩⟩

def map (F : C ⥤ D) : Bunk C → Bunk D := Quotient.lift (fun x => of (F.obj x))
  (fun _ _ ⟨e⟩ => iso (F.mapIso e))

lemma mono_map (F : C ⥤ D) : Monotone (map F) := by
  intro x y
  induction x; induction y
  intro h
  obtain ⟨r⟩ := le_iff.mp h
  exact le_iff.mpr ⟨r.map F⟩

lemma reflect (F : C ⥤ D) [F.Full] [F.Faithful] (x y : Bunk C) :
    map F x ≤ map F y → x ≤ y := by
  induction x; induction y
  intro h
  obtain ⟨r⟩ := le_iff.mp h
  exact le_iff.mpr ⟨⟨F.preimage r.i, F.preimage r.r, F.map_injective (by simp)⟩⟩

variable [Preadditive C] [HasFiniteBiproducts C]

open scoped ZeroObject

def plus : Bunk C → Bunk C → Bunk C := Quotient.lift₂ (fun x y => of (x ⊞ y))
  (fun _ _ _ _ ⟨i⟩ ⟨j⟩ => iso (biprod.mapIso i j))

instance : Add (Bunk C) := ⟨plus⟩

instance : Zero (Bunk C) := ⟨of 0⟩

instance : AddCommMonoid (Bunk C) where
  add_assoc := ind fun _ => ind fun _ => ind fun _ => iso (biprod.associator ..)
  add_comm := ind fun _ => ind fun _ => iso (biprod.braiding ..)
  add_zero := ind fun x => iso (X := x ⊞ 0) (Y := x) ⟨biprod.fst, biprod.inl, by ext; simp, by simp⟩
  zero_add := ind fun x => iso (X := 0 ⊞ x) (Y := x) ⟨biprod.snd, biprod.inr, by ext; simp, by simp⟩
  nsmul := nsmulRec

instance : IsOrderedAddMonoid (Bunk C) where
  add_le_add_left := by
    intro x y h z
    induction x; induction y; induction z
    obtain ⟨r⟩ := le_iff.mp h
    exact le_iff.mpr ⟨⟨biprod.map r.i (𝟙 _), biprod.map r.r (𝟙 _), by ext <;> simp⟩⟩

lemma is_zero (h : IsZero X) : of X = 0 := iso h.isoZero

def addMap [Preadditive D] [HasFiniteBiproducts D]
    (F : C ⥤ D) [F.Additive] : Bunk C →+ Bunk D where
  toFun := map F
  map_zero' := iso F.mapZeroObject
  map_add' :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts F
    ind fun _ => ind fun _ => iso (F.mapBiprod ..)

end Bunk

open P2 SharedCat QSlot
open scoped Cut

lemma Bunk.ses {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) (p : Projective Z) :
    of Y = of X + of Z :=
  iso (@ShortComplex.ShortExact.splittingOfProjective _ _ _ _ h.shortExact p).isoBinaryBiproduct

variable {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
  [IsIdempotentComplete P]
  {I : Type*} [Finite I] [LinearOrder I]
  {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {V : Type} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
  {r : RayData I V T} {X : Sh I T (Obj P)} {d : T} {p q : Cut T}

/-- Class of sections. -/
def berth (X : Sh I T (Obj P)) (d : T) : Bunk (Obj P) :=
  .of ((Γ X).obj d)

omit [HasFiniteBiproducts P] [IsIdempotentComplete P] [LinearOrder I] in
lemma swap (X : Sh I T (Obj P)) (p q : Cut T) (d : T) :
    berth (QSlot X [p, q]) d = berth (QSlot X [q, p]) d :=
  Bunk.iso ((Γiso (perm X (.swap ..))).app d)

variable (pm : IsPMat r X)
include pm

lemma discard_cut (hp : Reg X p) (ha : Concentrated X d) (hb : Concentrated X (d - p)) :
    berth (QSlot X [p]) d ≤ berth X d :=
  Bunk.of_epi (pm.splitEpi (regular_singleton.mpr hp)
    (by simpa [Corners.cons] using And.intro ha hb))

lemma factor_cut (hp : Reg X p) (ha : Concentrated X d) (hb : Concentrated X (d - p))
    (hk : Killed (QSlot X [p]) q) :
    berth (QSlot X [p]) d ≤ berth (QSlot X [q]) d := by
  have h := pm.splitEpi (regular_singleton.mpr hp)
    (by simpa [Corners.cons] using And.intro ha hb)
  rw [← π_res X [q] _ (by simpa using hk), Γmap_comp, NatTrans.comp_app] at h
  obtain ⟨⟨⟨s, e⟩⟩⟩ := h
  rw [← Category.assoc] at e
  exact Bunk.le_iff.mpr ⟨⟨_, _, e⟩⟩

lemma detect_cut (hp : Reg X p) (ha : Concentrated X d)
    (hz : IsZero ((Γ X).obj (d - p))) :
    berth X d ≤ berth (QSlot X [p]) d :=
  have := hp.mono_sections hz
  Bunk.of_mono ((pm.qslot (regular_singleton.mpr hp)).splitMono (pm.repr ha)
    ((Γmap (π X [p])).app d))

private lemma layers_add (hpq : Reg X (p + q))
    (ha : Concentrated X d) (hb : Concentrated X (d - p))
    (hc : Concentrated X (d - (p + q : Cut T))) :
    berth (QSlot X [p + q]) d =
      berth (QSlot X [p]) d + berth (QSlot X [q]) (d - p) := by
  have hp := hpq.of_le (self_le_add_right p q)
  have hq := hpq.of_le (self_le_add_left q p)
  have hz := (pm.qslot (regular_singleton.mpr hp)).projective (hp.concentrated ha hb)
  have hl : Concentrated (QSlot X [q]) (d - p) :=
    hq.concentrated hb (by rwa [sub_sub])
  rw [add_comm p q, add_comm (berth _ _)]
  exact Bunk.ses ((hp.ses_tail_shrink q).ses_Γ (d := d) hl) hz

omit pm in
def batch {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :=
  ∑ i ∈ Finset.range n, a i

omit pm in
lemma batch_succ {M : Type*} [AddCommMonoid M] (a : ℕ → M) (n : ℕ) :
    batch a (n + 1) = batch a n + a n := Finset.sum_range_succ a n

lemma layers (a : ℕ → Cut T) (n : ℕ)
    (hp : Reg X (batch a n))
    (hc : ∀ i ≤ n, Concentrated X (d - batch a i)) :
    berth (QSlot X [batch a n]) d =
      ∑ i ∈ Finset.range n, berth (QSlot X [a i]) (d - batch a i) := by
  have ha : Concentrated X d := by simpa [batch] using hc 0 (Nat.zero_le n)
  induction n with
  | zero =>
    simp only [batch, Finset.range_zero, Finset.sum_empty] at hp ⊢
    exact Bunk.is_zero ((hp.ses_sections (by simpa using ha)).isIso_f_iff.mp (by
      unfold inc
      have e : d - (0 : Cut T) = d := sub_zero _
      exact Functor.map_isIso _ (eqToHom e)))
  | succ n ih =>
    have hb := hc (n + 1) le_rfl
    rw [batch_succ] at hb hp ⊢
    rw [layers_add pm hp ha (hc n (by omega)) hb,
      ih (hp.of_le (self_le_add_right ..)) (fun i h => hc i (by omega)),
      Finset.sum_range_succ]

end BSD.P4.Time.Packing

end OAI.NumberTheory.BirchSwinnertonDyer
