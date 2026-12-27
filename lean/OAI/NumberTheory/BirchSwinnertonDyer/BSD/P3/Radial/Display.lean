module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Steps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Price
import Mathlib.Basic.ENNReal.BigOperators
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank

/-!
# Cuts and finite products
-/

@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C}

/-- X presented as a finite power of L. -/
structure Rack (κ : Type) [Fintype κ] (L X : C) where
  get : κ → (X ⟶ L)
  set : κ → (L ⟶ X)
  self (i) : set i ≫ get i = 𝟙 _
  off {i j} : i ≠ j → set i ≫ get j = 0
  all : ∑ i, get i ≫ set i = 𝟙 _

namespace Rack

attribute [local instance] Abelian.hasFiniteBiproducts

theorem exists_obj (κ : Type) [Fintype κ] (L : C) : ∃ X, Nonempty (Rack κ L X) :=
  ⟨_, ⟨{
    get := biproduct.π (fun _ => L)
    set := biproduct.ι _
    self := biproduct.ι_π_self _
    off := biproduct.ι_π_ne _
    all := biproduct.total
  }⟩⟩

variable {κ : Type} [Fintype κ]
variable (r : Rack κ L X)

/-- Tuple of elements as a single element. -/
def tuple : (κ → El L) →+ El X where
  toFun u := ∑ i, ap (r.set i) (u i)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

@[simp] lemma get_tuple (u i) : ap (r.get i) (r.tuple u) = u i := by
  change ap _ (∑ j, ap (r.set j) (u j)) = _
  rw [map_sum, Fintype.sum_eq_single i]
  · rw [← ap_comp, r.self, ap_id]
  · intro j h; rw [← ap_comp, r.off h, ap_zero]

lemma tuple_get (u) : r.tuple (fun i => ap (r.get i) u) = u := by
  change (∑ i, ap (r.set i) (ap (r.get i) u)) = _
  simp only [← ap_comp, ← ap_sum, r.all, ap_id]

lemma ext {u v} (h : ∀ i, ap (r.get i) u = ap (r.get i) v) : u = v := by
  rw [← r.tuple_get u, ← r.tuple_get v]
  exact congrArg _ (funext h)

lemma ext_ap {m n : X ⟶ X} (h : ∀ u i, ap (r.get i) (ap m u) = ap (r.get i) (ap n u)) :
    m = n := ap_ext (fun u => r.ext (h u))

/-- Diagonal arrow. -/
def dia (m : L ⟶ L) : X ⟶ X := ∑ i, r.get i ≫ m ≫ r.set i

@[simp] lemma get_dia (m u i) :
    ap (r.get i) (ap (r.dia m) u) = ap m (ap (r.get i) u) := by
  unfold dia
  simp only [ap_sum, ap_comp]
  exact r.get_tuple _ _

lemma dia_comp (m n) : r.dia (m ≫ n) = r.dia m ≫ r.dia n := by
  apply r.ext_ap
  simp

lemma dia_id : r.dia (𝟙 L) = 𝟙 X := by
  apply r.ext_ap
  simp

lemma dia_sub (m n) : r.dia (m - n) = r.dia m - r.dia n := by
  apply r.ext_ap
  simp

lemma dia_add (m n) : r.dia (m + n) = r.dia m + r.dia n := by
  apply r.ext_ap
  simp

lemma dia_fin [LengthInf C] {m} (h : erk m < ∞) : erk (r.dia m) < ∞ :=
  (erk_sum_le ..).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ =>
    (erk_comp_le_right ..).trans_lt ((erk_comp_le_left ..).trans_lt h))

def action (M : Mat κ) : X ⟶ X :=
  ∑ i, (∑ j, M i j • r.get j) ≫ r.set i

lemma ap_z {Y Z : C} (n : ℤ) (m : Y ⟶ Z) (u) : ap (n • m) u = n • ap m u :=
  let f : (Y ⟶ Z) →+ El Z :=
    ⟨⟨fun m => ap m u, ap_zero _⟩, fun _ _ => ap_add ..⟩
  map_zsmul f n m

@[simp] lemma get_action (M u i) :
    ap (r.get i) (ap (r.action M) u) = ∑ j, M i j • ap (r.get j) u := by
  unfold action
  rw [ap_sum]
  simp only [ap_comp, ap_sum, ap_z]
  exact r.get_tuple _ _

lemma commute (m M) :
    r.action M ≫ r.dia m = r.dia m ≫ r.action M := by
  apply r.ext_ap
  simp [map_zsmul]

variable {ι : Type} (S : Cuts ι L)

def cuts : Cuts ι X where
  P s := r.dia (S.P s)
  top := by rw [S.top, r.dia_id]
  compl s := by rw [S.compl, r.dia_sub, r.dia_id]
  comp s t := by rw [← r.dia_comp, S.comp]
  neg f a h := by rw [S.neg _ _ h]

lemma cuts_P (s) : (r.cuts S).P s = r.dia (S.P s) := rfl

lemma level_action (M f) : (r.cuts S).Level (r.action M) f :=
  Cuts.level_iff.mpr fun _ => r.commute ..

variable {S} in
lemma raises_dia {m f} (h : S.Raises m f) : (r.cuts S).Raises (r.dia m) f := by
  rw [Cuts.raises_iff]
  intro a
  rw [cuts_P, ← r.dia_comp, ← r.dia_comp, Cuts.raises_iff.mp h, r.dia_comp]

end Rack
end BSD.P3.Radial

/-!
# Realizing a radial system in a length category

A display puts bounded pieces into an abelian length category
(with FM, an exact faithful functor to modules). This implies the price
condition. The category actually need only have an extended length,
provided the pieces have finite length.
-/

namespace BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal
open scoped Classical

namespace Bed

variable {C : Type u} [Category.{v} C] [Abelian C] {L X : C} [LengthInf C]
variable {ι : Type} {V : Type*} [AddCommGroup V]

/-- V as bounded FM elements of L with compatible cuts. -/
structure Display (R : Bed ι V) (S : Cuts ι L) where
  showIn : V →+ El L
  inj : Function.Injective showIn
  cut (s x) : ap (S.P s) (showIn x) = showIn (R.P s x)
  fill {s : Zone ι} : s.Bdd → ∀ u, ∃ x, showIn x = ap (S.P s) u
  fin {s : Zone ι} : s.Bdd → erk (S.P s) < ∞
  wr (e I) : ∃ m, ∀ x, ap m (showIn x) = showIn (R.W e I x)

namespace Display
variable {R : Bed ι V} {S : Cuts ι L} (D : Display R S)

/-- An operator realized by an arrow. -/
def Draws (m : L ⟶ L) (f : Op V) := ∀ x, ap m (D.showIn x) = D.showIn (f x)

lemma cuts (s) : D.Draws (S.P s) (R.P s) := D.cut _

variable {D} {m n : L ⟶ L} {f g : Op V}

lemma Draws.one : D.Draws (𝟙 _) 1 := fun _ => ap_id _

lemma Draws.zero : D.Draws 0 0 := by intro x; rw [op_zero, ap_zero, map_zero]

lemma Draws.add (h : D.Draws m f) (k : D.Draws n g) : D.Draws (m+n) (f+g) := by
  intro x; rw [ap_add, h, k, op_add, map_add]

lemma Draws.neg (h : D.Draws m f) : D.Draws (-m) (-f) := by
  intro x; rw [ap_neg, h, ← map_neg]; rfl

lemma Draws.mul (h : D.Draws m f) (k : D.Draws n g) : D.Draws (n ≫ m) (f*g) := by
  intro x; rw [ap_comp, k, h, op_mul]

variable (D)

def ink : Subring (Op V) where
  carrier := {f | ∃ m, D.Draws m f}
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.add k⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.mul k⟩
  one_mem' := ⟨_, .one⟩
  zero_mem' := ⟨_, .zero⟩

/-- An internal group in V, given by a finite subobject. -/
structure Records (s : Set V) (A : Subobject L) : Prop where
  mem (u) : u ∈ A ↔ u ∈ D.showIn '' s
  finite : esize A ≠ ∞

def Small (s : Set V) := ∃ A, D.Records s A

def volume (s : Set V) : ℝ := if h : D.Small s then (esize h.choose).toReal else 0

namespace Records
variable {D} {A B : Subobject L} {s t : Set V}

lemma small (h : D.Records s A) : D.Small s := ⟨_, h⟩

lemma test (h : D.Records s A) (x) : D.showIn x ∈ A ↔ x ∈ s := by
  rw [h.mem]
  exact D.inj.mem_set_image

lemma le_iff (h : D.Records s A) (k : D.Records t B) : A ≤ B ↔ s ⊆ t := by
  rw [FM.le_iff]
  refine ⟨fun a x hx => (k.test x).mp (a ((h.test x).mpr hx)), ?_⟩
  simp only [h.mem, k.mem]
  intro sub u hu
  exact Set.image_mono sub hu

lemma volume (h : D.Records s A) : D.volume s = (esize A).toReal := by
  unfold Display.volume
  rw [_root_.dite_eq_left h.small]
  have k := h.small.choose_spec
  rw [le_antisymm ((k.le_iff h).mpr le_rfl) ((h.le_iff k).mpr le_rfl)]

lemma bot : D.Records {0} ⊥ where
  mem u := by simp
  finite := by simp

lemma image (h : D.Records s A) (a : D.Draws m f) :
    D.Records (f '' s) (A.push m) where
  mem u := by
    rw [FM.mem_push]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (h.mem _).mp hv
      exact ⟨_, ⟨x, hx, rfl⟩, (a x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, (h.test _).mpr hx, a x⟩
  finite := ne_top_of_le_ne_top h.finite (esize_push_le ..)

lemma ker (h : D.Records s A) (a : D.Draws m f) :
    D.Records {x ∈ s | f x = 0} (A ⊓ kernelSubobject m) where
  mem u := by
    rw [FM.mem_inf, FM.mem_kernelSubobject, h.mem]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, k⟩
      exact ⟨x, ⟨hx, D.inj (by rw [← a, k, map_zero])⟩, rfl⟩
    · rintro ⟨x, ⟨hx, k⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, by rw [a, k, map_zero]⟩
  finite := ne_top_of_le_ne_top h.finite (esize_mono inf_le_left)

end Records

lemma volume_bot : D.volume {0} = 0 := by rw [Records.bot.volume]; simp

lemma preimage {s : Zone ι} (hs : s.Bdd) (u) :
    ∃ x, R.On s x ∧ D.showIn x = ap (S.P s) u := by
  obtain ⟨x, h⟩ := D.fill hs u
  refine ⟨x, D.inj ?_, h⟩
  rw [← D.cut, h, S.ap_proj]

lemma fix {s : Zone ι} {x} (h : R.On s x) : ap (S.P s) (D.showIn x) = D.showIn x := by
  rw [D.cut, h.eq]

lemma record_cut {s : Zone ι} (hs : s.Bdd) :
    D.Records {x | R.On s x} (imageSubobject (S.P s)) where
  mem u := by
    rw [FM.mem_imageSubobject]
    constructor
    · rintro ⟨v, rfl⟩; exact D.preimage hs v
    · rintro ⟨x, h, rfl⟩; exact ⟨_, D.fix h⟩
  finite := by rw [esize_imageSubobject]; exact (D.fin hs).ne

namespace Small
variable {D} {s t : Set V}

lemma image (h : D.Small s) (hf : f ∈ D.ink) : D.Small (f '' s) :=
  let ⟨_, f⟩ := hf
  (h.choose_spec.image f).small

lemma ker (h : D.Small s) (hf : f ∈ D.ink) : D.Small {x ∈ s | f x = 0} :=
  let ⟨_, f⟩ := hf
  (h.choose_spec.ker f).small

lemma system (h : D.Small s) (k : Equations D.ink t) : D.Small (s ∩ t) := by
  induction k generalizing s with
  | ker hf => exact h.ker hf
  | inter _ _ i j => rw [← Set.inter_assoc]; exact j (i h)

lemma compare (h : D.Small s) (k : D.Small t) (st : s ⊆ t) :
    D.volume s ≤ D.volume t ∧ (D.volume s = D.volume t ↔ t ⊆ s) := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, k⟩ := k
  have le := (h.le_iff k).mpr st
  have mono : D.volume s ≤ D.volume t := by
    rw [h.volume, k.volume]
    exact ENNReal.toReal_mono k.finite (esize_mono le)
  refine ⟨mono, ?_, fun sub => congrArg _ (Set.Subset.antisymm st sub)⟩
  rw [h.volume, k.volume]
  intro eq
  exact (k.le_iff h).mp (eq_of_le_of_esize_le le
    ((ENNReal.toReal_le_toReal k.finite h.finite).mp eq.ge) h.finite).ge

lemma vol_ker (h : D.Small s) (hf : f ∈ D.ink) :
    D.volume {x ∈ s | f x = 0} + D.volume (f '' s) = D.volume s := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, hf⟩ := hf
  rw [(h.ker hf).volume, (h.image hf).volume, h.volume,
    ← ENNReal.toReal_add (h.ker hf).finite (h.image hf).finite, esize_inf_add_esize_push]

end Small

lemma local_small {s} (h : R.Local D.ink s) : D.Small s := by
  obtain ⟨w, hb, k⟩ := h.bound
  have i := (D.record_cut hb).small.system h.equations
  rwa [Set.inter_eq_self_of_subset_right (show s ⊆ {x | R.On w x} from fun x => k x)] at i

def price : R.Price where
  ink := D.ink
  cut s := ⟨_, D.cuts s⟩
  wr := D.wr
  len := D.volume
  zero := D.volume_bot
  complex {s t u} a b _ {f g} hf hg ff gg c inj surj := by
    have h := D.local_small a
    have k := D.local_small b
    have im : g '' t = u :=
      Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x => gg x)) surj
    have ker : {x ∈ s | f x = 0} = {0} := by
      ext x
      exact ⟨fun hx => inj x hx.1 hx.2, fun (hx : x = 0) => hx.symm ▸
        (show 0 ∈ s ∧ f 0 = 0 from ⟨a.equations.zero, map_zero _⟩)⟩
    rw [← h.vol_ker hf, ker, D.volume_bot, zero_add, ← k.vol_ker hg, im,
      add_le_add_iff_right, add_left_inj]
    have v := (h.image hf).compare (k.ker hg) (by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨ff _ hx, c _ hx⟩)
    exact ⟨v.1, v.2.trans ⟨fun sub _ hy e => sub ⟨hy, e⟩, fun w y hy => w y hy.1 hy.2⟩⟩

variable {κ : Type} [Fintype κ]
variable (r : Rack κ L X)

def showPower : (κ → V) →+ El X where
  toFun x := r.tuple (fun i => D.showIn (x i))
  map_zero' := r.ext (fun _ => by simp)
  map_add' _ _ := r.ext (fun _ => by simp)

lemma get_show (x i) :
    ap (r.get i) (D.showPower r x) = D.showIn (x i) := r.get_tuple ..

lemma draw_dia (h : D.Draws m f) (x : κ → V) :
    ap (r.dia m) (D.showPower r x) = D.showPower r (diagonal f x) :=
  r.ext (fun i => by rw [r.get_dia, get_show, get_show, h]; rfl)

/-- Realize the tuple system. -/
def power : (R.power κ).Display (r.cuts S) where
  showIn := D.showPower r
  inj := fun _ _ h => funext fun i => D.inj
    (by rw [← D.get_show r, ← D.get_show r, h])
  cut := fun s x => D.draw_dia r (D.cuts s) x
  fill hs u := by
    choose x h using fun i => D.fill hs (ap (r.get i) u)
    exact ⟨x, r.ext (fun i => by rw [r.cuts_P, r.get_dia, D.get_show, h])⟩
  fin hs := r.dia_fin (D.fin hs)
  wr e I :=
    let ⟨_, h⟩ := D.wr e I
    ⟨_, D.draw_dia r h⟩

lemma diagonal_power (h : D.Draws m f) : (D.power r).Draws (r.dia m) (diagonal f) :=
  D.draw_dia r h

lemma power_get (x i) :
    ap (r.get i) ((D.power r).showIn x) = D.showIn (x i) := D.get_show ..

lemma action (M) : (D.power r).Draws (r.action M) (act M) := by
  intro x
  apply r.ext
  simp [power_get, act_apply, map_zsmul]

include D in
lemma priced : R.Priced := by
  refine ⟨⟨D.price⟩, ?_⟩
  intro α _
  obtain ⟨_, ⟨a⟩⟩ := Rack.exists_obj α L
  exact ⟨(D.power a).price, fun M => ⟨_, D.action a M⟩⟩

end Display
end Bed
end BSD.P3.Radial

end OAI.NumberTheory.BirchSwinnertonDyer
