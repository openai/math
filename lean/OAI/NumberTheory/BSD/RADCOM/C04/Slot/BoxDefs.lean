module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

/-- An open interval of log frequencies of allowed bandwidth. -/
@[ext]
structure Band where
  lo : ℝ
  hi : ℝ
  lo_lt_hi : lo < hi
  small : hi - lo ≤ 0.54

/-- A frequency band with a nonnegative thickness parameter. -/
@[ext (flat := false)]
structure Box extends band : Band where
  h : ℝ
  h_nonneg : 0 ≤ h

namespace Band

variable (I : Band)

/-- The open interval. -/
def carrier : Set ℝ := Set.Ioo I.lo I.hi

/-- The half-open interval. -/
def oc : Set ℝ := Set.Ioc I.lo I.hi

def ell : ℝ := I.hi - I.lo

def nuLo : ℝ := Real.exp I.lo

def nuHi : ℝ := Real.exp I.hi

def dNu : ℝ := I.nuHi - I.nuLo

def avgNu : ℝ := I.dNu / I.ell

lemma ell_pos : 0 < I.ell := sub_pos.mpr I.lo_lt_hi
lemma ell_le : I.ell ≤ 0.54 := I.small

lemma nuLo_pos : 0 < I.nuLo := Real.exp_pos _
lemma nuHi_pos : 0 < I.nuHi := Real.exp_pos _
lemma nuLo_lt_nuHi : I.nuLo < I.nuHi := Real.exp_lt_exp.mpr I.lo_lt_hi

lemma dNu_pos : 0 < I.dNu := sub_pos.mpr I.nuLo_lt_nuHi
lemma avgNu_pos : 0 < I.avgNu := div_pos I.dNu_pos I.ell_pos

/-- The order is inclusion. -/
instance : PartialOrder Band where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Band.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

lemma le_def {I J : Band} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- Translate in log frequency. -/
def translate (t : ℝ) : Band where
  lo := I.lo + t
  hi := I.hi + t
  lo_lt_hi := by gcongr; exact I.lo_lt_hi
  small := by simpa using I.small

@[simp] lemma lo_translate (t : ℝ) : (I.translate t).lo = I.lo + t := rfl
@[simp] lemma hi_translate (t : ℝ) : (I.translate t).hi = I.hi + t := rfl
@[simp] lemma ell_translate (t : ℝ) : (I.translate t).ell = I.ell := by simp [ell]
@[simp] lemma translate_zero : I.translate 0 = I := by ext <;> simp

lemma translate_translate (s t : ℝ) : (I.translate s).translate t = I.translate (s+t) := by
  ext <;> simp [add_assoc]

/-- Bands are disjoint. Endpoints may touch. -/
def Disj (J : Band) : Prop := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

@[symm] lemma Disj.symm {I J : Band} (h : I.Disj J) : J.Disj I := Or.symm h

/-- Partition of `(a, b]` into half-open bands.
Include `[Fintype ι]` separately for a finite partition. -/
structure Partition (a b : ℝ) {ι : Type*} (f : ι → Band) : Prop where
  disj : Pairwise (fun i j ↦ (f i).Disj (f j))
  union_oc : (⋃ i, (f i).oc) = Set.Ioc a b

/-- Subdivision of a band as a half-open interval. -/
abbrev Subdivision {ι : Type*} (f : ι → Band) := Partition I.lo I.hi f

/-- Make a Band with given lower endpoint and length. -/
def ofEll (lo e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) : Band where
  lo := lo
  hi := lo + e
  lo_lt_hi := by simpa using he
  small := by simpa using hes

variable (x e : ℝ) (he : 0 < e) (hes : e ≤ 0.54)

@[simp] lemma lo_ofEll : (ofEll x e he hes).lo = x := rfl
@[simp] lemma hi_ofEll : (ofEll x e he hes).hi = x + e := rfl
@[simp] lemma ell_ofEll : (ofEll x e he hes).ell = e := by simp [ell]

instance : Inhabited Band := ⟨ofEll 0 0.54 (by norm_num) le_rfl⟩

/-- Make a box of given thickness, clipping negative thickness to zero.
Alternatively use the constructor directly to avoid clipping in the output. -/
def box (t : ℝ) : Box := ⟨I, max t 0, le_max_right ..⟩

@[simp] lemma band_box (t : ℝ) : (I.box t).band = I := rfl

@[simp] lemma h_box (t : ℝ) : (I.box t).h = max t 0 := rfl

lemma h_box_of_nonneg {t : ℝ} (ht : 0 ≤ t) : (I.box t).h = t := max_eq_left ht

end Band

namespace Box

variable (B : Box)

/-- Box mass. -/
def mass : ℝ := B.h * B.ell

def vol : ℝ := B.h * B.dNu

lemma mass_nonneg : 0 ≤ B.mass := mul_nonneg B.h_nonneg B.ell_pos.le
lemma vol_nonneg : 0 ≤ B.vol := mul_nonneg B.h_nonneg B.dNu_pos.le
lemma mass_pos : 0 < B.mass ↔ 0 < B.h := mul_pos_iff_of_pos_right B.ell_pos
lemma vol_pos : 0 < B.vol ↔ 0 < B.h := mul_pos_iff_of_pos_right B.dNu_pos

/-- The product order on band and thickness. -/
instance : PartialOrder Box where
  le A B := A.band ≤ B.band ∧ A.h ≤ B.h
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Box.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)

lemma le_def {A B : Box} : A ≤ B ↔ A.band ≤ B.band ∧ A.h ≤ B.h := Iff.rfl

instance : Inhabited Box := ⟨⟨default, 0, le_rfl⟩⟩

@[simp] lemma max_h_zero : max B.h 0 = B.h := max_eq_left B.h_nonneg

@[simp] lemma box_h : B.band.box B.h = B := Box.ext rfl (max_eq_left B.h_nonneg)

/-- Change band (e.g. restrict to subband). -/
def withBand (I : Band) : Box := {B with band := I}

@[simp] lemma band_withBand (I : Band) : (B.withBand I).band = I := rfl
@[simp] lemma h_withBand (I : Band) : (B.withBand I).h = B.h := rfl
@[simp] lemma withBand_band : B.withBand B.band = B := rfl

lemma withBand_le {I : Band} (h : I ≤ B.band) : B.withBand I ≤ B := ⟨h, le_rfl⟩

/-- Translate in log frequency. -/
def translate (t : ℝ) : Box := B.withBand (B.band.translate t)

@[simp] lemma band_translate (t : ℝ) : (B.translate t).band = B.band.translate t := rfl
@[simp] lemma h_translate (t : ℝ) : (B.translate t).h = B.h := rfl
@[simp] lemma mass_translate (t : ℝ) : (B.translate t).mass = B.mass := by simp [mass]
@[simp] lemma translate_zero : B.translate 0 = B := Box.ext (Band.translate_zero _) rfl

lemma translate_translate (s t : ℝ) : (B.translate s).translate t = B.translate (s+t) :=
  Box.ext (Band.translate_translate _ s t) rfl

end Box
end OAI.NumberTheory.BSD.RADCOM
end
end

public meta section

namespace OAI.NumberTheory.BSD.RADCOM

open Lean.Meta Qq Mathlib.Meta.Positivity

@[positivity Band.ell _]
meta def Band.ellPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Band.ell $x) =>
      assertInstancesCommute
      pure (.positive q(Band.ell_pos $x))
    | _, _, _ => throwError "not Band.ell"

@[positivity Band.nuLo _]
meta def Band.nuLoPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Band.nuLo $x) =>
      assertInstancesCommute
      pure (.positive q(Band.nuLo_pos $x))
    | _, _, _ => throwError "not Band.nuLo"

@[positivity Band.nuHi _]
meta def Band.nuHiPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Band.nuHi $x) =>
      assertInstancesCommute
      pure (.positive q(Band.nuHi_pos $x))
    | _, _, _ => throwError "not Band.nuHi"

@[positivity Band.dNu _]
meta def Band.dNuPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Band.dNu $x) =>
      assertInstancesCommute
      pure (.positive q(Band.dNu_pos $x))
    | _, _, _ => throwError "not Band.dNu"

@[positivity Band.avgNu _]
meta def Band.avgNuPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Band.avgNu $x) =>
      assertInstancesCommute
      pure (.positive q(Band.avgNu_pos $x))
    | _, _, _ => throwError "not Band.avgNu"

@[positivity Box.h _]
meta def Box.hPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Box.h $x) =>
      assertInstancesCommute
      pure (.nonnegative q(Box.h_nonneg $x))
    | _, _, _ => throwError "not Box.h"

@[positivity Box.mass _]
meta def Box.massPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Box.mass $x) =>
      assertInstancesCommute
      pure (.nonnegative q(Box.mass_nonneg $x))
    | _, _, _ => throwError "not Box.mass"

@[positivity Box.vol _]
meta def Box.volPositivity : PositivityExt where
  eval {u α} _ pα? e :=
    match pα? with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(Box.vol $x) =>
      assertInstancesCommute
      pure (.nonnegative q(Box.vol_nonneg $x))
    | _, _, _ => throwError "not Box.vol"

end OAI.NumberTheory.BSD.RADCOM
end
