module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Raster
public import OAI.NumberTheory.Langlands.Place.Prolongation
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.GField

/-!
# Local Pin faces

A `Face p` is an absolute value on the algebraic closure of the rationals over p.
It corresponds to compatible finite-level places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

def rat (p : ℕ) [Fact p.Prime] : FinPlace ℚ :=
  FinPlace.ratEquiv.symm ⟨p, Fact.out⟩

@[ext]
structure Face (p : ℕ) [Fact p.Prime] where
  abv : AbsoluteValue (AlgClosure ℚ) ℝ
  abv_rat : ∀ x, abv (algebraMap ℚ _ x) = (rat p).toPlace.abv x

namespace Face

variable {p : ℕ} [Fact p.Prime]

lemma exists_loc (w : Face p) (K : LField) :
    ∃ v : FinPlace K, (∀ x, v.toPlace.abv x = w.abv (K.emb x)) ∧
      v.restrict (algebraMap ℚ K) = rat p := by
  obtain ⟨v, hv, hv'⟩ := (rat p).toPlace.exists_of_abv (algebraMap ℚ K)
    (w.abv.comp K.emb.injective) fun x => by
      change w.abv ((K.emb.comp (algebraMap ℚ K)) x) = _
      rw [← w.abv_rat, Subsingleton.elim (K.emb.comp _) (algebraMap ℚ _)]
  cases v with
  | finite v =>
    exact ⟨v, fun x => DFunLike.congr_fun hv x, Place.finite.inj hv'⟩
  | infinite => cases hv'

/-- Finite place at a level. -/
def loc (w : Face p) (K : LField) : FinPlace K :=
  (w.exists_loc K).choose

lemma abv_loc (w : Face p) (K : LField) (x : K) :
    (w.loc K).toPlace.abv x = w.abv (K.emb x) :=
  (w.exists_loc K).choose_spec.1 x

lemma restrict_rat_loc (w : Face p) (K : LField) :
    (w.loc K).restrict (algebraMap ℚ K) = rat p :=
  (w.exists_loc K).choose_spec.2

@[simp]
lemma p_loc (w : Face p) (K : LField) :
    (w.loc K).p = ⟨p, Fact.out⟩ := by
  erw [← FinPlace.p_restrict (w.loc K) (algebraMap ℚ K), restrict_rat_loc, rat,
    FinPlace.p_ratEquiv_symm]

lemma restrict_loc (w : Face p) {K L : LField} (h : K ≤ L) :
    (w.loc L).restrict (LField.incl h) = w.loc K := by
  apply Place.finite.inj <| Place.ext fun x => ?_
  change ((w.loc L).restrict _).toPlace.abv x = (w.loc K).toPlace.abv x
  rw [FinPlace.abv_restrict, abv_loc, LField.emb_incl, abv_loc]

lemma loc_eq_down {w w' : Face p} {K L : LField} (h : K ≤ L)
    (e : w.loc L = w'.loc L) : w.loc K = w'.loc K := by
  rw [← restrict_loc _ h, ← restrict_loc w' h, e]

lemma loc_eq_below {w w' : Face p} {K L : GField} (h : K ≤ L)
    (e : w.loc L = w'.loc L) : w.loc K = w'.loc K :=
  loc_eq_down (GField.toLField_le.mpr h) e

lemma finite_range_loc (p : ℕ) [Fact p.Prime] (K : LField) :
    (Set.range (fun w : Face p => w.loc K)).Finite :=
  (FinPlace.finite_fiber (algebraMap ℚ K) (rat p)).subset <| by
    rintro _ ⟨w, rfl⟩
    exact w.restrict_rat_loc K

end Face

open Raster

instance (p : ℕ) [Fact p.Prime] : Raster (Face p) where
  Level := GField
  ord := inferInstance
  compact _ h := h.bddAbove
  grid K :=
    { r := fun x y => x.loc K = y.loc K
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
  mono h _ _ := Face.loc_eq_below h
  finite K := Raster.finite_quotient _ _ (Face.finite_range_loc p K) (fun _ _ => id)

abbrev Spot (p : ℕ) [Fact p.Prime] := Chip (Face p)

variable {p : ℕ} [Fact p.Prime]

lemma Face.step_iff {Y : Type*} (f : Face p → Y) :
    Step f ↔ ∃ K : GField, ∀ ⦃x y : Face p⦄, x.loc K = y.loc K → f x = f y := .rfl

lemma Face.step_loc (p : ℕ) [Fact p.Prime] (K : GField) :
    Step (fun w : Face p => w.loc K) :=
  (step_iff _).mpr ⟨K, fun _ _ => id⟩

def Spot.cell (K : GField) (v : FinPlace K) : Spot p :=
  ⟨{w | w.loc K = v}, (Face.step_loc p K).map (· = v)⟩

@[simp] lemma Spot.mem_cell {K : GField} {v : FinPlace K} {w : Face p} :
    w ∈ Spot.cell K v ↔ w.loc K = v := .rfl

/-! ### Time-place sectors -/

@[ext]
structure Ray (p : ℕ) [Fact p.Prime] where
  face : Face p
  t : ℝ
  nonneg : 0 ≤ t
  lt : t < Real.log p

namespace Ray

def h (x : Ray p) : ℝ := Real.exp (-x.t)

lemma h_pos (x : Ray p) : 0 < x.h := Real.exp_pos _

lemma h_le_one (x : Ray p) : x.h ≤ 1 := by
  rw [h, Real.exp_le_one_iff, neg_nonpos]
  exact x.nonneg

lemma inv_lt_h (x : Ray p) : (p : ℝ)⁻¹ < x.h := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [h, Real.exp_neg, inv_lt_inv₀ hp (Real.exp_pos _)]
  simpa only [Real.exp_log hp] using Real.exp_lt_exp.mpr x.lt

/-- Level tile agreement for time and face. -/
def Close (K : GField) (s : Finset ℝ) (x y : Ray p) : Prop :=
  x.face.loc K = y.face.loc K ∧ ∀ a ∈ s, (x.t < a ↔ y.t < a)

lemma Close.mono {K L : GField} {s t : Finset ℝ} {x y : Ray p}
    (h : Close L t x y) (hk : K ≤ L) (ht : s ⊆ t) : Close K s x y :=
  ⟨Face.loc_eq_below hk h.1, fun a ha => h.2 a (ht ha)⟩

instance (p : ℕ) [Fact p.Prime] : Raster (Ray p) where
  Level := GField × Finset ℝ
  ord := inferInstance
  compact _ h := h.bddAbove
  grid i :=
    { r := Close i.1 i.2
      iseqv := {
        refl := fun _ => ⟨rfl, fun _ _ => .rfl⟩
        symm := fun h => ⟨h.1.symm, fun a ha => (h.2 a ha).symm⟩
        trans := fun h h' =>
          ⟨h.1.trans h'.1, fun a ha => (h.2 a ha).trans (h'.2 a ha)⟩ } }
  mono h _ _ hx := Close.mono hx h.1 h.2
  finite i := by
    refine finite_quotient _ (fun x => (x.face.loc i.1, {a : i.2 | x.t < a})) ?_ ?_
    · refine ((Face.finite_range_loc p i.1).prod (Set.finite_univ : (Set.univ : Set (Set i.2)).Finite)).subset ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨x.face, rfl⟩, Set.mem_univ _⟩
    · intro x y h
      exact ⟨(Prod.mk.inj h).1, fun a ha => Set.ext_iff.mp (Prod.mk.inj h).2 ⟨a,ha⟩⟩

lemma step_iff {Y : Type*} (f : Ray p → Y) :
    Step f ↔ ∃ K s, ∀ ⦃x y⦄, Close K s x y → f x = f y :=
  ⟨fun ⟨⟨k,s⟩,h⟩ => ⟨k,s,h⟩, fun ⟨k,s,h⟩ => ⟨⟨k,s⟩,h⟩⟩

lemma refining_face : Refining (face (p := p)) :=
  fun k => ⟨⟨k,∅⟩, fun _ _ h => h.1⟩

lemma step_cut (a : ℝ) : Step (fun x : Ray p => x.t < a) := by
  rw [step_iff]
  exact ⟨⊥, {a}, fun _ _ h => propext (h.2 a (Finset.mem_singleton_self a))⟩

end Ray

abbrev Sector (p : ℕ) [Fact p.Prime] := Chip (Ray p)

def Spot.sector (a : Spot p) : Sector p :=
  ⟨{x | x.face ∈ a}, a.step.comp Ray.refining_face⟩

@[simp] lemma Spot.mem_sector {a : Spot p} {x : Ray p} :
    x ∈ a.sector ↔ x.face ∈ a := .rfl

namespace Sector

def cut (t : ℝ) : Sector p :=
  ⟨{x | x.t < t}, Ray.step_cut t⟩

def band (a b : ℝ) : Sector p := (cut a)ᶜ ⊓ cut b

@[simp] lemma mem_cut {a : ℝ} {x : Ray p} :
    x ∈ cut a ↔ x.t < a := .rfl

@[simp] lemma mem_band {a b : ℝ} {x : Ray p} :
    x ∈ band a b ↔ a ≤ x.t ∧ x.t < b := by simp [band]

def speedLe (h : ℝ) : Sector p :=
  if 0 < h then (cut (-Real.log h))ᶜ else ⊥

@[simp] lemma mem_speedLe {h : ℝ} {x : Ray p} :
    x ∈ speedLe h ↔ x.h ≤ h := by
  unfold speedLe
  split
  next hh =>
    rw [Chip.mem_compl, mem_cut, not_lt, neg_le, ← Real.exp_le_exp, Real.exp_log hh]
    rfl
  next hh => simp [not_le.mpr <| lt_of_le_of_lt (not_lt.mp hh) x.h_pos]

end Sector
