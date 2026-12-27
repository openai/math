module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.LM.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Regions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
open Function
open scoped Classical

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat FM
universe v u
open BSD.P3.Radial Filter MeasureTheory

variable {I J K : Type} {C : Type u} [Category.{v} C] [Abelian C] [Length C] {X : C}

/-- Volume of a zone (for bounded zones). -/
def vol {I : Type} [Fintype I] (s : Zone I) : ℝ := volume.real s.carrier

/-- A geometry on cells, with constant density. -/
@[ext]
structure Geometry (I : Type) [Fintype I] (X : C) where
  c : I → ℝ
  pos (i) : 0 < c i
  cut : Zone I → LM I (End X)
  cut_top : cut ⊤ = 1
  cut_compl (s) : cut sᶜ = 1 - cut s
  cut_inf (s t) : cut (s ⊓ t) = cut s * cut t
  cut_cell (m) : cut (cell c m) = LM.delta m
  mass (s m) : rk (CategoryTheory.End.coeHom ((cut s).entry m m)) =
    len X / (∏ i, c i) * vol (s ⊓ cell c m)

namespace Geometry

variable [Fintype I] (D : Geometry I X)

def density : ℝ := len X / (∏ i, D.c i)

/-- Raises f at least by d. -/
def Raises (M : LM I (End X)) (f : Form I) (d : ℝ) : Prop :=
  ∀ t, D.cut (high f (t + d)) * (M * D.cut (high f t)) = M * D.cut (high f t)

/-- Translates f by d. -/
def Slides (M : LM I (End X)) (f : Form I) (d : ℝ) : Prop :=
  ∀ t, M * D.cut (high f t) = D.cut (high f (t + d)) * M

def Level (M : LM I (End X)) (f : Form I) : Prop :=
  ∀ t, Commute M (D.cut (high f t))

/-- Support filter for expressions like `∀ᶠ x in D.supp u, x ∈ s`. -/
def supp (u : Series I X) : Filter (I → ℝ) where
  sets := {t | ∃ s : Zone I, (D.cut s).act u = u ∧ ↑s ⊆ t}
  univ_sets := ⟨⊤, by rw [D.cut_top, LM.act_one], Set.subset_univ _⟩
  sets_of_superset := by
    rintro a b ⟨s, h, hs⟩ hab
    exact ⟨s, h, hs.trans hab⟩
  inter_sets := by
    rintro a b ⟨s, h, hs⟩ ⟨t, k, ht⟩
    exact ⟨s ⊓ t, by rw [D.cut_inf, LM.act_mul, k, h], fun _ hx => ⟨hs hx.1, ht hx.2⟩⟩

def Depth (u : Series I X) (t : ℝ) : Prop :=
  ∀ᶠ x in D.supp u, t ≤ total x

def Bdd (u : Series I X) : Prop :=
  ∃ s : Zone I, s.Bdd ∧ ∀ᶠ x in D.supp u, x ∈ s

attribute [simp] cut_top cut_cell

@[simp] lemma cut_bot : D.cut ⊥ = 0 := by
  rw [← compl_top, D.cut_compl, D.cut_top, sub_self]

lemma commute (s t) : Commute (D.cut s) (D.cut t) := by
  unfold Commute SemiconjBy
  rw [← D.cut_inf, ← D.cut_inf, inf_comm]

@[simp] lemma cut_idem (s) : D.cut s * D.cut s = D.cut s := by
  rw [← D.cut_inf, inf_idem]


lemma cut_mul_of_le {s t} (h : s ≤ t) : D.cut s * D.cut t = D.cut s := by
  rw [← D.cut_inf, inf_eq_left.mpr h]

lemma mul_cut_of_le {s t} (h : s ≤ t) : D.cut t * D.cut s = D.cut s := by
  rw [← D.cut_inf, inf_eq_right.mpr h]

lemma cut_diagonal (s) : (D.cut s).Diagonal := by
  intro i j hij
  have h := (D.commute (cell D.c i) s).eq
  rw [D.cut_cell] at h
  have := congrArg (fun a => a.entry i j) h
  simpa [LM.entry_delta_mul, LM.entry_mul_delta, Ne.symm hij] using this

/-- Single-cell diagonal entry of the cut. -/
def proj (m : Cell I) (s : Zone I) : End X := (D.cut s).entry m m

lemma cut_eq (s) : D.cut s = diagonal (fun m => D.proj m s) := (D.cut_diagonal s).eq

lemma entry_cut (s) (i j) :
    (D.cut s).entry i j = if i = j then D.proj i s else 0 := by
  rw [D.cut_eq, LM.entry_diagonal]
  by_cases i = j <;> simp_all

lemma act_cut (s) (u) (i) :
    (D.cut s).act u i = ap (CategoryTheory.End.coeHom (D.proj i s)) (u i) :=
  (D.cut_diagonal s).act_apply ..

lemma rk_proj (m s) :
    rk (CategoryTheory.End.coeHom (D.proj m s)) = D.density * vol (s ⊓ cell D.c m) := D.mass s m

attribute [-simp] CategoryTheory.End.one_def CategoryTheory.End.mul_def

@[simp] lemma proj_top (m) : D.proj m ⊤ = 1 := by simp [proj]
@[simp] lemma proj_bot (m) : D.proj m ⊥ = 0 := by simp [proj]
lemma proj_compl (m s) : D.proj m sᶜ = 1 - D.proj m s := by simp [proj, cut_compl]

lemma proj_inf (m s t) : D.proj m (s ⊓ t) = D.proj m s * D.proj m t := by
  rw [proj, D.cut_inf]
  exact (D.cut_diagonal s).mul_entry ..

@[simp] lemma proj_cell (m n) :
    D.proj m (cell D.c n) = if m = n then 1 else 0 := by
  by_cases m = n <;> simp_all [proj]

lemma proj_local (m s) : D.proj m (s ⊓ cell D.c m) = D.proj m s := by simp [proj_inf]

lemma zone {u : Series I X} {s : Zone I} :
    (∀ᶠ x in D.supp u, x ∈ s) ↔ (D.cut s).act u = u := by
  constructor
  · rintro ⟨t, ht, h⟩
    conv_lhs =>
      rw [← ht, ← LM.act_mul, D.mul_cut_of_le (show t ≤ s from h), ht]
  · exact fun h => ⟨s, h, fun _ hx => hx⟩

lemma supp_cut (s) (u : Series I X) :
    ∀ᶠ x in D.supp ((D.cut s).act u), x ∈ s := by
  rw [D.zone, ← LM.act_mul, D.cut_idem]

lemma supp_cut_le (s) (u : Series I X) :
    D.supp ((D.cut s).act u) ≤ D.supp u := by
  rintro t ⟨z, hz, h⟩
  exact ⟨z, by rw [← LM.act_mul, (D.commute z s).eq, LM.act_mul, hz], h⟩

variable {u : Series I X} {s : Zone I} {f : Form I} {a d : ℝ} {M : LM I (End X)}

lemma outside : (∀ᶠ x in D.supp u, x ∉ s) ↔ (D.cut s).act u = 0 := by
  change (∀ᶠ x in D.supp u, x ∈ sᶜ) ↔ _
  rw [D.zone, D.cut_compl, LM.act_sub, LM.act_one]
  simp

lemma high_iff :
    (∀ᶠ x in D.supp u, a ≤ f x) ↔ (D.cut (high f a)).act u = u := D.zone (s := high f a)

lemma low_iff :
    (∀ᶠ x in D.supp u, f x < a) ↔ (D.cut (high f a)).act u = 0 := by
  simp only [← D.outside, mem_high, not_le]

lemma depth_iff : D.Depth u a ↔ (D.cut (high total a)).act u = u := D.high_iff

lemma raises_iff :
    D.Raises M f d ↔ ∀ t u, (∀ᶠ x in D.supp u, t ≤ f x) →
      ∀ᶠ x in D.supp (M.act u), t + d ≤ f x := by
  constructor
  · intro h t u hu
    rw [D.high_iff] at hu ⊢
    have := LM.act_congr (h t) u
    simpa only [LM.act_mul, hu] using this
  · intro h t
    apply LM.act_ext
    intro u
    rw [LM.act_mul, LM.act_mul, ← D.high_iff]
    exact h _ _ (D.supp_cut _ _)


lemma slides_zero_iff : D.Slides M f 0 ↔ D.Level M f := by
  simp [Slides, Level, Commute, SemiconjBy]

lemma level_cut (s : Zone I) (f : Form I) : D.Level (D.cut s) f :=
  fun _ => D.commute ..

variable {D}

lemma Raises.high (h : D.Raises M f d) (hu : ∀ᶠ x in D.supp u, a ≤ f x) :
    ∀ᶠ x in D.supp (M.act u), a + d ≤ f x :=
  D.raises_iff.mp h _ _ hu

lemma Raises.depth (h : D.Raises M total d) (hu : D.Depth u a) :
    D.Depth (M.act u) (a + d) := h.high hu

lemma Slides.raises (h : D.Slides M f d) : D.Raises M f d := by
  intro t
  rw [h t, ← mul_assoc, D.cut_idem]

lemma Level.slides (h : D.Level M f) : D.Slides M f 0 := D.slides_zero_iff.mpr h

lemma Level.raises (h : D.Level M f) : D.Raises M f 0 := h.slides.raises

end Geometry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
