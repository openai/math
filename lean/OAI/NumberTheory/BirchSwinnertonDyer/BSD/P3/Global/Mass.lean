module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.ArrayExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank
public import Mathlib.Basic.ENNReal.Operations

/-!
# Working with finite lengths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat
open scoped ENNReal

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

section

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] (L : Len C M)

theorem len_ses (h : IsSES f g) : L Y = L X + L Z := L.len_shortExact h.shortExact

theorem len_rows {ι : Type} [Fintype ι] (r : Rows ι X Y) :
    L X = Fintype.card ι • L Y := by
  let := Abelian.hasFiniteBiproducts (C := C)
  rw [L.len_iso (r.iso (Rows.standard ι Y)), L.len_biproduct, Finset.sum_const,
    Finset.card_univ]

end

/-- Wrapper for using rank and entropy length uniformly. Allows caching the
real coercion, just so the rank specialization is definitional. -/
structure Mass (C : Type*) [Category* C] [Abelian C] where
  ext : Len C ℝ≥0∞
  val : C → ℝ
  real_eq (X : C) : val X = (ext X).toReal

namespace Mass

instance : CoeFun (Mass C) (fun _ => C → ℝ) := ⟨val⟩

/-- Use the given extended length. -/
def of (e : Len C ℝ≥0∞) : Mass C := ⟨e, _, fun _ => rfl⟩

variable (m : Mass C)

def size (S : Subobject X) : ℝ := m S

/-- Length is finite. -/
def Finite (X : C) : Prop := m.ext X ≠ ∞

theorem nonneg (X : C) : 0 ≤ m X := by rw [m.real_eq]; exact ENNReal.toReal_nonneg

theorem iso (i : X ≅ Y) : m X = m Y := by rw [m.real_eq, m.real_eq, m.ext.len_iso i]

theorem rows {ι : Type} [Fintype ι] (r : Rows ι X Y) :
    m X = Fintype.card ι * m Y := by
  rw [m.real_eq, m.real_eq, len_rows _ r]
  simp

@[simp] theorem tray (a : Tray C) (V : C) : m (a.obj V) = a.n * m V :=
  m.rows (a.rows V)

theorem size_cut {ι : Type} [Fintype ι] (r : Rows ι X Y) (S : Subobject Y) :
    m.size (r.cut S) = Fintype.card ι * m.size S :=
  m.rows (r.sub S)

theorem size_nonneg (S : Subobject X) : 0 ≤ m.size S := m.nonneg _

theorem size_eq (S : Subobject X) : m.size S = (m.ext.size S).toReal := m.real_eq _

@[simp] theorem size_top : m.size (⊤ : Subobject X) = m X := by
  rw [m.size_eq, m.ext.size_top, m.real_eq]

@[simp] theorem size_bot : m.size (⊥ : Subobject X) = 0 := by simp [m.size_eq]

namespace Finite

variable {m}

theorem ne_top (hx : m.Finite X) : m.ext X ≠ ∞ := hx

theorem ofReal (hx : m.Finite X) : ENNReal.ofReal (m X) = m.ext X := by
  rw [m.real_eq]; exact ENNReal.ofReal_toReal hx

theorem down (hx : m.Finite X) (h : m.ext Y ≤ m.ext X) : m.Finite Y :=
  ne_top_of_le_ne_top hx h

theorem mono (hy : m.Finite Y) (f : X ⟶ Y) [Mono f] : m.Finite X :=
  hy.down (m.ext.len_le_of_mono f)

theorem epi (hx : m.Finite X) (f : X ⟶ Y) [Epi f] : m.Finite Y :=
  hx.down (m.ext.len_le_of_epi f)

theorem sub (hx : m.Finite X) (S : Subobject X) : m.Finite S := hx.mono S.arrow

theorem quot (hx : m.Finite X) (S : Subobject X) : m.Finite S.quot := hx.epi S.proj

theorem rows {ι : Type} [Fintype ι] (hy : m.Finite Y) (r : Rows ι X Y) : m.Finite X := by
  rw [Finite, len_rows _ r]
  rw [nsmul_eq_mul]
  exact ENNReal.mul_ne_top (by simp) hy

theorem tray (hx : m.Finite X) (c : Tray C) : m.Finite (c.obj X) := hx.rows (c.rows _)

theorem biprod (hx : m.Finite X) (hy : m.Finite Y) : m.Finite (X ⊞ Y) := by
  rw [Finite, Len.len_biprod]
  exact ENNReal.add_ne_top.mpr ⟨hx,hy⟩

theorem val_le (hy : m.Finite Y) (h : m.ext X ≤ m.ext Y) : m X ≤ m Y := by
  rw [m.real_eq, m.real_eq]; exact ENNReal.toReal_mono hy h

theorem le_mono (hy : m.Finite Y) (f : X ⟶ Y) [Mono f] : m X ≤ m Y :=
  hy.val_le (m.ext.len_le_of_mono f)

theorem le_epi (hx : m.Finite X) (f : X ⟶ Y) [Epi f] : m Y ≤ m X :=
  hx.val_le (m.ext.len_le_of_epi f)

theorem size_le (hx : m.Finite X) (S : Subobject X) : m.size S ≤ m X :=
  hx.le_mono S.arrow

theorem size_mono (hx : m.Finite X) : Monotone (m.size (X := X)) :=
  fun _ _ h => (hx.sub _).val_le (m.ext.size_mono h)

theorem val_eq_add (hy : m.Finite Y) (h : m.ext Y = m.ext X + m.ext Z) : m Y = m X + m Z := by
  have hxz := ENNReal.add_ne_top.mp (h ▸ hy.ne_top)
  rw [m.real_eq, m.real_eq, m.real_eq, h, ENNReal.toReal_add hxz.1 hxz.2]

theorem val_ses (hy : m.Finite Y) (h : IsSES f g) : m Y = m X + m Z :=
  hy.val_eq_add (len_ses _ h)

theorem val_sub (hx : m.Finite X) (S : Subobject X) :
    m X = m.size S + m S.quot :=
  hx.val_ses (ses_arrow S)

theorem val_biprod (hx : m.Finite X) (hy : m.Finite Y) :
    m (X ⊞ Y) = m X + m Y :=
  (hx.biprod hy).val_eq_add (m.ext.len_biprod ..)

theorem size_inf_push (hx : m.Finite X) (f : X ⟶ Y) (S : Subobject X) :
    m.size (S ⊓ kernelSubobject f) + m.size (S.push f) = m.size S :=
  ((hx.sub S).val_eq_add (m.ext.size_inf_add_size_push f S).symm).symm

theorem size_add_eq (hx : m.Finite X) (S T : Subobject X) :
    m.size S + m.size T = (m.ext.size S + m.ext.size T).toReal := by
  rw [m.size_eq, m.size_eq]
  exact (ENNReal.toReal_add (hx.sub S) (hx.sub T)).symm

theorem size_modular (hx : m.Finite X) (S T : Subobject X) :
    m.size (S ⊓ T) + m.size (S ⊔ T) = m.size S + m.size T := by
  rw [hx.size_add_eq, hx.size_add_eq S T, m.ext.size_inf_add_size_sup]

theorem val_le_add (hx : m.Finite X) (hz : m.Finite Z)
    (h : m.ext Y ≤ m.ext X + m.ext Z) : m Y ≤ m X + m Z := by
  rw [m.real_eq, m.real_eq, m.real_eq, ← ENNReal.toReal_add hx hz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx,hz⟩) h

theorem size_sup_le (hx : m.Finite X) (S T : Subobject X) :
    m.size (S ⊔ T) ≤ m.size S + m.size T :=
  (hx.sub S).val_le_add (hx.sub T) (m.ext.size_sup_le S T)

end Finite

theorem size_push_mono (f : X ⟶ Y) [Mono f] (S : Subobject X) :
    m.size (S.push f) = m.size S := by rw [m.size_eq, m.ext.size_push_of_mono, m.size_eq]

/-- Lift a real-valued length. -/
def total (r : Len C ℝ) : Mass C where
  val := r
  ext := {
    toFun := fun X => ENNReal.ofReal (r X)
    zero' := by intro _ h; rw [r.len_of_isZero h, ENNReal.ofReal_zero]
    nonneg' := by simp
    iso' := by intros X Y i; rw [r.len_iso i]
    exact' := by
      intro _ h
      rw [r.len_shortExact h, ENNReal.ofReal_add (r.len_nonneg _) (r.len_nonneg _)]
  }
  real_eq X := (ENNReal.toReal_ofReal (r.len_nonneg X)).symm

theorem total_ext (r : Len C ℝ) (X : C) : (total r).ext X = ENNReal.ofReal (r X) := rfl

theorem total_finite (r : Len C ℝ) (X : C) : (total r).Finite X :=
  ENNReal.ofReal_ne_top

end Mass

/-- Telescoping trick for the grade filtration. -/
theorem steps (n : ℕ) (d : ℕ → ℝ) :
    d 0 - d n = ∑ i : Fin n, (d i.val - d (i.val+1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => d i - d (i+1)), Finset.sum_range_sub']

namespace Mass

variable {m : Mass C}

theorem Finite.sum_size_part {ι : Type} [Fintype ι] (hx : m.Finite X)
    (r : Rows ι X Y) (S : Subobject X) :
    ∑ i, m.size (r.part i S) = m.size S := by
  let d (k) := m.size (S ⊓ r.vanish k)
  have e : m.size S = d 0 - d (Fintype.card ι) := by simp [d]
  rw [e, steps]
  refine Finset.sum_congr rfl (fun i _ => (eq_sub_iff_add_eq').mpr ?_)
  exact ((hx.sub _).val_ses (r.ses_part S i)).symm

end Mass

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
