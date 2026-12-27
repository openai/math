module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Fresh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Bank

/-!
# Cohomology lengths on rank-exact actions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ENNReal

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C}
variable {A : Act σ X} {B : Act σ Y} {D : Act σ Z}
variable {s : Set I} {b : Block I}
variable {S : Series σ} {t : Stats C}

namespace Series

variable [Uncountable I] [S.Bond C]

section

variable (S t)
variable {m : Mass C}

theorem f_iso (h : A.Valid ∅) {i : X ≅ Y} (hi : A.Eqv B ∅ i.hom) (j) :
    S.f m A j = S.f m B j :=
  m.iso (S.coh_iso h hi j).some

theorem f_rows {ι : Type} [Fintype ι] {r : Rows ι X Y}
    (a : A.Valid ∅) (b : B.Valid ∅) (h : r.Aligns A B ∅) (j) :
    S.f m A j = Fintype.card ι * S.f m B j :=
  (m.iso (S.coh_rows a b h j).some).trans (m.rows (std _ _))

theorem f_array (h : A.Valid ∅) (a : Tray C) (j) :
    S.f m (A.array a) j = a.n * S.f m A j :=
  S.f_rows (h.array a) h (A.align_array a ∅) j

theorem f_piece (h : A.Valid b.s) (j) :
    S.f m A j = m (S.piece b A j) :=
  m.iso (S.coh_piece h j).some

theorem f_H (h : A.Valid b.s) (j) :
    S.f m A j = m ((S.H b j).obj h.obj) :=
  m.iso (S.cohIso h j)

theorem f_below (h : A.Valid ∅) {j} (hj : ∀ b, j < S.lo b) : S.f m A j = 0 := by
  rw [f_real, S.fExt_below m h hj, ENNReal.toReal_zero]

theorem f_le (h : A.Valid b.s) (hx : m.Finite X) (j) :
    S.f m A j ≤ S.n b j * m X := by
  rw [← S.mass_term]
  apply (hx.rows (S.row b _ j)).val_le
  rw [S.len_term]
  exact S.fExt_le m h j

variable (m)

theorem f_bound (j : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {X : C} {A : Act σ X}, A.Valid ∅ → m.Finite X →
      S.f m A j ≤ K * m X := by
  obtain ⟨n,g⟩ : ∃ n, ∃ᶠ b in fresh I, S.n b j = n :=
    frequently_countable (Eventually.of_forall (fun b ↦ ⟨_,rfl⟩)).frequently
  refine ⟨n, by positivity, fun v hx => ?_⟩
  obtain ⟨b,rfl,h⟩ := (g.and_eventually v.often).exists
  exact S.f_le h hx _

omit [Uncountable I] [S.Bond C] in
variable {S m} in
theorem Exact.f_zero (ex : S.Exact m A) (j) :
    S.f m A j = 0 := by
  rw [f_real, ex.van, ENNReal.toReal_zero]

theorem f_zero (v : A.Valid ∅) (h : m.ext X = 0) (j) : S.f m A j = 0 :=
  (S.exact_of_zero m v h).f_zero _

theorem f_pull {g : X ⟶ Y} [Epi g] {U} (v : A.Valid ∅)
    (hg : A.Eqv B ∅ g) (hu : B.Inv ∅ U) (j) :
    S.f m (A.quot (U.pull g)) j = S.f m (B.quot U) j := by
  obtain ⟨_,e⟩ := hg.iso_pull hu
  exact S.f_iso (v.quot (hu.pull hg)) e j

structure LesFee (A : Act σ X) (B : Act σ Y) (D : Act σ Z) : Prop where
  left (j) : S.f t.e A j ≤ S.f t.e D (j-1) + S.f t.e B j
  mid (j) : S.f t.e B j ≤ S.f t.e A j + S.f t.e D j
  right (j) : S.f t.e D j ≤ S.f t.e B j + S.f t.e A (j+1)

end

namespace Exact

omit [Uncountable I] [S.Bond C] in
theorem finite (ex : S.Exact t.r A) (j) : t.e.Finite (S.coh A j) :=
  t.small (ex.f_zero j)

theorem f_plus (ex : S.Exact t.r A) (ey : S.Exact t.r B) (j) :
    S.f t.e (A.plus B) j = S.f t.e A j + S.f t.e B j :=
  ((ex.plus ey).finite j).val_eq_add (S.fExt_plus t.e ex.valid ey.valid j)

theorem les (ey : S.Exact t.r B) (h : A.Short B D) : S.LesFee t A B D := by
  obtain ⟨ex,ez⟩ := ey.ends h
  have l := S.les t.e h ey.valid
  exact ⟨fun j => (ez.finite _).val_le_add (ey.finite _) (l.left j),
    fun j => (ex.finite _).val_le_add (ez.finite _) (l.mid j),
    fun j => (ey.finite _).val_le_add (ex.finite _) (l.right j)⟩

variable {U V : Subobject X}

theorem cut (ex : S.Exact t.r A) (u : A.Inv ∅ U) :
    S.LesFee t (A.sub U) A (A.quot U) := ex.les u.short

theorem grade_quot (ex : S.Exact t.r A) (u : A.Inv ∅ U) (v : A.Inv ∅ V) (h : U ≤ V) :
    S.LesFee t (A.grade U V) (A.quot U) (A.quot V) :=
  (ex.quot u).les (u.short_quot v h)

end Exact

end Series

lemma Stats.r_quot_add (t : Stats C) (U V : Subobject X) :
    t.r (U ⊓ V).quot + t.r (U ⊔ V).quot = t.r U.quot + t.r V.quot := by
  simp only [t.r_quot]
  linarith [(t.fin X).size_modular U V]

lemma Stats.r_quot_anti (t : Stats C) {U V : Subobject X} (h : U ≤ V) :
    t.r V.quot ≤ t.r U.quot := by
  simp only [t.r_quot]
  gcongr
  exact (t.fin X).size_mono h

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
