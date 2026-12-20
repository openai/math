module

public import OAI.NumberTheory.BSD.Prob.Degree.Neutral
public import OAI.NumberTheory.BSD.C11.Script.QColumn

/-!
# Neutral quaternion degree

The semistable-of-slope-zero condition, including zero length. Mirrors the
scalar degree API, including reduction to scalar degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

variable {ι κ : Type} [Fintype ι] [Fintype κ]
open scoped Quaternion

namespace QDegree

variable {L : Type*} [RankLat L] (D : QDegree ι L)

/-- A neutral degree is semistable of slope zero: nonpositive degrees,
and whole degree zero. -/
structure Neutral : Prop where
  top : D.d ⊤ = 0
  nonpos (x) : D.d x ≤ 0

lemma neutral_iff : D.Neutral ↔ D.d ⊤ = 0 ∧ ∀ x, D.reg x → D.d x ≤ 0 := by
  refine ⟨fun h => ⟨h.top, fun x _ => h.nonpos x⟩, fun h => ⟨h.1, fun x => ?_⟩⟩
  by_cases hx : D.reg x
  · exact h.2 x hx
  · exact (D.d_eq_zero hx).le

variable {D}

@[simp] lemma neutral_zero : (0 : QDegree ι L).Neutral := ⟨rfl, fun _ => le_refl _⟩

lemma Neutral.extd_nonpos (h : D.Neutral) (x : L) : D.extd x ≤ 0 := by
  by_cases hx : D.reg x
  · rw [D.extd_eq hx]; exact WithBot.coe_le_coe.mpr (h.nonpos x)
  · rw [D.extd_not hx]; exact bot_le

lemma Neutral.zero_inf (h : D.Neutral) {x y : L} (hx : D.reg x) (hy : D.reg y)
    (hx0 : D.d x = 0) (hy0 : D.d y = 0) : D.d (x ⊓ y) = 0 := by
  have h0 := D.supermod hx hy
  rw [hx0, hy0, add_zero] at h0
  exact le_antisymm (h.nonpos _) (h0.trans (add_le_of_nonpos_right (h.nonpos _)))

lemma Neutral.zero_sup (h : D.Neutral) {x y : L} (hx : D.reg x) (hy : D.reg y)
    (hx0 : D.d x = 0) (hy0 : D.d y = 0) : D.d (x ⊔ y) = 0 := by
  have h0 := D.supermod hx hy
  rw [hx0, hy0, add_zero] at h0
  exact le_antisymm (h.nonpos _) (h0.trans (add_le_of_nonpos_left (h.nonpos _)))

lemma Neutral.restrict (h : D.Neutral) {L' : Type*} [RankLat L'] {f : L' → L}
    {rb rt fi fs} (hb : D.d (f ⊥) = 0) (ht : D.d (f ⊤) = 0) :
    (D.restrict f rb rt fi fs).Neutral := by
  rw [neutral_iff]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [D.d_restrict rt, hb, ht, sub_zero]
  · change D.reg (f x) at hx
    rw [D.d_restrict hx, hb, sub_zero]
    exact h.nonpos _

lemma Neutral.interval (h : D.Neutral) {a b : L} [Fact (a ≤ b)] {ha : D.reg a} {hb : D.reg b}
    (ha0 : D.d a = 0) (hb0 : D.d b = 0) :
    (D.interval ha hb).Neutral := h.restrict ha0 hb0

lemma Neutral.pullIso (h : D.Neutral) {L' : Type*} [RankLat L'] (e : L' ≃o L) :
    (D.pullIso e).Neutral :=
  ⟨by rw [d_pullIso, map_top, h.top], fun _ => h.nonpos _⟩

lemma Neutral.map (h : D.Neutral) {f : QHerm ι →ₗ[ℝ] QHerm κ}
    (hf : Monotone f) : (D.map f hf).Neutral :=
  ⟨by rw [d_map, h.top, map_zero], fun x => (hf (h.nonpos x)).trans_eq (map_zero f)⟩

lemma Neutral.scalar (h : D.Neutral) {X : QHerm ι} (hX : 0 ≤ X) : (D.scalar X hX).Neutral :=
  ⟨by rw [d_scalar, h.top, inner_zero_left],
    fun x => (QHerm.inner_le_left (h.nonpos x) hX).trans_eq (inner_zero_left _)⟩

lemma Neutral.probe (h : D.Neutral) (z : QCol ι) : (D.probe z).Neutral :=
  h.scalar _

variable (D)

lemma neutral_iff_probe : D.Neutral ↔ ∀ z, (D.probe z).Neutral := by
  refine ⟨fun h => h.probe, fun h => ⟨?_, ?_⟩⟩
  · exact QHerm.ext_eval fun z => by simpa using (h z).top
  · exact fun x z => by simpa using (h z).nonpos x

lemma neutral_iff_scalar : D.Neutral ↔ ∀ X (hX : 0 ≤ X), (D.scalar X hX).Neutral :=
  ⟨fun h _ => h.scalar, fun h => D.neutral_iff_probe.mpr fun _ => h _ _⟩

lemma Neutral.rebase {D : QDegree ι L} (h : D.Neutral) (M : Matrix ι κ ℍ) :
    (D.rebase M).Neutral :=
  h.map _

end QDegree

/-! ## Columns -/

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {G : Stage} [G.Full] {X : G.Obj}

namespace ColumnChart

variable {D : ColumnChart X}

def Neutral (D : ColumnChart X) : Prop := ∀ s, (D.d s).Neutral

lemma Neutral.base (h : D.Neutral) : D.base.Neutral := h _

lemma Neutral.copies (h : D.Neutral) (j : Type) [Finite j] :
    (D.copies j).Neutral := h _

end ColumnChart

namespace QColumn

variable {D : QColumn ι X}

def Neutral (D : QColumn ι X) : Prop := ∀ s, (D.d s).Neutral

lemma Neutral.base (h : D.Neutral) : D.base.Neutral := h _

lemma Neutral.copies (h : D.Neutral) (j : Type) [Finite j] :
    (D.copies j).Neutral := h _

lemma Neutral.scalar (h : D.Neutral) {A : QHerm ι} (hA : 0 ≤ A) :
    (D.scalar A hA).Neutral :=
  fun s => (h s).scalar hA

lemma Neutral.probe (h : D.Neutral) (z : QCol ι) :
    (D.probe z).Neutral :=
  fun s => (h s).probe z

lemma Neutral.rebase (h : D.Neutral) (M : Matrix ι κ ℍ) :
    (D.rebase M).Neutral :=
  fun s => (h s).rebase M

lemma neutral_iff_probe (D : QColumn ι X) : D.Neutral ↔ ∀ z, (D.probe z).Neutral :=
  ⟨fun h => h.probe, fun h s => (D.d s).neutral_iff_probe.mpr fun z => h z s⟩

lemma neutral_iff_scalar (D : QColumn ι X) :
    D.Neutral ↔ ∀ A hA, (D.scalar A hA).Neutral :=
  ⟨fun h _ => h.scalar, fun h s => (D.d s).neutral_iff_scalar.mpr fun A hA => h A hA s⟩

end QColumn
end OAI.NumberTheory.BSD
