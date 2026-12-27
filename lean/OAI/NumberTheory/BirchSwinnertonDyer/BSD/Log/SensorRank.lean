module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Sensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LenRank


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped ENNReal

namespace BSD.Log
namespace SensorSystem

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
    {R : Type*} [Ring R]
    {X Y Z : Raw R}
    (F : SensorSystem R C)

lemma size_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.size (f ≫ g) ≤ F.size f := by
  unfold size
  refine iSup_mono fun d => ?_
  rw [Functor.map_comp]
  exact (F.len d).rk_comp_le_left ..

lemma size_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) :
    F.size (f ≫ g) ≤ F.size g := by
  unfold size
  refine iSup_mono fun d => ?_
  rw [Functor.map_comp]
  exact (F.len d).rk_comp_le_right ..

lemma size_add_le (f g : X ⟶ Y) :
    F.size (f+g) ≤ F.size f + F.size g := by
  unfold size
  refine iSup_le fun d => ?_
  rw [Functor.map_add]
  exact ((F.len d).rk_add_le ..).trans (add_le_add
    (le_iSup (fun d => (F.len d).rk ((F.eval d).map f)) d)
    (le_iSup (fun d => (F.len d).rk ((F.eval d).map g)) d))

lemma size_sum_le {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    F.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (F.size_add_le ..).trans (add_le_add le_rfl ih)

lemma size_le_source (f : X ⟶ Y) : F.size f ≤ F.size (𝟙 X) := by
  simpa only [Category.id_comp] using F.size_comp_le_left (𝟙 X) f

lemma size_le_target (f : X ⟶ Y) : F.size f ≤ F.size (𝟙 Y) := by
  simpa only [Category.comp_id] using F.size_comp_le_right f (𝟙 Y)

variable {F}

namespace Regular

variable (h : F.Regular)
include h

lemma size_le_card (f : X ⟶ Y) : F.size f ≤ Fintype.card X.shape := by
  let T := Raw.taut X
  refine (F.size_le_source f).trans ?_
  have he : ∑ i, T.proj i ≫ T.incl i = 𝟙 X := T.total
  rw [← he]
  refine (F.size_sum_le ..).trans ?_
  refine le_trans (b := ∑ _ : X.shape, (1 : ℝ≥0∞)) ?_ (by simp)
  exact Finset.sum_le_sum fun i _ =>
    ((F.size_comp_le_left ..).trans (F.size_le_target _)).trans h.normalized.le

lemma size_ne_top (f : X ⟶ Y) : F.size f ≠ ∞ :=
  ((h.size_le_card f).trans_lt (by simp)).ne

lemma size_eq_zero {f : X ⟶ Y} (e : F.size f = 0) : f = 0 := by
  apply (Raw.taut X).entry_ext (Raw.taut Y)
  intro i j
  rw [zero_comp, comp_zero]
  refine h.detects (nonpos_iff_eq_zero.mp ?_)
  exact ((F.size_comp_le_right ..).trans (F.size_comp_le_left ..)).trans e.le

end Regular

section Matrix

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

section dec
variable [DecidableEq m] [DecidableEq n] [DecidableEq k]

private def arrow (x : Matrix m n R) :
    standard R (Shape.of n) ⟶ standard R (Shape.of m) :=
  Raw.hom x (Matrix.mul_one _) (Matrix.one_mul _)

private lemma matrix_arrow (x : Matrix m n R) : (arrow x).matrix = x := rfl

private lemma arrow_add (x y : Matrix m n R) :
    arrow (x + y) = arrow x + arrow y :=
  Proj.Hom.ext_matrix (by simp only [Proj.Hom.matrix_add, matrix_arrow])

private lemma arrow_mul (x : Matrix m n R) (y : Matrix n k R) :
    arrow (x*y) = arrow y ≫ arrow x :=
  Proj.Hom.ext_matrix (by simp only [Proj.Hom.matrix_comp, matrix_arrow])

end dec

variable (F)

private def value (x : Matrix m n R) : ℝ :=
  letI := Classical.decEq m
  letI := Classical.decEq n
  (F.size (arrow x)).toReal

private lemma value_eq [dm : DecidableEq m] [dn : DecidableEq n] (x : Matrix m n R) :
    F.value x = (F.size (arrow x)).toReal := by
  rw [Subsingleton.elim dm (Classical.decEq m), Subsingleton.elim dn (Classical.decEq n)]
  rfl

end Matrix


/-- The rank furnished by the sensors. -/
def Regular.rank (h : F.Regular) : Rank R where
  mat := F.value
  nonneg _ := ENNReal.toReal_nonneg
  eq_zero_iff {m n} _ _ x := by
    classical
    rw [F.value_eq, ENNReal.toReal_eq_zero_iff, or_iff_left (h.size_ne_top _)]
    constructor
    · intro hx
      rw [← matrix_arrow x, h.size_eq_zero hx, Proj.Hom.matrix_zero]
    · rintro rfl
      rw [show arrow (0 : Matrix m n R) = 0 from Proj.Hom.ext_matrix rfl, F.size_zero]
  add_le x y := by
    classical
    rw [F.value_eq, F.value_eq, F.value_eq, arrow_add]
    rw [← ENNReal.toReal_add (h.size_ne_top _) (h.size_ne_top _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h.size_ne_top _, h.size_ne_top _⟩)
      (F.size_add_le ..)
  mul_le_left x y := by
    classical
    rw [F.value_eq, F.value_eq, arrow_mul]
    exact ENNReal.toReal_mono (h.size_ne_top _) (F.size_comp_le_right ..)
  mul_le_right x y := by
    classical
    rw [F.value_eq, F.value_eq, arrow_mul]
    exact ENNReal.toReal_mono (h.size_ne_top _) (F.size_comp_le_left ..)
  normalized := by
    rw [F.value_eq]
    have : arrow (1 : Matrix Unit Unit R) = 𝟙 _ := Proj.Hom.ext_matrix rfl
    rw [this]
    change (F.size (𝟙 (standard R 1))).toReal = _
    rw [h.normalized, ENNReal.toReal_one]

private lemma Regular.size_mat (h : F.Regular) {m n : Shape}
    (f : standard R n ⟶ standard R m) :
    F.size f = ENNReal.ofReal (h.rank.mat f.matrix) := by
  change _ = ENNReal.ofReal (F.value f.matrix)
  rw [F.value_eq, ENNReal.ofReal_toReal (h.size_ne_top _)]
  have e : arrow f.matrix = f := Proj.Hom.ext_matrix rfl
  rw [e]

lemma Regular.measures (h : F.Regular) : F.Measures h.rank := by
  intro X Y f
  let a := Presentation.taut X
  let b := Presentation.taut Y
  rw [← h.rank.mat_encode a b]
  let g := a.p ≫ f ≫ b.i
  change F.size f = ENNReal.ofReal (h.rank.mat g.matrix)
  rw [← h.size_mat g]
  apply le_antisymm
  · have e : a.i ≫ g ≫ b.p = f := by simp [g]
    conv_lhs => rw [← e]
    exact (F.size_comp_le_right ..).trans (F.size_comp_le_left ..)
  · exact (F.size_comp_le_right ..).trans (F.size_comp_le_left ..)

end SensorSystem

section Action
attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C]
    {Wall : C}
    {X Y : Raw R} (l : Len C ℝ≥0∞) {ρ : R →+* End Wall}

namespace Raw.Frame

lemma rk_map (a a' : Frame ρ X) (b b' : Frame ρ Y) (f : X ⟶ Y) :
    l.rk (a.map b f) = l.rk (a'.map b' f) := by
  let e := Iso.refl Wall
  have hc (Z : Raw R) : Compatible ρ ρ Z e.hom := by
    intro i j
    simp [e]
  let i := a.transportIso a' e (hc X)
  let j := b.transportIso b' e (hc Y)
  have h : a.map b f ≫ j.hom = i.hom ≫ a'.map b' f :=
    transport_natural a b a' b' e.hom (hc X) (hc Y) f (by simp [e])
  rw [← l.rk_comp_mono _ j.hom, h, l.rk_epi_comp]

lemma rk_scalar (a : Frame ρ (unit R)) (x : R) :
    l.rk (a.map a (scalar R x)) = l.rk (ρ x) := by
  rw [← l.rk_comp_mono _ a.unitIso.hom, a.unitIso_scalar, l.rk_epi_comp]

end Raw.Frame

namespace SensorSystem

variable (ρ)

/-- Singleton system for an action. -/
@[expose] def action : SensorSystem R (fun _ : Unit => C) where
  len _ := l
  eval _ := Raw.realize ρ

lemma size_action (f : X ⟶ Y) :
    (action l ρ).size f = l.rk ((Raw.realize ρ).map f) := by
  simp [size, action]

lemma size_action_scalar (x : R) :
    (action l ρ).size (Raw.scalar R x) = l.rk (ρ x) := by
  rw [size_action]
  exact (Raw.frame ρ (Raw.unit R)).rk_scalar l _

lemma regular_action (hn : l Wall = 1)
    (hd : ∀ x, l.rk (ρ x) = 0 → x = 0) :
    (action l ρ).Regular where
  detects := by
    intro f h
    obtain ⟨x,rfl⟩ := (Raw.scalar R).surjective f
    rw [size_action_scalar] at h
    rw [hd x h, map_zero]
  normalized := by
    have e : Raw.scalar R 1 = 𝟙 (standard R 1) := map_one _
    rw [← e, size_action_scalar, map_one]
    exact (l.rk_id _).trans hn

variable {l ρ}
lemma Measures.action_frame {r : Rank R} (h : (action l ρ).Measures r)
    (a : Raw.Frame ρ X) (b : Raw.Frame ρ Y) (f : X ⟶ Y) :
    l.rk (a.map b f) = ENNReal.ofReal (r.raw f) :=
  (Raw.Frame.rk_map l a (Raw.frame ρ _) b (Raw.frame ρ _) f).trans
    ((size_action ..).symm.trans (h f))

lemma Measures.action_scalar {r : Rank R} (h : (action l ρ).Measures r) (x : R) :
    l.rk (ρ x) = ENNReal.ofReal (r.scalar x) :=
  (size_action_scalar ..).symm.trans (h (Raw.scalar R x))

end SensorSystem

end Action

namespace Rank

open SensorSystem

variable {C : Type*} [Category* C] [Abelian C]
  (l : Len C ℝ≥0∞) (X : C) (hn : l X = 1) (hd : ∀ f : End X, l.rk f = 0 → f = 0)

include hn hd

/-- Rank on an endomorphism ring via normalized length detecting endomorphisms. -/
@[expose] def ofEnd : Rank (End X) :=
  (regular_action l (RingHom.id (End X)) hn hd).rank

lemma ofEnd_measures :
    (action l (RingHom.id (End X))).Measures (ofEnd l X hn hd) :=
  (regular_action l (RingHom.id (End X)) hn hd).measures

lemma ofEnd_raw_frame {A B : Raw (End X)}
    (p : Raw.Frame (RingHom.id _) A) (q : Raw.Frame (RingHom.id _) B) (f : A ⟶ B) :
    l.rk (p.map q f) = ENNReal.ofReal ((ofEnd l X hn hd).raw f) :=
  (ofEnd_measures l X hn hd).action_frame p q f

lemma ofEnd_scalar (x : End X) :
    l.rk x = ENNReal.ofReal ((ofEnd l X hn hd).scalar x) :=
  (ofEnd_measures l X hn hd).action_scalar x

end Rank

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
