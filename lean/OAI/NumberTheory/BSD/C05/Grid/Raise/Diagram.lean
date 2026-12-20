module

public import OAI.NumberTheory.BSD.C05.Grid.Raise.CallData
public import OAI.NumberTheory.BSD.C05.Grid.Raise.Transport
public import OAI.NumberTheory.BSD.C05.Grid.Raise.LexVal
import OAI.NumberTheory.BSD.Cat.Sq
import OAI.NumberTheory.BSD.Cat.Exact
import OAI.NumberTheory.BSD.C04.Herm.Basic
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Raising diagrams

This file: one raise; raising on both colors with length convergence and
asymptotic exactness at tiny faces; construction of a transversal sequence
of columns for primary axes.

## One raise

Raise a diagram by one pencil (brush): take the kernel of the pencil
boundary between shifts. No left exactness assumption needed; when the
pencil sequence is already left exact, the diagram is unchanged.

The construction on diagrams is left exact. On a test of cutting or
pencil type, left exactness is preserved in passing to the kernel
provided it holds throughout (at the two shifts). Quantitatively, the
left defect on the kernel is bounded by the sum of the left defects,
one for the double shift and two for the single shift.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness.Stage.TestRow

variable {C : Stage} {R S T : TestRow C}

namespace Vert

variable (α : R.Vert S) (β : S.Vert T)

lemma map_ker_le : α.y.map R.g.ker ≤ S.g.ker :=
  Sq.map_ker_le (show Sq R.g S.g α.y α.z from ⟨α.right.symm⟩)

/-- Induced vertical map on kernels of the second horizontal arrow. -/
def kerMap : R.g.ker.sub ⟶ₒ S.g.ker.sub :=
  α.y.subMap _ _ α.map_ker_le

lemma kerMap_injective (h : Function.Injective α.y) :
    Function.Injective α.kerMap :=
  fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))

lemma mem_ker_iff (h : Function.Injective α.z) (y) :
    y ∈ R.g.ker ↔ α.y y ∈ S.g.ker := by
  rw [Obj.Hom.mem_ker, Obj.Hom.mem_ker, ← α.right_apply, ← h.eq_iff (a := R.g y), map_zero]

variable {α β}

lemma Iso.kerMap (h : α.Iso) : Function.Bijective α.kerMap := by
  refine ⟨α.kerMap_injective h.y.1, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨y,rfl⟩ := h.y.2 y
  exact ⟨⟨y,(α.mem_ker_iff h.z.1 y).mpr hy⟩,rfl⟩

lemma LExact.kerMap (h : α.LExact β) : α.kerMap.LExact β.kerMap := by
  refine ⟨α.kerMap_injective h.y.1, Obj.Hom.exact_iff.mpr ?_⟩
  rintro ⟨y, hy⟩
  constructor
  · rintro ⟨x,e⟩
    rw [← e]
    exact Subtype.ext (h.y.exact.apply_eq_zero x.val)
  · intro hy'
    obtain ⟨x,rfl⟩ := h.y.exact.exists_eq (y := y) (congrArg Subtype.val hy')
    exact ⟨⟨x,(α.mem_ker_iff h.z.1 x).mpr hy⟩,rfl⟩

end Vert

lemma Lex.bijective_ker (h : R.Lex) (hle : R.f.range ≤ R.g.ker) : Function.Bijective
    (R.f.restrict R.g.ker hle) := by
  constructor
  · intro x y e
    exact h.1 (congrArg Subtype.val e)
  · rintro ⟨y, hy⟩
    obtain ⟨x,rfl⟩ := h.exact.exists_eq (Obj.Hom.mem_ker.mp hy)
    exact ⟨x,rfl⟩

end OAI.NumberTheory.ShaFiniteness.Stage.TestRow

namespace OAI.NumberTheory.BSD.C05

open ShaFiniteness Stage

variable {C : Stage} {k : C.Scalars Kalg} {M : MarkAlg}
  {ι : Bool → Type} [∀ b, Finite (ι b)] {ok : DFace ι → Prop}
  (X : Diagram M ι ok C) (s : Brush M ι)

namespace Rep

def selfToShift (a : FLbl M ι) {T : DWidth ι} (h : a.deg = T) : X ⟶ᵣ X.shift T :=
  X.preMap (Shape.id _) (FShape.shift M ok T) rfl a fun _ => ⟨le_rfl, by rw [h]; rfl⟩

abbrev brushPair : Diagram M ι ok C :=
  (X.shift s.P).prod (X.shift s.P)

def brushStart : X ⟶ᵣ X.brushPair s :=
  (X.selfToShift s.a s.deg_a).prod (X.selfToShift s.b s.deg_b)

def brushEnd : X.brushPair s ⟶ᵣ X.shift s.Q :=
  (X.shiftMap s.b (T := s.P) (by rw [s.deg_b, s.add])).comp (fst _ _) -
  (X.shiftMap s.a (T := s.P) (by rw [s.deg_a, s.add])).comp (snd _ _)

lemma brushStart_app (f W) :
    (X.brushStart s).app ⟨f,W⟩ = ((s.test f W).row X).f := rfl

lemma brushEnd_app (f W) :
    (X.brushEnd s).app ⟨f,W⟩ = ((s.test f W).row X).g := rfl

lemma brush_le : (X.brushStart s).range ≤ (X.brushEnd s).ker :=
  fun i => Obj.Hom.range_le_ker.mpr (s.valid i.face i.width X)

/-- Raise the diagram by the brush. -/
@[implicit_reducible] def raise : Diagram M ι ok C :=
  (X.brushEnd s).ker.sub

def raiseIncl : X.raise s ⟶ᵣ X.brushPair s :=
  (X.brushEnd s).ker.incl

lemma raiseIncl_lexact : (X.raiseIncl s).LExact (X.brushEnd s) :=
  fun i => ((X.brushEnd s).app i).lexact_ker

lemma vol_raise (f W) :
    ((X.raise s).cell f W).vol = len ((s.test f W).row X).g.ker :=
  ((s.test f W).row X).g.ker.vol_sub

def raiseUnit : X ⟶ᵣ X.raise s :=
  (X.brushStart s).restrict _ (X.brush_le s)

variable {X}

lemma bijective_raiseUnit {f W} (h : ((s.test f W).row X).Lex) :
    Function.Bijective ((X.raiseUnit s).app ⟨f,W⟩) :=
  h.bijective_ker (X.brush_le s ⟨f,W⟩)

/-- The unit is invertible wherever pencils are already exact. -/
def Pencils.raiseUnitIso (h : X.Pencils) : X ≅ᵣ X.raise s :=
  (X.raiseUnit s).iso fun _ => bijective_raiseUnit s (s.lex _ _ h)

variable {Y Z : Diagram M ι ok C}

namespace Hom

variable (φ : X ⟶ᵣ Y)

def brushPair : X.brushPair s ⟶ᵣ Y.brushPair s :=
  let u := φ.pre (FShape.shift M ok s.P)
  u.prodMap u

lemma brushPair_app (f W) :
    (φ.brushPair s).app ⟨f,W⟩ = ((s.test f W).vertical φ).y := rfl

lemma map_ker_brushEnd_le : (φ.brushPair s).map (X.brushEnd s).ker ≤ (Y.brushEnd s).ker :=
  fun i => ((s.test i.face i.width).vertical φ).map_ker_le

/-- Induced map between raised diagrams. -/
def raise : X.raise s ⟶ᵣ Y.raise s :=
  (φ.brushPair s).subMap _ _ (φ.map_ker_brushEnd_le s)

lemma raise_app (f W) :
    (φ.raise s).app ⟨f,W⟩ = ((s.test f W).vertical φ).kerMap := rfl

variable {φ}

lemma bijective_raise {f} (h : ∀ W, Function.Bijective (φ.app ⟨f,W⟩)) (W) :
    Function.Bijective ((φ.raise s).app ⟨f,W⟩) :=
  ((s.test f W).vertical_iso h h).kerMap

lemma Bijective.raise (h : φ.Bijective) : (φ.raise s).Bijective :=
  fun _ => bijective_raise s (fun _ => h _) _

lemma LExact.raise {ψ : Y ⟶ᵣ Z} (h : φ.LExact ψ) :
    (φ.raise s).LExact (ψ.raise s) :=
  fun i => ((s.test i.face i.width).vertical_lexact h).kerMap

end Hom

def Iso.raise (e : X ≅ᵣ Y) : X.raise s ≅ᵣ Y.raise s :=
  (e.hom.raise s).iso (Hom.Bijective.raise s fun i => (e.app i).bijective)

lemma raise_subsingleton (h : ∀ i, Subsingleton (X.obj i)) (i) :
    Subsingleton ((X.raise s).obj i) := by
  refine ⟨fun a b => (X.raiseIncl_lexact s i).1 ?_⟩
  exact Prod.ext ((h _).elim ..) ((h _).elim ..)

lemma LexFiltered.raise {n : ℕ} {D : Fin n → Diagram M ι ok C} (h : X.LexFiltered D) :
    (X.raise s).LexFiltered (fun j => (D j).raise s) :=
  h.map (·.raise s) (fun h => raise_subsingleton s h) (fun e => ⟨e.raise s⟩)
    (fun h => ⟨_, _, h.raise s⟩)

lemma Rels.brushPair (h : X.Rels k) : (X.brushPair s).Rels k :=
  (h.shift s.P).prod (h.shift s.P)

lemma Rels.raise (h : X.Rels k) : (X.raise s).Rels k :=
  (h.brushPair s).sub _

lemma Pencils.raise (h : X.Pencils) : (X.raise s).Pencils :=
  h.of_iso (h.raiseUnitIso s)

lemma lex_raise (τ : PTest M ι ok)
    (hP : ((τ.shift s.P).row X).Lex) (hQ : ((τ.shift s.Q).row X).Lex) :
    (τ.row (X.raise s)).Lex := by
  rw [← PTest.row_shift] at hP hQ
  exact τ.lex_of_lexact (X.raiseIncl_lexact s) (τ.lex_prod hP hP) hQ

lemma brush_lex_raise (t : Brush M ι) {f}
    (h : ∀ W, ((t.test f W).row X).Lex) (W) :
    ((t.test f W).row (X.raise s)).Lex :=
  lex_raise s _ (by rw [Brush.shift_test]; apply h) (by rw [Brush.shift_test]; apply h)

lemma ldefect_raise_le (h : X.Rels k) (τ : PTest M ι ok) :
    (τ.row (X.raise s)).ldefect ≤
      ((τ.shift s.P).row X).ldefect + ((τ.shift s.P).row X).ldefect +
      ((τ.shift s.Q).row X).ldefect := by
  rw [← PTest.row_shift, ← PTest.row_shift, ← PTest.ldefect_prod]
  exact (τ.vertical_lexact (X.raiseIncl_lexact s)).ldefect_le
    (τ.valid (h.brushPair s)) (τ.valid (h.shift s.Q))

open Filter Topology in
lemma tendsto_ldefect_raise {J : Type*} {l : Filter J} {s : J → Brush M ι}
    {X : J → Diagram M ι ok C} {τ : J → PTest M ι ok}
    (h : ∀ j, (X j).Rels k)
    (hP : Tendsto (fun j => (((τ j).shift (s j).P).row (X j)).ldefect) l (𝓝 0))
    (hQ : Tendsto (fun j => (((τ j).shift (s j).Q).row (X j)).ldefect) l (𝓝 0)) :
    Tendsto (fun j => ((τ j).row ((X j).raise (s j))).ldefect) l (𝓝 0) :=
  squeeze_zero (fun j => ((τ j).valid ((h j).raise _)).ldefect_nonneg)
    (fun j => ldefect_raise_le _ (h j) _) (by simpa using (hP.add hP).add hQ)

end Rep
end OAI.NumberTheory.BSD.C05
end

/-!
## Raising on both colors

For call data with probe columns `Z`, raise on each color with brushes
costing a divergent amount on each direction not killed by `Z`.
Then:

* The left defects on tests based at tiny faces go to zero. Indeed,
  the quantitative bound involves shifts by P or Q=2P in each
  color, so these total shifts meet the call data growth condition.
* Lengths at point faces are unchanged. Lengths at curve faces
  converge to the called length. For this calculation we drop the
  brush on the inactive color, because it would act by an
  isomorphism even if applied after an active raising.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage Filter Topology
open scoped Matrix

namespace OAI.NumberTheory.BSD.C05

variable {M : MarkAlg} {ι κ : Bool → Type} {ok : DFace ι → Prop} {C : Stage} {k : C.Scalars Kalg}

section

variable [∀ c, Finite (ι c)]

lemma PTest.shift_shift (τ : PTest M ι ok) (S T) : (τ.shift S).shift T = τ.shift (S+T) := by
  cases τ <;> simp [shift, add_assoc]

namespace Rep

variable (X : Diagram M ι ok C) (s : Bool → Brush M ι)

/-- Raise on both colors, second then first. -/
@[implicit_reducible] def raiseBoth : Diagram M ι ok C :=
  (X.raise (s true)).raise (s false)

variable {X}

lemma Rels.raiseBoth (h : X.Rels k) : (X.raiseBoth s).Rels k :=
  (h.raise _).raise _

def Pencils.raiseBothIso (h : X.Pencils) : X ≅ᵣ X.raiseBoth s :=
  (h.raiseUnitIso _).trans ((h.raise _).raiseUnitIso _)

lemma LexFiltered.raiseBoth {n : ℕ} {D : Fin n → Diagram M ι ok C} (h : X.LexFiltered D) :
    (X.raiseBoth s).LexFiltered (fun j => (D j).raiseBoth s) :=
  (h.raise _).raise _

lemma vol_raise_of_lex (p : Brush M ι) {f W} (h : ((p.test f W).row X).Lex) :
    ((X.raise p).cell f W).vol = (X.cell f W).vol :=
  (Obj.Hom.vol_eq (bijective_raiseUnit p h)).symm

lemma vol_raiseBoth (b : Bool) {f} (h : ∀ W, (((s (!b)).test f W).row X).Lex) (W) :
    ((X.raiseBoth s).cell f W).vol = ((X.raise (s b)).cell f W).vol := by
  cases b with
  | false =>
    exact (Obj.Hom.vol_eq (Hom.bijective_raise (s false)
      (fun V => bijective_raiseUnit _ (h V)) W)).symm
  | true =>
    exact vol_raise_of_lex (s false) (brush_lex_raise _ _ h W)

end Rep

/-- Either cost, P or Q, for expanding the ldefect bound. -/
@[implicit_reducible] def Brush.cost (s : Brush M ι) : Bool → DWidth ι
  | false => s.P
  | true => s.Q

end

variable [∀ c, Fintype (ι c)] {J : Type*}

structure Brush.Growth (s : J → Bool → Brush M ι) (l : Filter J) (Z : DCols κ ι) : Prop where
  off (j : J) (b : Bool) : (s j (!b)).P b = 0
  growth (b : Bool) (u : ι b → ℝ) :
    Z b *ᵥ u = 0 ∨ Tendsto (fun j => ((s j b).P b).quad u) l atTop

variable {s : J → Bool → Brush M ι} {l : Filter J} {Z : DCols κ ι}

namespace Brush.Growth

variable (hs : Brush.Growth s l Z)
include hs

lemma cost_off (j b d) : (s j (!b)).cost d b = 0 := by
  cases d
  · exact hs.off j b
  · rw [cost, ← Brush.add, Pi.add_apply, hs.off, add_zero]

lemma cost_growth (b d) (u) :
    Z b *ᵥ u = 0 ∨ Tendsto (fun j => ((s j b).cost d b).quad u) l atTop := by
  cases d
  · exact hs.growth b u
  · apply (hs.growth b u).imp_right
    intro h
    simp only [cost, ← Brush.add, Pi.add_apply, Herm.quad_add]
    exact h.atTop_add_atTop h

lemma cost_add_growth (b d e) (u) :
    Z b *ᵥ u = 0 ∨ Tendsto
      (fun j => (((s j false).cost d + (s j true).cost e) b).quad u) l atTop := by
  cases b with
  | false =>
    exact (hs.cost_growth false d u).imp_right fun h => h.congr fun j => by
      rw [Pi.add_apply, show (s j true).cost e false = 0 from hs.cost_off j false e, add_zero]
  | true =>
    exact (hs.cost_growth true e u).imp_right fun h => h.congr fun j => by
      rw [Pi.add_apply, show (s j false).cost d true = 0 from hs.cost_off j true d, zero_add]

end Brush.Growth

namespace Rep.CallData

variable {X : J → Diagram M ι ok C} {r : ℝ} {H : ∀ b, (κ b → ℝ) → ℝ → ℝ}
    (h : CallData k X l r Z H)
include h

lemma point_raiseBoth (j : J) (t : Bool → Brush M ι)
    (f : {f // ok f}) (hf : f.val.Point) (W) :
    (((X j).raiseBoth t).cell f W).vol = f.val.b * r := by
  rw [vol_raiseBoth t true (h.inactive_point j _ f hf),
      vol_raise_of_lex _ (h.inactive_point j _ f hf W), h.point j f hf]

variable (hs : Brush.Growth s l Z)
include hs

lemma curve_raiseBoth (f : {f // ok f}) {b u} (hf : f.val.Direction b u) (W) :
    Tendsto (fun j => (((X j).raiseBoth (s j)).cell f W).vol) l
      (𝓝 (f.val.b * H b (Z b *ᵥ u) ((W b).quad u))) :=
  (h.curve f hf W (fun j => s j b) (hs.growth b u)).congr fun j =>
    Eq.symm <| (vol_raiseBoth _ b
      (h.inactive j _ f hf (by rw [hs.off, Herm.quad_zero])) W).trans (vol_raise ..)

lemma ldefect_cost_add (τ : PTest M ι ok) (hf : τ.base.val.Tiny) (d e) :
    Tendsto (fun j =>
      ((τ.shift ((s j false).cost d + (s j true).cost e)).row (X j)).ldefect) l (𝓝 0) := by
  rcases DFace.tiny_iff.mp hf with hp|hc
  · exact h.ldefect_point τ hp _
  · obtain ⟨b,u,hu⟩ := hc.exists_direction
    exact h.ldefect τ hu _ (hs.cost_add_growth b d e u)

lemma ldefect_raiseBoth (τ : PTest M ι ok) (hf : τ.base.val.Tiny) :
    Tendsto (fun j => (τ.row ((X j).raiseBoth (s j))).ldefect) l (𝓝 0) := by
  have base (d e) : Tendsto (fun j =>
      (((τ.shift ((s j false).cost d)).shift ((s j true).cost e)).row (X j)).ldefect)
      l (𝓝 0) := by
    simp only [PTest.shift_shift]
    exact h.ldefect_cost_add hs τ hf d e
  have inner (d) : Tendsto (fun j =>
      ((τ.shift ((s j false).cost d)).row ((X j).raise (s j true))).ldefect) l (𝓝 0) :=
    tendsto_ldefect_raise h.rels (base d false) (base d true)
  exact tendsto_ldefect_raise (fun j => (h.rels j).raise _) (inner false) (inner true)

lemma convergent_raiseBoth (f : {f // ok f}) (hf : f.val.Tiny) (W) :
    ∃ x, Tendsto (fun j => (((X j).raiseBoth (s j)).cell f W).vol) l (𝓝 x) := by
  rcases DFace.tiny_iff.mp hf with hp|hc
  · exact ⟨_, tendsto_const_nhds.congr fun j => (h.point_raiseBoth j _ f hp W).symm⟩
  · obtain ⟨_,_,hu⟩ := hc.exists_direction
    exact ⟨_, h.curve_raiseBoth hs f hu W⟩

end Rep.CallData
end OAI.NumberTheory.BSD.C05
end

open Filter Polynomial

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Raise

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- One sequence of positive thicknesses and directions that will work at all tangents. -/
public theorem exists_column :
    ∃ c : ℕ → Col ι, ∀ x : ι → ℝ, x ≠ 0 →
      Tendsto (fun n : ℕ => (n + 1 : ℝ) * (∑ i, x i * ↑(c n i))^2) atTop atTop := by
  classical
  let e := Fintype.equivFin ι
  let k (i : ι) : ℕ := e i
  have hk : Function.Injective k := Fin.val_injective.comp e.injective
  obtain ⟨a, ha⟩ : ∃ a, k a = 0 := by
    obtain ⟨a, ha⟩ := e.surjective ⟨0, Fintype.card_pos⟩
    exact ⟨a, congrArg Fin.val ha⟩
  let v (n : ℕ) : ι →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i => (n + 1 : ℤ)^k i
  have hv (n : ℕ) (i : ι) : v n i = (n + 1 : ℤ)^k i :=
    by simp [v]
  refine ⟨fun n => ⟨v n, Col.prim_of_eq_one a (by rw [hv, ha, pow_zero])⟩, ?_⟩
  intro x hx
  let p : ℝ[X] := ∑ i, monomial (k i) (x i)
  have hp : p ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa [p, finsetSum_coeff, coeff_monomial, hk.eq_iff] using
      congrArg (fun q : ℝ[X] => q.coeff (k i)) h
  have hd : 0 < (X * p^2).degree := by
    rw [degree_mul, degree_X, degree_eq_natDegree (pow_ne_zero _ hp)]
    exact zero_lt_one.trans_le (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le _))
  have hz : Tendsto (fun n : ℕ => ‖(n : ℝ) + 1‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ((X * p^2).tendsto_norm_atTop hd hz).congr' ?_
  refine Eventually.of_forall fun n => ?_
  change ‖(X * p^2).eval (n + 1 : ℝ)‖ = (n + 1 : ℝ) * (∑ i, x i * ↑(v n i))^2
  rw [eval_mul, eval_X, eval_pow, Real.norm_of_nonneg (by positivity)]
  simp [p, eval_finsetSum, hv]

end OAI.NumberTheory.BSD.C05.Raise

namespace OAI.NumberTheory.BSD.C05

/-- Families of brushes moving outwards on every direction of one color.
No padding here: lift along the primary axes for use at padded levels. -/
public theorem Brush.exists_diverging (M : MarkAlg) (ι : Bool → Type)
    [∀ b, Finite (ι b)] (b : Bool) [Nonempty (ι b)] :
    ∃ s : ℕ → Brush M ι, (∀ n c, c ≠ b → (s n).P c = 0) ∧
      ∀ x : ι b → ℝ, x ≠ 0 → Tendsto (fun n => ((s n).P b).quad x) atTop atTop := by
  let := Fintype.ofFinite (ι b)
  obtain ⟨c,hc⟩ := Raise.exists_column (ι := ι b)
  let w (n : ℕ) (j : ℤ) : DWall ι := ⟨b, (c n).wall j⟩
  let T (n : ℕ) := (n+1 : ℝ)
  have hT (n : ℕ) : 0 < T n := by unfold T; positivity
  let P n := T n • (w n 0).cost
  let s (n : ℕ) : Brush M ι := {
    a := .wall (w n 0) (T n)
    b := .wall (w n 1) (T n)
    pencil := .wall (.mk (by simp)) (hT n) (hT n)
    P := P n
    Q := P n + P n
    deg_a := FLbl.deg_wall _ (hT n).le
    deg_b := FLbl.deg_wall _ (hT n).le
    add := rfl
  }
  refine ⟨s, fun n d h => ?_, fun x hx => (hc x hx).congr fun n => ?_⟩
  · change T n • (w n 0).cost d = 0
    rw [DWall.cost_ne (w n 0) h, smul_zero]
  · change _ = (T n • (w n 0).cost b).quad x
    simp only [w, DWall.cost_mk, DWidth.single_same, Wall.sq_wall]
    rw [Herm.quad_smul, Col.sq_eq, Herm.quad_outer, star_trivial, star_trivial, dotProduct_comm, sq]
    rfl

end OAI.NumberTheory.BSD.C05
