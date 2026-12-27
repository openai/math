module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Nest.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Defect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Convex
import Mathlib.Tactic.Linarith

/-!
# Entropy state spaces and their grades
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory

open _root_.Filter Filter Topology Set

namespace Nest

variable {σ : Scale} (W : Nest σ) {A B C : Label σ}

/-- The entropy space at a label. The order is **emitter order**:
the larger emits into the smaller. Predicate order will be its reverse. -/
def Bath (A : Label σ) : Type := closure {x : W.pt A | W.Emitter x}

namespace Bath
variable {W}

def val (x : W.Bath A) : W.pt A := x.1

theorem closed_mem (x : W.Bath A) : x.val ∈ closure {x : W.pt A | W.Emitter x} :=
  x.2

def ofEmitter {x : W.pt A} (h : W.Emitter x) : W.Bath A :=
  ⟨x, subset_closure h⟩

@[simp] theorem val_ofEmitter {x : W.pt A} (h : W.Emitter x) : (ofEmitter h).val = x := rfl

@[simp] theorem val_inj {x y : W.Bath A} : x.val = y.val ↔ x = y :=
  ⟨Subtype.ext, congrArg _⟩

instance : MetricSpace (W.Bath A) := by unfold Bath; infer_instance

@[simp] theorem dist_val (x y : W.Bath A) : dist x.val y.val = dist x y := rfl

@[fun_prop] theorem continuous_val : Continuous (val : W.Bath A → W.pt A) := continuous_subtype_val

instance : CompleteSpace (W.Bath A) := isClosed_closure.completeSpace_coe


local instance : MixClosed (closure {x : W.pt A | W.Emitter x}) :=
  MixClosed.closure ⟨by intros; apply W.emitter_mix; assumption; assumption⟩

instance : CAT0 (W.Bath A) := inferInstanceAs (CAT0 (closure {x : W.pt A | W.Emitter x}))

@[simp] theorem val_mix (t : ℝ) (x y : W.Bath A) :
    (mix t x y).val = mix t x.val y.val := coe_mix t x y

theorem dense : Dense {x : W.Bath A | W.Emitter x.val} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp x.closed_mem ε hε
  exact ⟨ofEmitter hy, hy, d⟩

theorem self (x : W.Bath A) : Emits x.val x.val :=
  closure_minimal (s := {x : W.pt A | W.Emitter x}) (t := {x | Emits x x})
    (fun _ h => Therm.Emitter.self_emit h)
    ((W.closed_emit _).preimage (continuous_id.prodMk continuous_id))
    x.closed_mem

instance : PartialOrder (W.Bath A) where
  le x y := Emits y.val x.val
  le_refl x := self x
  le_trans _ _ _ h k := Emit.trans k h
  le_antisymm _ _ h k := Subtype.ext (W.antisymm k h)

@[simp] theorem emits_iff (x y : W.Bath A) : Emits x.val y.val ↔ y ≤ x := .rfl

instance : Zero (W.Bath A) :=
  ⟨ofEmitter (x := 0) (by simpa using W.emitter_c 0 A)⟩

@[simp] theorem val_zero : (0 : W.Bath A).val = 0 := rfl



@[simp] theorem norm_val (x : W.Bath A) : dist 0 x.val = dist 0 x := rfl

def translate (t : ℝ) (x : W.Bath A) : W.Bath A :=
  ⟨W.move t x.val, MapsTo.closure (f := fun x => W.move t x)
    (fun _ => W.emitter_move t) (by unfold move; fun_prop) x.closed_mem⟩

@[simp] theorem val_translate (t : ℝ) (x : W.Bath A) :
    (translate t x).val = W.move t x.val := rfl

@[simp] theorem val_translate_zero (t : ℝ) :
    (translate t (0 : W.Bath A)).val = W.c t A := W.tr_origin ..

theorem bounds_iff {a b} (x : W.Bath A) :
    W.Bounds a b x.val ↔ x ∈ Icc (translate a 0) (translate b 0) := by
  rw [mem_Icc, ← emits_iff, ← emits_iff, val_translate_zero, val_translate_zero]
  exact ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.1,h.2⟩⟩

theorem emitter {a b} (x : W.Bath A) (h : W.Bounds a b x.val) : W.Emitter x.val :=
  ⟨h.capped, x.self⟩

def turn {e : A ≅ B} (h : W.Gate e) (x : W.Bath A) : W.Bath B :=
  ⟨e ◃ x.val, MapsTo.closure (fun _ hx => Therm.Emitter.act hx h)
    (W.continuous_act e) x.closed_mem⟩

@[simp] theorem val_turn {e : A ≅ B} (h : W.Gate e) (x : W.Bath A) :
    (turn h x).val = e ◃ x.val := rfl


def pairUp (x : W.Bath A) (y : W.Bath B) : W.Bath (A ⊗ B) :=
  ⟨x.val ⊗ₛ y.val, by
    have h : (x.val,y.val) ∈ closure ({x | W.Emitter x} ×ˢ {y | W.Emitter y}) := by
      rw [closure_prod_eq]
      exact ⟨x.closed_mem,y.closed_mem⟩
    exact MapsTo.closure (fun _ h => Therm.Emitter.tensor h.1 h.2) (W.continuous_ten A B) h⟩

@[simp] theorem val_pairUp (x : W.Bath A) (y : W.Bath B) :
    (pairUp x y).val = x.val ⊗ₛ y.val := rfl

@[simp] theorem pairUp_le (x x' : W.Bath A) (y y' : W.Bath B) :
    pairUp x y ≤ pairUp x' y' ↔ x ≤ x' ∧ y ≤ y' :=
  W.emits_tensor_iff ..

section
variable [Conic W]

instance : IsCone (W.Bath A) where
  exists_dilations := by
    refine ⟨fun t x => ⟨scale t x.val,
      MapsTo.closure (f := scale t) (fun _ h => W.emitter_scale h t)
        (by fun_prop) x.closed_mem⟩, ?_⟩
    exact ⟨fun x => Subtype.ext (scale_zero x.val),
      fun x => Subtype.ext (scale_one x.val), fun x => dilations_scale.ray x.val,
      fun ht x y => dilations_scale.dist_eq ht x.val y.val⟩

@[simp] theorem val_scale (t) (x : W.Bath A) :
    (scale t x).val = scale t x.val :=
  map_scale_of_mix _ val_zero val_mix ..

end

end Bath


namespace Grade
variable {W} {x x' : W.pt A} {y y' : W.pt B} {z w : W.pt (A ⊗ B)}

theorem dist_left (h : W.Grade z x y) (k : W.Grade w x' y') : dist x x' ≤ dist z w :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.dist_le k))

theorem dist_right (h : W.Grade z x y) (k : W.Grade w x' y') : dist y y' ≤ dist z w :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (h.dist_le k))

theorem limit {f : ℕ → W.pt (A ⊗ B)} {g : ℕ → W.pt A} {h : ℕ → W.pt B}
    (hf : Tendsto f atTop (𝓝 z)) (hg : Tendsto g atTop (𝓝 x)) (hh : Tendsto h atTop (𝓝 y))
    (k : ∀ i, W.Grade (f i) (g i) (h i)) : W.Grade z x y := by
  have hp : Tendsto (fun i => g i ⊗ₛ h i) atTop (𝓝 (x ⊗ₛ y)) :=
    ((W.continuous_ten A B).tendsto _).comp (hg.prodMk_nhds hh)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have a : 0 < ε / 3 := by positivity
  obtain ⟨i, h1, h3⟩ := ((Metric.tendsto_nhds.mp hf _ a).and
    (Metric.tendsto_nhds.mp hp _ a)).exists

  filter_upwards [Metric.tendsto_nhds.mp (k i).tendsto _ a] with t h2
  rw [dist_comm] at h1
  refine lt_of_le_of_lt (dist_triangle4 _ (W.bake t (f i)) (g i ⊗ₛ h i) _) ?_
  linarith only [W.dist_bake t z (f i), h1, h2, h3]

end Grade

namespace Bath
variable {W}

private theorem lim_of_short {X Y : Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {f : ℕ → X} {g : ℕ → Y} {x}
    (hf : Tendsto f atTop (𝓝 x)) (h : ∀ i j, dist (g i) (g j) ≤ dist (f i) (f j)) :
    ∃ y, Tendsto g atTop (𝓝 y) := by
  refine cauchy_iff_exists_le_nhds.mp (show CauchySeq g from Metric.cauchySeq_iff.mpr ?_)
  intro ε hε
  obtain ⟨i, hi⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq ε hε
  exact ⟨i, fun m hm n hn => lt_of_le_of_lt (h m n) (hi m hm n hn)⟩

theorem exists_grade (z : W.Bath (A ⊗ B)) :
    ∃ x : W.Bath A, ∃ y : W.Bath B, W.Grade z.val x.val y.val ∧
      Emit z.val (fun _ a => a.1) x.val ∧ Emit y.val (fun _ a => (0,a)) z.val := by
  obtain ⟨f,hf,h⟩ := mem_closure_iff_seq_limit.mp z.closed_mem
  choose g j k p q using fun i => W.exists_grade_emitter (hf i)
  obtain ⟨x,hx⟩ := lim_of_short h (fun i l => (k i).dist_left (k l))

  obtain ⟨y,hy⟩ := lim_of_short h (fun i l => (k i).dist_right (k l))
  refine ⟨⟨x, mem_closure_iff_seq_limit.mpr ⟨g, fun i => ((k i).emitter (hf i)).1, hx⟩⟩,
          ⟨y, mem_closure_iff_seq_limit.mpr ⟨j, fun i => ((k i).emitter (hf i)).2, hy⟩⟩,
          Grade.limit h hx hy k, ?_, ?_⟩
  · exact (W.closed_emit _).mem_of_tendsto (h.prodMk_nhds hx) (.of_forall p)
  · exact (W.closed_emit _).mem_of_tendsto (hy.prodMk_nhds h) (.of_forall q)

/-- Projection grade. -/
def fstGrade (z : W.Bath (A ⊗ B)) : W.Bath A :=
  z.exists_grade.choose

/-- Kernel grade. -/
def sndGrade (z : W.Bath (A ⊗ B)) : W.Bath B :=
  z.exists_grade.choose_spec.choose

theorem grade (z : W.Bath (A ⊗ B)) :
    W.Grade z.val z.fstGrade.val z.sndGrade.val :=
  z.exists_grade.choose_spec.choose_spec.1

theorem fst (z : W.Bath (A ⊗ B)) :
    Emit z.val (fun _ a => a.1) z.fstGrade.val :=
  z.exists_grade.choose_spec.choose_spec.2.1

theorem inr (z : W.Bath (A ⊗ B)) :
    Emit z.sndGrade.val (fun _ a => (0,a)) z.val :=
  z.exists_grade.choose_spec.choose_spec.2.2

variable (z : W.Bath (A ⊗ B))

theorem emit_inr (v : W.pt C) (f : Label.Map C B) :
    Emit v (fun n a => (0,f n a)) z.val ↔ Emit v f z.sndGrade.val := by

  exact ⟨z.grade.inr f, fun h => h.comp z.inr
    (fun _ _ _ => Prod.ext (zero_add _).symm rfl)⟩

theorem emit_fst (v : W.pt C) (f : Label.Map A C)
    (hf : ∀ n a b, f n (a+b) = f n a + f n b) :
    Emit z.val (fun n a => f n a.1) v ↔ Emit z.fstGrade.val f v :=
  ⟨z.grade.fst f, fun h => z.fst.comp h hf⟩

theorem grade_mono {z w : W.Bath (A ⊗ B)} (e : z ≤ w) :
    z.fstGrade ≤ w.fstGrade ∧ z.sndGrade ≤ w.sndGrade :=
  w.grade.mono z.grade e

@[simp] theorem fstGrade_pairUp (x : W.Bath A) (y : W.Bath B) :
    (pairUp x y).fstGrade = x :=
  Subtype.ext ((pairUp x y).grade.unique (W.grade_tensor ..)).1

@[simp] theorem sndGrade_pairUp (x : W.Bath A) (y : W.Bath B) :
    (pairUp x y).sndGrade = y :=
  Subtype.ext ((pairUp x y).grade.unique (W.grade_tensor ..)).2

end Bath
end Nest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
