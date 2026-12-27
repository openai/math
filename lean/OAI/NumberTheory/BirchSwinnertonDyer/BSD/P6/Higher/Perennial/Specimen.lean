module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Glass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Smooth
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Algebra.Algebra.Hom.Rat


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

open BSDSpec.Periods Common Plate
open scoped Common.Analytic

namespace Perennial

variable {A : Type} [CommRing A]

/-! ### Comparing explicit and manifold cubes -/

section Cubes
open _root_.Topology Topology

variable {Y : Type} [TopologicalSpace Y]

/-- The locus matches a manifold: identification on points
such that smoothness is tested by coordinate functions. -/
structure Palette (X : Set (A →+* ℂ)) (M : Stage Y) where
  points : X ≃ Y
  smooth : ∀ a, M.Smooth (Room ℂ) fun y => (points.symm y).val a
  detect : ∀ {n} {f : (Fin n → ℝ) → Y} {x},
    (∀ a, (Room (Fin n → ℝ)).SmoothAt (Room ℂ) (fun y => (points.symm (f y)).val a) x) →
    (Room (Fin n → ℝ)).SmoothAt M f x

namespace Palette

variable {X : Set (A →+* ℂ)} {M : Stage Y} (p : Palette X M) {n : ℕ}

def paint (a : A) : Y → ℂ :=
  fun y => (p.points.symm y).val a

lemma paint_apply (a : A) (x : X) : p.paint a (p.points x) = x.val a := by
  simp [paint]

lemma smoothAt (a : A) (y : Y) : M.SmoothAt (Room ℂ) (p.paint a) y :=
  p.smooth a y

def extension (c : Cube X n) : (Fin n → ℝ) → Y :=
  p.points ∘ c.σ

lemma paint_extension (c : Cube X n) (a : A) (x : Fin n → ℝ) :
    p.paint a (p.extension c x) = (c.σ x).val a :=
  p.paint_apply ..

lemma extension_smooth (c : Cube X n) {x} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    (Room (Fin n → ℝ)).SmoothAt M (p.extension c) x := by
  obtain ⟨U,ho,hu,h⟩ := c.smooth
  refine p.detect fun a => Stage.smoothAt_room_iff.mpr ?_
  filter_upwards [ho.mem_nhds (hu hx)] with z hz
  simpa only [extension, Function.comp_apply, Equiv.symm_apply_apply] using h z hz a

lemma extension_exists (f : (Fin n → ℝ) → Y)
    (hf : ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1, (Room (Fin n → ℝ)).SmoothAt M f x) :
    ∃ c : Cube X n, p.extension c = f := by
  refine ⟨⟨p.points.symm ∘ f, ?_⟩, funext fun x => p.points.apply_symm_apply _⟩
  let U := {x | (Room (Fin n → ℝ)).SmoothAt M f x}
  have ho : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun _ h => Stage.SmoothAt.eventually h
  refine ⟨U, ho, fun x hx => hf x hx, fun x hx a => ?_⟩
  exact (Stage.SmoothAt.trans hx (p.smoothAt a (f x))).contDiffAt

private lemma chain_rule (c : Cube X n) (a : A)
    {x} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) (v : Fin n → ℝ) :
    M.dv (p.paint a) (p.extension c x)
      ((Room (Fin n → ℝ)).D M (p.extension c) x v) =
    fderiv ℝ (fun y => (c.σ y).val a) x v := by
  have h := (p.extension_smooth c hx).dv_trans (p.smoothAt a _)
  rw [Stage.dv_room, funext (p.paint_extension c a)] at h
  exact DFunLike.congr_fun h.symm v


lemma cube_integral (c : Cube X n) (w : Form A n) (α : M.Form)
    (eval : ∀ y (v : Fin n → M.Tx y), Blade.eval (List.ofFn v) (α y) =
      (w.map fun f => p.paint (f 0) y * (Matrix.of fun (i j : Fin n) =>
        M.dv (p.paint (f i.succ)) y (v j)).det).sum) :
    (∫ x in Set.Icc (0 : Fin n → ℝ) 1,
      Blade.eval (List.ofFn (fun j : Fin n => (Pi.single j 1 : Fin n → ℝ)))
      ((Room (Fin n → ℝ)).pull M (p.extension c) α x)) =
    c.integral w := by
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc ?_
  intro x hx
  dsimp only
  rw [Stage.pull_apply]
  erw [Blade.eval_pull, List.map_ofFn, eval]
  simp only [Function.comp_apply, paint_extension]
  refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
  refine congrArg ((c.σ x).val (f 0) * ·) (congrArg Matrix.det ?_)
  exact Matrix.ext fun i j => p.chain_rule c (f i.succ) hx (Pi.single j 1)

end Palette
end Cubes

/-! ### Comparing tangent spaces -/

variable (i : Ω →+* A)

private lemma dual_ext (v w : Ω →+* DualNumber ℂ)
    (h : ∀ t, (v t).fst = (w t).fst) : v = w := by
  have hsq : IsNilpotent (RingHom.ker (SplitSq.proj ℂ ℂ)) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker (SplitSq.proj ℂ ℂ))).trans ?_
    rw [Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    exact SplitSq.sq_proj ha hb
  have := Algebra.FormallyUnramified.of_isSeparable ℚ Ω
  exact congrArg AlgHom.toRingHom <| Algebra.FormallyUnramified.ext'
    (SplitSq.proj ℂ ℂ) hsq v.toRatAlgHom w.toRatAlgHom h

private lemma tangent_lift (x : A →+* ℂ) (u : A →+* DualNumber ℂ)
    (h : ∀ a, (u a).fst = x a) :
    ∃ v : (Sch.spec i).Tangent (f := x.comp i) ⟨x, rfl⟩, v.val.val = u := by
  have hu : u.comp i = (SplitSq.incl ℂ ℂ).comp (x.comp i) :=
    dual_ext _ _ (fun t => h (i t))
  exact ⟨⟨⟨u, hu⟩, Subtype.ext (RingHom.ext h)⟩, rfl⟩

private lemma closed_iff {n : ℕ} (w : Form A n) :
    Closed w ↔
    ∀ (r : Ω →+* ℂ) (x : (Sch.spec i).pt r)
      (v : Fin (n+1) → (Sch.spec i).Tangent x),
      (w.map fun f => (Matrix.of fun k j =>
        ((v j).val.val (f k)).snd).det).sum = 0 := by
  refine ⟨fun h r x v => h x.val _ ?_, fun h x u hu => ?_⟩
  · intro j a
    exact DFunLike.congr_fun (congrArg Subtype.val (v j).reduce) a
  · choose v hv using fun j => tangent_lift i x (u j) (hu j)
    exact funext hv ▸ h (x.comp i) ⟨x, rfl⟩ v

/-- For convenience, a chosen smooth affine test. -/
structure Specimen (A : Type) [CommRing A] where
  base : Ω →+* A
  smooth : base.Smooth

namespace Specimen

variable (t : Specimen A)

abbrev variety : QP Ω :=
  QP.spec t.base t.smooth

abbrev points (r : Ω →+* ℂ) : Set (A →+* ℂ) :=
  locus t.base r

abbrev stage (r : Ω →+* ℂ) : Stage (t.variety.space.pt r) :=
  (t.variety.scene r).toStage

@[instance_reducible]
def chart : t.variety.space.AffChart where
  S := A
  a := t.base
  pt := Sch.specId t.base
  openImmersion := by
    change AlgebraicGeometry.IsOpenImmersion ((Sch.spec _).probe _)
    infer_instance

lemma chart_contains {R : Type} [CommRing R] {r : Ω →+* R}
    (x : t.variety.space.pt r) : t.chart.contains x :=
  t.chart.contains_map_pt x.val x.prop

lemma chart_coord {R : Type} [CommRing R] {r : Ω →+* R}
    (a : A) (x : t.variety.space.pt r) : t.chart.coord a x = x.val a := by
  have h := t.chart.coord_map t.chart.contains_pt x.val x.prop a
  rw [Sch.AffChart.coord_pt] at h
  exact h

def palette (r : Ω →+* ℂ) : Palette (t.points r) (t.stage r) where
  points := Equiv.refl _
  smooth := by
    intro a y
    change (t.stage r).SmoothAt _ (fun x => x.val a) y
    rw [← funext (t.chart_coord a)]
    exact (t.chart.holAt_coord (t.chart_contains y) a).smooth
  detect := by
    intro n f x h
    rw [t.chart.smoothAt_iff (t.chart_contains (f x))]
    refine ⟨Filter.Eventually.of_forall (fun _ => t.chart_contains _), fun a => ?_⟩
    simp only [chart_coord]
    exact h a

def coordinate : A ≃+* t.variety.space.Func :=
  (RingEquiv.ofBijective _ (Sch.univ_specId t.base).bijective).symm

lemma eval_coordinate {R : Type} [CommRing R] {r : Ω →+* R}
    (a : A) (x : t.variety.space.pt r) :
    t.variety.space.eval x (t.coordinate a) = x.val a := by
  have h : t.variety.space.eval (Sch.specId t.base) (t.coordinate a) = a :=
    t.coordinate.symm_apply_apply a
  exact (Sch.eval_map_apply x.val x.property _ _).trans (congrArg _ h)

lemma deval_coordinate {r : Ω →+* ℂ}
    (a : A) {x : t.variety.space.pt r} (v : t.variety.space.Tangent x) :
    t.variety.space.deval x (t.coordinate a) v = (v.val.val a).snd := by
  rw [Sch.deval_apply, eval_coordinate]

lemma dv_paint (r : Ω →+* ℂ) (a : A) (x : t.variety.space.pt r)
    (v : t.variety.space.Tangent x) :
    (t.stage r).dv ((t.palette r).paint a) x v = (v.val.val a).snd := by
  have h : (t.palette r).paint a = t.chart.coord a :=
    (funext (t.chart_coord a)).symm
  rw [h, t.chart.dv_coord_apply (t.chart_contains x), t.chart.dcoord_apply, chart_coord]


/-! ### Ink -/

variable {n : ℕ}

def expr (w : Form A n) : t.variety.space.DExpr n :=
  w.map fun f => (t.coordinate (f 0), fun j => t.coordinate (f j.succ))

lemma exists_expr (e : t.variety.space.DExpr n) :
    ∃ w : Form A n, t.expr w = e := by
  induction e with
  | nil => exact ⟨[], rfl⟩
  | cons p e ih =>
    obtain ⟨w, rfl⟩ := ih
    let f : Fin (n+1) → A :=
      Fin.cons (t.coordinate.symm p.1) (fun j => t.coordinate.symm (p.2 j))
    exact ⟨f :: w, by simp [expr, f]⟩

lemma alt_d_expr (w : Form A n)
    (r : Ω →+* ℂ) (x : t.variety.space.pt r)
    (v : Fin (n+1) → t.variety.space.Tangent x) :
    (t.expr w).d.alt x v =
      (w.map fun f => (Matrix.of fun k j => ((v j).val.val (f k)).snd).det).sum := by
  induction w with
  | nil => simp [expr]
  | cons f w ih =>
    have h : (t.expr (f :: w)).d =
        (1, fun k => t.coordinate (f k)) :: (t.expr w).d := by
      simp only [expr, List.map_cons, Sch.DExpr.d_cons]
      congr 2
      funext k; cases k using Fin.cases <;> simp
    rw [h, Sch.DExpr.alt_cons, ih, map_one, one_mul, ← Matrix.det_transpose]
    simp only [deval_coordinate, List.map_cons, List.sum_cons]
    rfl

lemma closed_expr (w : Form A n) :
    (t.expr w).Closed ↔ Closed w := by
  rw [closed_iff t.base]
  constructor
  · intro h r x v
    exact (t.alt_d_expr w r x v).symm.trans
      (DFunLike.congr_fun (h r x) v)
  · intro h r x
    ext v
    exact (t.alt_d_expr w r x v).trans (h r x v)

lemma integral_expr (r : Ω →+* ℂ) (c : Cube (t.points r) n) (w : Form A n) :
    (∫ x in Set.Icc (0 : Fin n → ℝ) 1,
      Blade.eval (List.ofFn (fun j : Fin n => (Pi.single j 1 : Fin n → ℝ)))
        ((Room (Fin n → ℝ)).pull (t.stage r) ((t.palette r).extension c)
          (t.variety.ink r (t.expr w)) x)) =
    c.integral w := by
  apply Palette.cube_integral
  intro y v
  rw [QP.eval_ink]
  induction w with
  | nil => simp [expr]
  | cons f w ih =>
    have h : t.expr (f :: w) =
        (t.coordinate (f 0), fun j => t.coordinate (f j.succ)) :: t.expr w := rfl
    rw [h, Sch.DExpr.alt_cons, ih, eval_coordinate, ← Matrix.det_transpose]
    simp only [deval_coordinate, List.map_cons, List.sum_cons, dv_paint]
    rfl

end Specimen
end Perennial

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
