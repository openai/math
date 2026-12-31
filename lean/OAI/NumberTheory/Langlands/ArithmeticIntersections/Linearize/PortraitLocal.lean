module

public import OAI.NumberTheory.Langlands.PortraitGeneric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.PortraitPlace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Local embedding of a clear portrait

Value-preserving map to local lattices on bounded points, extended by density.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Arith LMS

section

variable {C : Ac.{0}} [Tensor C] [Rows C]

structure OnBounded (S T : LMS C) where
  f {A} (x : S A) (hx : IsScalarBound 0 x) : T A
  zero (A) : f (0 : S A) (.refl _) = 0
  map_shift {A} (x : S A) (hx) (t : ℝ) : f (shift x t) (IsScalarBound.shift hx _) = shift (f x hx) t
  rk_f {A} (x : S A) (hx) : rk (f x hx) = rk x
  map_inf {A} (x y : S A) (hx hy) : f (x ⊓ y) (IsScalarBound.inf hx hy) = f x hx ⊓ f y hy
  act {A B} (e : Row.Iso A B) (x : S A) (hx) : f _ (act_bound S e hx) = T.act e (f x hx)
  sum {A B} (h : Row.Same A B) (x : S A) (y : S B) (hx hy) :
    f _ (sum_bound S h hx hy) = T.sum h (f x hx) (f y hy)
  mul {A B} (x : S A) (y : S B) (hx hy) :
    f _ (mul_bound S hx hy) = T.mul (f x hx) (f y hy)

namespace OnBounded

variable {S T : LMS C} (F : OnBounded S T) {A : Row C}

theorem gap_f (x y : S A) (hx hy) : gap (F.f x hx) (F.f y hy) = gap x y := by
  rw [gap, ← F.map_inf, F.rk_f, F.rk_f]; rfl

theorem dist_f (x y : S A) (hx hy) : dist (F.f x hx) (F.f y hy) = dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂, d₂, d₂]
  simp_rw [← F.map_shift, F.gap_f]

-- Existence form, to avoid naming the density extension
theorem embed_exists :
    ∃ e : S.Embedding T, ∀ {A} (x : S A) (hx), e x = F.f x hx := by
  let D (A : Row C) := {x : S A | IsScalarBound 0 x}
  have hd (A) : Dense (D A) := dense_isScalarBound _
  let f (A) (x : D A) := F.f x.val x.property
  have hf (A) : Isometry (f A) :=
    isometry_iff_dist_eq.mpr fun _ _ => F.dist_f ..
  let g (A) := (hd A).extend (f A)
  have hg (A) : Continuous (g A) :=
    ((hd A).uniformContinuous_extend (hf A).uniformContinuous).continuous
  have eq {A} (x : S A) (hx) : g A x = F.f x hx :=
    (hd A).extend_eq (hf A).continuous ⟨x, hx⟩
  have unary {A} {Z : Type} [TopologicalSpace Z] [T2Space Z]
      {u v : S A → Z} (x : S A) (hu : Continuous u) (hv : Continuous v)
      (e : ∀ z, IsScalarBound 0 z → u z = v z) : u x = v x :=
    (isClosed_eq hu hv).closure_subset_iff.mpr (fun z hz => e z hz) (hd A x)
  have binary {A B} {Z : Type} [TopologicalSpace Z] [T2Space Z]
      {u v : S A × S B → Z} (x : S A) (y : S B) (hu : Continuous u) (hv : Continuous v)
      (e : ∀ z w, IsScalarBound 0 z → IsScalarBound 0 w → u (z,w) = v (z,w)) :
      u (x,y) = v (x,y) :=
    (isClosed_eq hu hv).closure_subset_iff.mpr (fun p hp => e _ _ hp.1 hp.2)
      ((hd A).prod (hd B) (x,y))
  refine ⟨{
    toFun := g _
    dist_map := ?_
    map_zero := fun A => (eq _ (.refl _)).trans (F.zero A)
    map_shift := ?_
    map_act := ?_
    map_sum := ?_
    map_mul := ?_
  }, eq⟩
  · intro A x y
    refine binary x y (((hg A).comp continuous_fst).dist ((hg A).comp continuous_snd))
      (continuous_fst.dist continuous_snd) ?_
    intro z w hz hw
    change dist (g A z) (g A w) = _
    rw [eq _ hz, eq _ hw, F.dist_f]
  · intro A B e x
    refine unary x ((hg B).comp (S.continuous_act e)) ((T.continuous_act e).comp (hg A)) ?_
    intro z hz
    simp only [Function.comp_apply, eq _ hz, eq _ (act_bound S e hz)]
    exact F.act _ _ _
  · intro A x t
    have cont (U : LMS C) : Continuous (fun x : U A => shift x t) :=
      BTMetric.continuous_shift.comp (continuous_id.prodMk continuous_const)
    refine unary x ((hg A).comp (cont S)) ((cont T).comp (hg A)) ?_
    intro z hz
    change g A (shift z t) = shift (g A z) t
    rw [eq _ (hz.shift _), eq _ hz, F.map_shift]
  · intro A B h x y
    refine binary x y ((hg _).comp (S.continuous_sum h)) ((T.continuous_sum h).comp
      (((hg A).comp continuous_fst).prodMk ((hg B).comp continuous_snd))) ?_
    intro z w hz hw
    change g _ (S.sum h z w) = T.sum h (g _ z) (g _ w)
    rw [eq _ hz, eq _ hw, eq _ (sum_bound _ h hz hw), F.sum]
  · intro A B x y
    refine binary x y ((hg _).comp (S.continuous_mul A B)) ((T.continuous_mul A B).comp
      (((hg A).comp continuous_fst).prodMk ((hg B).comp continuous_snd))) ?_
    intro z w hz hw
    change g _ (S.mul z w) = T.mul (g _ z) (g _ w)
    rw [eq _ hz, eq _ hw, eq _ (mul_bound _ hz hw), F.mul]

end OnBounded
end

namespace Portrait.Clear

open Arith.Place.Lat

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]
  {ι : Type} [Fintype ι] {n : ι → ℝ} {L : ι → LMS C} {R : ∀ i, G.Solar (L i)}
  {H : G.Height n L R} {m : Tuner H} {E : Arith} (P : Portrait m E) {A B : Row C}
variable {P} (c : P.Clear) (i : ι)

def lat (x : L i A) (hx : IsScalarBound 0 x) :
    (c.place i).Lat (P.rowF.row A).bdl where
  form := P.form (Ref.single i x hx)
  near := by
    change Place.Near _ (E.genForm (P.F A.obj)) _
    obtain ⟨t, lo, hi⟩ := id hx
    refine ⟨-t, t, ?_⟩
    rw [← c.form_offset, ← c.form_offset]
    exact ⟨c.mono (Ref.single_mono _ _ _ lo), c.mono (Ref.single_mono _ _ _ hi)⟩

theorem form_lat (x : L i A) (hx) : (c.lat i x hx).form = P.form (Ref.single i x hx) := rfl

theorem lat_zero (A) (h) : c.lat i (0 : L i A) h = 0 := by
  apply Place.Lat.ext
  rw [form_lat, Ref.single_zero, P.form_zero]
  rfl

theorem lat_shift (x : L i A) (hx : IsScalarBound 0 x) (t : ℝ) :
    c.lat i (shift x t) (hx.shift _) = shift (c.lat i x hx) t := by
  apply Place.Lat.ext
  rw [form_lat, Ref.single_shift, c.form_slide]
  rfl

theorem lat_inf (x y : L i A) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    c.lat i (x ⊓ y) (hx.inf hy) = c.lat i x hx ⊓ c.lat i y hy := by
  apply Place.Lat.ext
  rw [form_lat, Ref.single_inf i hx hy]
  exact (c.glb ..).unique (isGLB_form (c.lat i x hx) (c.lat i y hy))

theorem rk_lat (x : L i A) (hx) : rk (c.lat i x hx) = A.dim * rk x := by
  rw [rank_eq, form_lat, P.form_single_deg, P.form_zero, weight]
  have e : (E.genForm (P.F A.obj)).deg = (P.rowF.row A).bdl.deg := Bundle.deg_form _
  rw [e, add_sub_cancel_left]
  rw [div_eq_iff (c.pos i).ne']
  ring

theorem lat_mono {x y : L i A} (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) (h : x ≤ y) :
    c.lat i x hx ≤ c.lat i y hy :=
  c.mono (Ref.single_mono _ _ _ h)

variable [CompletionTheory.{0}]

def onBounded : OnBounded (L i) ((c.place i).system.pull P.rowF) where
  f x hx := (c.lat i x hx).pt
  zero A := by rw [lat_zero, pt_zero]
  map_shift x hx t := by rw [lat_shift _ _ _ hx, pt_shift]
  rk_f {A} x hx := by
    rw [rank_pt, rk_lat, RowFun.row_dim]
    exact mul_div_cancel_left₀ _ A.dim_ne_zero
  map_inf x y hx hy := by rw [lat_inf _ _ _ _ hx hy, pt_inf]
  act e x hx := by
    rw [LMS.pull_act, act_pt]
    congr 1
    apply Place.Lat.ext
    rw [form_lat, Ref.single_act _ hx, P.form_act]
    rfl
  sum h x y hx hy := by
    rw [LMS.pull_sum, sum_pt, act_pt]
    congr 1
    apply Place.Lat.ext
    rw [form_lat, Ref.single_sum _ hx hy, P.form_sum, seq_genT_bipIso]
    rfl
  mul x y hx hy := by
    rw [LMS.pull_mul, mul_pt, act_pt]
    congr 1
    apply Place.Lat.ext
    rw [form_lat, Ref.single_mul _ hx hy, P.form_mul, seq_genT_mul]
    rfl

def loc : (L i).Embedding ((c.place i).system.pull P.rowF) :=
  (c.onBounded i).embed_exists.choose

theorem loc_lat (x : L i A) (hx) :
    c.loc i x = (c.lat i x hx).pt :=
  (c.onBounded i).embed_exists.choose_spec x hx

end Portrait.Clear
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
