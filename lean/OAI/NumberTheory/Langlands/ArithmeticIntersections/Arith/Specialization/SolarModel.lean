module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.LatPrismModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# Arithmetic prism models in system spaces

In total units; aggregate and evaluated. Also prism model for zero bundles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Place

variable {R : Arith} [R.Coherent] {v : R.Place}
    (s : Specialization v)

section

variable (A : R.Bundle)

lemma prismModel_of_grow (len : R.C → ℝ)
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {o : Z}
    (p : Prism A.Cut o)
    (f : v.Lat A → Z)
    (hf : Monotone f)
    (hsup : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hinf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hscalar : ∀ t, f (shift 0 t) = shift o t)
    (hgrow : ∀ (w : PosReal) x, rk (f (v.grow 0 w A x)) - rk o = len x.obj)
    (hrect : ∀ w x, (p.rect w x).val.val = f (s.strip 0 w A x)) :
    s.PrismModel len A p := by
  intro w
  have hzero : f 0 = o := by simpa using hscalar 0
  let F : BoundedLatticeHom (BTWin (0 : v.Lat A) w) (BTWin o w) :=
    { toFun := fun x =>
        ⟨⟨f x.val.val, hzero.ge.trans (hf x.val.lower),
          (hf x.val.upper).trans (hscalar _).le⟩⟩
      map_sup' := fun _ _ => BTWin.ext (hsup _ _)
      map_inf' := fun _ _ => BTWin.ext (hinf _ _)
      map_top' := BTWin.ext (hscalar _)
      map_bot' := BTWin.ext hzero }
  refine ⟨fun _ _ h => mul_lt_mul_of_pos_left (rk_strictMono h) w.property,
    F.comp (latGrow v w A), fun x => ?_, fun x => BTWin.ext (hrect w x)⟩
  dsimp only
  rw [BTWin.len_eq]
  exact hgrow w x

lemma prismModel_zero [s.Good] (h : A.rank = 0) (e : v.Eval) :
    s.PrismModel e.len A (s.prism A) := by
  have hz : R.rk A.obj = 0 := (R.rank_iso A.iso).trans h
  intro w
  obtain ⟨hm,f,hf,he⟩ := s.prism_model A w
  refine ⟨hm,f,fun x => (hf x).trans ?_,he⟩
  have h₁ : IsZeroA (v.reduce 0 w A.obj) :=
    v.len_eq_zero.mp (by rw [len_reduce, hz, mul_zero])
  have h₂ : IsZeroA x.obj :=
    IsZeroA.iff_elements.mpr fun t => x.incl_monic
      ((h₁.all_eq_zero _).trans (h₁.all_eq_zero _).symm)
  rw [v.len_iso h₂.isoZero, len_zero, ← e.eLength_toReal, e.eLength.isZero h₂, ENNReal.toReal_zero]

end

variable [s.Good] (A : Row R.B)

lemma prismSystem_model [LMS.CompletionTheory.{0}] :
    s.PrismModel v.len A.bdl (s.prismSystem A) := by
  refine s.prismModel_of_grow _ _ _ (fun x => ⟨x.pt⟩)
    (fun _ _ h => Lat.pt_le.mpr h)
    (fun _ _ => Weight.ext (Lat.pt_sup ..))
    (fun _ _ => Weight.ext (Lat.pt_inf ..))
    ?_ ?_ (fun _ _ => Weight.ext (s.rect_prismSystem A _ _))
  · intro t
    refine Weight.ext ((Lat.pt_shift ..).trans ?_)
    rw [Lat.pt_zero]
    rfl
  · intro w x
    change A.dim * rk (Lat.pt _) - A.dim * rk (0 : v.system A) = _
    rw [Lat.rank_pt, mul_div_cancel₀ _ A.dim_ne_zero, v.rank_grow,
        min_eq_left w.property.le, mul_zero, zero_add, LMS.rk_zero, mul_zero, sub_zero]

variable [LMS.RevalueAPI.{0}] [EvalRank]

lemma prismEval_model (e : v.Eval) (A : Row R.B) :
    s.PrismModel e.len A.bdl (s.prismEval e A) := by
  refine s.prismModel_of_grow _ _ _ (fun x => ⟨e.pt x⟩)
    (fun _ _ h => e.pt_mono h)
    (fun _ _ => Weight.ext (e.pt_sup ..))
    (fun _ _ => Weight.ext (e.pt_inf ..))
    ?_ ?_ (fun _ _ => Weight.ext (s.rect_prismEval e A _ _))
  · intro t
    refine Weight.ext ((e.pt_shift ..).trans ?_)
    rw [e.pt_zero]
    rfl
  · intro w x
    change A.dim * rk (e.pt _) - A.dim * rk (0 : e.system A) = _
    rw [e.rank_pt, mul_div_cancel₀ _ A.dim_ne_zero, e.value_grow,
        min_eq_left w.property.le, mul_zero, zero_add, LMS.rk_zero, mul_zero, sub_zero]

lemma prismatic_eval [R.Complete] (e : v.Eval) : s.Prismatic e.len := by
  intro X
  obtain h | h := (show 0 ≤ X.rank from R.rank_nonneg _).eq_or_lt
  · exact ⟨_, _, _, _, inferInstance, _, _, s.prismModel_zero X h.symm e⟩
  · exact ⟨_, _, _, _, BTMetric.rankCC _, _, _, s.prismEval_model e (X.row h)⟩

lemma prismatic_focus [R.Complete] {len} (h : v.Focus len) : s.Prismatic len := by
  cases h with
  | total => exact s.prismatic_len
  | eval e => exact s.prismatic_eval e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
