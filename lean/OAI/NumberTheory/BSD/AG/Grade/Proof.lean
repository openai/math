module

public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.AG.Grade.PatternBasic
import OAI.NumberTheory.BSD.AG.Grade.Form
import OAI.NumberTheory.BSD.AG.Grade.Generate
import OAI.NumberTheory.BSD.AG.Stage.SubComp
import OAI.NumberTheory.BSD.AG.Widths.Shear
import OAI.NumberTheory.BSD.C12.Amp.ThetaQuad
import OAI.NumberTheory.BSD.AG.End.TurnLine

/-!
# Proof of matrix line API

The strict equalities, including rigidification at the origin, come
directly from the recipe `pattern`. We can then work in Pic, upgrading
to ratios at the end. We prove additivity and rank-one formulas
from the *abstract* quadratic algebra of `pattern`, applied to
the quadratic form "theta pulled back by a row" (using the cube theorem).
Finally we prove the substitution rule on additive generators.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.Grade

open RankCircuits.EC (Geo)
open stage

variable (E : Geo) {A : Type} [CommRing A] (u : A)

/-! ## Strict equalities -/

lemma zero_line (t : Bool) (J : Scope) : line E u t J 0 = 0 := by
  rw [line_impl, pattern_zero]

lemma induction_line (t : Bool) (J : Scope) (W : Width)
    (P : Line (stage E A t J) → Prop)
    (zero : P 0) (add : ∀ L M, P L → P M → P (L + M)) (neg : ∀ L, P L → P (-L))
    (theta : ∀ c x, AGRow t c x →
      P ((Curve.θ (c.geo E)).pull (row E u t J c x))) :
    P (line E u t J W) := by
  let S : AddSubgroup (Line (stage E A t J)) := {
    carrier := {L | P L}
    zero_mem' := zero
    add_mem' := add _ _
    neg_mem' := neg _
  }
  rw [line_impl]
  exact pattern_mem _ S fun c x h => theta c x h.row

lemma origin_line (t : Bool) (J : Scope) (W : Width) :
    (line E u t J W).pull (origin E A t J) = 0 :=
  induction_line E u t J W (fun L => L.pull (origin E A t J) = 0)
    (Line.zero_pull _)
    (fun _ _ h h' => by rw [Line.add_pull, h, h', add_zero])
    (fun _ h => by rw [Line.neg_pull, h, neg_zero])
    (fun _ _ _ => by rw [← Line.pull_comp, row_comp_origin, Curve.θ_pull_zero])

lemma single_line (t : Bool) (J : Scope) (i : Axis) (n : ℤ) :
    line E u t J (FMat.single i i n) =
      n • (Curve.θ (i.color.geo E)).pull (coord E A t J i) := by
  rw [line_impl, pattern_single, row_axis]
  split
  · rfl
  · rename_i hi
    rw [coord_of_notMem hi, Curve.θ_pull_zero, smul_zero]

lemma pull_line (t : Bool) (J : Scope) (W : Width)
    {S : Space} (f : Hom S (stage E A t J)) :
    (line E u t J W).pull f =
      pattern (fun c x => (Curve.θ (c.geo E)).pull ((row E u t J c x).comp f)) t J W := by
  rw [line_impl]
  exact map_pattern (fun c x => (Curve.θ (c.geo E)).pull (row E u t J c x))
    (Line.pullHom f) t J W

lemma real_line (v : A) (t : Bool) (J : Scope)
    {W : Width} (hw : RealMatrix W) :
    line E u t J W = line E v t J W := by
  rw [line_impl, line_impl]
  exact pattern_eq_of _ _ fun _ _ h => congrArg _ (row_real (h.real hw))

lemma change_line {B : Type} [CommRing B] (φ : A →+* B) (t : Bool) (J : Scope)
    {W : Width} (hu : u^2 = -1 ∨ RealMatrix W) :
    (line E u t J W).pull (stage.change E φ t J) = line E (φ u) t J W := by
  rw [pull_line, line_impl]
  exact pattern_eq_of _ _ fun _ _ h => congrArg _
    (row_comp_change φ (hu.imp (fun hu => ⟨hu,rfl⟩) h.real))

lemma proj_one_line (J : Scope) {W : Width} (hw : RawWidth false W) :
    (line E u false J W).pull (proj E A J 1) = line E u true J W := by
  rw [pull_line, line_impl, pattern_t_integral _ true _ hw]
  exact pattern_eq_of _ _ fun _ _ h => congrArg _ (row_comp_proj_one h.row)

lemma resize_line (t : Bool) (I : Scope)
    {J : Scope} {W : Width} (hw : W.In J) :
    (line E u t J W).pull (resize E A t I J) = line E u t I W := by
  rw [pull_line, line_impl]
  refine Eq.trans ?_ (pattern_scope _ I (fun _ => ?_) (fun _ _ _ h => ?_) t hw)
  · exact pattern_eq_of _ _ fun _ _ h => congrArg _ (row_comp_resize h.supp)
  · rw [row_zero, Curve.θ_pull_zero]
  · exact congrArg _ (row_congr h)

/-! ## In Pic -/

def rowHom (t : Bool) (J : Scope) (c : Color) :
    Row t c →+ Hom (stage E A t J) (Curve (c.geo E)) where
  toFun x := row E u t J c x.val
  map_zero' := row_zero
  map_add' x y := row_add (valid x) (valid y)

variable [Curve.CubeAPI]

lemma rowQuad (t : Bool) (J : Scope) (c : Color) :
    IsQuad fun x : Row t c =>
      Pic.cl ((Curve.θ (c.geo E)).pull (row E u t J c x.val)) :=
  (Curve.isQuad_θ _ _).precomp (rowHom E u t J c)

def thetaForm (t : Bool) (J : Scope) :
    Form t (Pic (stage E A t J)) where
  Q c x := Pic.cl ((Curve.θ (c.geo E)).pull (row E u t J c x))
  B {c} := (rowQuad E u t J c).crossHom
  b_eq _ _ := rfl
  q_zero' c := (rowQuad E u t J c).zero
  q_zsmul' n x := (rowQuad E u t J _).zsmul n x

lemma cl_line (t : Bool) (J : Scope) (W : Width) :
    Pic.cl (line E u t J W) = pattern (thetaForm E u t J).Q t J W := by
  rw [line_impl, map_pattern]
  rfl

lemma cl_add {t : Bool} (J : Scope) {W V : Width}
    (hw : RawWidth t W) (hv : RawWidth t V) :
    Pic.cl (line E u t J (W+V)) =
      Pic.cl (line E u t J W) + Pic.cl (line E u t J V) := by
  rw [cl_line, cl_line, cl_line, Form.pattern_add _ _ hw hv]

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI]

lemma theta_rot (t : Bool) (J : Scope) (hu : u^2 = -1)
    (y : MarkRow) (hy : AGRow t .M y) :
    (thetaForm E u t J).Q .M (Complex.I • y) =
      (thetaForm E u t J).Q .M y := by
  have e : algebraMap A (O (stage E A t J)) u ^ 2 = -1 := by
    rw [← map_pow, hu, map_neg, map_one]
  change Pic.cl ((Curve.θ _).pull (row E u t J .M _)) = _
  rw [row_I hy (.inl hu), rot_M hu]
  obtain ⟨i,_⟩ := Curve.exists_rot_iso e (row E u t J .M y)
  exact i.cl_eq

lemma cl_outer {t : Bool} (J : Scope) (m : ℕ)
    {c : Color} {x : MarkRow} (hx : AGRow t c x)
    (hu : u^2 = -1 ∨ ∀ i, (x i).im = 0)
    (hp : PureRow t x ∨ m = 2) :
    m • Pic.cl (line E u t J (FMat.outer x)) =
      m • Pic.cl ((Curve.θ (c.geo E)).pull (row E u t J c x)) := by
  rw [cl_line]
  refine (thetaForm E u t J).pattern_outer J m hx ?_ ?_ hp
  · intro y h
    exact congrArg (fun f => Pic.cl ((Curve.θ (c.geo E)).pull f)) (row_congr h)
  · rcases hu with hu | hr
    · cases c
      · exact .inl (hx.real rfl)
      · exact .inr ⟨rfl, theta_rot E u t J hu⟩
    · exact .inl hr

end OAI.NumberTheory.BSD.AG.Grade

/-! ## Substitution

The defect of substitution is additive on raw widths. To show vanishing,
we reduce to generators, then use the rank-one formulas on both sides.
For the even-block hypothesis the reduction uses `split_even`.
-/

namespace OAI.NumberTheory.BSD.AG.Grade

open RankCircuits.EC (Geo)
open stage

variable {s t : Bool} {I J : Scope} {M W : Width}

/-- Decompose into main-color part and twice a raw width. -/
lemma split_even (hw : AGWidth t W) (hs : W.In J) :
    ∃ V U : Width, RawWidth t V ∧ V.In (J.filter (·.color = .E)) ∧
      RawWidth t U ∧ U.In J ∧ W = V + (U + U) := by
  let K := J.filter (·.color = .E)
  let V := W.restrict K K
  have hv : RawWidth t V := hw.toRawWidth.restrict _
  have hvK : V.In K := .restrict
  have hd := hw.toRawWidth.sub hv
  let U := (1/2 : ℚ) • (W-V)
  refine ⟨V, U, hv, hvK, ?_, (hs.sub (hvK.mono (Finset.filter_subset ..))).smul _, ?_⟩
  · refine {
      toBlockWidth := hd.toBlockWidth.qsmul _
      rat := (hd.toRatBlock.qsmul _).rat
      int := ?_
    }
    intro i j hi hj
    rw [show U i j = (W i j - V i j) / 2 by
      simp [U, Rat.smul_def, div_eq_mul_inv, mul_comm]]
    rw [show V i j = _ from FMat.restrict_apply W K K i j]
    split
    · rw [sub_self, zero_div]
      exact ZI.zero_mem
    rename_i e
    rw [sub_zero]
    cases hc : i.color
    · have hz : W i j = 0 := by
        by_cases h : i.color = j.color
        · by_cases hi : i ∈ J
          · exact hs.2 (fun hj => e ⟨Finset.mem_filter.mpr ⟨hi,hc⟩,
              Finset.mem_filter.mpr ⟨hj,h.symm.trans hc⟩⟩)
          · exact hs.1 hi
        · exact hw.cross h
      rw [hz, zero_div]
      exact ZI.zero_mem
    · exact hw.evenM hi hj hc
  · unfold U
    rw [← add_smul, add_halves, one_smul, add_sub_cancel]

lemma pure_of_E (hm : AGSubst s t M)
    {c : Color} {x : MarkRow} (hx : AGRow t c x)
    (hs : ∀ i ∈ x.support, i.color = .E) :
    PureRow s (M.vecMul x) := by
  have hx' : AGRow t .E x := by
    cases c
    · exact hx
    · have e : x = 0 := by
        ext i : 1
        by_contra h
        exact h (hx.cross (by rw [hs i (Finsupp.mem_support_iff.mpr h)]; decide))
      rw [e]
      exact .zero
  exact (hx'.vecMul hm).toBlockRow.pureRow_E

variable {E : Geo} {A : Type} [CommRing A] {u : A}

def defect (E : Geo) (u : A) (s : Bool) (I : Scope) (t : Bool) (J : Scope)
    (M W : Width) : Pic (stage E A s I) :=
  Pic.pull (sub E u s I t J M) (Pic.cl (line E u t J W)) -
    Pic.cl (line E u s I (pullW M W))

lemma defect_zero : defect E u s I t J M 0 = 0 := by
  rw [defect, pullW_zero, zero_line, zero_line, map_zero, map_zero, map_zero, sub_zero]

variable [Curve.CubeAPI]

lemma defect_add (hm : AGSubst s t M)
    {V : Width} (hw : RawWidth t W) (hv : RawWidth t V) :
    defect E u s I t J M (W+V) = defect E u s I t J M W + defect E u s I t J M V := by
  unfold defect
  rw [pullW_add, cl_add E u _ hw hv, cl_add E u _ (hw.pullW hm) (hv.pullW hm),
    map_add, add_sub_add_comm]

lemma defect_neg (hm : AGSubst s t M) (hw : RawWidth t W) :
    defect E u s I t J M (-W) = -defect E u s I t J M W := by
  rw [eq_neg_iff_add_eq_zero, ← defect_add hm hw.neg hw, neg_add_cancel, defect_zero]

variable [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI]

lemma defect_outer (hm : AGSubst s t M) (m : ℕ)
    {c : Color} {x : MarkRow} (hx : AGRow t c x) (hs : x.support ⊆ J)
    (hu : u^2 = -1 ∨ (∀ i, (x i).im = 0) ∧ RealMatrix M)
    (hp : PureRow t x) (hp' : PureRow s (M.vecMul x) ∨ m = 2) :
    m • defect E u s I t J M (FMat.outer x) = 0 := by
  have hy := hx.vecMul hm
  have hrx := hu.imp_right And.left
  have hry := hu.imp_right (fun h => h.2.vecMul h.1)
  rw [defect, smul_sub, sub_eq_zero, ← map_nsmul,
      pullW_outer, cl_outer E u _ _ hx hrx (.inl hp), cl_outer E u _ _ hy hry hp',
      map_nsmul, Pic.pull_cl, ← Line.pull_comp,
      row_comp_sub hx hm (.inl hs) (hrx.imp_right Or.inl)]

/-- The rank-one rule handles pure rows, provided their transforms
also meet the purity condition (or we double). Hence prove vanishing
by checking this just on generators. We keep a scope `K` here because
for main-color widths we want main-color generators. -/
lemma defect_induction (hm : AGSubst s t M) (m : ℕ)
    (hw : RawWidth t W) {K : Scope} (hs : W.In K) (hK : K ⊆ J)
    (hu : u^2 = -1 ∨ RealMatrix W ∧ RealMatrix M)
    (hp : ∀ c x, AGRow t c x → x.support ⊆ K → PureRow t x →
      (RealMatrix W → ∀ i, (x i).im = 0) →
      PureRow s (M.vecMul x) ∨ m = 2) :
    m • defect E u s I t J M W = 0 := by
  refine (hw.outer_induction hs
    (fun V => RawWidth t V ∧ m • defect E u s I t J M V = 0)
    ⟨.zero, by rw [defect_zero, smul_zero]⟩ ?_ ?_ ?_).2
  · rintro _ _ ⟨hv,d⟩ ⟨hv',d'⟩
    exact ⟨hv.add hv', by rw [defect_add hm hv hv', smul_add, d, d', add_zero]⟩
  · rintro _ ⟨hv,d⟩
    exact ⟨hv.neg, by rw [defect_neg hm hv, smul_neg, d, neg_zero]⟩
  · intro c x hx hxK hp₀ hr _
    have hp₁ : PureRow t x := fun i _ _ => hp₀ i
    exact ⟨hx.outer, defect_outer hm m hx (hxK.trans hK)
      (hu.imp_right fun h => ⟨hr h.1, h.2⟩) hp₁ (hp c x hx hxK hp₁ hr)⟩

lemma defect_even (hm : AGSubst s t M)
    (hw : AGWidth t W) (hs : W.In J) (hu : u^2 = -1) :
    defect E u s I t J M W = 0 := by
  obtain ⟨V, U, hv, hvK, hu', huJ, e⟩ := split_even hw hs
  have hV : defect E u s I t J M V = 0 := by
    rw [← one_nsmul (defect ..)]
    refine defect_induction hm 1 hv hvK (Finset.filter_subset ..) (.inl hu) ?_
    intro _ _ hx hxK _ _
    exact .inl (pure_of_E hm hx (fun _ hi => (Finset.mem_filter.mp (hxK hi)).2))
  rw [e, defect_add hm hv (hu'.add hu'), hV, zero_add, defect_add hm hu' hu',
    ← two_nsmul]
  exact defect_induction hm 2 hu' huJ (Finset.Subset.refl _) (.inl hu)
    (fun _ _ _ _ _ _ => .inr rfl)

lemma defect_vanish (hm : AGSubst s t M) (hw : RawWidth t W) (hs : W.In J)
    (hu : u^2 = -1 ∨ RealMatrix W ∧ RealMatrix M)
    (hp : PullOK s t M W) :
    defect E u s I t J M W = 0 := by
  by_cases hr : RealMatrix W ∧ RealMatrix M
  · rw [← one_nsmul (defect ..)]
    refine defect_induction hm 1 hw hs (Finset.Subset.refl _) hu ?_
    intro _ _ _ _ _ h
    exact .inl fun i _ _ => .inr (hr.2.vecMul (h hr.1) i)
  rcases hp with he | hr' | hc
  · exact defect_even hm he hs (hu.resolve_right hr)
  · exact (hr hr').elim
  · rw [← one_nsmul (defect ..)]
    refine defect_induction hm 1 hw hs (Finset.Subset.refl _) hu ?_
    intro _ _ _ _ hp _
    exact .inl (hp.vecMul hm hc)

end OAI.NumberTheory.BSD.AG.Grade

namespace OAI.NumberTheory.BSD.AG.Grade

open RankCircuits.EC (Geo)
open stage

lemma rel_of_cl_eq {E : Geo} {A : Type} [CommRing A] {t : Bool} {J : Scope}
    {L M : Line (stage E A t J)}
    (hc : Pic.cl L = Pic.cl M)
    (ho : L.pull (origin E A t J) = M.pull (origin E A t J)) :
    Rel L M := by
  obtain ⟨e⟩ := Pic.cl_eq.mp hc
  exact .of_iso e ho

public theorem grade [Curve.CoordAPI] [Curve.ThetaAPI] [Curve.TurnAPI] [Curve.CubeAPI] :
    GradeAPI where
  line_zero := @zero_line
  line_add_right E _ _ u t J W _ hv := by
    rw [line_impl, line_impl, line_impl, pattern_add_right _ _ _ _ hv]
  line_add_disjoint E _ _ u t J _ _ h := by
    rw [line_impl, line_impl, line_impl, pattern_add_disjoint _ _ _ h]
  line_congr E _ _ u t _ _ _ h := by
    rw [line_impl, line_impl, pattern_congr _ _ h]
  line_induction := @induction_line
  line_real := @real_line
  pull_line_origin := @origin_line
  line_single := @single_line
  pull_line_resize := @resize_line
  pull_line_change E _ _ _ _ u φ t J _ hu := change_line E u φ t J hu
  pull_line_proj_one := @proj_one_line
  rel_line_add E _ _ u _ J _ _ hw hv := by
    apply rel_of_cl_eq
    · rw [map_add, cl_add E u J hw hv]
    · simp [origin_line]
  rel_line_outer E _ _ u _ J _ _ hx hu hp := by
    apply rel_of_cl_eq
    · simpa only [one_nsmul] using cl_outer E u J 1 hx hu (.inl hp)
    · rw [origin_line, ← Line.pull_comp, row_comp_origin, Curve.θ_pull_zero]
  rel_line_two_outer E _ _ u _ J _ _ hx hu := by
    apply rel_of_cl_eq
    · rw [map_nsmul, two_nsmul, cl_add E u J hx.outer hx.outer, ← two_nsmul]
      exact cl_outer E u J 2 hx hu (.inr rfl)
    · rw [origin_line, Line.nsmul_pull, ← Line.pull_comp, row_comp_origin,
        Curve.θ_pull_zero, smul_zero]
  rel_pull_line_sub E _ _ u _ _ I _ _ _ hm hw hs hu hp := by
    apply rel_of_cl_eq
    · rw [← Pic.pull_cl, ← sub_eq_zero]
      exact defect_vanish hm hw hs hu hp
    · rw [← Line.pull_comp, sub_comp_origin, origin_line, origin_line]

end OAI.NumberTheory.BSD.AG.Grade
