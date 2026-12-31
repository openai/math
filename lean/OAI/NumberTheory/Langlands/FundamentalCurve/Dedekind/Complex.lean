module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind.Internal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind.Rays
public import Mathlib.Analysis.Complex.Basic

/-!
# Dedekind scalars

P2 recovery "Coefficients and exponents": [ℝ], [ℂ] represent Dedekind real
and complex numbers. Compatibility with arithmetic is witnessed by the interval
formula `arithmetic`, general for binary continuous operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind

open Sites CategoryTheory TopologicalSpace

variable {k : Type} [CommRing k] {D : Display k} {V : D.Psh} {X : D.Test}

/-- Brackets respect operations: pointwise evaluation. -/
def operate {M N T : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace T]
    (f : C(M × N, T)) (a : V ⟶ bracket D M) (b : V ⟶ bracket D N) :
    V ⟶ bracket D T :=
  mkAsec (fun _ v => ⟨f.comp ((curve a v).prodMk (curve b v))⟩) fun _ _ g v =>
    ULift.ext _ _ (ContinuousMap.ext fun x => by
      change f (curve a v (locMap g x), curve b v (locMap g x)) =
        f (curve a (rsec V g v) x, curve b (rsec V g v) x)
      rw [curve_res, curve_res])

def realPart (z : V ⟶ bracket D ℂ) : V ⟶ bracket D ℝ :=
  operate ⟨_, Complex.continuous_re.comp continuous_fst⟩ z z

def imagPart (z : V ⟶ bracket D ℂ) : V ⟶ bracket D ℝ :=
  operate ⟨_, Complex.continuous_im.comp continuous_fst⟩ z z

variable (V) in
def complexParts :
    (V ⟶ bracket D ℂ) ≃ (V ⟶ bracket D ℝ) × (V ⟶ bracket D ℝ) where
  toFun z := (realPart z, imagPart z)
  invFun p := operate ⟨_, Complex.equivRealProdCLM.symm.continuous⟩ p.1 p.2
  left_inv z := ext_asec fun _ v => ULift.ext _ _ (ContinuousMap.ext fun x =>
    Complex.equivRealProdCLM.symm_apply_apply (curve z v x))
  right_inv p := Prod.ext
    (ext_asec fun _ v => ULift.ext _ _ (ContinuousMap.ext fun x =>
      congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (curve p.1 v x, curve p.2 v x))))
    (ext_asec fun _ v => ULift.ext _ _ (ContinuousMap.ext fun x =>
      congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (curve p.1 v x, curve p.2 v x))))

variable [IsSite D]

variable (V) in
/-- [ℝ] classifies Dedekind cuts. -/
def real : (V ⟶ bracket D ℝ) ≃ Rays (Subpred V) :=
  (internalEquiv V ℝ).trans (Rays.presentation _)

theorem real_L (a : V ⟶ bracket D ℝ) (p : ℚ) (v : SAt V X) :
    ((real V a).L p).holds v ↔ ∀ x, p < curve a v x := .rfl

theorem real_R (a : V ⟶ bracket D ℝ) (q : ℚ) (v : SAt V X) :
    ((real V a).R q).holds v ↔ ∀ x, curve a v x < q := .rfl

variable (V) in
/-- [ℂ] classifies pairs of Dedekind cuts. -/
def complex : (V ⟶ bracket D ℂ) ≃ Rays (Subpred V) × Rays (Subpred V) :=
  (complexParts V).trans (Equiv.prodCongr (real V) (real V))

theorem complex_val (z : V ⟶ bracket D ℂ) :
    complex V z = (real V (realPart z), real V (imagPart z)) := rfl

variable (V) in
def literal (r : ℝ) : V ⟶ bracket D ℝ :=
  mkAsec (fun _ _ => ⟨.const _ r⟩) fun _ _ _ _ => rfl

theorem literal_true {U : Opens ℝ} {r : ℝ} (h : r ∈ U) :
    internalEquiv V ℝ (literal V r) U = ⊤ :=
  top_unique fun _ _ _ _ => h

theorem literal_false {U : Opens ℝ} {r : ℝ} (h : r ∉ U) :
    internalEquiv V ℝ (literal V r) U = ⊥ :=
  bot_unique fun _ _ hv => trivial_holds (fun x => h (hv x)) _ _

section Arithmetic

/-- Rational open rectangle. -/
structure Rect where
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ

def Rect.region (d : Rect) : Opens (ℝ × ℝ) :=
  ⟨Set.Ioo (d.p : ℝ) d.q ×ˢ Set.Ioo (d.r : ℝ) d.s, isOpen_Ioo.prod isOpen_Ioo⟩

private theorem rect_cover (W : Opens (ℝ × ℝ)) :
    (⨆ d : Rect, ⨆ (_ : d.region ≤ W), d.region) = W := by
  refine le_antisymm (iSup₂_le fun _ h => h) ?_
  rintro ⟨x, y⟩ h
  obtain ⟨u, v, ou, ov, hx, hy, sub⟩ := isOpen_prod_iff.mp W.isOpen x y h
  obtain ⟨p, q, hp, hq, sx⟩ := Rays.shrink (U := ⟨u, ou⟩) hx
  obtain ⟨r, s, hr, hs, sy⟩ := Rays.shrink (U := ⟨v, ov⟩) hy
  refine Opens.mem_iSup.mpr ⟨⟨p, q, r, s⟩, Opens.mem_iSup.mpr ⟨?_, ⟨hp, hq⟩, hr, hs⟩⟩
  exact fun _ h => sub ⟨sx (Set.Ioo_subset_Icc_self h.1), sy (Set.Ioo_subset_Icc_self h.2)⟩

/-- Interval formula. Apply to either ray for any rational threshold on the
output; this determines both sides of its cut in terms of the input cuts. -/
theorem arithmetic (f : C(ℝ × ℝ, ℝ)) (a b : V ⟶ bracket D ℝ) (U : Opens ℝ) :
    internalEquiv V ℝ (operate f a b) U =
      ⨆ d : Rect, ⨆ (_ : d.region ≤ Opens.comap f U),
        ((real V a).L d.p ⊓ (real V a).R d.q) ⊓ ((real V b).L d.r ⊓ (real V b).R d.s) := by
  let F := internalEquiv V _ (operate (.id _) a b)
  change F (Opens.comap f U) = _
  conv_lhs => rw [← rect_cover (Opens.comap f U)]
  simp only [map_iSup]
  refine iSup_congr fun d => iSup_congr fun _ => Subpred.ext fun X v => ?_
  simp only [Subpred.inf_holds, real_L, real_R, ← forall_and]
  exact Iff.rfl

end Arithmetic

end OAI.NumberTheory.Langlands.FundamentalCurve.Dedekind
