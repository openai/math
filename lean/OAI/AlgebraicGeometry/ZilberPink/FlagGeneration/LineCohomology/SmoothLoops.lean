module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LoopGenerators
public import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Smooth semialgebraic loop

Via Mathlib Bernstein approximation (unwrapped as a polynomial).
-/
open _root_.Topology Filter
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo

lemma tubeOpen {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {p : X × Y → Prop} (o : IsOpen {v | p v}) : IsOpen {x | ∀ y, p (x,y)} := by
  simpa [Set.image, Set.compl_ofPred] using
    (isClosedMap_fst_of_compactSpace _ o.isClosed_compl).isOpen_compl

def spin (n : ℕ) (f : C(I,ℂ)) (t : ℝ) : ℂ :=
  ∑ j : Fin (n+1),
    ((n.choose j.val : ℝ) * t ^ j.val * (1-t) ^ (n-j.val)) • f (bernstein.z j)

lemma spin_smooth (n f) : ContDiff ℝ 1 (spin n f) := by
  unfold spin; fun_prop

lemma spin_sa (n f) : SA Set.univ (spin n f) := by
  unfold spin; sadef

lemma spin_eq (n f) (t : I) : spin n f t = bernsteinApproximation n f t := by
  simp only [spin,bernsteinApproximation.apply,bernstein_apply]

open AffineMap

lemma spoke {U : Set ℂ} (o : IsOpen U) {x y : U} (c : Path.Homotopic.Quotient x y) :
    ∃ (p : Path x y) (f : ℝ → ℂ), Path.Homotopic.Quotient.mk p = c ∧
      (∀ t : I, f t = p t) ∧ ContDiff ℝ 1 f ∧ SA Set.univ f := by
  induction c with
  | mk p =>
    let f : C(I,ℂ) := ⟨_,continuous_subtype_val.comp p.continuous⟩
    have e : ∀ᶠ g : C(I,ℂ) in 𝓝 f, ∀ z : I × I,
        lineMap (f z.2) (g z.2) (z.1:ℝ) ∈ U :=
      (tubeOpen (o.preimage (show Continuous (fun v : C(I,ℂ) × I × I =>
          lineMap (f v.2.2) (v.1 v.2.2) (v.2.1:ℝ)) from by fun_prop))).mem_nhds (fun z => by
        simp [f])
    obtain ⟨n,h,r⟩ := (((bernsteinApproximation_uniform f).eventually e).and (eventually_gt_atTop 0)).exists
    let g := bernsteinApproximation n f
    have a : g 0 = f 0 := bernsteinApproximation.apply_zero ..
    have b : g 1 = f 1 := bernsteinApproximation.apply_one r.ne' _
    let q : Path x y :=
      { toFun t := ⟨g t,by simpa using h (1,t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (a.trans (congrArg Subtype.val p.source))
        target' := Subtype.ext (b.trans (congrArg Subtype.val p.target)) }
    refine ⟨q, spin n f, (Path.Homotopic.Quotient.eq.mpr ?_).symm,
      spin_eq _ _, spin_smooth .., spin_sa ..⟩
    refine ⟨{
      toFun z := ⟨lineMap (f z.2) (g z.2) (z.1:ℝ),h z⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => Subtype.ext (by simp; rfl)
      map_one_left := fun _ => Subtype.ext (by simp; rfl)
      prop' := ?_
    }⟩
    intro t j k
    apply Subtype.ext
    change lineMap (f j) (g j) (t:ℝ) = f j
    have gj : g j = f j := k.elim (fun e => e.symm ▸ a) (fun e => (show j=1 from e).symm ▸ b)
    simp [gj]
