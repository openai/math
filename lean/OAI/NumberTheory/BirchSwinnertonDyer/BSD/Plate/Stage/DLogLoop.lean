module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.DLogClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Difference
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes

/-!
# Loop periods by endpoints

Periods of logarithmic differentials, evaluated on arbitrary loops via
a continuous logarithm lift; proved using the degree −1 morphism
of diagrams `Dia.difference`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace Stage

open CategoryTheory Sing Dia
open scoped unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Stage X} {N : Stage Y} {x : X} {f : Y → X} {g : Y → ℂ}

/-- Suppose a closed differential pulls back to an exact form `dg`. To
evaluate its period on any loop admitting a path lift `q`, evaluate `g`
on the endpoints. -/
theorem evalLoop_per_of_exact (sm : N.Smooth M f) (hg : N.Smooth (Room ℂ) g)
    (ω : M.dR) (hω : M.dR.Cycle ω) (ex : N.pull M f ω.val = N.df g)
    (p : Path x x) (q : I → Y) (cq : Continuous q) (hq : ∀ t, f (q t) = p t) :
    evalLoop (.mk p) (M.per (M.dR.cl ω hω)) = g (q 1) - g (q 0) := by
  let u := sm.hom
  let c (t : I) := (M.smooth_const N (c:=q t)).hom
  have hc : c 0 ≫ u = c 1 ≫ u :=
    StageCat.ext fun _ => ((hq 0).trans p.source).trans ((hq 1).trans p.target).symm
  let w : (Glob.pull u).Fiber := (ω, ⟨N.fn g, fun y => (hg y).good_fn⟩)
  have hw := (DG.Hom.Fiber.cycle_iff (Glob.pull u) (x:=w)).mpr ⟨hω, N.dR_ext ex⟩
  let a : (pair u).ev Glob := (Glob.pull u).Fiber.cl w hw
  have h1 := Glob.period.natural (pairι u) a
  rw [ev_pairι, ev_pairι] at h1
  have h2 : M.per (M.dR.cl ω hω) =
      ((Sing.pull sm.continuous ℂ).fiberFst.H (Glob.period.ev (pair u) a)) := by
    dsimp only [a] at h1
    erw [DG.Hom.H_cl] at h1
    exact h1
  rw [h2]
  have h3 := evalLoop_difference_mk StageCat.space hc x p
    ⟨⟨⟨q,cq⟩,rfl,rfl⟩,hq⟩ (Glob.period.ev (pair u) a)
  refine h3.trans ?_
  rw [← Glob.period.natural]
  have h4 : (difference hc).eval Glob w =
      ((g (q 1)-g (q 0)) • 1 : M.dR) := by
    rw [eval_difference]
    apply M.dR_ext
    change M.pull N (fun _ => q 1) (N.fn g) - M.pull N (fun _ => q 0) (N.fn g) =
      (g (q 1)-g (q 0)) • 1
    rw [M.pull_fn, M.pull_fn, M.fn_const, M.fn_const, sub_smul]
  have h5 : (difference hc).ev Glob a =
      ((g (q 1)-g (q 0)) • M.dR.cl 1 M.dR_cycle_one) := by
    dsimp only [a]
    erw [Hom.ev_cl, ← DG.cl_smul]
    exact DG.cl_congr h4
  rw [h5]
  change bAtPt x (M.per _) = _
  rw [M.per_smul, M.per_one, bAtPt_smul, bAtPt_bOne, smul_eq_mul, mul_one]

theorem evalLoop_per (sm : N.Smooth M f) (hg : N.Smooth (Room ℂ) g)
    (ω : M.dR) (hω : M.dR.Cycle ω) (ex : N.pull M f ω.val = N.df g)
    {y z} (hy : f y = x) (hz : f z = x) (q : PathQ y z) :
    evalLoop ((q.push sm.continuous).cast hy.symm hz.symm)
      (M.per (M.dR.cl ω hω)) = g z - g y := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk q =>
    refine (evalLoop_per_of_exact sm hg ω hω ex
      ((q.map sm.continuous).cast hy.symm hz.symm) q q.continuous (fun _ => rfl)).trans ?_
    rw [q.source, q.target]

/-- Loop period of a logarithmic differential. -/
theorem SmoothUnit.evalLoop {o : X → ℂ} (h : M.SmoothUnit o)
    (p : Path x x) (q : I → ℂ) (cq : Continuous q)
    (hq : ∀ t, o (p t) = (q t).exp) :
    Sing.evalLoop (.mk p) (M.per h.cl) = q 1 - q 0 := by
  let S := Room ℂ
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  let T := S.cut U
  let l : X → U := fun y => ⟨o y,h.nz y⟩
  have sl : M.Smooth T l := (M.smooth_toCut_iff S U).mpr h.smooth
  have k : T.SmoothUnit Subtype.val := ⟨S.smooth_cut U, fun y => y.2⟩
  let e : ℂ → U := fun z => ⟨z.exp, Complex.exp_ne_zero _⟩
  have se : S.Smooth T e := (S.smooth_toCut_iff S U).mpr S.smooth_id.cexp
  have ex : S.pull T e k.omega.val = S.df (fun z => z) :=
    (se.pull_dLog k.smooth).trans S.smooth_id.dLog_cexp
  change Sing.evalLoop _ (M.per (k.pull sl).cl) = _
  rw [← k.pull_cl sl, per_dRPull, evalLoop_bPull]
  exact evalLoop_per_of_exact se S.smooth_id k.omega k.cycle ex (p.map sl.continuous)
    q cq (fun t => Subtype.ext (hq t).symm)

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
