module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsInverseCoordinates

/-!
# The inverse evaluation map and surjectivity on loops
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Transport Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
  {Y : BoundaryPair E ι}

open Polynomial

variable {P : Plain E (Option (J ι))} {b c : ℚ}

variable {D : MobiusBoundary P} {H : SeparatedDivisors Y P b c}

open Filter

private lemma rat_ev {X : Type} [TopologicalSpace X] (a : Arena X) {S : Hall}
    (s : X → S.Pt) (z : X → ℂ)
    (h : ∀ b, a.Rat (fun x => s x b)) (hz : a.Rat z)
    (p : Polynomial S.A) :
    a.Rat (fun x => ev (s x) (z x) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n b =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,ev_C,ev_X]
    exact (h b).mul (hz.pow _)

private lemma solve_fresh {p : P.H.Pt} {q : H.R.stage.H.Pt} (z k : ℂ)
    (e : H.R.stage.coord q = P.coord p ∘ some)
    (nz : z ≠ 0) (d : ev p z H.F ≠ 0) :
    H.fresh p z = k ↔ P.coord p none = (k - b) * ev q z H.R.roots.poly / z := by
  have w : ev p z H.F = ev q z H.R.roots.poly := by
    rw [H.eqF,ev_map,H.R.stage.injective_coord ((H.coord p).trans e.symm)]
  rw [SeparatedDivisors.fresh,← w,eq_div_iff nz,add_comm, ← eq_sub_iff_add_eq,div_eq_iff d]

private lemma through_strip {N : Type} [TopologicalSpace N] (a : Arena N)
    {κ : Type} [Finite κ] {Q : Plain E κ} (B : Q.Strip)
    (x : N → κ → ℂ) (z : N → ℂ)
    (h : ∀ i, a.Rat (fun t => x t i)) (hz : a.Rat z)
    (s : B.total.H.Pt) (hs : Q.coord (B.base.pt s) = x a.x) (hs' : s B.z = z a.x) :
    ∃ f : N → B.total.H.Pt, f a.x = s ∧
      ∀ᶠ t in a.near, ContinuousAt f t ∧ Q.coord (B.base.pt (f t)) = x t ∧ f t B.z = z t := by
  let v t := splice (x t) (z t)
  have w : B.total.coord s = v a.x := by
    rw [B.base_coord] at hs
    apply _root_.funext; rintro (_|i)
    · exact hs'
    · exact congrFun hs i
  have g (i) : a.Rat (fun t => v t i) := by
    cases i
    · exact hz
    · exact h _
  obtain ⟨f,-,hf⟩ := Arena.Rat.through B.total g (w ▸ B.total.good_coord s)
  refine ⟨f,B.total.injective_coord ((a.self hf).1.trans w.symm),?_⟩
  filter_upwards [hf] with t ht
  rw [B.base_coord,ht.1]
  exact ⟨ht.2,rfl,congrFun ht.1 none⟩

namespace EvaluationMaps

variable (A : EvaluationMaps D H)

include A in
lemma evF (t : D.out.total.H.Pt) : ev (D.out.base.pt t) (t D.out.z) H.F ≠ 0 := by
  exact ((A.map.good ..).mp ((D.good ..).mp (D.out.good_coord t)).2).1

lemma onto (t : D.out.total.H.Pt) (loop : Path (A.tuple t) (A.tuple t)) :
    ∃ p : Path t t, (p.map A.tuple.continuous).Homotopic loop := by
  let s := D.out.base.pt t
  let v := A.tuple t
  have h : H.R.W.Early v (P.coord s ∘ some) (t D.out.z) :=
    ⟨(A.tuple_here t).symm,fun i => (A.tuple_aux t i).symm⟩
  obtain ⟨z,x,ez,ex,rz,rx,m⟩ :=
    H.R.W.unroll v _ _ (D.zout_pt _) (D.denout_pt _) h
  have nz : z v ≠ 0 := ez.symm ▸ D.zout_pt t
  obtain ⟨q,rq,g⟩ := Arena.Rat.through H.R.stage rx (by
    change x v ∈ _
    rw [ex, ← H.coord]
    exact H.R.stage.good_coord _)
  let u w := (freshVal w - b) * ev (q w) (z w) H.R.roots.poly / z w
  let params w := splice (x w) (u w)
  have rp (i) : (field v).Rat (fun w => params w i) := by
    cases i
    · exact (((fresh_rat v).sub (.const _)).mul (rat_ev _ _ _ rq rz _)).div rz nz
    · exact rx _
  have ep : P.coord s = params v := by
    refine _root_.funext ?_
    rintro (_|i)
    · change _ = u v
      dsimp only [u]
      rw [ez]
      exact (solve_fresh _ _ (((field v).self g).1.trans ex) (D.zout_pt _) (A.evF t)).mp
        (A.tuple_fresh t).symm
    · exact congrFun ex.symm i
  obtain ⟨f,ef,r⟩ := through_strip _ D.out _ _ rp rz t ep ez.symm
  refine (field v).loop_section A.tuple f ?_ t ef loop
  filter_upwards [m,g,r] with w early gw hw
  have xw : P.coord (D.out.base.pt (f w)) ∘ some = x w := by rw [hw.2.1]; rfl
  refine ⟨hw.1, tuple_ext ?_ ?_ (fun i => ?_)⟩
  · rw [A.tuple_here,xw,hw.2.2]
    exact early.1
  · rw [A.tuple_fresh,
      solve_fresh _ _ (gw.1.trans xw.symm) (D.zout_pt _) (A.evF (f w)),
      hw.2.1, hw.2.2]; rfl
  · rw [A.tuple_aux,xw,hw.2.2]
    exact early.2 _
