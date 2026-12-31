module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.Intertwine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI

-- internal

/-!
# Asymptotic bounds for coefficient maps and error estimates

`qsym_poly`: quasilinear lower order term, polynomial control at
moderate inputs provided the metric value is near a temporal metric.

`Frozen` fields: CvJet convergence for the operators and wave coefficients.

Finally, `Frozen.dom_linF_J` and `Frozen.dom_linC_linF`:
gauge and constraint residual estimates in the presence of small errors
in the background. These express an approximate intertwining.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped PolyRel.Tactic

lemma qsym_poly (K : Scale)
    {x : ℋ (Data ℝ × (Option (Fin 4) → Ten ℝ))} (hx : K.Modt x)
    {g : Ten ℝ} (hg : Cv (x.2 none) g) (ht : Temporal (unpack g)) :
    K.PolyAt ⊤ qsym.low x := /-impl-/ by
  let E := Data ℝ × (Option (Fin 4) → Ten ℝ)
  have hj := Scale.PolyAt.id (n := ⊤) hx
  have hg0 := hj.snd.apply none
  have hd := ht.lorentz.det
  have hz := left_ne_zero_of_mul_eq_one (mul_normalizer ht)
  have hu := hg0.thenPost (.of_cv (invTen_cAt hd) hg) le_top
  have hr := hg0.thenPost (.of_cv (normalizer_cAt hd hz) hg) le_top
  let P : PolyRel E ℝ ℝ := {
    rel := fun _ f _ => K.PolyAt ⊤ f x
    zero := fun _ => .zero
    rat := fun _ => .const (.of_cv cv_const)
    add := fun h h' => h.add h'
    mul := fun h h' => h.mul h' }
  let z : E := 0
  have h1 (i) : P.rel 0 (fun y => y.1 i) (z.1 i) := hj.fst.apply i
  have h2 (k i) : P.rel 0 (fun y => y.2 k i) (z.2 k i) := (hj.snd.apply k).apply i
  have h3 (i) : P.rel 0 (fun y => invTen (y.2 none) i) (invTen (z.2 none) i) := hu.apply i
  have h4 : P.rel 0 (fun y => normalizer (y.2 none)) (normalizer (z.2 none)) := hr
  refine .pi fun i => ?_
  change P.rel 0 (fun y => qsym.low y i) (qsym.low z i)
  simp only [qsym, rhsLow]
  polyrel0

namespace Frozen

variable {k : ℕ∞} {x : ℋ (X 4)} {y : X 4} {g : ℋ TenF} {h : TenF}
    {s : ℋ Frozen} {t : Frozen}

lemma data_cvJet (ha : CvJet (k+1) s.a x t.a y)
    (hl : CvJet k s.lam x t.lam y) (hf : CvJet k s.f x t.f y) :
    CvJet k s.data x t.data y := /-impl-/ by
  apply CvJet.pi
  intro i
  cases i with
  | a i => exact (ha.lower le_self_add).apply i
  | da i b => exact (ha.pd i le_rfl).apply b
  | lam => exact hl
  | f i => exact hf.apply i

lemma input_cvJet (hg : CvJet (k+2) g x h y)
    (hs : CvJet k s.data x t.data y) :
    CvJet k (s.input g) x (t.input h) y := /-impl-/ by
  rw [show k+2 = k+1+1 from (add_assoc k 1 1).symm] at hg
  have h1 := hg.lower (l := k+1) le_self_add
  apply CvJet.pi
  intro i
  cases i with
  | g i => exact (h1.lower le_self_add).apply i
  | p j i => exact (h1.pd j le_rfl).apply i
  | q l j i => exact ((hg.pd j le_rfl).pd l le_rfl).apply i
  | data i => exact hs.apply i

lemma C_cvJet (hg : CvJet (k+1) g x h y) (ht : Temporal (unpack (h y)))
    (ha : CvJet k s.a x t.a y) :
    CvJet k (s.C g) x (t.C h) y := /-impl-/ by
  have hp : CvJet k (grad4 g) x (grad4 h) y := .pi fun i => hg.pd i le_rfl
  have hj := (hg.lower (l := k) le_self_add).prodMk (hp.prodMk ha)
  have hc : CAt k (fun (z : Ten ℝ × Four (Ten ℝ) × Aux ℝ) =>
      Raw.C z.1 (invTen z.1) z.2.1 z.2.2) (h y, grad4 h y, t.a y) := by
    polysmooth
    exact ((invTen_cAt ht.lorentz.det).lower le_top).comp (h y, grad4 h y, t.a y)
      (f := Prod.fst) contDiffAt_fst
  exact hj.smooth hc

lemma F_cvJet (hg : CvJet (k+2) g x h y) (ht : Temporal (unpack (h y)))
    (hs : CvJet k s.data x t.data y) :
    CvJet k (s.F g) x (t.F h) y := /-impl-/ by
  exact (input_cvJet hg hs).smooth
    ((Inp.localF_cAt (j := t.input h y) (Inp.good_of_temporal ht)).lower le_top)

lemma eWave_cvJet (hg : CvJet (k+2) g x h y) (ht : Temporal (unpack (h y)))
    (hs : CvJet k s.data x t.data y) :
    CvJet k (s.eWave g) x (t.eWave h) y := /-impl-/ by
  exact (input_cvJet hg hs).smooth ((Inp.eCoeff_cAt (j := t.input h y) ht).lower le_top)

lemma xWave_cvJet (hg : CvJet (k+2) g x h y) (ht : Temporal (unpack (h y)))
    (ha : CvJet (k+1) s.a x t.a y) :
    CvJet k (s.xWave g) x (t.xWave h) y := /-impl-/ by
  let base (u : Frozen) : Frozen := ⟨u.a, 0, 0⟩
  have hd : CvJet k (base s).data x (base t).data y :=
    data_cvJet ha (.const cv_const) (.const cv_const)
  exact (input_cvJet hg hd).smooth ((Inp.xCoeff_cAt (j := (base t).input h y) ht).lower le_top)

lemma cWave_cvJet (hg : CvJet (k+1) g x h y) (ht : Temporal (unpack (h y)))
    (ha : CvJet (k+1) s.a x t.a y) :
    CvJet k (s.cWave g) x (t.cWave h) y := /-impl-/ by
  let base (u : Frozen) : Frozen := ⟨u.a, 0, 0⟩
  have hd : CvJet k (base s).data x (base t).data y :=
    data_cvJet ha (.const cv_const) (.const cv_const)
  let jet (u : Frozen) (g : TenF) y :=
    Inp.mk (g y) (grad4 g y) 0 ((base u).data y)
  have hj : CvJet k (jet s g) x (jet t h) y := by
    apply CvJet.pi
    intro i
    cases i with
    | g i => exact (hg.lower le_self_add).apply i
    | p j i => exact (hg.pd j le_rfl).apply i
    | q => exact .const cv_const
    | data i => exact hd.apply i
  exact hj.smooth ((Inp.cCoeff_cAt (j := jet t h y) ht).lower le_top)

/-! ## Intertwining with errors in the background -/

open Filter Topology

variable {G : Gauge} {ell : ℋ ScalF} {w : ℋ TenF} {v : ℋ VecF}
    {a b c d : ℋ ℝ}
    (hg : G.Sym 3 g x 1 1) (ha : G.Sym 2 s.a x 1 1)
    (ht : Ev (Temporal (tensor g x))) (hs : G.Dom (temporalSize (tensor g x)) 1)
    (he : Ev (CAt 3 ell x)) (hz : Ev (Raw.z ∘ s.a =ᶠ[𝓝 x] grad4 ell))
    (hl : Ev (s.lam =ᶠ[𝓝 x] 0)) (hf : Ev (s.f =ᶠ[𝓝 x] 0))
    (hC : G.Sym 2 (s.C g) x 1 a)
    (hF : G.Sym 1 (s.F g) x 1 a)

include hg ha ht hs he hz hl hf hC hF

lemma dom_linF_J (hv : G.Sym 3 v x 1 b) (hc : G.Sym 1 (s.linC g (s.J g v)) x 1 c) :
    G.Dom (s.linF g (s.J g v) x) (|a*b| + |c|) := /-impl-/
  (Intertwine.Near.packaged hg ha ht hs he hz hl hf hC hF).gauge hv hc

lemma dom_linC_linF (hw : G.Sym 3 w x 1 b) (hc : G.Sym 2 (s.linC g w) x 1 c)
    (hd : G.Dom (s.linF g w x) d) :
    G.Dom (s.linC g (s.linF g w) x) (|a*b| + |c| + |d|) := /-impl-/
  (Intertwine.Near.packaged hg ha ht hs he hz hl hf hC hF).constraint hw hc hd

end Frozen

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
