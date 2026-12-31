module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpinPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSpin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ChartPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Gauge invariance of linearized rates (V E4.4)

`linRates_phys_lie`: infinitesimal periodic diffeomorphism, acting by
Lie derivative of the physical metric, gives zero variation of all four
rates. For V E4.4 this justifies the
gauge addition to prescribe constraint data while retaining control of
the invariants. Uses `VariationAPI` for the definition-independent reading
of the rates via an unnormalized periodic solution.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Extensions

open Ray Set _root_.Filter Topology

open scoped Accelerate FastAdditive

-- begin internal

open ChartPath

namespace GaugeProof
open scoped Est

/-! ## Linearized Poincaré covariance

If F takes X to a multiple of Y, then dF maps solutions of the
linearized equation to solutions, modulo the flow direction.
-/

section Projection

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Time-dependent field with unit time component adjoined. -/
def full (Y : ℝ × H → H) (q : ℝ × H) := ((1 : ℝ), Y q)

/-- Differential on a constant-time slice. -/
def slice (Y : ℝ × H → H) (q : ℝ × H) : H →L[ℝ] H :=
  fderiv ℝ (fun z => Y (q.1, z)) q.2

/-- `dF` projected along `full Y`. -/
def proj (Y : ℝ × H → H) (F : E → ℝ × H) (p u : E) : H :=
  (fderiv ℝ F p u).2 - (fderiv ℝ F p u).1 • Y (F p)

lemma proj_smul (Y : ℝ × H → H) (F : E → ℝ × H) (p : E) (c : ℝ) (u : E) :
    proj Y F p (c • u) = c • proj Y F p u := by
  unfold proj
  rw [map_smul, Prod.smul_fst, Prod.smul_snd, smul_sub, smul_eq_mul, mul_smul]

variable {X : E → E} {Y : ℝ × H → H} {F : E → ℝ × H}

lemma slice_eq {q} (hy : DifferentiableAt ℝ Y q) (w : H) :
    slice Y q w = fderiv ℝ Y q (0, w) :=
  fderiv_right hy w

lemma fderiv_full {q} (hy : DifferentiableAt ℝ Y q) (w : H) :
    fderiv ℝ (full Y) q (0, w) = (0, slice Y q w) := by
  rw [slice_eq hy]
  exact ((hasFDerivAt_const (1 : ℝ) _).prodMk hy.hasFDerivAt).fderiv_apply _

/-- Evolution of a section-to-section variation across a conjugacy.
See the `proj_deriv` paragraph. -/
theorem proj_deriv {p u : ℝ → E} {v : E} {t : ℝ}
    (hp : HasDerivAt p (X (p t)) t) (hu : HasDerivAt u v t)
    (hf : CAt 2 F (p t)) (hx : DifferentiableAt ℝ X (p t))
    (hy : DifferentiableAt ℝ Y (F (p t)))
    (he : ∀ᶠ x in 𝓝 (p t),
      fderiv ℝ F x (X x) = (fderiv ℝ F x (X x)).1 • full Y (F x)) :
    let x := p t
    HasDerivAt (fun s => proj Y F (p s) (u s))
      ((fderiv ℝ F x (X x)).1 • slice Y (F x) (proj Y F x (u t)) +
       proj Y F x (v - fderiv ℝ X x (u t))) t := by
  intro x
  let B q := fderiv ℝ F q (X q)
  have hfd := hf.diff (by decide)
  have hfd' := (hf.fderiv_c le_rfl).diff1
  have hb : DifferentiableAt ℝ B x := hfd'.clm_apply hx
  -- Differentiate conjugacy (he) in direction u.
  let K := fderiv ℝ B x (u t)
  have hk : K.2 = (B x).1 • fderiv ℝ Y (F x) (fderiv ℝ F x (u t)) + K.1 • Y (F x) := by
    have eq : (fun y => (B y).2) =ᶠ[𝓝 x] (fun y => (B y).1 • Y (F y)) :=
      he.mono fun _ h => congrArg Prod.snd h
    have hd := hb.hasFDerivAt.fst.smul (hy.hasFDerivAt.comp x hfd.hasFDerivAt)
    exact DFunLike.congr_fun (hb.hasFDerivAt.snd.unique (hd.congr_of_eventuallyEq eq)) (u t)
  -- Exchange the derivatives and insert the linearized defect w.
  let w := v - fderiv ℝ X x (u t)
  have hz : HasDerivAt (fun s => fderiv ℝ F (p s) (u s))
      (K + fderiv ℝ F x w) t := by
    unfold K B w
    rw [fderiv_eval hfd' hx, map_sub, add_assoc, add_sub_cancel,
      hf.isSymmSndFDerivAt (by simp)]
    exact (hfd'.hasFDerivAt.comp_hasDerivAt t hp).clm_apply hu
  -- Project. Time-speed variation (`K.1`) drops out.
  have hd : HasDerivAt (fun s => Y (F (p s)))
      ((B x).1 • fderiv ℝ Y (F x) (full Y (F x))) t := by
    rw [← map_smul, ← show B x = (B x).1 • _ from he.self_of_nhds]
    exact hy.along_path (hfd.along_path hp rfl) rfl
  have e : (0, proj Y F x (u t)) =
      fderiv ℝ F x (u t) - (fderiv ℝ F x (u t)).1 • full Y (F x) :=
    Prod.ext (by simp [full]) rfl
  rw [slice_eq hy, e, map_sub, map_smul]
  refine (hz.snd_val.sub (hz.fst_val.smul hd)).congr_deriv ?_
  rw [Prod.fst_add, Prod.snd_add, hk]
  unfold proj
  module

end Projection

/-! ## Action on driven squad

Lift the extended phase transformation. This also handles a nontrivial
time change on the ray: project all slow variations to the target
constant-time section.
-/

abbrev B := ℝ × Phase 3
abbrev U := ℝ × Squad

def base (p : U) : B := (p.1, p.2.1)
def D (g : GField) (v : Rates) (b : B) : Phase 3 := drive g v.κ b.1 b.2
def J (g : GField) (v : Rates) (p : U) : Squad := Squad.field g v p.1 p.2
def slow (p : U) (i : Fin 2) : B := (0, p.2.2.1 i)

def slowLift (g : GField) (v : Rates) (F : B → B) (p : U) (i : Fin 2) : Phase 3 :=
  Real.exp (-v.b i * ((F (base p)).1 - p.1)) •
    proj (D g v) F (base p) (slow p i)

/-- Map on extended squad states; g is the target metric. -/
def lift (g : GField) (v : Rates) (F : B → B) (α : B → ℝ) (p : U) : U :=
  let b' := F (base p)
  (b'.1, b'.2, slowLift g v F p,
    p.2.2.2 + α (base p) - v.ω * (b'.1 - p.1))

variable {g g₀ : GField} {v : Rates} {b : B} {p : U} {t : ℝ}
variable {F : B → B} {α : B → ℝ} {q : ℝ → U}

def speed (g₀ : GField) (v : Rates) (F : B → B) (b : B) : ℝ :=
  (fderiv ℝ F b (full (D g₀ v) b)).1

theorem dbase (h : HasDerivAt q (full (J g v) (q t)) t) :
    HasDerivAt (base ∘ q) (full (D g v) (base (q t))) t :=
  h.fst_val.prodMk h.snd_val.fst_val

theorem dslow (h : HasDerivAt q (full (J g v) (q t)) t)
    (hd : DifferentiableAt ℝ (D g v) (base (q t))) (i : Fin 2) :
    HasDerivAt (fun s => slow (q s) i)
      (fderiv ℝ (full (D g v)) (base (q t)) (slow (q t) i) - v.b i • slow (q t) i) t := by
  unfold slow
  rw [fderiv_full hd, Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero]
  exact (hasDerivAt_const t _).prodMk (hasDerivAt_pi.mp h.snd_val.snd_val.fst_val i)

/-- Conjugacy for ray speed and angle. -/
structure MapsD (g₀ g : GField) (v : Rates) (F : B → B) (α : B → ℝ) (b : B) : Prop where
  source : DifferentiableAt ℝ (D g₀ v) b
  target : DifferentiableAt ℝ (D g v) (F b)
  map_reg : CAt 2 F b
  angle_reg : DifferentiableAt ℝ α b
  ray : fderiv ℝ F b (full (D g₀ v) b) = speed g₀ v F b • full (D g v) (F b)
  angle : speed g₀ v F b * spin g (F b).1 (F b).2 =
    spin g₀ b.1 b.2 + fderiv ℝ α b (full (D g₀ v) b)

section Lift

variable (h : HasDerivAt q (full (J g₀ v) (q t)) t)
  (hm : ∀ᶠ b in 𝓝 (base (q t)), MapsD g₀ g v F α b)
include h hm

theorem dF : HasDerivAt (fun t => F (base (q t)))
    (speed g₀ v F (base (q t)) • full (D g v) (F (base (q t)))) t := by
  have ha := hm.self_of_nhds
  rw [← ha.ray]
  exact (ha.map_reg.diff (by decide)).hasFDerivAt.comp_hasDerivAt t (dbase h)

theorem dgap : HasDerivAt (fun t => (F (base (q t))).1 - (q t).1)
    (speed g₀ v F (base (q t)) - 1) t := by
  have hd := (dF h hm).fst_val.sub h.fst_val
  change HasDerivAt _ (_ • (1 : ℝ) - 1) t at hd
  rwa [smul_eq_mul, mul_one] at hd

theorem dslowLift (i : Fin 2) :
    let b := base (q t)
    let l := slowLift g v F (q t) i
    HasDerivAt (fun t => slowLift g v F (q t) i)
      (speed g₀ v F b • (slice (D g v) (F b) l - v.b i • l)) t := by
  intro b l
  have ha := hm.self_of_nhds
  have hx : DifferentiableAt ℝ (full (D g₀ v)) b :=
    (differentiableAt_const _).prodMk ha.source
  -- Project the original slow vector, then adjust the exponential weight.
  have hw := proj_deriv (dbase h) (dslow h ha.source i) ha.map_reg hx ha.target
    (hm.mono fun _ h => h.ray)
  dsimp only [Function.comp_apply] at hw
  rw [sub_sub_cancel_left, ← neg_smul, proj_smul] at hw
  have hd := ((dgap h hm).const_mul (-v.b i)).exp.smul hw
  have he (a s c : ℝ) (x y : Phase 3) :
      s • (a • y - c • (a • x)) =
      a • (s • y + -c • x) + (a * (-c * (s - 1))) • x := by module
  unfold l slowLift
  rw [map_smul, he]
  exact hd

theorem dangleLift :
    HasDerivAt (fun t => (lift g v F α (q t)).2.2.2)
      (speed g₀ v F (base (q t)) * (spin g (F (base (q t))).1 (F (base (q t))).2 - v.ω)) t := by
  have ha := hm.self_of_nhds
  have hd := ha.angle_reg.hasFDerivAt.comp_hasDerivAt t (dbase h)
  rw [mul_sub, ha.angle]
  have he (x y s c : ℝ) : x + y - s * c = (x - c + y) - c * (s - 1) := by ring
  rw [he]
  exact (h.snd_val.snd_val.snd_val.add hd).sub ((dgap h hm).const_mul _)

theorem dlift : HasDerivAt (fun t => lift g v F α (q t))
    (speed g₀ v F (base (q t)) • full (J g v) (lift g v F α (q t))) t := by
  have hf := dF h hm
  exact hf.fst_val.prodMk (hf.snd_val.prodMk
    ((hasDerivAt_pi.mpr (dslowLift h hm)).prodMk (dangleLift h hm)))

end Lift

/-- Lift of phase and spin conjugacy to squad dynamics. -/
theorem dlift_point
    (hm : ∀ᶠ b in 𝓝 (base p), MapsD g₀ g v F α b)
    (hd : DifferentiableAt ℝ (lift g v F α) p) :
    fderiv ℝ (lift g v F α) p (full (J g₀ v) p) =
      speed g₀ v F (base p) • full (J g v) (lift g v F α p) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ → U, HasDerivAt q (full (J g₀ v) p) 0 ∧ p = q 0 :=
    ⟨_, hasDerivAt_affine p _ 0, by simp⟩
  exact (hd.hasFDerivAt.comp_hasDerivAt 0 hq).unique (dlift hq hm)

theorem lift_id (g : GField) (v : Rates) (p : U) (h : α (base p) = 0) :
    lift g v id α p = p := by
  unfold base at h
  unfold lift slowLift
  simp [proj, h, slow, base]

theorem D_shift {L : ℝ} (hg : Periodic g L) (v : Rates) (b : B) :
    D g v (b + (L, 0)) = D g v b := by
  unfold D
  rw [Prod.fst_add, Prod.snd_add, add_zero, hg.drive v.κ b.1]

theorem J_shift {L : ℝ} (hg : Periodic g L) (v : Rates) (p : U) :
    J g v (p + (L, 0)) = J g v p := by
  unfold J
  rw [Prod.fst_add, Prod.snd_add, add_zero, hg.field v p.1]

theorem lift_shift {L : ℝ} (hg : Periodic g L)
    (h : ∀ b, F (b + (L, 0)) = F b + (L, 0) ∧ α (b + (L, 0)) = α b)
    (v : Rates) (p : U) :
    lift g v F α (p + (L, 0)) = lift g v F α p + (L, 0) := by
  have he : base (p + (L, 0)) = base p + (L, 0) := rfl
  unfold lift slowLift
  simp [proj, he, h, fderiv_of_shift (fun b => (h b).1), slow, D_shift hg]

theorem lift_reg {F : ℝ → B → B} {α : ℝ → B → ℝ}
    (hf : CAt 3 (Function.uncurry F) (t, base p))
    (ha : CAt 2 (Function.uncurry α) (t, base p))
    (hd : CAt 2 (D g v) (F t (base p))) :
    CAt 2 (fun z => lift g v (F z.1) (α z.1) z.2) (t, p) := by
  have hx : CAt 2 (fun z => (z.1, base z.2)) (t, p) := by unfold base; est
  have hf' : CAt 2 (fun z => F z.1 (base z.2)) (t, p) :=
    hx.thenPost (hf.lower (by decide))
  have hD := hf'.thenPost hd
  have ha' : CAt 2 (fun z => α z.1 (base z.2)) (t, p) := hx.thenPost ha
  have hfd : CAt 2 (fun z => fderiv ℝ (F z.1) (base z.2)) (t, p) :=
    hx.thenPost (hf.fderiv_snd le_rfl)
  have hs (i) : CAt 2 (fun z => slowLift g v (F z.1) z.2 i) (t, p) := by
    unfold slowLift proj slow
    est
  have hs' : CAt 2 (fun z => slowLift g v (F z.1) z.2) (t, p) := contDiffAt_pi.mpr hs
  unfold lift
  dsimp only
  est

/-! ## Deducing the linearized invariance -/

/-- One-parameter variation `G` of `g` (velocity `h`) with a family
of conjugacies in the sense of `MapsD`, equivariant under the period
translation in time; hypotheses around the marked orbit suffice for
the local conditions. -/
structure Symmetry (g : GField) (L : ℝ) (m : Mark) (h : GField)
    (G : ℝ → GField) (F : ℝ → B → B) (α : ℝ → B → ℝ) : Prop where
  start : G 0 = g
  regG (t : ℝ) : CAt 3 (Function.uncurry G) (0, m.x t)
  derivG (t : ℝ) : ∀ᶠ x in 𝓝 (m.x t), HasDerivAt (fun s => G s x) (h x) 0
  startF : F 0 = id
  startA (t : ℝ) : ∀ᶠ b in 𝓝 (t, m.z t), α 0 b = 0
  shift (s : ℝ) (b : B) :
    F s (b + (L, 0)) = F s b + (L, 0) ∧ α s (b + (L, 0)) = α s b
  maps (t : ℝ) :
    CAt 3 (Function.uncurry F) (0, t, m.z t) ∧
    CAt 2 (Function.uncurry α) (0, t, m.z t) ∧
    ∀ᶠ w in 𝓝 (0, t, m.z t), MapsD (G w.1) g m.v (F w.1) (α w.1) w.2

theorem D_reg {k : ℕ∞} (hg : TemporalAt (k+1) g (event b.1 b.2))
    (hp : b.2.2 ≠ 0) (v : Rates) : CAt k (D g v) b :=
  drive_cAt hg.smooth hg.temporal hp _

-- Enlarge source space once more by the variation parameter.

def JJ (G : ℝ → GField) (m : Mark) (w : ℝ × U) : ℝ × U :=
  (0, full (J (G w.1) m.v) w.2)

def psi (g : GField) (m : Mark) (F : ℝ → B → B) (α : ℝ → B → ℝ) (w : ℝ × U) : U :=
  lift g m.v (F w.1) (α w.1) w.2

def pt (m : Mark) (t : ℝ) : U := (t, m.a t)

section
variable {L : ℝ} {m : Mark} {h : GField} {G : ℝ → GField}
  {F : ℝ → B → B} {α : ℝ → B → ℝ}

local notation "Ψ" => psi g m F α

variable (mark : IsMark g L m) (dom : MarkDomain g L)
  (hs : Symmetry g L m h G F α)

include mark dom

lemma J_deriv (t : ℝ) :
    DifferentiableAt ℝ (J g m.v) (pt m t) ∧
    ∀ u, slice (J g m.v) (pt m t) u = Squad.lin g m t (0, u) := by
  have hg := dom.good _ (mark.mem t)
  let f (p : ℝ × Rates × Squad) := Squad.field g p.2.1 p.1 p.2.2
  have hf : CAt 1 f (t, m.v, m.a t) :=
    Squad.field_cAt hg.smooth hg.temporal (mark.neg t).ne _
  constructor
  · exact hf.diff1.comp (f := fun p : U => (p.1, m.v, p.2)) (pt m t)
      (differentiableAt_fst.prodMk ((differentiableAt_const _).prodMk differentiableAt_snd))
  · exact fderiv_right hf.right.diff1

include hs

lemma JJ_deriv (t : ℝ) :
    DifferentiableAt ℝ (JJ G m) (0, pt m t) ∧
    fderiv ℝ (JJ G m) (0, pt m t) (1, 0) = (0, 0, forcing g m h t) := by
  have hg := dom.good _ (mark.mem t)
  have ht : Temporal (G 0 (m.x t)) := hs.start.symm ▸ hg.temporal
  have hc : CAt 1 (JJ G m) (0, pt m t) :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk
      ((show CAt 1 (fun w => (w.1, m.v, w.2)) ((0 : ℝ), pt m t) from
        contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)).thenPost
          (Squad.field_cAt_joint (hs.regG t) ht (mark.neg t).ne _)))
  have hh := forcing_path (mark.neg t).ne hg.temporal hg.smooth (hs.regG t)
    (Eventually.of_forall (congrFun hs.start)) (hs.derivG t)
  refine ⟨hc.diff1, ?_⟩
  rw [← fderiv_left hc.diff1]
  have hd : HasDerivAt (fun s => JJ G m (s, pt m t)) (0, 0, forcing g m h t) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const _ (1 : ℝ)).prodMk hh)
  exact hd.deriv

lemma reg_psi (t : ℝ) : CAt 2 Ψ (0, pt m t) := by
  refine lift_reg (hs.maps t).1 (hs.maps t).2.1 ?_
  rw [hs.startF]
  exact D_reg (dom.good _ (mark.mem t)) (mark.ne t) _

lemma psi_zero (t : ℝ) :
    Ψ (0, pt m t) = pt m t ∧
      ∀ u, fderiv ℝ Ψ (0, pt m t) (0, u) = u := by
  have hb : ContinuousAt base (pt m t) := continuousAt_fst.prodMk continuousAt_snd.fst
  have he : (fun p => Ψ (0, p)) =ᶠ[𝓝 (pt m t)] id := by
    filter_upwards [hb.eventually (hs.startA t)] with p hp
    rw [psi, hs.startF]
    exact lift_id _ _ _ hp
  refine ⟨he.eq_of_nhds, fun u => ?_⟩
  rw [← fderiv_right ((reg_psi mark dom hs t).diff (by decide)), he.fderiv_eq, fderiv_id]
  rfl

lemma equiv_psi (t : ℝ) :
    ∀ᶠ w in 𝓝 (0, pt m t),
      fderiv ℝ Ψ w (JJ G m w) =
        (fderiv ℝ Ψ w (JJ G m w)).1 • full (J g m.v) (Ψ w) := by
  have hc : ContinuousAt (fun w => (w.1, base w.2)) ((0 : ℝ), pt m t) :=
    continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_snd.snd.fst)
  filter_upwards [(reg_psi mark dom hs t).ev (by decide),
    hc.eventually (hs.maps t).2.2.eventually_nhds] with ⟨s, p⟩ hr hm
  have hl := dlift_point (g₀ := G s) (g := g) (v := m.v) (p := p)
    (F := F s) (α := α s)
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hm)
    (hr.right.diff (by decide))
  have hj : fderiv ℝ Ψ (s, p) (JJ G m (s, p)) =
      speed (G s) m.v (F s) (base p) • full (J g m.v) (Ψ (s, p)) := by
    rw [JJ, ← fderiv_right (hr.diff (by decide))]
    exact hl
  rw [hj, Prod.smul_fst, full, smul_eq_mul, mul_one]

def variation (g : GField) (m : Mark) (Ψ' : ℝ × U → U) (t : ℝ) : Squad :=
  proj (J g m.v) Ψ' (0, pt m t) (-(1, 0))

local notation "δ" => variation g m Ψ

lemma var_deriv (t : ℝ) :
    HasDerivAt δ (Squad.lin g m t (0, δ t) + forcing g m h t) t := by
  obtain ⟨hx, hdu⟩ := JJ_deriv mark dom hs t
  obtain ⟨hy, hdj⟩ := J_deriv mark dom t
  obtain ⟨hz, hz'⟩ := psi_zero mark dom hs t
  -- Take source curve = marked squad at parameter 0;
  -- variation vector = constant `-∂s`.
  have hp : HasDerivAt (fun t => (0, pt m t)) (JJ G m (0, pt m t)) t := by
    simp only [JJ, hs.start]
    have hpt := (hasDerivAt_id' t).prodMk (mark.deriv t)
    exact (hasDerivAt_const t (0 : ℝ)).prodMk hpt
  have hd := proj_deriv hp (hasDerivAt_const t (-(1, 0))) (reg_psi mark dom hs t) hx
    (by rwa [hz]) (equiv_psi mark dom hs t)
  have ht : (fderiv ℝ Ψ (0, pt m t) (JJ G m (0, pt m t))).1 = 1 := by
    rw [JJ, hz']
    rfl
  dsimp only at hd
  refine hd.congr_deriv (congrArg₂ (· + ·) ?_ ?_)
  · rw [ht, one_smul, hz, hdj]
    rfl
  · rw [map_neg, hdu, zero_sub, neg_neg, proj, hz', zero_smul, sub_zero]

lemma var_periodic : Function.Periodic δ L := by
  have he (w) : Ψ (w + (0, L, 0)) = Ψ w + (L, 0) := by
    rcases w with ⟨s, p⟩
    rw [Prod.mk_add_mk, add_zero]
    exact lift_shift dom.periodic (hs.shift s) _ _
  intro t
  unfold variation proj
  have hp : ((0 : ℝ), pt m (t+L)) = (0, pt m t) + (0, L, 0) := by
    simp [pt, mark.periodic t, Prod.mk_add_mk]
  rw [hp, he, J_shift dom.periodic, fderiv_of_shift he]

theorem symmetry_rates (hh : COn 2 h (tube 0.3)) : linRates g L m h = 0 :=
  response_v_unique mark dom (continuous_forcing mark dom hh)
    ⟨0, δ⟩
    (fun t _ => (var_deriv mark dom hs t).hasDerivWithinAt)
    (by simpa using var_periodic mark dom hs 0)

end

/-! ## Ray conjugacy for a chart map

With ordinary (unscaled) momentum, `Ray.extMap` transforms the
momentum by inverse transpose. To respect the scaling in `drive`, add
a dilation for the change in clock.
-/

def evt (b : B) := event b.1 b.2

def reweight (κ : ℝ) (F : B → B) (b : B) : B :=
  ((F b).1, dil (Real.exp (κ * ((F b).1 - b.1))) (F b).2)

def R (a : ℝ) (b : B) : B := (b.1, dil a b.2)
def D₀ (g : GField) (b : B) : B := (1, rhs g 0 b.1 b.2)

def scale (κ τ : ℝ) (b : B) : B := R (Real.exp (κ * (b.1 - τ))) b

lemma scale_ray {q : ℝ → B} {c : ℝ} (hq : HasDerivAt q (c • D₀ g (q 0)) 0)
    (v : Rates) (τ : ℝ) :
    HasDerivAt (fun t => scale v.κ τ (q t))
      (c • full (D g v) (scale v.κ τ (q 0))) 0 := by
  have he := ((hq.fst_val.sub_const τ).const_mul v.κ).exp
  simp only [D₀, Prod.smul_fst, smul_eq_mul, mul_one] at he
  refine hq.fst_val.prodMk ?_
  change HasDerivAt _ (c • drive _ _ _ (dil _ _)) _
  rw [drive_dil _ _ _ _ (Real.exp_pos _), drive_eq_rhs,
    ← dilMap_eq, ← map_smul, smul_add, smul_smul]
  exact deriv_dil_path hq.snd_val (he.congr_deriv (by ring))

/-- Rescale corresponding ordinary rays to driven rays. `τ` is
an arbitrary anchor time on both sides; the net change of scale
across `F` uses only the clock difference. -/
lemma reweight_deriv {c : ℝ} (v : Rates)
    (hR : ∀ b a, 0 < a → F (R a b) = R a (F b))
    (hf : DifferentiableAt ℝ F b)
    (hf' : DifferentiableAt ℝ (reweight v.κ F) b)
    (hm : fderiv ℝ F b (D₀ g₀ b) = c • D₀ g (F b)) :
    fderiv ℝ (reweight v.κ F) b (full (D g₀ v) b) =
      c • full (D g v) (reweight v.κ F b) := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ → B, HasDerivAt q (D₀ g₀ b) 0 ∧ b = q 0 :=
    ⟨_, hasDerivAt_affine b _ 0, by simp⟩
  let S := scale v.κ (q 0).1
  have comm (b) : reweight v.κ F (S b) = S (F b) := by
    unfold S reweight scale
    rw [hR _ _ (Real.exp_pos _)]
    dsimp only [R]
    rw [← dil_mul, ← Real.exp_add, ← mul_add, sub_add_sub_cancel]
  have he : S (q 0) = q 0 := by simp [S, scale, R, dil_one]
  have hx : HasDerivAt (fun t => S (q t)) (full (D g₀ v) (q 0)) 0 :=
    (scale_ray (hq.congr_deriv (one_smul ℝ _).symm) v (q 0).1).congr_deriv
      ((one_smul ℝ _).trans (congrArg _ he))
  have hy := hf'.along_path hx he
  simp only [comm] at hy
  rw [← show S (F (q 0)) = reweight v.κ F (q 0) by rw [← comm, he]]
  exact hy.unique (scale_ray ((hf.along_path hq rfl).congr_deriv hm) v _)

section Chart
variable {φ : X 4 → X 4}

def chartF (g : GField) (φ : X 4 → X 4) :=
  extMap (pullMetric φ g) φ

def chartM (g : GField) (φ : X 4 → X 4) (b : B) :=
  twist (g (φ (evt b))) (jac φ (evt b)) b.2.2 (chartF g φ b).2.2

def chartA (g : GField) (φ : X 4 → X 4) (b : B) :=
  twistAngle (chartM g φ b)

lemma chartF_R (g : GField) (φ : X 4 → X 4) (b : B) (a : ℝ) (ha : 0 < a) :
    chartF g φ (R a b) = R a (chartF g φ b) := by
  have hc := cov_dil (pullMetric φ g (evt b)) 0 ha.le b.2.2
  rw [mul_zero] at hc
  unfold chartF extMap R dil Ray.momentum
  dsimp only
  rw [show event b.1 (b.2.1, a • b.2.2) = evt b from rfl, Pi.zero_apply,
    hc, Mat.mv_smul, X.tail_smul]
  rfl

lemma chartA_R (g : GField) (φ : X 4 → X 4) (b : B) (a : ℝ) (ha : 0 < a) :
    chartA g φ (R a b) = chartA g φ b := by
  unfold chartA chartM
  rw [chartF_R _ _ _ a ha]
  exact congrArg twistAngle (twist_smul ha.ne' ha.ne' ..)

lemma chart_maps
    (hg₀ : TemporalAt 2 (pullMetric φ g) (evt b)) (hg : TemporalAt 2 g (φ (evt b)))
    (hφ : CAt 2 φ (evt b)) (hj : (jac φ (evt b)).det ≠ 0)
    (hp : b.2.2 0 ≠ 0) (hq : (chartF g φ b).2.2 0 ≠ 0)
    (hpos : 0 < (jac φ (evt b)).mv (velocity (pullMetric φ g) 0 b.1 b.2) 0)
    (hok : TwistOK (chartM g φ b))
    (hf : CAt 2 (reweight v.κ (chartF g φ)) b)
    (ha : DifferentiableAt ℝ (chartA g φ) b) :
    MapsD (pullMetric φ g) g v (reweight v.κ (chartF g φ)) (chartA g φ) b := by
  let F := reweight v.κ (chartF g φ)
  let c := (jac φ (evt b)).mv (event 1 (rhs (pullMetric φ g) 0 b.1 b.2)) 0
  have hp' : b.2.2 ≠ 0 := fun h => hp (congrFun h _)
  have hq' : (F b).2.2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (fun h => hq (congrFun h _))
  have hg' : TemporalAt 2 g (evt (F b)) := by
    rw [show evt (F b) = φ (evt b) from X.cons_tail _]
    exact hg
  have hfr : CAt 1 (chartF g φ) b := extMap_reg (hg₀.of_le (by decide)) hp' hφ hj
  have hd := extMap_rhs (good_null.mpr ⟨hg₀, hp'⟩) hφ hg rfl rfl hpos
  have hd' := reweight_deriv (g₀ := pullMetric φ g) (g := g) (c := c) v
    (chartF_R g φ) hfr.diff1 (hf.diff (by decide)) (by
      rw [D₀, D₀, Prod.smul_mk, smul_eq_mul, mul_one]
      exact hd)
  have hs : speed (pullMetric φ g) v F b = c := by
    unfold speed F
    rw [hd']
    exact mul_one _
  refine ⟨(D_reg hg₀ hp' v).diff1, (D_reg hg' hq' v).diff1, hf, ha, ?_, ?_⟩
  · rw [← hs] at hd'
    exact hd'
  · change speed _ v F b * spin g _ (dil _ _) = _
    rw [hs, spin_dil _ _ hq (Real.exp_pos _), full, D,
      fderiv_drive_zeroHom _ (chartA_R g φ b)]
    exact spin_pull hg hg₀ hφ hj hpos hp hq hok

end Chart

/-! ## Infinitesimal diffeomorphism -/

section Lie

def pathG (g : GField) (V : X 4 → X 4) (s : ℝ) := pullMetric (step V s) g

def pathF (g : GField) (V : X 4 → X 4) (v : Rates) (s : ℝ) :=
  reweight v.κ (chartF g (step V s))

def pathA (g : GField) (V : X 4 → X 4) (s : ℝ) :=
  chartA g (step V s)

variable {V : X 4 → X 4}

lemma pathG_zero (g V) : pathG g V 0 = g := by
  rw [pathG, step_zero, pullMetric_id]

lemma f_zero (g V) : chartF g (step V 0) = id := by
  funext b
  rw [chartF, step_zero]
  simp [extMap, Ray.momentum, cov, event, jac_id, Mat.inv_one, Mat.tp_one, Mat.one_mv]

lemma pathF_zero (g V v) : pathF g V v 0 = id := by
  funext b
  simp [pathF, f_zero, reweight, dil]

lemma m_zero (hg : Temporal (g (evt b))) :
    chartM g (step V 0) b = Mat.one 2 := by
  rw [chartM, f_zero, step_zero, jac_id]
  exact twist_one hg _

/-- Local part of `Symmetry` for the Lie case. All relevant maps are
jointly regular in parameter and phase-time near `o = (0,b)`; all
required nondegeneracy conditions are open (or open within symmetric
forms) and hold at o since there we have the identity. -/
lemma path_local (v : Rates) (h : CAt 4 V (evt b)) (hg : TemporalAt 3 g (evt b))
    (hp : b.2.2 0 ≠ 0) :
    CAt 3 (Function.uncurry (pathF g V v)) (0, b) ∧
    CAt 2 (Function.uncurry (pathA g V)) (0, b) ∧
    ∀ᶠ w in 𝓝 (0, b),
      MapsD (pathG g V w.1) g v (pathF g V v w.1) (pathA g V w.1) w.2 := by
  let T := ℝ × B
  let o : T := (0, b)
  let m (w : T) := pathG g V w.1 (evt w.2)
  let y (w : T) := step V w.1 (evt w.2)
  let j (w : T) := jac (step V w.1) (evt w.2)
  let p (w : T) := w.2.2.2
  let f (w : T) := chartF g (step V w.1) w.2
  let M (w : T) := chartM g (step V w.1) w.2
  have hx : CAt 3 (fun w => (w.1, evt w.2)) o := contDiffAt_fst.prodMk
    (CAt.thenPost contDiffAt_snd ((event_reg _ _).lower le_top))
  have hm : CAt 3 m o := hx.thenPost (path_reg h hg.smooth)
  have hy : CAt 3 y o := hx.thenPost ((step_reg h).lower (by decide))
  have hj : CAt 3 j o := hx.thenPost (jac_step_reg h)
  have hp' : CAt 3 p o := contDiffAt_snd.snd.snd
  have ht : Temporal (m o) := by change Temporal (pathG g V 0 _); rw [pathG_zero]; exact hg.temporal
  have hg' : TemporalAt 3 g (y o) := by change TemporalAt 3 g (step V 0 _); rwa [step_zero]
  have hr : 0 < radicand (m o) 0 (p o) := (radicand_zero_pos ht).mpr (fun e => hp (congrFun e _))
  have ej : j o = Mat.one 4 := by simp [j, o, step_zero, jac_id]
  have hjd : (j o).det ≠ 0 := by rw [ej, Mat.det_one]; exact one_ne_zero
  have ef : f o = b := congrFun (f_zero g V) b
  -- Regularity for velocity and push; in particular twist is in the
  -- trivial branch at o.
  have hmp : CAt 3 (fun w => (m w, (0 : ℝ), p w)) o :=
    hm.prodMk (contDiffAt_const.prodMk hp')
  have hv : CAt 3 (fun w => (j w).mv (vel (m w) 0 (p w))) o :=
    hj.mv (hmp.thenPost ((vel_reg ht hr).lower le_top))
  have hf : CAt 3 f o := by
    have hc : CAt 3 (fun w => cov (m w) 0 (p w)) o := hmp.thenPost ((cov_reg ht hr).lower le_top)
    change CAt 3 (fun w => (y w 0, X.tail (y w),
      X.tail ((j w).inv.tp.mv (cov (m w) 0 (p w))))) o
    est
  have hq : (f o).2.2 0 ≠ 0 := ef.symm ▸ hp
  have hM : CAt 3 M o :=
    CAt.thenPost ((hy.thenPost hg'.smooth).prodMk (hj.prodMk (hp'.prodMk hf.snd.snd)))
      ((twist_cAt hg'.temporal ht hp hq).lower le_top)
  have ho : TwistOK (M o) :=
    (show M o = Mat.one 2 from m_zero hg.temporal).symm ▸ TwistOK.one
  have ha : CAt 3 (Function.uncurry (pathA g V)) o :=
    hM.thenPost ((twistAngle_cAt ho.cos).lower le_top)
  have hF : CAt 3 (Function.uncurry (pathF g V v)) o := by
    change CAt 3 (fun w => ((f w).1,
      dil (Real.exp (v.κ * ((f w).1 - w.2.1))) (f w).2)) o
    unfold dil
    est
  refine ⟨hF, ha.lower (by decide), ?_⟩
  -- Gather the `chart_maps` hypotheses on a neighborhood.
  have hpos : 0 < (j o).mv (vel (m o) 0 (p o)) 0 := by
    rw [ej, Mat.one_mv]; exact vel_pos ht hr
  filter_upwards [
    hm.continuousAt.eventually ht.eventually,
    hy.continuousAt.eventually (hg'.eventually (by decide)),
    hx.continuousAt.eventually ((step_reg h).ev (by decide)),
    hj.det.continuousAt.eventually_ne hjd,
    (contDiffAt_pi.mp hp' 0).continuousAt.eventually_ne hp,
    (contDiffAt_pi.mp hf.snd.snd 0).continuousAt.eventually_ne hq,
    (contDiffAt_pi.mp hv 0).continuousAt.eventually (lt_mem_nhds hpos),
    hM.continuousAt.eventually ho.eventually,
    hF.ev (by decide), ha.ev (by decide)]
    with ⟨s, u⟩ htemp ht hc hj hp hq hv ho hf ha
  have hm₀ : MetricAt 3 (pathG g V s) (evt u) := ht.metricAt.pull hc.right hj
  have ht₀ := TemporalAt.of_metricAt hm₀ (htemp hm₀.symm.self_of_nhds)
  exact chart_maps (φ := step V s) (ht₀.of_le (by decide)) (ht.of_le (by decide))
    (hc.right.lower (by decide)) hj hp hq hv ho (hf.right.lower (by decide))
    (ha.right.diff (by decide))

lemma path_shift {L : ℝ} (hg : Periodic g L) (h : Periodic V L) (v : Rates) (s : ℝ) (b : B) :
    pathF g V v s (b + (L, 0)) = pathF g V v s b + (L, 0) ∧
      pathA g V s (b + (L, 0)) = pathA g V s b := by
  let φ := step V s
  let a := X.cons L (0 : X 3)
  have he : evt (b + (L, 0)) = evt b + a := X.cons_add ..
  have hc (x) : φ (x+a) = φ x + a := by unfold φ step; rw [h x, add_right_comm]
  have hj := jac_of_shift hc
  have hm (x) : pullMetric φ g (x+a) = pullMetric φ g x := by
    rw [pullMetric, hc, hg _, hj]; rfl
  have hf : chartF g φ (b + (L, 0)) = chartF g φ b + (L, 0) := by
    unfold chartF extMap Ray.momentum
    unfold evt at he
    dsimp only
    rw [he, hc, hj, hm]
    simp [a]
  unfold φ at hc hj hf
  constructor
  · unfold pathF reweight
    rw [hf]
    simp
  · unfold pathA chartA chartM
    rw [hf, he, hc, hj, hg _]
    simp

end Lie

end GaugeProof

open GaugeProof

-- end internal

/-! ## Results -/

variable {g : GField} {L : ℝ} {m : Mark}
  (mark : IsMark g L m) (dom : MarkDomain g L)

include mark dom

/-- Gauge in cylinder-scale variables. -/
public theorem linRates_lie {V : X 4 → X 4} (hV : COn 4 V (tube 0.3)) (hL : Periodic V L) :
    linRates g L m (lie V g) = 0 := /-impl-/ by
  have hv t := hV _ (mark.mem t)
  have hg t := dom.good _ (mark.mem t)
  have hs : Symmetry g L m (lie V g) (pathG g V) (pathF g V m.v) (pathA g V) :=
    { start := pathG_zero ..
      regG := fun t => path_reg (hv t) (hg t).smooth
      derivG := fun t => by
        filter_upwards [(hv t).ev (by decide), (hg t).smooth.ev (by decide)] with x hv hg
        exact path_vel (hv.diff (by decide)) (hg.diff (by decide))
      startF := pathF_zero ..
      startA := fun t => by
        filter_upwards [(event_reg t (m.z t)).continuousAt.eventually
          ((hg t).eventually (by decide))] with b hb
        rw [pathA, chartA, m_zero hb.temporal, twistAngle_one]
      shift := path_shift dom.periodic hL m.v
      maps := fun t => path_local m.v (hv t) (hg t) (mark.neg t).ne }
  exact symmetry_rates mark dom hs (fun x hx =>
    lie_reg ((hV x hx).lower (by decide)) (dom.good x hx).smooth)

/-- Conformal variation; no periodicity of the scale needed. -/
public theorem linRates_conformal {f : X 4 → ℝ} (hf : COn 2 f (tube 0.3)) :
    linRates g L m (fun x => f x • g x) = 0 := /-impl-/ by
  let h : GField := fun x => f x • g x
  have hh : forcing g m h = 0 := by
    funext t
    have hg := dom.good _ (mark.mem t)
    let a (s : ℝ) x := 1 + s * f x
    have he (s : ℝ) : g + s • h = fun x => a s x • g x := by
      funext x
      simp [h, a, add_smul, mul_smul]
    have hc : ContinuousAt (fun s => a s (m.x t)) 0 := by unfold a; fun_prop
    unfold forcing
    refine ((hasDerivAt_const (0 : ℝ) (Squad.field g m.v t (m.a t))).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hc.eventually (lt_mem_nhds (show 0 < a 0 (m.x t) by simp [a]))]
      with s hs
    rw [he]
    exact field_conf (hg.of_le (by decide)) (mark.neg t).ne
      (contDiffAt_const.add (contDiffAt_const.mul ((hf _ (mark.mem t)).lower (by decide)))) hs _
  unfold linRates
  rw [hh]
  exact response_v_unique mark dom continuous_const ⟨0, 0⟩
    (fun t _ => by
      change HasDerivWithinAt _ (Squad.lin g m t 0 + 0) _ _
      rw [map_zero, add_zero]
      exact hasDerivWithinAt_const ..) rfl

/-- Gauge of physical metric, rescaled back to cylinder variables.
For variations merely agreeing with this one on the tube see `linRates_congrOn`. -/
public theorem linRates_phys_lie {l : X 4 → ℝ} (hl : COn 3 l (tube 0.3))
    {V : X 4 → X 4} (hV : COn 4 V (tube 0.3)) (hL : Periodic V L) :
    linRates g L m (fun x => Real.exp (-2 * l x) •
      lie V (fun y => Real.exp (2 * l y) • g y) x) = 0 := /-impl-/ by
  let a x := Real.exp (2 * l x)
  let b x := Real.exp (-2 * l x)
  let G x := a x • g x
  let f x := b x * fderiv ℝ a x (V x)
  have ha : COn 3 a (tube 0.3) := fun x hx => (contDiffAt_const.mul (hl x hx)).exp
  have hb : COn 3 b (tube 0.3) := fun x hx => (contDiffAt_const.mul (hl x hx)).exp
  have hf : COn 2 f (tube 0.3) := fun x hx => ((hb x hx).lower (by decide)).mul
    (((ha x hx).fderiv_c le_rfl).clm_apply ((hV x hx).lower (by decide)))
  have hV₁ : COn 2 (lie V g) (tube 0.3) :=
    fun x hx => lie_reg ((hV x hx).lower (by decide)) (dom.good x hx).smooth
  have hV₂ : COn 2 (fun x => f x • g x) (tube 0.3) :=
    fun x hx => (hf x hx).smul ((dom.good x hx).smooth.lower (by decide))
  refine (linRates_congrOn mark ?_).trans ((linRates_add mark dom hV₁ hV₂).trans
    (by rw [linRates_lie mark dom hV hL, linRates_conformal mark dom hf, add_zero]))
  intro x hx
  change b x • lie V G x = lie V g x + (b x * _) • g x
  have hv := (hV x hx).diff (by decide)
  have hg := (dom.good x hx).smooth.diff (by decide)
  have ha := (ha x hx).diff (by decide)
  have hd := (ha.along_line (V x)).smul (path_vel hv hg)
  simp only [zero_smul, add_zero, step_zero, pullMetric_id] at hd
  have he := path_vel hv (show DifferentiableAt ℝ G x from ha.smul hg)
  have e := he.unique (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => Mat.smul_pull ..))
  have ab : b x * a x = 1 := by simp [a, b, ← Real.exp_add]
  rw [e, smul_add, smul_smul, smul_smul, ab, one_smul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
