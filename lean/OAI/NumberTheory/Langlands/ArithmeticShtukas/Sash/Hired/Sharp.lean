module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.BasicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Security
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Secure.SecureFunds

/-!
# A uniform camera

At a visible unary slot with valid dial, WT pricing as a function
of the underlying label weight is controlled at every booth width.
Constants may depend on scope, sash and terrain.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired

open scoped Ac

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission
open AG AG.Space

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale] [WTProgram (l.roster Unit)] [WTBasicAPI (l.roster Unit)]
  [MarkProper p.val l.ground.k g.n g.setup.Emb]
  [ChowPointAPI l.ground.k] [ProperCancel (Space l.ground.k)]
  [WTInjectAPI (l.roster Unit)]

variable {y : ℕ → g.setup.QuakeShape}
    {r : Sash g l floor} {j : ℕ} {c : Face} {t : Terrain l y} {k : Census}

local notation "dial" => g.arcDial l c (t.sched.paint c)
local notation "N" => g.clock.totalDim / 2

omit [GenericKit] [WTBasicAPI (l.roster Unit)] in
private lemma safe (rdy : r.Hired k) (h : r.Prom t j c) :
    (r.A.alcove dial).Secure (N)
      (fun μ => WTProgram.run r.A dial () (N) 0 μ ∘ₗ g.grant l) := by
  let := (l.setting Unit).action
  let α := (g.sashMosaic l).create p.val l.ground.k
  have e : g.grant l =
      MarkCH.act (l.setting Unit).wtRep α ∘ₗ
        MarkCH.std (l.setting Unit).wtRep ∘ₗ
          l.weightsUnit.toLinearEquiv.toLinearMap :=
    LinearMap.ext (g.grant_mosaic l (g.sashMosaic_eq l))
  rw [e]
  exact (r.A.secure_act_std rdy.ready dial h.valid () (N) 0 α).comp
    l.weightsUnit.toContinuousLinearMap

variable [Serre.Available.{0}] {o : x.Slot H}

theorem sharp (rdy : r.Hired k) (v : o.Serves (k.emblem l)) (h : r.Prom t j c)
    (n : Seal.Mode) (law : (bareDepot K n).BasicLaw)
    {f : Face} (le : c ⊆ f) (fit : t.Fits f) :
    ∃ d a, ∀ w : ℝ, 1 ≤ w →
      Film.Camera (fun z => r.honor (g.grant l z) n o) c f t w d a := by
  let d := c.light (fun _ => g.clock.totalDim)
  obtain ⟨a, _, focus⟩ := (safe rdy h).focus_income (rdy.state h) (tariff d)
  refine ⟨d, a, ?_⟩
  intro w hw
  have issued := rdy.issue v hw (v.evergreen.spots h.nonempty le fit) h.toHolds
  constructor
  · exact law.base.bench ⟨_, issued.age⟩
  · simp_rw [r.honor_fee _ n o t h.slots f hw]
    exact focus (issued.pays n) (issued.lights n).staffed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired
