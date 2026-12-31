module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Laurel
public import OAI.NumberTheory.Langlands.Dusk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brocade.Issues.Fabric
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lights.Autumn

/-!
# Ribbon calibration over lit palettes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired

open LatticeModifications Denouement AG AG.Space FieldSetup Wall Supply Rush Lander Author Emission

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}
  {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale] [WTProgram (l.roster Unit)]

variable [MarkProper p.val l.ground.k g.n g.setup.Emb]
    [ProperCancel (Space l.ground.k)] [ChowPointAPI l.ground.k]
    [WTInjectAPI (l.roster Unit)] [WTCoarsenAPI (l.roster Unit)]
    [Serre.Available.{0}] [CurtainLaw N] [ClimaxLaw N]

variable [Orientation l.ground.k] [TileOrientationLaws p.val l.ground.k g.n g.setup.Emb]

variable {B : (l.twilight floor).Tables} {k : Census}
    {r : Sash g l floor} {d : Dusk g l}
    {o : x.Slot H} {u : TFun N K}

/-- Kindled chambers with spanning palette have calibrated tariff. -/
theorem sponsored
    (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l))
    (lease : P.Lease u)
    (sup : d.Sponsors)
    {y} {t : Terrain l y} {j : ℕ} {c f : Face}
    (le : c ⊆ f) (fit : t.Fits f)
    (prom : r.Prom t j c)
    (kind : (l.twilight floor).Kindled (t.venue.quake j))
    (span : Function.Surjective (g.arcDial l c (t.sched.paint c)).width)
    {w : l.Weight} (hw : ∀ j, j ∈ J.unit _ _ _ _ → l.weightRep j w = w)
    (n : Seal.Mode) {W} (h : 1 ≤ W) :
    (r.honor (g.grant l w) n o).Ribbons u c f t W := by
  refine rdy.ribbons tab v lease le fit prom kind.fits d.issues ?_ hw n h
  choose s hs using span
  refine Brocade.Issues.tango (sup.tuition_at rdy tab prom kind) ?_
    (fun a => hs (Regalia.kronecker a))
  rw [Config.venue_eq_sashQuake _ prom.shape] at kind
  obtain ⟨c,-⟩ := tab.from_crown _ (g.sash_sound l _) kind.fits (.inl (g.slot_ordinary l))
  exact c.epoch.armed

/-- In particular the Rose certificate for terminals over illuminated palettes. -/
theorem rose
    (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l))
    (lease : P.Lease u)
    (sup : d.Sponsors)
    {w : l.Weight} (hw : ∀ j, j ∈ J.unit _ _ _ _ → l.weightRep j w = w)
    (n : Seal.Mode) :
    ∀ {c f Y}, Service.Lights (g := g) p c f Y →
      ∀ k W, 0 ≤ k → 1 ≤ W →
        (r.honor (g.grant l w) n o).Ribbons u c f (g.plainLag l k Y) W := by
  intro c f Y light k W hk h
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp light.slots
  obtain ⟨fit,prom,kind,span⟩ := light.autumn r hk hj
  exact rdy.sponsored tab v lease sup light.sub fit prom kind span hw n h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired
