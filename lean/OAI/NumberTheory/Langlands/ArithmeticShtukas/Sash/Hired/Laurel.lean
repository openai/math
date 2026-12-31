module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Terminal
public import OAI.NumberTheory.Langlands.BinderPayout
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Payout

/-!
# Issuing ribbons for a grant that meets the Tango criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash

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

variable {B : (l.twilight floor).Tables} {k : Census}
    {r : Sash g l floor} {made : g.Creator l}
    {o : x.Slot H} {y : ℕ → g.setup.QuakeShape}
    {t : Terrain l y} {j : ℕ} {c : Face}
    {u : TFun N K}

theorem Hired.ribbons
    (rdy : r.Hired k) (tab : B.Enamel k)
    (v : o.Serves (k.emblem l))
    (lease : P.Lease u)
    {f : Face} (le : c ⊆ f) (fit : t.Fits f)
    (prom : r.Prom t j c)
    (late : (l.twilight floor).Fits (t.venue.quake j))
    (paid : g.Issues l made)
    (tango : ((l.twilight floor).ord _ (g.sash_sound l (t.venue.tag j))).Tango
        (g.arcDial l c (t.sched.paint c)) () (g.clock.totalDim / 2) made)
    {w : l.Weight} (hw : ∀ j, j ∈ J.unit _ _ _ _ → l.weightRep j w = w)
    (n : Seal.Mode) {W} (h : 1 ≤ W) :
    (r.honor (g.grant l w) n o).Ribbons u c f t W := by
  let a := o.stop h t (P.film.pad f t)
  have issued := (v.year h).issue (late_admitted tab.ready
    (rdy.issue v h (v.evergreen.spots prom.nonempty le fit) prom.toHolds).admitted prom.shape late)
  intro car
  rw [show (r.honor (g.grant l w) n o).fee c f t W =
      fun Z => ((g.latePhoto B a j c).bounty n).price () (g.clock.totalDim / 2)
        made Z (l.weightsUnit w) from funext (rdy.payout paid tab v le fit prom late h n w)]
  refine issued.toPage.ribbon (fun _ => car) lease ?_
  refine Ordnance.ChartBook.Bounty.price_fresco (rdy.late_ready tab prom.shape late)
    prom.valid tango ?_
  let := (l.setting Unit).action
  change l.weightsUnit w ∈ (l.setting Unit).plaques.weightsFixed (l.roster Unit).JBox
  rw [Plaques.mem_weightsFixed]
  intro j hj
  rw [← l.weightsUnit_rep, hw _ (((l.roster Unit).mem_JBox).mp hj ())]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash
