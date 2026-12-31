module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.Dusk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Shuttles
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTInjectAPI.InjectAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.ActStd

/-!
# Salary coherence at Twilight

For a covered unary station, given the venue credentials in `Endowment`
we identify the (scaled) salary with an income. We obtain the particular
crown to use from the enamelled table, at the tag of the station. This tag
is β by the pinning hypothesis, which in particular gives the cutglass.
At any width, the table identity lets us compute the income using the given
sash. The Payor rule promotes this to rank.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar

open ArithmeticIntersections Arith LatticeModifications Supply Solo Moray Wall
open scoped Flume Shuttles

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

private lemma vol_smul {X : Type} (v : ℝ) (f : X → ℂ) :
    (v : ℂ)⁻¹ • f = v⁻¹ • f := by rw [← Complex.ofReal_inv, Complex.coe_smul]

-- As in the bounds step of ../../LatticeModifications/Wall/Ordnance/ChartBook/Bounty/Payout; here
-- only one term,
-- allowing transport of the weights by any bounded linear map.
open Lab AG AG.Space in
private lemma income_grant_funds
    {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [MarkProper R.p R.k R.n R.E]
    [ProperCancel (Space R.k)] [ChowPointAPI R.k]
    [WTProgram R] [WTInjectAPI R]
    {A : Ordnance S} {d : Dial S σ} (ready : A.WTReady) (valid : d.Valid)
    {V : Venue (orthant σ)} (staff : V.Staffed)
    {p : (A.alcove d).Bounty V} {fare : Tariff} (pays : p.Pays fare)
    (i : R.I) (q : ℕ)
    (made : Corr R.p R.k [] (S.profile i).word)
    {W : Type} [SeminormedAddCommGroup W] [NormedSpace ℂ W]
    (f : W →L[ℂ] A.D.plaques.weights)
    (g : W → MarkCH A.D.wtRep (S.profile i).word)
    (hg : ∀ w, g w = MarkCH.act _ made (MarkCH.std _ (f w))) :
    ∃ z ∈ (orthant σ).tube, ∃ C, ∀ w, ‖w‖ ≤ 1 → V.Funds z C (p.income i q 0 (g w)) := by
  have hy : (orthant σ).Pos 1 := fun _ => zero_lt_one
  have hz : ic 1 ∈ (orthant σ).tube := by simpa [mem_tube]
  obtain ⟨_,y,inj⟩ := MarkCH.act_std_inject A.D.wtRep made
  obtain ⟨C,hC,bd⟩ := (WTInjectAPI.injectBound A ready d valid i q 0).bound y fare
  refine ⟨ic 1, hz, C * ‖f‖, fun w hw => ?_⟩
  rw [hg w, inj]
  intro Z
  have h := bd (pays.trusted Z staff) (pays.affords Z staff hy.nn)
    zero_lt_one (fun _ => le_rfl) (f w)
  rw [one_pow, div_one] at h
  rw [mul_right_comm]
  have fw : ‖f w‖ ≤ ‖f‖ :=
    (f.le_opNorm w).trans ((mul_le_mul_of_nonneg_left hw (norm_nonneg f)).trans (mul_one _).le)
  exact h.trans <| mul_le_mul_of_nonneg_left fw <| mul_nonneg hC
    (staff.bench.fare_basic ((orthant σ).tube_subset_ctube hz) Z).nonneg

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [Flume]
open Filigree

variable (g : Config F) {W : Palace g.setup} [Payroll W] [W.Installed]
  (P : Pulp W) [WTProgram (P.l.roster Unit)]
  (c : Census) (G : Face) (j : ℕ)
  {I J : Type} {U : UFrame I} {V : UFrame J}
  (b : U.Branch V) (x : J → ℝ) (i : P.SeatPad U) (m : Seal.Mode)

/-- χ is the gross revenue. -/
structure Revenue (χ : g.HolderClass P.l →
    ((P.seat.years I).venue U m G i.data).C.Obj → ℂ)
    {d : Diadem (g.arcRise P.l)} (k : Crown d) : Prop where
  brief : P.Brief (beta (g.arcRise P.l)) G j k c
  covers : P.CoversPanel G
  ready : d.A.WTReady
  far : b.Far x
  fit : (P.patch I).Fits ⊤ G P.face i
  earned (α) :
    (P.vol : ℂ)⁻¹ • χ α =
      (P.rankWage (beta (g.arcRise P.l)) G j k m b x i).income ()
        (g.clock.totalDim / 2) 0 α

variable {g P c G j b x i m}

section
open FieldSetup
variable [WTBasicAPI (P.l.roster Unit)] [WTCoarsenAPI (P.l.roster Unit)]

/-- Income for a unary appointment, no opals needed. -/
theorem revenue
    {D : Daylight g.setup} {r : Reservoir} (payor : Payor W D r c)
    (v : P.Viable) (sub : G ⊆ P.face)
    {K} (cove : Cove (g.arcRise P.l) K P.t G j)
    (covers : P.CoversPanel G)
    {floor : ℕ} {B : (P.l.twilight floor).Tables} (tab : B.Enamel c)
    {S : Sash g P.l floor} (hire : S.Hired c)
    (serves : P.slot.Serves (c.emblem P.l))
    (far : b.Far x) (fit : (P.patch I).Fits ⊤ G P.face i)
    (m : Seal.Mode) :
    ∃ (d : Diadem (g.arcRise P.l)) (k : Crown d),
      Revenue g P c G j b x i m
        (fun α => P.salary P.pol (S.honor α m P.slot) G b x i) k := by
  let tags := P.t.venue.tag j
  have shape : P.y j = g.slot P.l := congrArg Scope.Quake.shape cove.pins
  have tag : tags = fun _ => Coil.beta P.p := congrArg Scope.Quake.tag cove.pins
  let z : (g.arcRise P.l).Tags := fun _ => tags
  have zb : z = beta (g.arcRise P.l) := funext fun _ => tag
  have late : (P.l.twilight floor).Fits (P.t.venue.quake j) := by
    intro a
    change (P.l.twilight floor).Taggable (tags a)
    rw [tag]
    simpa only [Coil.hue, Tag.F_zero] using P.l.twilight_hue floor (some 0) (by simp)
  let q := g.sashQuake P.l tags
  have qs : q.SoundWave := g.sash_sound P.l tags
  let d : Diadem (g.arcRise P.l) := (P.l.twilight floor).diadem q qs
  have dawn : (P.l.twilight floor).Fits q := late
  obtain ⟨k',accept,table⟩ :=
    tab.from_crown q qs dawn (.inl (g.slot_ordinary P.l))
  let k : Crown d := k'
  have ready : d.A.WTReady := hire.late_ready tab shape late
  have fits : d.Fits z := dawn.stamp
  have cut : Cutglass d := by
    refine ⟨zb ▸ fits, ?_, rfl, ready.portrait⟩
    intro a a'
    let e := (g.arcRise P.l).panel (g.arcRise P.l).base
    change (P.l.twilight floor).polynomial (tags (e a).2) =
      (P.l.twilight floor).polynomial (tags (e a').2)
    rw [tag]
  have brief : P.Brief (beta (g.arcRise P.l)) G j k c :=
    ⟨v, sub, g.arcRise_ordinary P.l, cove.slots, cove.pins, cut, cut.fits, accept⟩
  have brief' : P.Brief z G j k c := zb.symm ▸ brief
  have prom : S.Prom P.t j G :=
    ⟨S.holds_late shape cove.slots late, brief.valid covers⟩
  refine ⟨d, k, brief, covers, ready, far, fit, ?_⟩
  intro α
  refine (vol_smul _ _).trans (.trans ?_ (congrArg
    (fun z' => (P.rankWage z' G j k m b x i).income () (g.clock.totalDim / 2) 0 α) zb))
  have st := WTBasicAPI.state d.A ready _ (brief'.valid covers)
    () (g.clock.totalDim / 2) 0
  symm
  refine payor.payout brief' far fit st α _ ?_
  intro H h
  symm
  refine (S.honor_fee α m P.slot P.t cove.slots P.face h).trans ?_
  refine (hire.earning_late tab (serves.year h)
    (hire.issue serves h (serves.evergreen.spots prom.nonempty sub v.fits)
      prom.toHolds).admitted prom late α m).trans ?_
  -- The two badges coincide after setting the table.
  let a := P.slot.stop h P.t (P.terminal P.pol)
  let V := (P.slot.booth h).run.years.venue Rush.frame m G a.m
  exact congrArg (β := V.C.Obj → ℂ)
    (fun t : q.Table qs d.A =>
      ((a.capture j (t.plain G (P.t.sched.paint G))).bounty m).income ()
        (g.clock.totalDim / 2) 0 α)
    table
end

namespace Revenue
variable [HaveLocale] [Shuttles]
open AG Lab

variable {χ : g.HolderClass P.l →
  ((P.seat.years I).venue U m G i.data).C.Obj → ℂ}
  {d : Diadem (g.arcRise P.l)} {k : Crown d}
  [TileOrientationLaws P.p.val P.l.ground.k g.n g.setup.Emb]

lemma price (R : Revenue g P c G j b x i m χ k) (u : Dusk g P.l) (w) :
    (P.vol : ℂ)⁻¹ • χ (g.grant P.l w) = fun Z =>
      (P.rankWage (beta (g.arcRise P.l)) G j k m b x i).price ()
        (g.clock.totalDim / 2) u.made Z (P.l.weightsUnit w) := by
  refine (R.earned _).trans ?_
  let p := P.rankWage (beta (g.arcRise P.l)) G j k m b x i
  refine (congrArg (fun α => p.income () (g.clock.totalDim / 2) 0 α) (u.issues w)).trans ?_
  funext Z
  symm
  exact Wall.Ordnance.ChartBook.Bounty.price_no_aux _ _
    ((g.arc_no_aux P.l).empty ()) _ _ _ _

variable [Solo.Desk W] [DayLaw]
  [MarkProper P.p.val P.l.ground.k g.n g.setup.Emb]
  [ProperCancel (AG.Space P.l.ground.k)]
  [ChowPointAPI P.l.ground.k]
  [WTInjectAPI (P.l.roster Unit)]

lemma linear {D : Daylight g.setup} {r : Reservoir}
    (R : Revenue g P c G j b x i m χ k)
    (payor : Payor W D r c) (u : Dusk g P.l) :
    ∃ T : P.l.Weight →ₗ[ℂ] (((P.seat.years I).venue U m G i.data).C.Obj → ℂ),
      (∀ w, T w = (P.vol : ℂ)⁻¹ • χ (g.grant P.l w)) ∧
      (∃ z ∈ G.cone.tube, ∃ C, ∀ w, ‖w‖ ≤ 1 →
        ((P.seat.years I).venue U m G i.data).Funds z C (T w)) := by
  let l := P.l
  let p := P.rankWage (beta (g.arcRise l)) G j k m b x i
  let q := g.clock.totalDim / 2
  let fare := tariff g.setup.clock.totalDim
  have pays : p.Pays fare := payor.pays R.brief R.far R.fit m
  have staff := (((P.rankDeck R.fit R.brief.ne).age
    R.brief.viable.duty.toAwake).lights m).staffed
  exact ⟨p.income () q 0 ∘ₗ g.grant l, fun w => (R.earned _).symm,
    income_grant_funds R.ready (R.brief.valid R.covers) staff pays () q
      (u.made 0) l.weightsUnit.toContinuousLinearMap (g.grant l) u.issues⟩

end Revenue
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Nectar
