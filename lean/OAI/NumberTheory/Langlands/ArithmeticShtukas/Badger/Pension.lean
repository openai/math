module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BadgerSale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Anniversary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Lobby
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dusk.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCheque
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Snaps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Medal.Revel

/-!
Annual sale lemma. At an appointment, use the annual Badge.
Room caps/enlargement, and rent agrees with global payout:
both via the salary exchange. Thus Tenancy, and
the Levy law with uniform stipend on the temperature rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger

open LatticeModifications Wall FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open Lab Mountain Supply

lemma stipend {c : Face} {β : Beam c} {σ : ℝ}
    {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {V : c.cone.Venue}
    {x : E →ₗ[ℂ] (V.C.Obj → ℂ)}
    {r : ℝ} {n : ℕ} {B : Set E}
    (pos : 0 < σ) (lo : ∀ i, σ ≤ β.ray i)
    {d} (bench : V.P.Bench d) (caps : V.Caps n r x) :
    Allowance (β.dial V) B (r / σ^n) x where
  charge _ := caps.isCharge _
  plus := by intros; rw [map_add]; rfl
  scalar := by intros; rw [map_smul]; rfl
  bound := by
    intro w _ v
    have b := caps.funds (y := qr β.ray) pos lo w v
    have e : β.slice UpperHalfPlane.I = ic (qr β.ray) := by
      rw [β.slice_eq]
      rfl
    have positive : β.Positive := fun i => by exact_mod_cast pos.trans_le (lo i)
    erw [← e, bench.fare_eq (positive.slice _)] at b
    rw [div_mul_eq_mul_div]
    exact b

open scoped Ac
open Supply Rush Lander Author Emission

variable {u : ℕ}
variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

open AG Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k g.n g.Emb]
  [ChainOrientation p l.ground.k g.n g.Emb]
  [TileOrientation p l.ground.k g.n g.Emb]
  [WTProgram (l.roster Unit)]
  [HaveLocale]

variable [Serre.Available.{0}]
variable {sx : x.Slot H}

namespace Appointment

variable (a : Appointment sx) (r : Sash g l u) {c : Face} (s : a.Streets) {j : ℕ}

lemma rate (slots : c.slots = {j}) (k w) :
    a.payout r c s k w =
      r.room a.persona.snap .direct (k.layouts (a.crew s)) j c w :=
  r.chips_eq_income _ _ _ _ _ _ _ slots _

theorem pension [BareLaw] {β : Beam c} {σ : ℝ} (pos : 0 < σ) (lo : ∀ i, σ ≤ β.ray i)
    (slots : c.slots = {j})
    (h : r.Lobby a.persona.snap j c (σ⁻¹ * σ⁻¹))
    {B : Set l.Weight} :
    Levy β B (g.perAnnum σ) (a.payout r c s) where
  allowance k fit := by
    rw [show a.payout r c s k = _ from funext (a.rate r s slots k)]
    exact stipend pos lo (fit.bench (c := a.crew s) h.grown)
      (h.caps (fit.grown (c := a.crew s) h.grown) _)
  grow edge w _ X := by
    rw [a.rate r s slots, a.rate r s slots]
    exact h.enlarge (edge.enlarges (c := a.crew s) h.grown) _ _ _

end Appointment

open BoxOffice Mandate
variable [Orientation l.ground.k]

/-- Additional hooks for attaching salary tenancy and norm caps to a badge. -/
structure Franchise (M : Medal g l) (a : Census) (u : ℕ) : Prop
    extends M.Rule a u where
  portrait : (l.setting Unit).Portrait
  premium {b : Badge g l} : M.Voucher a u b → b.A.T.Fine 1 →
    M.play.Underwritten b.A ∧ M.k.market.Splice b.A () 1 M.f.base

variable {M : Medal g l} {b : Badge g l}

namespace Franchise

omit [GenericKit] [Serre.Available] in
lemma landlord {a : Census} (f : Franchise M a u) (v : M.Voucher a u b)
    (fine : b.A.T.Fine 1)
    {y} (P : Site l y) (good : P.annual.Good) :
    Landlord (b.head P) M.f M.k where
  store := ⟨good, v.homog, f.portrait, v.tradeAll, fun _ => v.issues _⟩
  aperture := v.aperture
  splice := (f.premium v fine).2

variable [Bunker.EstateAPI l.ground] [BookLaw] [SealLaw] [DayLaw]
  [WTBasicAPI (l.roster Unit)] [WTCoarsenAPI (l.roster Unit)]

variable {a : Appointment sx} {D₀ : Clearance.Domain g.clock} {o : Thermo a.persona.twin}
variable (sun : a.persona.Weathered D₀ o)
variable {r : Sash g l u}

include sun in
theorem award {c : Census} (f : Franchise M c u)
    (warm : ∃ q, P.Warm q ∧ q.d = g.clock.totalDim)
    (hired : r.Hired c) (clerk : (sx.booth a.wide).Clerk (c.emblem l))
    (v : M.Voucher c u b) (fine : b.A.T.Fine 1) (z : a.site.s.q.tag = b.z)
    (d : Bool) (s : a.Streets) :
    (a.site.side d).slots = {a.site.s.slot d} ∧
    r.Lobby a.persona.snap (a.site.s.slot d) (a.site.side d) (lens D₀.σ) ∧
    ∀ k : Mountain.Kit, k.Fits → ∀ w,
      a.persona.rent (b.head a.site) M.f d s k w = a.payout r (a.site.side d) s k w := by
  have h := Annual.axes a.persona a.stay sun d
  have date := Annual.date (p₀ := a.persona) (stay := a.stay) sun warm z d
  have earn := Annual.earn (p₀ := a.persona) (stay := a.stay)
    sun warm hired clerk f.toRule v z d
  obtain ⟨_, age⟩ := date.age
  have vis :
      (a.persona.photo (b.head a.site) d).Visible (c.emblem l) (fun _ => g.clock.totalDim) := by
    have t := date.fine v.toGood
    rw [show a.persona.snap.t.venue.tag _ = _ from
      Badge.stamp_at a.persona.site sun.playing.good d] at t
    exact t
  refine ⟨date.poses.slots, ?_, ?_⟩
  · exact Sash.lobby_of date.poses.slots h.1 h.2 v.ready v.degree (f.premium v fine).1
      age.grown (fun l => (a.persona.photo (b.head a.site) d).salary l)
      (fun _ ok => (clerk.salaried vis ok).pays)
      (fun _ _ ok => clerk.carries vis ok)
      fun yr grow n w => (earn yr grow n w).symm
  · intro k fit w
    refine Eq.trans ?_ (a.rate r s date.poses.slots k w).symm
    exact earn _ (fit.grown (c := a.crew s) age.grown) _ _

theorem sale [BareLaw] [SpringAPI]
    {B : Board} (f : Franchise M B.c u) (hi : l.moon B.g.min ≤ u)
    (warm : ∃ q, P.Warm q ∧ q.d = g.clock.totalDim)
    (hired : r.Hired B.c) (clerks : ∀ {W} (wide : 1 ≤ W), (sx.booth wide).Clerk (B.c.emblem l)) :
    ∃ T, Lantern T ∧ r.Sale sx B T := by
  refine ⟨_, f.glitter, ?_⟩
  rintro a ⟨b, z, v, fine⟩ D₀ o sun s K
  have pos := sun.ordered.domain.pos
  have award' := award sun f warm hired (clerks a.wide) v fine z.symm
  obtain ⟨slotsX, lobbyX, rentX⟩ := award' false s
  obtain ⟨slotsY, lobbyY, rentY⟩ := award' true s
  exact ⟨a.pension r s pos sun.sunny.red.left.base slotsX lobbyX,
    a.pension r s pos sun.sunny.red.right.base slotsY lobbyY,
    b.head a.site, M.f, M.k, v.toGood.enough hi _ z.symm,
    f.landlord v fine _ sun.playing.good,
    fun k fit w _ => rentX k fit w, fun k fit w _ => rentY k fit w⟩

end Franchise

variable [ChartChow l.ground.k]
  [(l.roster Unit).Valid]
  [PostmarkAPI p l.ground.k g.n g.Emb]
  [ProperCancel (Space l.ground.k)] [ChowPointAPI l.ground.k]
  [MarkProper p l.ground.k g.n g.Emb]
  [WTBasicAPI (l.roster Unit)] [WTInjectAPI (l.roster Unit)]

omit [GenericKit] [Serre.Available] in
theorem franchise {r : Reservoir} {k : Dusk g l} (lit : k.Lit r)
    {c : Census} (basic : c.Basic) (hu : l.moon c.min ≤ u) (por : (l.setting Unit).Portrait) :
    ∃ M : Medal g l, Franchise M c u := by
  let M : Medal g l := ⟨k.flare, k⟩
  have constant : M.Constant := Medal.constant lit.aperture rfl k.degree k.ermine
  refine ⟨M, Medal.rule constant lit.silver lit.issues basic hu por, por, ?_⟩
  intro b v fine
  constructor
  · exact g.arc_cheque l (c := M.f.base) v.degree v.ready b.k.epoch.armed v.trade
      (fun d => by rw [← v.base]; exact v.issues d) v.aperture
  · exact M.k.splice b.k.epoch fine (fun _ m _ => m.pos) (lit.tells _ _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger
