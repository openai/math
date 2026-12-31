module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Stripe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Boots
public import OAI.NumberTheory.Langlands.Stay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Postage

/-!
# Matched offers at either end

On ordinary pages, the priced ticket pulls to the realized tag in the
viewer (Stripe). For paid story along a trail, the Chief's realizations
approximate its offers. Offers ship exactly: the match of minus clips
reads precisely as match of the shown tickets. Use Stripe to compare the
two prices. `fades` assumes mark + unit on endpoint side (from Cast).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Stripe

open LatticeModifications Place Yard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]

open scoped WindowOp in
attribute [local instance] Podium.minusQ in
private lemma spreads {B : Backdrop} [QLinear B.N] (d : Podium B) (b : d.R.Back)
    (w e : Height) {X : d.A.op.N} {p : b.minus.Cut e X}
    (h : b.minus.door.On e.property p) :
    b.minus.door.Pair e.property p
      (d.A.op.spread e _ ((d.pay b w e).showCut p)) := by
  have s := Low.Door.On.pair h
  have eq : d.A.op.spread e X ((d.pay b w e).showCut p) =
      (d.A.op.widen e).sb ((d.pay b w e).showCut p) := (Cloud.widen_sb ..).symm
  rw [eq]
  change b.minus.door.Pair _ _ ((d.A.op.widen e).sb
    (((d.A.op.widen e).symm (d.A.op.widen_surjective e)).sb ((d.gate b).cut e.property p)))
  erw [Porthole.Emb.sb_symm]
  exact s


variable [Serre.Available.{0}] [Brew] [Blend] [GenericKit.{0}]
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
    {t : Timbral m} {s : g.Shop} {x : Host l y}
    (r : t.Twin s x)

private lemma ferry
    (w e : Height) {X : r.fleet.N₀}
    {P : (t.hereBack x).minus.Cut e X}
    {Q : ∀ j, r.polished.back.minus.Cut e (r.each X j)}
    (h : (t.post r.valid x.1.a x.2 r.z).Matches e.property P Q) :
    r.fleet.wash e X (((t.here x).pay (t.hereBack x) w e).showCut P) =
      r.fleet.ship e X (fun j => (m.toPodium.pay r.polished.back w e).showCut (Q j)) := by
  let q := t.post r.valid x.1.a x.2 r.z
  apply (t.wash_eq_ship_iff r.valid _ _ _ _ _ _).mpr
  exact (q.matches_pair_iff (spreads (t.here x) (t.hereBack x) w e h.on)
    (q.toShuttle.pair _ fun j => spreads m.toPodium r.polished.back w e (q.full _ (Q j)))).mp h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Stripe

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Fleece
open LatticeModifications Supply Custodian Wall PIT Lander Place
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {g : Foundry B S}
    {I : Type} {U : UFrame I} {T : Theme I} {f : Face}
    {r : Run g.costumer T} {m : T.Records}
    {R : Wall.Roster} {P : Wall.Shape R} {Q : Counter P f}
    (y : Period.Till (m.station U f) (r.month m) (r.holder m) Q)
    (c : Cabinet r y.O)
    (a : Q.Yaw) (b : Bool)

abbrev slip (i) (A : Tokens) :=
  dist (offerTag y c a b i (Addr (m i).tray A)) (priceTag y a b i A)

private lemma slip_at (i) (A : Tokens) {T' : Tray} (h : (m i).tray = T') :
    slip y c a b i A =
      dist (offerTag y c a b i (Addr T' A))
        (Stripe.tag (r.actor i) (m i) T' A (r.pay i).lamp.eval
          (y.deposit.office.duo.cut a b i A)) := by
  subst T'
  erw [Stripe.tag, Costume.billAt_self]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Fleece

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT
open scoped Ac
open Wall Custodian Teller Mitten

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {m : Actual B p} {t : Timbral m}
    [QLinear B.N] {g : Foundry B S} {s : g.Shop}
    {f : Face}
    {Flt : Fleet B.rates p}
    {μ : Mist l y t}
variable [JacketKit]
namespace Maze.Ribbon

open Yard Fleece Stripe

variable {z : Island l y} {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
    {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ} {w : m.Warranty s l Flt} {v : t.Valid}
    {M : Maze t w z L Q} (pays : M.Finance v) {k : Floor z U} {r : k.x.Forms t}
    (h : k.Tower μ f r)
    (k' : (pays.paid k h).Trail)

abbrev ear := pays.earns h.toStatus h.high

abbrev day := M.till k r (ear pays h).lit

abbrev nightD (yaw) (b) :=
  slip (day pays h) (M.chief.cabinet s k.c k.H (width z)) yaw b

variable {pays h}

abbrev ok := Rise.Clear.toPageOK k'.seen

abbrev visit := pays.visits h.toArea (ok k') h.high

abbrev ep := M.epTill k k'.e k'.n (visit k').lit

abbrev echo := M.chief.visitSale w k.c k.H (width z) k'.turns

abbrev nightA (yaw) (b) := slip (ep k') (echo k') yaw b

lemma guest :
    Cabinet.Earned (echo k') (ep k').era := by
  apply (visit k').earns
  have q := (pays.islet k.burst).turn k'.e (fun ij => k'.spin ij.1 ij.2)
  unfold Vesper.Stays at q
  rw [pays.slots] at q
  exact q

section
variable (yaw : Q.Yaw) (b : Bool) (i : I) (A : Tokens)

lemma same_ask : (request (day pays h) yaw b : L.O.Fee) = request (ep k') yaw b := by
  cases b <;> rfl

private abbrev addr := Mitten.Addr (k'.twins i).T A

private abbrev d :=
  offerTag (day pays h) (M.chief.cabinet s k.c k.H (width z))
    yaw b i (addr k' i A)

private abbrev n (j) := offerTag (ep k') (echo k') yaw b ⟨i,j⟩ (addr k' i A)

private lemma matchEq :
    (k'.twins i).fleet.wash (Cloud.normalize (k.H i)) (note (k'.twins i) A) (d k' yaw b i A) =
      (k'.twins i).fleet.ship (Cloud.normalize (k.H i)) (note (k'.twins i) A)
        (n k' yaw b i A) := by
  let w := Cloud.normalize (width z)
  have q := (pays.agrees.shine k.cabin (k.H i) (k'.turns i)
    (request (day pays h) yaw b) (addr k' i A)).matches_clip
  unfold n d Fleece.offerTag Fleece.offer
  rw [← same_ask]
  exact ferry (k'.twins i) w (Cloud.normalize (k.H i)) (X := note (k'.twins i) A) q

abbrev spotD :=
  (day pays h).deposit.office.duo.cut yaw b i A
abbrev spotA (j) :=
  (ep k').deposit.office.duo.cut yaw b ⟨i,j⟩ A

private lemma nightD_eq :
    nightD pays h yaw b i A =
      dist (d k' yaw b i A)
        (pricedD (k'.twins i) (k.paid.level i) A (spotD (pays := pays) (h := h) yaw b i A)) :=
  slip_at _ _ _ _ i A (T' := (k'.twins i).T) rfl

private lemma nightA_eq (j) :
    nightA k' yaw b ⟨i,j⟩ A =
      dist (n k' yaw b i A j)
        (pricedA (k'.twins i) (k.paid.level i) A (spotA k' yaw b i A) j) :=
  slip_at (ep k') (echo k') yaw b ⟨i,j⟩ A (T' := (k'.twins i).T) (h.tray_ep (ok k') ⟨i,j⟩)


abbrev centerD :=
  (k'.twins i).priceD (k.paid.level i) (deg A) (spotD (pays := pays) (h := h) yaw b i A)

abbrev centerA :=
  (k'.twins i).priceA (k.paid.level i) (deg A) (spotA k' yaw b i A)

theorem frame [Dust.ChartKit] (incl : A ⊆ (r.tray i).kit.tokens) (plain : A.Plain) :
    ∀ᶠ j in k.cabin.V.f,
      dist (centerD k' yaw b i A) (centerA k' yaw b i A) ≤
        nightD pays h yaw b i A + 2 * nightA k' yaw b ⟨i,j⟩ A := by
  obtain ⟨j⟩ := k.cabin.V.f.nonempty_of_mem (univ_mem (f := k.cabin.V.f))
  filter_upwards [budget (k'.twins i) (k.paid.level i) w.ready.on
    ((ear pays h).operating.actual.ready i) ((visit k').operating.actual.ready ⟨i,j⟩)
    (h.sound i) (fun l => (ok k').sound ⟨i,l⟩)
    rfl (fun l => h.tray_ep (ok k') ⟨i,l⟩) incl plain
    (spotD (pays := pays) (h := h) yaw b i A) (spotA k' yaw b i A)
    _ _ (matchEq k' yaw b i A)] with j' budget'
  rw [nightD_eq k', nightA_eq]
  exact budget'

end

open scoped _root_.Topology

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend]
  [GenericKit] [VelocityKit] [JacketKit] in
private lemma budget_limit {J : Type} {V : UFrame J} (r : V.Reindex U)
    {X d f u : I → ℝ} {a v : J → ℝ}
    (D : Tendsto (fun i => f i * d i / u i) U.f (𝓝 0))
    (A : Tendsto (fun j => f (r j) * a j / v j) V.f (𝓝 0))
    (unit : ∀ᶠ j in V.f, v j = u (r j))
    (est : ∀ᶠ j in V.f, X (r j) ≤ d (r j) + 2 * a j)
    (pos : ∀ i, 0 < f i) (w : ∀ i, 0 < u i) (nn : ∀ i, 0 ≤ X i) :
    Tendsto (fun i => f i * X i / u i) U.f (𝓝 0) := by
  rw [← r.map_eq, tendsto_map'_iff]
  have t := (D.comp r.tendsto).add (A.const_mul 2)
  rw [mul_zero, add_zero] at t
  refine squeeze_zero' (.of_forall fun j =>
    div_nonneg (mul_nonneg (pos _).le (nn _)) (w _).le) ?_ t
  filter_upwards [unit, est] with j hj q
  dsimp only [Function.comp_apply]
  rw [hj, ← mul_div_assoc, ← add_div, mul_left_comm (2:ℝ), ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q (pos _).le) (w _).le

theorem fades [Dust.ChartKit] [Period.TillKit] [PrintingKit]
    {yaw : Q.Yaw} (b : Bool)
    {A : I → Tokens} {mkr : I → Marker} {n : Qty}
    (live : Q.ledger.live n yaw)
    (d : OrdMark (r.station U f) n A mkr)
    (ep : OrdMark (k'.n.station k.burst f) n (fun j => A j.1) (fun j => mkr j.1))
    (unit : ∀ᶠ j in k.burst.f, (k'.n.station k.burst f).unit (fun j => mkr j.1) j =
      (r.station U f).unit mkr j.1) :
    Tendsto (fun i => k.paid.factor i *
      dist (centerD k' yaw b i (A i)) (centerA k' yaw b i (A i)) /
        (r.station U f).unit mkr i) U.f (𝓝 0) := by
  refine budget_limit (d := fun i => nightD pays h yaw b i (A i))
    (a := fun j => nightA k' yaw b j (A j.1)) (k.cabin.fstBurst U)
    ?_ ?_ unit ?_ k.paid.pos (fun _ => Scale.unit_pos ..) (fun _ => dist_nonneg)
  · let e := ear pays h
    exact offers b (pays.register v e).opened e.operating.ground
      (fun i => (e.operating.width i).symm) e.earned d live
  · let e := visit k'
    exact offers b (pays.epRegister e).opened e.operating.ground
      (fun i => (e.operating.width i).symm) (guest k') ep live
  · apply U.eventually_bind.mpr
    filter_upwards [d.allowed.valid, d.plain] with i h p
    exact frame k' yaw b i (A i) h p

end Maze.Ribbon
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
