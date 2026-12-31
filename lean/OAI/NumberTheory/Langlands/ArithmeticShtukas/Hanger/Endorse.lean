module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Trade
import OAI.NumberTheory.Langlands.LatticeModifications.CoutureDispatch

/-!
# Endorsing the horizontal traffic

Seal and trade via Nexus, given two runway hypotheses (intended
from the passive passport) and ambient kit. The angle credential
after a flight uses post-composition, so in particular the relay
via a wide visit needs no extra comparison law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture WireSys Filter Hall

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- Passive clearance hypotheses used in active horizontal moves. -/
structure Runway : Prop where
  flight {S s} {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {h} :
    g.S₀ ⊆ S → g.Flyable S s b h → ((W.τ s).flight (W.lock S) h).Real b
  probe {S s} {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
    {e : Excursion g W.T.K s I} {k x y} (hd : e.d.p ∉ g.S₀) :
    g.S₀ ⊆ S → e.Exposure S b k x y →
    (W.probe S s (W.τ s) e.d hd (e.drives b k)).Real b

variable {W}
variable {S : Finset Nat.Primes} {s : Stage g.d.N}
variable {I J K : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame K}

section endorsement
omit [VelocityKit]
variable [W.T.ProductLaws] [W.Equipped]
variable [RankQuotients.{0}] [TicketKit]

theorem licensed {b : U.Branch V} {h}
    (f : ((W.τ s).flight (W.lock S) h).Real b) : W.Licensed S s b h :=
  W.done_horizontal (W.gsilk S s) W.rsilk _ _ f

variable [W.Installed]

theorem Runway.endorse (r : W.Runway) : W.Seal where
  visit d hd := W.done_visit (W.visitEmb d hd) _
  weave S s := fun _ _ => W.done_horizontal (W.gsilk S s) (W.gsilk _ _) _ _ (weave_real _ _ _)
  enlarge s ss := fun _ => W.done_horizontal (W.gsilk _ _) (W.gsilk _ _) _ _
    (Eventually.of_forall fun _ => crystal_emb _ fun _ => _)
  fly ss f := licensed (r.flight ss f)
  drive {S s I J U V b e k x y} ss exp := by
    have hd : e.d.p ∉ g.S₀ := fun m => exp.eligible.ok.prime (ss m)
    exact licensed (Fuze.Real.of_post (r := fun _ => (W.visitEmb _ hd).spec)
      (r.probe hd ss exp))
  probe d hd := fun f w => W.done_after (W.gsilk _ _) _
    (f.clear.passive.post fun _ => W.visitEmb d hd) w

end endorsement

theorem Seal.trade [W.T.ProductLaws] [W.Equipped] [RankQuotients.{0}] [TicketKit]
    (e : W.Seal) (ss : g.S₀ ⊆ S) (s : Stage g.d.N) : (W.traffic S s).Trade S where
  woven b := fun {_} _ => (e.weave _ _ b _).ignited
  flying f := (e.fly ss f).ignited
  splice {_ _ _ _ _ _ b c} := fun {p h h'} _ _ _ n =>
    (e.weave _ _ b p).chains (e.weave _ _ c h) (e.weave _ _ _ h') (weave_triangle _ n)
  taxi {_ _ _ _ b} := fun {p h h'} _ f f' n =>
    (e.weave _ _ (.id _) p).chains (e.fly ss f) (e.fly ss f')
      (Fold.flight_triangle _ _ n)
  rest b := (e.weave _ _ b _).trivial (fun _ _ _ _ => wspec_one ..)
  tight U := Eventually.of_forall fun i _ a d r => by
    change Tendsto (fun j => dist ((wspec (W.lock S) (1 : s.Packet → _)).sp a) (d j))
      (pure i) (nhds 0) at r
    erw [wspec_one] at r
    have t := tendsto_nhds_unique (tendsto_pure_nhds _ _) r
    exact (dist_eq_zero.mp t : _)
  sample {I J U V} f := fun {p} _ _ =>
    (e.weave _ _ (.id V) (p ∘ f)).feeds W.foundryReady.on
      ((W.gsilk _ _).keyed _) (fun _ => (W.gsilk _ _).keyed _)
      (Fuze.Twin.of_exact
        ⟨fun _ => rfl, fun _ => tendsto_pure_pure _ _⟩
        (Eventually.of_forall fun _ _ _ => rfl))


theorem Seal.follow (e : W.Seal) {b : U.Branch V} {c : V.Branch Z}
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀)
    {h w} (f : W.Licensed S s b h) (a : c.Far w) :
    ((W.traffic S s).fly b h).Chains
      ((W.rHitch d hd).shift c (fun _ => ()) w)
      ((W.gHitch S s d hd).shift (b.trans c) (h ∘ c.base) w) :=
  f.chains (e.visit d hd a) (e.probe d hd f a)
    (Fuze.Triangle.of_exact (Eventually.of_forall fun _ _ _ => rfl))

theorem Seal.relay (e : W.Seal) (ss : g.S₀ ⊆ S)
    (d : Donor W.T.K) (hd : d.p ∉ g.S₀) :
    (W.Q d hd).Relay d (W.traffic S s) S (W.rHitch d hd) (W.gHitch S s d hd) :=
  fun soar _ => e.follow d hd (e.fly ss soar.flyable)

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend]
    [VelocityKit] [Reamp] in
private theorem liftTriangle
    {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {A : Type} [Finite A] (τ : Fold T (Option A))
    (L L' : T.Lock) (p : (L.prod (Option A)).Emb (L'.prod (Option A)))
    (cmp : ∀ X (x : (L.prod (Option A)).pred X),
      (L'.prodSub _).incl (p x) = (L.prodSub _).incl x)
    {b : U.Branch V} (h : J → A → T.Z) :
    Fuze.Triangle (.id U) b (fun _ _ => p.spec) (τ.flight L' h) (τ.flight L h) :=
  Fuze.Triangle.of_exact (Eventually.of_forall fun j _ x =>
    congrArg (τ.land (extend (h j))).sp (cmp _ x).symm)

theorem Seal.chain_upgrade (e : W.Seal)
    {S' : Finset Nat.Primes} (ss : g.S₀ ⊆ S) (inc : S ⊆ S')
    {b : U.Branch V} {h} (f : g.Flyable S' s b h) :
    ((W.upgrade _ _ s inc).inc U).Chains ((W.traffic S' s).fly b h)
      ((W.traffic S s).fly ((.id U : U.Branch U).trans b) h) := by
  have g' : g.Flyable S s b h :=
    ⟨f.stabilizes, f.buffets.imp fun _ y => ⟨fun m => y.prime (inc m), y.ok, y.offset⟩⟩
  exact (e.enlarge s inc (.id U)).chains (e.fly (ss.trans inc) f) (e.fly ss g')
    (liftTriangle (W.τ s) _ _ (expand W.T s.Axis inc) (by
      intro X x
      unfold expand
      apply Sub.incl_lift
      intro _ p
      rw [Tower.Lock.mem_prodSub]
      intro k hk
      exact (Tower.Lock.mem_prodSub _).mp p.property k
        (fun j => policyLevel_antitone inc (hk j))) h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
