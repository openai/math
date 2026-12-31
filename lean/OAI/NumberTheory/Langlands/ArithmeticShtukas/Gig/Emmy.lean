module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Grammy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Projection
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Echo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Gala.Concert
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Postcard
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Return

/-!
# Grammy by projecting an airing

Horizontal sample receipt closure from physical ticket projection,
Era width replay and movement.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open ArithmeticIntersections Arith LatticeModifications Supply Emission Choreo Stereo Rush Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}
  {D : Daylight S}
  {P : Seat W X U}
  {O : Office (fun _ => X) (W.o p e) l a U V}
  {w : J → ℝ} {u : Tune l a} {j : ℚ}

lemma soundcheck [RankQuotients.{0}] {n wide μ x}
    (h : P.Hosts O w) (k : P.Credential O D u)
    (t : P.Admits O w n)
    (c : (P.series u.pair).Resonates (O.meeting u j) wide μ x) :
    Soundcheck W D e V w O.T n u j wide (P.series u.pair) x (staged O.b) (Seat.passive O) where
  face := rfl
  act := ⟨_,_,_,_,h.onAir k,h.open_ticket k t⟩
  step := ⟨_,h.step t ⟨_,u.left_mem⟩ k.covers⟩
  reserve := ⟨_,_,h.escrow _,c⟩

open Regional Couture

abbrev leg (k : Route I I X (W.o p e).sys) (U : UFrame I) :=
  fun i => WireSys.facet ((staged (postbox U)).over i)
    (fun j => k i j.1.1)

/-- Open up a posted placement through the identity-office return box.
According to availability this can be done for *any* admission ticket.
The key here is the universal quantifier: we'll fix an outer ticket
and return it through the sampler. -/
structure Broadcast (P : Seat W X U)
    (D : Daylight S) (e : (W.B.prime p).Eval)
    (T : I → Terrain l (fun _ => a))
    (k : Route I I X (W.o p e).sys)
    (u : Tune l a) (j : ℚ) (wide : PIT.Qty → Prop)
    (x : (P.series u.pair).Draft) : Prop where
  strong : S.Strong p
  pos : 0 < j
  key : W.hall.Keyed P.look
  sent : Regional.sent P e k
  available : ∃ n, addressee P e T k n
  any {n} : addressee P e T k n →
    Soundcheck W D e _ (size I) (T ∘ Sigma.fst) n u j wide (P.series u.pair)
      x (staged (postbox U)) (leg k U)

lemma broadcast (g : Gala W D) {q T k fee high x}
    (b : P.Poster (e := e) D q T k u j fee high x) :
    Broadcast P D e T k u j high x := by
  let := g.rank
  obtain ⟨t,run,h,p,r⟩ := b
  have play := h.hosts (far U)
  refine ⟨p.strong,p.pos,h.seated.keyed,play.performance.done,?_,?_⟩
  · have t := g.admits play
    exact t
  · intro n ticket
    have c := soundcheck (j := j) play (p.cred.extend (wide U)) ticket r
    exact c

public theorem Gala.grammy (g : Gala W D) (law : Projection W) :
    Grammy W D := by
  constructor
  intro I L U Z I' U' p l a π e X P u q T k j fee high x x' hi post rows
  obtain ⟨d,rows⟩ := Z.eventually_exists.mp rows
  have out := broadcast g post
  obtain ⟨n,ticket⟩ := out.available
  refine g.reverb.sample π (stretch π) out.strong out.pos hi (out.any ticket) ?_

  have sync : ∀ᶠ i in Z.f, P.deck.Sync (π.piece i) (d i) := by
    filter_upwards [rows] with i r
    obtain ⟨_,_,_,sync,_⟩ := r
    exact sync
  have renew : ∀ᶠ i in Z.f,
      sent (P.row (π.piece i) (d i)) e (Seat.rowRoute π π k i) := by
    filter_upwards [rows] with i r
    obtain ⟨_,_,_,_,r⟩ := r
    exact (broadcast g r).sent
  have tickets := return_ticket (π := π) (d := d) (r := k) (T := T) (e := e) (P := P) law out.key out.sent sync renew ticket
  filter_upwards [rows,tickets] with i r t
  obtain ⟨_,_,_,_,r⟩ := r
  have b := broadcast g r
  have replay := b.any t
  refine ⟨_,_,replay,?_⟩
  have h := postcard (B := W.bg) (X := fun _ => X) (Y := fun _ => (W.o p e).sys)
    (fun i b => k i b.1.1) (bridge_postbox π i).staged
  exact h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
