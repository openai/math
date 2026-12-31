module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Merchant
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Glove
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island.Mild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Playback
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.Coffer


/-!
# Static sales and the paid era
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
open Filter LatticeModifications Custodian Epic Mirror
open scoped Ac

open Supply Lander Place Cabinet Emission
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {B : Backdrop} [QLinear B.N] {m : Actual B p}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {σ : Type}
    (t : Timbral m) (g : Foundry B S) (z : Island l y)
    (L : Legend l y Z σ)

abbrev bankHost (c : Cabin) : Host l y := (z.v,c)
abbrev cashWire (c : Cabin) (w : Sigils) :=
  (t.Demb z.v.a c).op (g.lib.v w)

abbrev KioskSale (c : Cabin) (e : ℝ) :=
  L.O.Fee → (w : Sigils) →
    Vouch (t.back z.v.a) (Cloud.normalize e).property (cashWire t g z c w)

abbrev EchoSale (e : ℝ) :=
  L.O.Fee → (w : Sigils) →
    Ticket (east (t.back z.v.a)) (Cloud.normalize e).property (m.emb.op (g.lib.v w))

/-- Data not indexed by deck, face, claim, or year chosen to earn against.
An `Echo` is at the identity cabin map. -/
structure Chief where
  rate : Tray → Vacuum.RateCard
  prices (c : Cabin) (e : ℝ) (b : Badges) (r : (t.script (bankHost z c)).Record) :
    Stall ((t.window (bankHost z c)).locker e).gear L.O.S
      ((t.here (bankHost z c)).wire (g.lib.v (b.withZoom r.tray.badgeZoom)))
  sale (c : Cabin) (e : ℝ) : KioskSale t g z L c e
  native (u : Bool) (e : ℝ) : EchoSale t g z L e
  echo (c : Cabin) (e : ℝ) (k : z.v.a.Ends c.J) (j : c.J) : EchoSale t g z L e

namespace Chief

variable {t g z L} (b : Chief t g z L)
    (s : g.Shop) {I : Type} {U : UFrame I}

abbrev reduced (c : Cabin) (e e' : ℝ)
    (le : (Cloud.normalize e).val ≤ (Cloud.normalize e').val) :
    KioskSale t g z L c e :=
  fun a w => reduce _ le (b.sale c e' a w)

abbrev hauled (v : t.Valid) (c c' : Cabin) (j : c.Reindex c') (e : ℝ) :
    KioskSale t g z L c e :=
  fun a w => haul (v.valid _) j (b.sale c' e a w)

def Fenced (v : t.Valid) (c : Cabin) (e : ℝ) (u : KioskSale t g z L c e) : Prop :=
  ∀ a w, Guard (t.back z.v.a) (v.valid _) (Cloud.normalize e).val (u a w).sp

structure Static (v : t.Valid) : Prop where
  flat (c e A r) : (b.prices c e A r).width = 1
  guarded (c e) : Fenced v c e (b.sale c e)
  guard_reduced (c e e' le) : Fenced v c e (b.reduced c e e' le)
  guard_hauled (c c' j e) : Fenced v c e (b.hauled v c c' j e)
  shine (c : Cabin) (e k a w) :
    Shines (Y := cashWire t g z c w) (k := t.back z.v.a)
      (hd := (Cloud.normalize e).property) (v.valid _) (.id c.V) k (b.sale c e a w) (fun j => b.echo c e k j a w)

variable (z) in
abbrev rows (c : I → Cabin) : I → Host l y := bankHost z ∘ c

variable (t) in
def run (z : Island l y) (c : I → Cabin) (e : I → ℝ) (W : ℝ) :
    Run g.costumer (t.theme (rows z c)) where
  actor := t.castYear s _
  win _ := t.window _
  d _ := W
  e := e

section Year

variable (c : I → Cabin) (e : I → ℝ) (W : ℝ) (d : Deck U)

def coffer (f : Face) (n : (t.theme (rows z c)).Records)
    (lit : (run t s z c e W).Lit) :
    Coffer (run t s z c e W) n U f L.O where
  lit := lit
  d := d
  rate := fun i => b.rate (d.tray i)
  W := W
  paint := L.paint z.v.base f
  prices β i := b.prices _ _ β (n i)

abbrev period (f : Face) (n : (t.theme (rows z c)).Records)
    (lit : (run t s z c e W).Lit) := (b.coffer s c e W d f n lit).period

abbrev display (t : Timbral m) (s : g.Shop) (z : Island l y) (L : Legend l y Z σ)
    (c : I → Cabin) (e : I → ℝ) (W : ℝ)
    (u : ∀ i, KioskSale t g z L (c i) (e i)) : Cabinet (run t s z c e W) L.O :=
  u

abbrev cabinet :=
  display t s z L c e W (fun i => b.sale (c i) (e i))

abbrev Lower (e' : I → ℝ) :=
  ∀ i, (Cloud.normalize (e i)).val ≤ (Cloud.normalize (e' i)).val

abbrev narrow (e' : I → ℝ) (le : Lower e e') :=
  display t s z L c e W (fun i => b.reduced (c i) (e i) (e' i) (le i))

abbrev recore (v : t.Valid) (c' : I → Cabin) (j : ∀ i, (c i).Reindex (c' i)) :=
  display t s z L c e W (fun i => b.hauled v (c i) (c' i) (j i) (e i))

variable (z) in
abbrev High := (Alps.Base.ofIsland z c).High U d e

/-- The `W` argument to a run (not high-width) can be either
`max 1 z.W` or `z.W` with Span. -/
structure Request (z : Island l y) (Z : Finset ℕ) (f : Face)
    (c : I → Cabin) (e : I → ℝ) (W : ℝ) (d : Deck U) (r : Face) : Prop where
  under : d.Under f
  covers : d.Covers r
  slots : r.slots = Z
  width : W = max 1 z.W
  high : High z c e d
  span : 1 ≤ z.W

namespace Request

set_option linter.unusedSectionVars false

variable {c e W d} {f r : Face} (h : Request z Z f c e W d r)
include h

lemma eq_W : W = z.W := h.width.trans (max_eq_right h.span)

lemma tall (i) : W ≤ e i := by
  have k : (Cloud.normalize z.W).val ≤ e i := h.high.tall i
  rw [Cloud.normalize_pos (zero_lt_one.trans_le h.span)] at k
  rw [h.eq_W]
  exact k

end Request

structure Earnings (v : t.Valid) (r : Face) (n : (t.theme (rows z c)).Records) : Prop where
  lit : (run t s z c e W).Lit
  operating : Operating (b.period s c e W d r n lit)
  earned : Earned (b.cabinet s c e W) (b.period s c e W d r n lit)
  recore (c' j) : Earned (b.recore s c e W v c' j) (b.period s c e W d r n lit)
  narrow {e'} : High z c e' d → ∀ le,
    Earned (b.narrow s c e W e' le) (b.period s c e W d r n lit)

end Year

variable [VelocityKit.{0}] {s} {H : Fleet B.rates p} (w : m.Warranty s l H)

variable {w}

abbrev nativeSale (u : Bool) (a : Shooting w.tape U y) :
    Cabinet a.run L.O :=
  fun i => b.native u (a.e i)

structure NativeEarnings (u : Bool) (a : Shooting w.tape U y) (r : Face) : Prop where
  lit : a.run.Lit
  operating : Operating (a.period H r L (z.T u) lit)
  earned : Earned (b.nativeSale u a) (a.period H r L (z.T u) lit)

variable (w)

section Endpoint

variable (c : I → Cabin) (e : I → ℝ) (W : ℝ) (d : Deck U)

abbrev left : Deck (Cabin.era U c) := d.left _

variable (m) in
abbrev Copy := ((m.script S).theme (Cabin.Ix c)).Records

def visit (z : Island l y) (u : Bool) (n : Copy (S := S) m c)
    (flap : Cabin.Ix c → Option Tray) :
    Shooting w.tape (Cabin.era U c) y where
  d := left c d
  m := n
  T _ := z.T u
  W := W
  e := fun p => e p.1
  flap := flap

abbrev runEP : Run g.costumer ((m.script S).theme (Cabin.Ix c)) where
  actor := w.plate.actors _
  win _ := w.plate.win
  d _ := W
  e := fun p => e p.1

variable (z) in
abbrev Spots := ∀ i, z.v.a.Ends (c i).J

def visitSale (k : Spots z c) : Cabinet (runEP w c e W) L.O :=
  fun p => b.echo _ _ (k p.1) p.2


abbrev KioskRun (t : Timbral m) (g : Foundry B S) (z : Island l y) (L : Legend l y Z σ)
    (c : I → Cabin) (e : I → ℝ) := ∀ i, KioskSale t g z L (c i) (e i)

inductive Qualified (d : Deck U) (v : t.Valid) : KioskRun t g z L c e → Prop where
 | here : Qualified d v (fun i => b.sale (c i) (e i))
 | reduce (e') (hi : High z c e' d) (le : Lower e e') :
     Qualified d v (fun i => b.reduced (c i) (e i) (e' i) (le i))
 | haul (c' : I → Cabin) (j : ∀ i, (c i).Reindex (c' i)) :
     Qualified d v (fun i => b.hauled v (c i) (c' i) (j i) (e i))

variable {w c e W}

def Catches (v : t.Valid) (k : Spots z c) (u : KioskRun t g z L c e)
    (E : Cabinet (runEP w c e W) L.O) : Prop :=
  ∀ i a p, Matches
    ((t.back z.v.a).sight (v.valid _) (.id (c i).V) (k i))
      (Cloud.normalize (e i)).val
      (Y := cashWire t g z (c i) p) (u i a p).sp (fun j => (E ⟨i,j⟩ a p).sp)

end Endpoint

structure VisitEarnings (c : I → Cabin) (e : I → ℝ) (W : ℝ)
    (d : Deck U) (r : Face) (u : Bool) (n : Copy (S := S) m c)
    (flap : Cabin.Ix c → Option Tray) : Prop where
  lit : (runEP w c e W).Lit
  operating : Operating ((visit w c e W d z u n flap).period H r L (z.T u) lit)
  earns (k : Spots z c) :
    (∀ᶠ p in (Cabin.era U c).f, z.v.Guest (k p.1 p.2).val Z (z.venue u)) →
      Earned (b.visitSale w c e W k)
        ((visit w c e W d z u n flap).period H r L (z.T u) lit)
  more (v : t.Valid) (k : Spots z c) {R} :
    (∀ᶠ p in (Cabin.era U c).f, z.v.Guest (k p.1 p.2).val Z (z.venue u)) →
    b.Qualified c e d v R →
    ∃ E : Cabinet (runEP w c e W) L.O,
      Catches v k R E ∧ Earned E ((visit w c e W d z u n flap).period H r L (z.T u) lit)

structure Agrees (v : t.Valid) (f : Face) : Prop extends b.Static v where
  year {I : Type} {U : UFrame I} {c e W} {d : Deck U} {r n} :
    Request z Z f c e W d r →
    (t.patch (rows z c)).OK d n →
    (∀ i, (n i).tray = d.tray i) →
      b.Earnings s c e W d v r n
  ep {I : Type} {U : UFrame I} {c e W} {d : Deck U} {r u n flap} :
    Request z Z f c e W d r →
    (w.plate.film.patch (fun _ => z.T u)).OK (left c d) n →
    (∀ p, (n p).tray = (left c d).tray p) →
    (∀ p, ((visit w c e W d z u n flap).back p).tray = (left c d).tray p) →
      b.VisitEarnings w c e W d r u n flap
  localYear {I : Type} {U : UFrame I} {u} {a : Shooting w.tape U y} {r : Face} :
    a.T = (fun _ => z.T u) →
    a.Booked f →
    1 ≤ a.W →
    a.d.Covers r →
    r.slots = Z →
    (∀ i, (a.m i).tray = a.d.tray i) →
      b.NativeEarnings u a r

end Chief

variable {t g} [VelocityKit.{0}] {s : g.Shop} {H : Fleet B.rates p}

/-- Paid year service. One set of sales per legend and island, independent
of ambient face, valid whenever that island supports that unary palette. -/
def Market (w : m.Warranty s l H) (v : t.Valid) (P : Legend.Patch l)
    (y : ℕ → S.QuakeShape) : Prop :=
  ∀ {Z σ} (z : Island l y) (L : Legend l y Z σ), Z.card = 1 →
    L.O.native.Mixable →
    ∃ b : Chief t g z L, ∀ {f : Face}, f.slots = Z → Alps.Islet z f → z.Mild P L f →
      b.Agrees w v f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten
