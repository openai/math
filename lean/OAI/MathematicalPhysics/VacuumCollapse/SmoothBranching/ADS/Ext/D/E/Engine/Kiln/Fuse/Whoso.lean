module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Primer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Foil

/-!
# Classifying transactions

Assembly interface for F.D9: stress and arrow observations and
the pressure terms in wages. `Policy` is the roster of primitives
we'll need from gauges and evolution. `Stock` is the resulting
classification (a field of KilnLaw).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Aurora
open scoped Classical
open ZoomCalc Finset

variable [Request] [Design] [Forecast] [Zoom] [Size] {m : Menu} {b : Book}

open Microwave Trade
open scoped ArrayFast

variable [Socket]
variable (o : Office b) (e : Age)

/-- Late tier with a real calendar date. -/
structure Tier (b : Book) (e : Age) : Prop where
  valid : e.Valid b
  pos : 0 < e.j
  last : e.j ≤ Rung.steps b.page

section
variable (u : Packet b.page) {ι : Type} [Finite ι] (v : ι → Packet b.page) (s : Finset ι)

/-- Stress input test, with the zeroth case vacuum-subtracted. -/
def photo : Packet b.page :=
  if s.Nonempty then jet o.rig u v s else stress o.rig u

/-- Arrow fee test, with the zeroth case vacuum-subtracted. -/
def billow : AXJet b.page :=
  feeZ b (if s.Nonempty then ticketJet o u v s else ticket o u - ticket o 0)

structure Probe : Prop where
  cap : Captain o e u
  dirs (i) : Chalet o e (.fresh e.j) (v i)

/-- Primitive gauge properties. -/
structure Observation : Prop where
  cabin : Cabin o e (photo o u v s)
  alarm : Alarm o e u v s (off o (pay o (photo o u v s)))
  bill {w p} : Walk b p → billow o u v s w p ≠ 0 →
    ∃ d, d.2.2 = b.ann.pocketChart p ∧ Flash o e u v s d 0

end

/-- Issuing one lot at no surcharge. -/
structure Spent (g : Lot o.a) (f : Packet b.page) : Prop where
  chalet : Chalet o e (.fresh e.j) f
  off : off o f = 0
  issued : Issued o e g 0 f

/-- Spark prerequisites. -/
structure Prompt (k : Stem o.a) (f : Spark) : Prop where
  fresh : Fresh e.j k.r
  visible : k.r.Visible k.x
  head : k.x (k.r.node.date, .head) ≠ 0
  price : ∃ r : ℝ, Price r f
  contract : (e.showing o.toJar).Contract (Pi.single k f)

/-- On the wage rung with transactions enabled. -/
abbrev day (n : Node m) : Age := .wage n.date.val true

section
variable (n : Node b.page) (s : Session o.a)

/-- The target of a hole. -/
abbrev owed (t : Tags b) (i : Leg n.kind) : Stem o.a :=
  (s.cell, n.ray i, -(key n s t i).x)

/-- Credentials for wages. -/
structure License : Prop where
  right : (s.pod n).Right
  title (t i) : (s.pod n).Title (n.ray i) (owed o n s t i).x
  title_parent {r arm} : n.prev? = some (r, arm) → (s.pod n).Title r s.parent
  positive (t i) : (s.pod n).Title (n.ray i) (key n s t i).x
  prompt (t i) {f} : Tender b n.date.val f →
    Prompt o (day n) (key n s t i) f
end

structure Policy : Prop where
  observation {e : Age} {ι : Type} [Finite ι] {u} {v : ι → _} (s : Finset ι) :
    Tier b e → Probe o e u v → Observation o e u v s
  spend {e : Age} {u k f} : Tier b e → Captain o e u → Prompt o e k f →
    Spent o e (lot k) (primary o.rig e.j u (o.seed (Pi.single k f)))
  license {n s} : Admitted o.toJar n s → License o n s

/-! ## Wages -/

def Cold (j : ℕ) (u : Packet m) : Prop :=
  keep (.veteran j) u = u

def Choked (j : ℕ) (f : Packet b.page) : Prop :=
  ∀ ⦃a z⦄, f a z ≠ 0 → Age.Choke o.a j z.2

/-- A payment back into the host at the wage step.
No reality yet (for an individual summand). -/
structure Payment (j : ℕ) (f : Packet b.page) : Prop where
  cabin : Cabin o (.wage j true) f
  choke : Choked o j f
  tt : tt o f = f
  host : keep (.host j) f = f
  off : off o f = f

section
variable (n : Node b.page) (s : Session o.a) (t : Tags b)

/-- A debt-direction spending authorization. -/
structure Drawn (i : Leg n.kind) (f : Packet b.page) : Prop where
  chalet : Chalet o (day n) (.fresh n.date.val) f
  off : off o f = f
  packs : Packs o (s.pod n) (owed o n s t i).word f
  choke : Choked o n.date.val f

/-- Exact packaging of a missing-leg payment. -/
structure Repays (i : Leg n.kind) (z : Packet b.page) (d : IOU) : Prop where
  packs : Packs o (s.pod n) (owed o n s t i).word (due o (.fresh n.date.val) z)
  draft : Draft o.toJar n s d
  eq : due o (.fresh n.date.val) z = lay o n s t i d

structure Wages (u : Packet b.page) : Prop where
  play (i) {f} : Tender b n.date.val f →
    Spent o (day n) (lot (key n s t i)) (play o u n s t i f)
  WM (e : Edge n.kind) {F} (h) : (∀ p, Tender b n.date.val (F p)) →
    Repays o n s t (dims.hit e h)
      (jet o.rig u (wSeeds o u n s t e F) (univ.erase h))
      (WM o u n s t e F h)
  DM (i) {d} : Draft o.toJar n s d →
    Repays o n s t i (force o.rig u (lay o n s t i d)) (DM o u n s t i d)
  WS (e : Edge n.kind) {F} : (∀ p, Tender b n.date.val (F p)) →
    Payment o n.date.val (WS o u n s t e F)
  KS (i) {d f} : Draft o.toJar n s d → Tender b n.date.val f →
    Payment o n.date.val (KS o u n s t i d f)
  pilot (e : Edge n.kind) {F} : u = 0 → dims.Feature e →
    (∀ p, Tender b n.date.val (F p)) →
    ∀ h, Trade.WM o u n s t e F h = 0
  cold (e : Edge n.kind) {F} : Cold n.date.val u → n.Fragile → dims.Feature e →
    (∀ p, Tender b n.date.val (F p)) →
    (∀ h, Trade.WM o u n s t e F h = 0) ∧
    keep (.veteran n.date.val) (Trade.WS o u n s t e F) = 0

end

/-- The wage conclusions in our classification. -/
structure Payroll : Prop where
  lay {n s} (t i) {d} : Admitted o.toJar n s → Draft o.toJar n s d →
    Drawn o n s t i (lay o n s t i d)
  wages {n s} (t) {u} : Admitted o.toJar n s → Captain o (day n) u →
    Wages o n s t u

/-! ## Assays -/

section

variable (u : Packet b.page) {ι : Type} [Finite ι]
  (v : ι → Packet b.page) (s : Finset ι) (g : ι → Lot o.a)

/-- The primary-only test.

Through order m, a fresh charge requires at least m−1 directions;
a charge to the host or Arrow requires m. At minimum such rank,
when all lots are spotted they form a single coherent transaction.
Cold erasure if too many lots are perilous (for host fees only
needed off the weak sector). -/
structure Assessment : Prop where
  fresh : due o (.fresh e.j) (photo o u v s) ≠ 0 →
    dims.order ≤ #s + 1 ∧
    (Cold e.j u → ¬ Many g s) ∧
    (#s + 1 = dims.order → Spotted g s → ∃ c h z, Accord g s c h z)
  host : due o (.host e.j) (photo o u v s) ≠ 0 →
    #s = dims.order ∧
    (Spotted g s → ∃ c h z, Accord g s c h z)
  cold : Cold e.j u → Many g s →
    keep (.veteran e.j) (due o (.host e.j) (photo o u v s)) = 0
  bill {w p} : Walk b p → billow o u v s w p ≠ 0 →
    #s = dims.order ∧
    (Cold e.j u → ¬ Many g s) ∧
    (Spotted g s → ∃ c h z, Accord g s c h z ∧
      High (2*b.d) (p 2 - o.a.depth (o.a.birth c h.node)))

end

section
variable (n : Node b.page) (sn : Session o.a) (t : Tags b) (i : Leg n.kind)
  (u v : Packet b.page)

/-- Test for debt plus at most one spotted primary. -/
structure Pledge : Prop where
  host : due o (.host n.date.val) (force o.rig u v) = 0
  bill {p} : Walk b p → ∀ w, billow o u (fun _ : Unit => v) univ w p = 0
  match_key {z k} : Spent o (day n) (lot k) z →
    due o (.host n.date.val) (jet o.rig u (fun h => bif h then v else z) univ) ≠ 0 →
    k = key n sn t i

end

/-- Aggregate classification interface. -/
structure Stock : Prop extends Policy o, Payroll o where
  base {e : Age} {u} : Tier b e → Captain o e u → Base o e u (Cold e.j u)
  assess {e : Age} {ι : Type} [Finite ι] {u} {v : ι → _} (s : Finset ι) (g) :
    Tier b e → Captain o e u → (∀ i, Spent o e (g i) (v i)) →
    #s ≤ dims.order → Assessment o e u v s g
  pledge {n sn t i u v} :
    Admitted o.toJar n sn → Captain o (day n) u → Drawn o n sn t i v →
    Pledge o n sn t i u v
  companion {e : Age} {k f} :
    Tier b e → Spent o e (lot k) f → Spent o e (lot (k.c, k.r, -k.x)) (companion f)
  residual {e : Age} {f} :
    Tier b e → Chalet o e (.fresh e.j) f → off o f = 0 →
    ∀ r, Fresh e.j r → Spent o e ⟨r, none⟩ (keep (.singleton r) f)
  axial {e : Age} {u} : Tier b e → Captain o e u →
    off o (pressure o u) = 0 ∧
    ∀ ⦃p⦄, Walk b p → ∀ w, feeZ b (ticket o u - ticket o 0) w p = 0

variable {o e}

theorem Spent.has_mint {k : Stem o.a} {f} (spent : Spent o e (lot k) f) :
    HasMint e.j f (Code.mint (hot e.j) k.code) :=
  spent.issued.has_mint rfl

/-! ## Checking perilous lots -/

section
omit [Size] [Socket]
variable {a : Atlas b} {n : Node b.page} {s : Session a}

/-- A fragile positive key from an admissible session
is at peril (only the `Fits` hypothesis actually needed). -/
theorem peril (fit : s.Fits n) (t : Tags b) {i}
    (fr : (n.ray i).Fragile) :
    (lot (key n s t i)).Peril := by
  refine ⟨fr, _, _, rfl, fun r arm hp => ?_⟩
  change n.prev? = _ at hp
  change r.cap ((n.ray i).cap _) ≠ 0
  rw [cap_twice (n.ray i) r (Node.prior_lt hp), fit.pays_parent _ hp]
  exact (fit.pair hp).1

theorem Lot.Peril.neg {k : Stem a} (p : (lot k).Peril) :
    (lot (k.c, k.r, -k.x)).Peril := by
  obtain ⟨fr, c, x, e, ne⟩ := p
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Option.some.inj e)
  refine ⟨fr, _, _, rfl, fun r arm hp => ?_⟩
  change r.cap (-k.x) ≠ 0
  rw [map_neg]
  exact neg_ne_zero.mpr (ne r arm hp)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse
