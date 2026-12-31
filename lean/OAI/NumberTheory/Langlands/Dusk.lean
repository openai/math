module

public import OAI.NumberTheory.Langlands.BinderPayout
public import OAI.NumberTheory.Langlands.Kindled
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.ArcCenter
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare

/-!
# Dusk: backers at twilight

The bare flare issued on the canonical arc center gives the right
granted class. With Blue underwriting this pays with receipts at
twilight wherever kindled.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Sunset

open Wall Polynomial

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {s : Sunset l}

/-- The whole stamped quake has tags fine enough at depth one. -/
lemma Kindled.clips_one {q} (h : s.Kindled q) (sound) :
    (s.ord q sound).T.Clips 1 := by
  right
  intro i
  exact (h _).order_two

end Sunset

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac

open LatticeModifications FieldSetup Wall

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

/-- Use a bare flare on the canonical arc center and the
same chronicle to back its receipts. -/
abbrev Dusk (g : Config F) (l : g.setup.Scope p) :=
  (g.arcCenter l).Chronicle

namespace Dusk

variable {g : Config F} {l : g.setup.Scope p} (u : Dusk g l)

abbrev flare : (g.arcForm l).Flare :=
  letI := g.arc_no_aux l
  Shape.Center.Chronicle.flare u

lemma degree : u.flare.m = g.clock.totalDim / 2 := by
  change (g.sashMosaic l).dim = _
  rw [g.sash_degree l (g.sashMosaic l), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

lemma scale :
    u.flare.scale = (g.d.mosaic g.setup.hn).selfScalar :=
  g.arcCenter_inv l (fun a => a.selfScalar)

lemma graph : u.flare.graph = 1 :=
  letI := g.arc_no_aux l
  Shape.Center.Chronicle.graph u

lemma ermine : u.flare.base.ermine.weave u.flare.graph = (g.arcCenter l).ermine := by
  rw [u.graph, Regalia.weave, map_one, mul_one]
  rfl

open AG AG.Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale]

variable [Orientation l.ground.k]

abbrev made : g.Creator l :=
  u.flare.made

lemma issues [TileOrientationLaws p.val l.ground.k g.n g.setup.Emb] : g.Issues l u.made := by
  apply g.issues_mosaic l u.made (g.sashMosaic_eq l)
  exact (g.sashMosaic l).imprint_one ..

variable [WTProgram (l.roster Unit)]

/-- The single-depth receipt certificate needed for tuition at twilight. -/
abbrev Sponsors : Prop :=
  u.flare.BlueAmber u

/-- Backing agreement evaluated at a dial. -/
abbrev Receipt (A : Ordnance (g.arcForm l)) {σ : Type} [Finite σ]
    (d : Dial (g.arcForm l) σ) : Prop :=
  u.market.Issues A d () (g.clock.totalDim / 2) (g.arcCenter l).ermine () u.made 1

omit [HaveLocale] in
lemma Sponsors.receipt {u : Dusk g l} (s : u.Sponsors)
    (A : Ordnance (g.arcForm l)) {σ : Type} [Finite σ]
    (d : Dial (g.arcForm l) σ)
    (clips : A.T.Clips 1) (exactOnly : A.N = .exactOnly _)
    (port : A.D.Portrait) (e : A.Epoch) (vd : d.Valid) :
    u.Receipt A d := by
  unfold Receipt
  rw [← u.ermine, ← u.degree]
  exact s A d 1 clips exactOnly port e vd

variable {floor : ℕ} {B : (l.twilight floor).Tables} {k : Census}

abbrev training (g : Config F) (l : g.setup.Scope p)
    (floor : ℕ) (z : g.setup.clock.Panel → StringTag p) :=
  (l.twilight floor).ord _ (g.sash_sound l z)

omit [HaveLocale] in
lemma Sponsors.tuition {u : Dusk g l} (s : u.Sponsors)
    (tab : B.Enamel k) (port : (l.setting Unit).Portrait)
    (z : g.setup.clock.Panel → StringTag p)
    (kind : (l.twilight floor).Kindled (g.sashQuake l z))
    {σ : Type} [Finite σ] {d : Dial (g.arcForm l) σ} (vd : d.Valid) :
    u.Receipt (training g l floor z) d := by
  obtain ⟨c,-⟩ := tab.from_crown _ (g.sash_sound l _) kind.fits (.inl (g.slot_ordinary l))
  exact s.receipt _ d (kind.clips_one _) rfl port c.epoch vd

omit [HaveLocale] in
/-- At a terrain's kindled arc slot. -/
lemma Sponsors.tuition_at {u : Dusk g l} (s : u.Sponsors)
    {r : Sash g l floor} (rdy : r.Hired k) (tab : B.Enamel k)
    {y} {t : Terrain l y} {j} {c}
    (prom : r.Prom t j c)
    (kind : (l.twilight floor).Kindled (t.venue.quake j)) :
    u.Receipt (training g l floor (t.venue.tag j)) (g.arcDial l c (t.sched.paint c)) := by
  rw [Config.venue_eq_sashQuake _ prom.shape] at kind
  exact s.tuition tab rdy.ready.portrait _ kind prom.valid

end Dusk

open LatticeModifications FieldSetup Wall Supply Rush Lander Author Emission

variable {g : Config F} {l : g.setup.Scope p} {floor : ℕ}
variable {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Dusk

open AG AG.Space

variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k g.n g.setup.Emb]
  [ChainOrientation p.val l.ground.k g.n g.setup.Emb]
  [TileOrientation p.val l.ground.k g.n g.setup.Emb]
  [HaveLocale]

variable [Orientation l.ground.k] [WTProgram (l.roster Unit)]
  [Serre.Available.{0}] [WTCoarsenAPI (l.roster Unit)]

variable {b : Album x U} {B : (l.twilight floor).Tables} {k : Census}

theorem Sponsors.twilight {u : Dusk g l} (s : u.Sponsors)
    (paid : g.Issues l u.made)
    {r : Sash g l floor} (rdy : r.Hired k) (tab : B.Enamel k)
    (reg : b.Registers (k.emblem l))
    {a : b.Snap} {j} {c}
    (adm : (r.photo a j c).Admitted (k.emblem l))
    (prom : r.Prom a.t j c)
    (kind : (l.twilight floor).Kindled (a.t.venue.quake j)) :
    let p := g.latePhoto B a j c
    p.Issued (k.emblem l) ∧
    u.Receipt (training g l floor (a.t.venue.tag j)) (g.arcDial l c (a.t.sched.paint c)) ∧
    ∀ n w Z, r.earning (g.grant l w) n a j c Z =
      (p.bounty n).price () (g.clock.totalDim / 2) u.made Z (l.weightsUnit w) :=
  ⟨reg.issue (Sash.late_admitted tab.ready adm prom.shape kind.fits),
   s.tuition_at rdy tab prom kind,
   rdy.earning_grant_late paid tab reg adm prom kind.fits⟩

theorem Sponsors.payout {u : Dusk g l} (s : u.Sponsors)
    (paid : g.Issues l u.made)
    {r : Sash g l floor} (rdy : r.Hired k) (tab : B.Enamel k)
    {o : x.Slot H} (v : o.Serves (k.emblem l))
    {y} {t : Terrain l y} {j} {c f : Face} (le : c ⊆ f) (fit : t.Fits f)
    (prom : r.Prom t j c)
    (kind : (l.twilight floor).Kindled (t.venue.quake j))
    {W} (h : 1 ≤ W) :
    let p := g.latePhoto B (o.stop h t (P.film.pad f t)) j c
    p.Issued (k.emblem l) ∧
    u.Receipt (training g l floor (t.venue.tag j)) (g.arcDial l c (t.sched.paint c)) ∧
    ∀ n w Z, (r.honor (g.grant l w) n o).fee c f t W Z =
      (p.bounty n).price () (g.clock.totalDim / 2) u.made Z (l.weightsUnit w) := by
  have e := s.twilight paid rdy tab (v.year h)
    (rdy.issue v h (v.evergreen.spots prom.nonempty le fit) prom.toHolds).admitted
    prom kind
  exact ⟨e.1,e.2.1,rdy.payout paid tab v le fit prom kind.fits h⟩

end Dusk
end OAI.NumberTheory.Langlands.ArithmeticShtukas
