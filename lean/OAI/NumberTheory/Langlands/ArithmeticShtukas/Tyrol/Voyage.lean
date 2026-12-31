module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Booth.Cashier
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkCoach
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolLook.LookPool
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.CheckAcrossSample.CheckoutSample
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint.SignTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Till.Signed
import OAI.NumberTheory.Langlands.LatticeModifications.Till.League
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.LiftMark
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Fee movement: sample

Again use the cashier condition. Signatures on paid mix with
respect to the traced marks are needed; for those we use the
mixed look. Marks are backed by lifted till marks as this backing
passes to traces. Till signatures come from second-order ink on
till marks.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

open LatticeModifications Lab Venue Teller Wall PIT Collapse Chord
open _root_.CategoryTheory _root_.Filter DG

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false



section
variable {σ : Type} {L : Lab σ} {d : Direction L} {I : Type}
    {U : UFrame I} {T : I → Till d} {dim : ℕ}

private lemma payroll_sign [BookLaw] [Price.InitialAPI] (v : Till.League U T dim)
    {s : d.desk.Script} (h : d.Eligible s)
    {e l} (hl : (e,l) ∈ s) {k : ℕ} (hk : 0 < k)
    {m} (t : Till.Lift U T (k • e) m) :
    (Till.merger U T).Sign m (symbol l) (Till.payroll U T s) := by
  have := v.crew.finite
  have a := v.crew.stock.inPrint
  refine a.sign t (v.runs _) (v.valid.mono fun _ u => u.law.self _)
    (((v.purse h).base v.crew v.ready).cash.summable a)
    (f := fun _ => symbol l) (fun _ => tendsto_const_nhds) ?_
  filter_upwards [v.valid] with i u
  change (T i).home.Ink _ (((1 : ℝ) : ℂ) • promote (.id _) (symbol l)) _
  rw [promote_id,Complex.ofReal_one,one_smul]
  exact u.ink h.sound hl hk

end

namespace Booth

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
  {Q : Counter S σ} {I : Type}

variable (U : UFrame I) (W : I → Booth Q)

private abbrev aisles := fun i => (W i).bare
private abbrev vaults := fun i => (W i).paid
private abbrev tills := fun i => (W i).till
private abbrev salaries (G : ∀ i, (W i).look) (s : Q.dir.desk.Script) :=
  fun i => (W i).salary (G i) s

private structure Tour (n : ℕ) (G : ∀ i, (W i).look) : Prop where
  ci : U.CI
  ok : ∀ᶠ i in U.f, (W i).Office n (G i)

variable {U W} {n : ℕ} {s : Q.dir.desk.Script} {G : ∀ i, (W i).look}

namespace Tour

private lemma exists_of [OfficeLaw] (ci : U.CI)
    (h : ∀ᶠ i in U.f, (W i).Valid n) :
    ∃ G, Tour U W n G := by
  have : ∀ i, Nonempty ((W i).look) := fun i =>
    (Stable.zero (C := (W i).paid.C.bar ⤇ (W i).home.C)).nonempty.map DMap.mk
  exact ⟨fun i => Classical.epsilon ((W i).Office n),ci,h.mono fun _ v =>
    Classical.epsilon_spec v.office⟩

variable (v : Tour U W n G)
include v

private lemma league : Till.League U (tills W) n :=
  ⟨inferInstance,v.ci,v.ok.mono fun _ a => a.valid.valid⟩

private lemma batch : Scene.Batch U (fun i => (W i).scene) .direct (vaults W)
    Q.dir.old (fun i => (W i).seed) where
  source := ⟨v.ci,inferInstance,n,v.ok.mono fun _ a => a.bareBench⟩
  target := ⟨v.ci,inferInstance,n,v.ok.mono fun _ a => a.paidBench⟩
  safe := Q.safe_footing
  ready := v.ok.mono fun _ a => a.bareReady
  sold := ⟨1,v.ok.mono fun _ a => a.sold⟩

private lemma look :
    PoolLook U (vaults W) (Till.grounds (tills W)) (.id _) G 1 where
  source := v.batch.target
  target := v.league.crew
  enter :=
    let ⟨_,a⟩ := v.ok.exists
    a.showcase.enters
  eventually := v.ok.mono fun _ a => a.showcase.leg

private lemma strong (d) : ∃ b : ∀ i, Mark (W i).paid.C,
    ∀ᶠ i in U.f, (W i).Strong d (b i) :=
  haveI : ∀ i, Nonempty (Mark (W i).paid.C) := fun _ => ⟨⟨_,𝟙 _⟩⟩
  ⟨fun i => Classical.epsilon ((W i).Strong d),v.ok.mono fun _ a =>
    Classical.epsilon_spec (a.strong d)⟩

omit v in
private lemma base (Q : Counter S σ) :
    Q.dir.old (orthant σ).base ∈ Q.footing.cone.ctube :=
  Q.safe_footing.maps_closed ((orthant σ).tube_subset_ctube (orthant σ).base_mem)

variable (w : Q.dir.Eligible s)
include w

private lemma purse :
    Purse U (vaults W) (Q.dir.old (orthant σ).base) (salaries W G s) :=
  v.look.purse (base Q) (v.league.purse w) (Eventually.of_forall fun _ => rfl)

variable [BookLaw] [Price.InitialAPI]

private lemma sign {e l} (h : (e,l) ∈ s) {k : ℕ} (hk : 0 < k)
    {b} (hb : ∀ᶠ i in U.f, (W i).Strong (k • e) (b i))
    {m} (t : Mark.Trace (Catalog.family U (vaults W)).bup b m) :
    (mix U (vaults W)).Sign m (symbol l) (pool U (vaults W) (salaries W G s)) := by
  have u := v.look.target.stock.inPrint
  have tr := (v.league.runs (k • e)).trace u
  have backs := t.backsMap tr v.look.source.stock.inPrint.valid u.valid u.thin v.look.via
    ((v.ok.and hb).mono fun _ ⟨a,d⟩ => a.backs _ _ d)
  rw [← v.look.collect (base Q) (v.league.purse w)
    (x := salaries W G s) (Eventually.of_forall fun _ => rfl)]
  apply v.look.leg.sign v.look.source.mix
    (v.look.target.mix.license v.look.enter.toSafe) backs
  rw [promote_id]
  exact payroll_sign v.league w h hk tr

private lemma sample [SealLaw] {X : Booth Q} {m} {F : X.look}
    (u : X.Office m F) {f} (e : X.Sample U W f) :
    f.collect 1 (pool U (aisles W) fun i => (W i).fee s) = X.fee s := by
  obtain ⟨pf,g,pg,c,r⟩ := e
  have cost : g.collect 1 (pool U (vaults W) (salaries W G s)) = X.salary F s := by
    refine u.recall w v.batch.target.mix pg
      ((v.purse w).pool v.batch.target (base Q)).isCharge ?_
    intro d l h j hj a ha
    obtain ⟨b,hb⟩ := v.strong (j • d)
    obtain ⟨_,t,p⟩ := r _ b hb
    exact ⟨_,p _ ha,v.sign w h hj hb t⟩
  refine c.collect (s := 1) u.bareReady u.license v.batch ?_ ?_ (v.purse w) ?_
    (v.ok.mono fun _ a => a.tender w)
  · exact fun _ hz => pf.shows u.bareBench v.batch.source.stock.inPrint.bench hz (.self hz)
  · exact fun _ hz => pg.quotes (Q.safe_footing.maps_closed hz)
  · rw [cost]
    exact u.tender w

end Tour

variable [OfficeLaw] [BookLaw] [Price.InitialAPI] [SealLaw]

public lemma Sample.collect (ci : U.CI) {X : Booth Q} {m} {f} (e : X.Sample U W f)
    (u : X.Valid m) (v : ∀ᶠ i in U.f, (W i).Valid n) (w : Q.dir.Eligible s) :
    f.collect 1 (pool U (fun i => (W i).bare) fun i => (W i).fee s) = X.fee s := by
  obtain ⟨_,u⟩ := u.office
  obtain ⟨_,v⟩ := Tour.exists_of ci v
  exact v.sample w u e

public lemma purse (ci : U.CI)
    (v : ∀ᶠ i in U.f, (W i).Valid n) (w : Q.dir.Eligible s) :
    Purse U (fun i => (W i).bare) (orthant σ).base (fun i => (W i).fee s) := by
  obtain ⟨_,v⟩ := Tour.exists_of ci v
  exact v.batch.purse (v.purse w) (v.ok.mono fun _ a => a.tender w)

end Booth
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol
