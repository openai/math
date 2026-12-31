module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Record
public import OAI.NumberTheory.Langlands.BlochKato.SW.Desk.Trade.Listen
import OAI.NumberTheory.Langlands.BlochKato.SW.Ledger
import OAI.NumberTheory.Langlands.BlochKato.SW.Extract

/-!
# Ray assay inputs from a trading session

Simultaneous trades give a tilt; use meter columns corresponding to
the trades and the ordinary spectral request. Column summation
and final assay proof of `ProfitLaw`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace

abbrev Deck.fan (D : Deck) (m : Mesh) : Fan := ⟨D.primes,m⟩

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r}
  {E : Env H W R} {y : Env.Payloads W R} {S : Shadow H W} {A : Rig W R T}

abbrev Env.desk (E : Env H W R) (y : Env.Payloads W R) (S : Shadow H W) (p : H.primes) :=
  (E.till y p).desk S

lemma Heard.good (g : Heard E y S) (p) : (E.desk y S p).Good := (g.till _ p.2).good

/-- Simultaneous trades at one mesh. -/
abbrev Session (E : Env H W R) (y : Env.Payloads W R) (S : Shadow H W) (m : Mesh) :=
  ∀ p, (E.desk y S p).Trade m

namespace Session

variable {m : Mesh} (t : Session E y S m)

def Valid := ∀ p, (t p).Valid

def bend (p : H.primes) (i) : Bend (W.group i) m p (W.tape T i) where
  active := (t p).active i
  twice := (t p).twice i
  target j := (t p).target j i

def tilt (i) : Tilts (W.group i) (H.fan m) (joint pureOdds) (W.tape T i) :=
  fun _ p => t.bend p i

def ray (i) : Raybook (W.group i) pureOdds (H.fan m) (Return n T) :=
  fun _ p j => (t p).reply j i

variable (b : Meters n T)

def pickup (f : PulseBank B T) (k : b.I) (i) : Pickup (W.group i) (H.fan m) (joint pureOdds) where
  f := b.request f (W.k i) k
  curve _ p := (t p).curve (b.b k) i

def signal (f : PulseBank B T) (k : b.I) (i) :=
  (S.log i).signal (W.surface r i) (t.ray i) (t.pickup b f k i) (b.b k)

private lemma beam (E : Env H W R) (y : Env.Payloads W R) (S : Shadow H W)
    {i} (a : H.Notated (A i).s) (p : H.primes) (z : W.Ray p i) :
    (A i).s.beam z = (E.desk y S p).base i z := by
  funext c
  cases c
  · rw [Script.beam,a.axis]; rfl
  · rw [Script.beam,a.axis]; rfl
  · rw [Script.beam,a.rel]; rfl

private lemma factors (E : Env H W R) (y : Env.Payloads W R) (S : Shadow H W)
    {i} (p : H.primes) (z : W.Ray p i) (m : Mesh) :
    (W.surface r i).factors m z = fun c j => (E.desk y S p).mul i z c j.val := by
  funext c
  cases c <;> rfl

namespace Valid

variable {t} (v : t.Valid)
include v

lemma rates : RayRates W.U (W.engine R) (E.screen y) t.tilt t.ray :=
  fun _ p j => (v p).rated j

private lemma bend (a : ∀ᶠ i in W.U.f, H.Notated (A i).s) (p) :
    ∀ᶠ i in W.U.f, (t.bend p i).Valid (W.engine R i).X.rate (A i).s := by
  filter_upwards [a,(v p).can] with i ai hi
  obtain ⟨_,hw⟩ := (v p).twice.abs
  refine ⟨(v p).active i, fun j => ((v p).target j).meas i, ?_,
    ((v p).twice.meas i).measurable, ⟨_,hw i⟩, ?_⟩
  · choose c hc using fun j => ((v p).target j).bound
    obtain ⟨d,hd⟩ := (Set.finite_range c).bddAbove
    exact ⟨d,fun j z x y => (hc j i z x y).trans (hd (Set.mem_range_self j))⟩
  · intro z hz
    rw [beam E y S ai p,factors E y S p]
    exact hi z hz

lemma allows (h : H.Sound) (a : ∀ᶠ i in W.U.f, H.Notated (A i).s) :
    ∀ᶠ i in W.U.f, (W.engine R i).Allows (A.plan i) (t.tilt i) := by
  filter_upwards [eventually_all.mpr (v.bend a)] with i hi
  refine ⟨fun _ hp => h.good hp, fun k p => ?_⟩
  dsimp only [Rig.plan]
  rw [Act.plan_cell]
  exact hi p

variable {d : Drum T} {f : PulseBank B T}

private lemma bounded (f : PulseBank B T) (k) :
    ∃ C, ∀ i l p z j, |((t.pickup b f k i).curve l p z).curv j| ≤ C := by
  choose c hc using fun s : (↥H.primes × m.Index) => ((v s.1).curve (b.b k) s.2).abs
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C,fun i _ p z j => (hc (p,j) i z).trans (hC (Set.mem_range_self _))⟩

private lemma pickup (fit : d.Fits H r f) (k i) :
    (t.pickup b f k i).Valid (W.surface r i) (t.tilt i) := by
  obtain ⟨_,hc⟩ := v.bounded b f k
  exact ⟨b.test fit .., fun _ p j => (((v p).curve _ j).meas i).measurable, ⟨_, hc i⟩,
    fun _ p z hz => (v p).curve_off _ i z hz⟩

lemma earns (fit : d.Fits H r f)
    (tk : Tickets W.U (W.engine R) A.pad (E.screen y) S.log t.tilt t.ray H.scene)
    (k) :
    Earns W.U (W.engine R) A.plan (E.screen y) t.tilt (t.pickup b f k) (b.b k) (t.signal b f k) := by
  obtain ⟨_,hc⟩ := v.bounded b f k
  obtain ⟨_,hd⟩ := b.bound fit k
  exact tk _ (.of_forall (v.pickup b fit k)) ⟨_,.of_forall hc⟩
    ⟨_,.of_forall fun _ z _ => hd _ z⟩ _

end Valid

/-! Revenue calculation. -/

def bill (i) := ∑ p : H.primes, ∫ z, (t p).bill i z ∂W.leg p i

def total := ∑ p : H.primes, W.U.mean (W.leg p) (t p).bill

private def receive (p : H.primes) (k i) :=
  ∑ j, ∫ z, (t p).meter (b.b k) j i z ∂W.leg p i

private def pay (p : H.primes) (k i) :=
  ∫ z, (t p).energy (b.b k) i z ∂W.leg p i

private lemma bill_eq (g : Heard E y S) (v : t.Valid) (i) :
    t.bill i = (∑ k, ∑ p, t.receive b p k i) -
      (∑ k, ∑ p, t.pay b p k i) / 2 - (t.tilt i).bill / 2 := by
  rw [Tilts.bill]
  unfold tilt
  rw [Lottery.avg_const, Finset.sum_comm (f:=fun k p => t.receive b p k i),
    Finset.sum_comm (f:=fun k p => t.pay b p k i), Finset.sum_div,
    Finset.sum_div (f:=fun p => (t.bend p i).bill),
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => (v p).integral_bill (g.good p) b.b i

variable (f : PulseBank B T)

private lemma charge (k i) :
    (t.pickup b f k i).charge (W.surface r i) / 2 =
      (B.C.score r _).Q (b.request f (W.k i) k) + (∑ p, t.pay b p k i) / 2 := by
  rw [Pickup.charge,add_div]
  dsimp only [pickup]
  rw [Lottery.avg_const]
  rfl

private lemma signal_eq (v : S.Valid) (k i) :
    t.signal b f k i =
      (∫ z, b.impact r f (W.k i) k z (S.R .rel i z) ∂(W.μ .rel i)) + ∑ p, t.receive b p k i := by
  rw [signal,Logbook.signal,Pickup.read]
  simp_rw [v.pull, ← inner_sub_left]
  dsimp only [pickup,ray]
  rw [Lottery.avg_const]
  rfl

def earnings (A : Rig W R T) (i) :=
  (W.engine R i).net (A.plan i) (t.tilt i) + ∑ k,
    (t.signal b f k i - (t.pickup b f k i).charge (W.surface r i) / 2)

variable {t f} {d : Drum T}
  (h : H.Sound) (g : Heard E y S) (v : t.Valid) (fit : d.Fits H r f)

include h g v fit

private lemma stage (i) (a : d.pay n ≤ (W.engine R i).cost (A.plan i)) :
    d.value n - S.price i + t.bill i ≤ t.earnings b f A i := by
  rw [earnings,Engine.net,t.bill_eq b g v]
  simp_rw [t.charge,t.signal_eq b f g.valid]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,b.cost fit,← Finset.sum_div]
  unfold Drum.pay at a
  linear_combination a + g.valid.spec h fit b i

lemma Valid.aggregate (a : ∀ᶠ i in W.U.f, d.pay n ≤ (W.engine R i).cost (A.plan i)) :
    ∀ x < d.value n - penalty S + t.total, ∀ᶠ i in W.U.f, x ≤ t.earnings b f A i := by
  intro x hx
  have bills : Tendsto t.bill W.U.f (𝓝 t.total) :=
    tendsto_finsetSum _ fun p _ => ((v p).bill (g.good p)).leg
  filter_upwards [(((g.valid.price h).const_sub (d.value n)).add bills).eventually
    (le_mem_nhds hx), a] with i hi ai
  exact le_trans hi (stage b h g v fit i ai)

end Session

/-! Assembly. -/

variable [Law] [Criterion]

lemma Program.profit {ε M} {d : Drum T} (p : Program E d ε A M) (h : E.Sound)
    (response : ResponseLaw) :
    ∃ (S : Shadow H W), ∃ D L, Profit S D L d ε := by
  obtain ⟨f,fit⟩ := p.fits
  obtain ⟨_,power⟩ := p.powered
  obtain ⟨_,_,ready⟩ := power.models
  obtain ⟨y,_,load,rev⟩ := power.exists_loaded
  obtain ⟨S,g⟩ := response E h y
  obtain ⟨⟨z,path,hz⟩,tickets⟩ := Criterion.records
    (.of_forall h.core) load.valid (g.records h p.notated)
  have rv := rev z path.grad
  refine ⟨S,fun q => E.till y q,income M z,h.unit,g.valid,
    fun q => g.till _ q.2, rv.balance,
    income_le_leak h.hall g.valid fit p.total hz,
    income_le_total g.valid p.total hz, ?_⟩
  intro m (t : Session E y S m) (v : t.Valid)
  obtain ⟨b⟩ := meters n T
  have allow := v.allows h.hall p.notated
  obtain ⟨_,_,tube,le⟩ := load.revenue path allow b.b
    (v.earns b fit (tickets allow v.rates))
    (v.aggregate b h.hall g fit (ready.mono fun _ a => a.pay))
  exact le.trans ((min_le_left ..).trans (rv.cost tube))

theorem profitLaw : ProfitLaw := by
  intro response _ _ _ _ _ _ _ _ W _ _ _ _ _ _ h p
  filter_upwards [p] with ε ⟨_,_,a⟩
  exact ⟨W,a.profit h response⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
