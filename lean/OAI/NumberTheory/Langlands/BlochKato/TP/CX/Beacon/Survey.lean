module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconSharpAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Outpost
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Angles
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Zone

/-!
# The test relation

All trial seams, all float addresses. The membership test is
concretely the output, after assay, lying in gamma.

* Test outputs linked; zero iff zero after testing.
* Every seed with a rich cable passes.
* A primed seed with a broad cable passes too.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {x y z : ℕ} {T : Finset ℕ} {K : Set (HD I G)} {d : HD I G}
variable {l : Lantern U P X D ι} {c : Cable I G}
local notation "s" => c.fuse S x y z
variable {H : HS I G} {a b : ℝ}

section
omit [Stabilizers G] [SecondCountableTopology G] [HasContact G]

private theorem layFlagB (hc : c.OK p) :
    Laid I.all (s).b.flag :=
  Laid.seam hc.pigment.choose_spec.flat _ _

private theorem layFlagG (hc : c.OK p) :
    Laid I.all (s).g.flag := by
  rw [Cable.flagG]
  exact Laid.seam hc.buzz.flat _ _

private theorem layFeeB (hc : c.OK p) : Laid I.all (s).b.fee := by
  change Laid I.all (pike S x c.fare : HD I G)
  rcases hc.rate with ⟨_, e⟩ | e
  · rw [e]; exact cube_laid ..
  · rw [e]; exact tab_laid ..

end

def survey (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks)
    (l : Lantern U P X D ι) [Fintype ι] (y z x : ℕ) (K : Set (HD I G)) :
    Submodule E.R (l.V K (bay S x) d1) :=
  ⨅ (H : HS I G) (_ : Trial p.P H) (a : ℝ) (b : ℝ),
    (l.assay (inspect S x z H) K).zone (bay S x)
      ((hold p S π l x y).gamma ((inspect S x z H).add K)
        (Arc.float S x a b + night p y) d2)

variable [Fintype ι] [Fintype D] [DecidableEq D] [DecidableEq ι]
local notation "trial₀" => inspect S x z H

namespace Permit

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
private theorem transp {j : Jump (HD I G)} {e : HD I G}
    (src : j.Here P.F K) (bij : Bij (j.lift P.F K d1) d e) :
    ∃ φ : P.co K d 1 ≃ₗ[E.R] P.co K e 2,
      Transparent φ ∧ Runs (j.lift P.F K d1) d e φ.toLinearMap := by
  have land := (j.lift P.F K d1).runs bij.le
  refine ⟨.ofBijective _ bij.bijective, ?_, land⟩
  intro o u
  have h := ((op_runs o d1 (add_zero d).le).lands u).seq (land.lands _)
  rw [← src.lift_op src] at h
  exact h.uniq ((land.lands u).seq ((op_runs o d2 (add_zero e).le).lands _))

theorem test [Fabric.ForestTheorem] (r : Permit p S π y l)
    (o : Outpost p x y z T K)
    {v : l.V K (bay S x) d1}
    (good : v ∈ survey p S π l y z x K)
    (trial : Trial p.P H)
    {w : l.V ((trial₀).add K) (Arc.float S x a b) d1}
    (post : Lands (l.test trial₀ K d1) v w) :
    LinkedTests p S π l.dock l.gP.r l.gX.r x y w.1 w.2 := by
  simp only [survey, Submodule.mem_iInf] at good
  have fan := o.test (S := S) trial
  have ch : Chart p y (insert x (insert z T)) 1 (Arc.float S x a b : HD I G) :=
    float_chart o.xy ..
  have angle := ch.angle r.ok (float_laid ..)
  have site := r.here fan
  let d := (Arc.float S x a b : HD I G)
  let e := d + night p y
  suffices Bij (l.jump.lift P.F ((trial₀).add K) d1) d e ∧
      Bij (l.jump.lift X.F ((trial₀).add K) d1) d e by
    obtain ⟨φ,hφ,jφ⟩ := transp site.p this.1
    obtain ⟨ψ,hψ,jψ⟩ := transp site.x this.2
    refine ⟨o.xy, _, _, fan, angle, r.connects o.xy fan angle, φ, ψ, hφ, hψ,
      mem_zone.mp (good H trial a b) _ ?_⟩
    rw [Lantern.assay, (r.here o.fan).swing_test site]
    refine post.seq ?_
    exact (((jφ.pow _).lands w.1).zip ((jψ.pow _).lands w.2) rfl)
  constructor
  · rw [r.leap]
    exact ch.bij r.ok r.nat.pUse.loom fan.tree (isolated o.xy fan) d1
  · rw [r.leap]
    exact ch.bij r.ok r.nat.xUse.loom fan.tree (isolated o.xy fan) d1

variable [HitchAPI G]

private theorem result (r : Permit p S π y l) (o : Outpost p x y z T K)
    (hc : c.OK p) {v : l.V K d d1} (seed : l.Seed s v)
    (trial : Trial p.P H) {e} (ld : Laid I.all e)
    {w : l.V ((trial₀).add K) e d2}
    (post : Lands (l.assay trial₀ K) v w) :
    l.Kindled (s).b (mend (s).b e) w := by
  have ne : (s).b.pair ≠ (trial₀).pair := by
    change ({x, y} : Set ℕ) ≠ {x, z}
    intro eq
    have mem : y ∈ ({x, z} : Set ℕ) := by rw [← eq]; simp
    simp [o.xy.symm, o.yz] at mem
  obtain ⟨_, _, ready⟩ := r.ready
  refine seed.kindle ready (r.fit o hc) (r.here o.fan)
    (inspect_ok o.xz trial) ne (r.test_fit o hc trial) (mend_fee ..) ?_ post
  apply r.pulls o.xz trial hc (hc.rings o.xz trial r.broad r.long)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rw [Fuse.both, Trip.add, Cable.flagG]
    exact Set.mem_insert _ _
  · exact Spread.insert (layFlagG hc) (.insert (layFlagB hc) (o.test trial).spread)
  · exact ((ld.sub (layFeeB hc)).add (layFlagB hc)).add (layFlagG hc)

variable {v : l.V K (bay S x) d1}

theorem pass (r : Permit p S π y l) (o : Outpost p x y z T K)
    (rich : c.Rich p) (seed : l.Seed s v) :
    v ∈ survey p S π l y z x K := by
  simp only [survey, Submodule.mem_iInf, mem_zone]
  intro H trial a b w post
  have fit := r.test_fit o rich.ok trial
  have ld := (float_laid S x a b).add (night_laid (I := I) p y)
  have res := result r o rich.ok seed trial ld post
  refine cash res (rich.sample.pencil π) ?_ fit.p.b fit.x.b
    (o.test trial).spread ld
  change pike S x c.fare = _
  rw [rich.fare]

theorem paid (r : Permit p S π y l) (o : Outpost p x y z T K)
    (hc : c.OK p) (fare : c.fare = HB.natScale ^ 5)
    {m : l.Bill (reward x)} (con : Contract p S π x y m)
    (primed : l.Primed s m d v) :
    v ∈ survey p S π l y z x K := by
  simp only [survey, Submodule.mem_iInf]
  intro H trial a b
  have fit := r.test_fit o hc trial
  have ld := (float_laid S x a b).add (night_laid (I := I) p y)
  refine primed.test con.ok (r.here o.fan) (inspect_ok o.xz trial)
    (sub_add_cancel ..) ?_
  intro _ seed _ test _ bill
  exact con.cash hc fare o.xy (o.test trial)
    ((float_chart o.xy a b).angle r.ok (float_laid ..)) fit
    (result r o hc seed trial (ld.sub (reward_laid _)) test) bill

end Permit
end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
