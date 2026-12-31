module

public import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.Joint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureRide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoProvider
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Connector
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult

/-!
# Proof of both results from programmable visibility

## Projecting the Cauchy conclusions

Work at the level of a single development from Smooth Branching.
In particular we spell out the joint experiment:

* use the placement of simultaneous experiments in the smooth passage,
* select continuum many maximal enlargements by the distinction result,
* apply persistence of the observation window to those very enlargements,
* also obtain equality of all derivatives at the crossing by continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

set_option autoImplicit false
open SmoothBranching

open Set Filter
open scoped ContDiff Topology
open SmoothBranching.Lor SmoothBranching.Future

variable {N : Mfd 4}

attribute [local instance] makeCurvatureAPI Connector.makeConnectAPI Connector.makeParallelAPI
  makeGeoAPI makeKAPI

variable {g : Lor N} {M : Set N}

/-- Derivatives at the horizon are limits of the derivative readings in M.
We use the existing naturality and regularity of `wave`, the sequence of
derivatives of the reading. -/
lemma jet_limit (reg : g.Regular ∞ M)
    (b : Branch N) (iso : g.IsoEmb b.X.g ∞ M b.X.U b.mark) (r : b.X.Regular ∞)
    {p : Tangent N} {T : ℝ} (pos : 0 < T)
    (life : Ico 0 T ⊆ g.life M p) (exit : b.X.g.Lives b.X.U (b.observer p) T)
    (v : V 4) (n : ℕ) :
    Tendsto (fun s => g.wave M p v s n) (𝓝[<] T)
      (𝓝 (iteratedDeriv n (b.record p v) T)) := by
  have record : iteratedDeriv n (b.record p v) T =
      b.X.g.wave b.X.U (b.observer p) (b.vector p v) T n :=
    congrFun (exit.wave_eq r (b.vector p v)) n
  rw [record]
  refine ((exit.deriv_wave r (b.vector p v) n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ico_mem_nhdsLT pos] with s hs
  exact congrFun (iso.toLocalIso.wave_map reg r (life hs) v) n

variable {r : ℕ} {σ : V 3 → N}

lemma futures {P H S J : Set N} {h : Lor N} {B D : Set N} {F : Sky N}
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
    (mg : g.MG M σ)
    (cf : CausalFacts r true g M σ P H S J h B D F a γ)
    (pl : Last.Placement g M σ P H S J h B D F) :
    Futures g M σ S J γ := by
  obtain ⟨_, experiments⟩ := pl.available
  obtain ⟨G, good, distinct, _, _, L, _, full, detects⟩ :=
    (pl.games experiments).1 ∅ countable_empty
  have typical : Typical L := ⟨full.1, full.2⟩

  -- Select maximal enlargements indexed by the reals.
  obtain ⟨e, Y, _, maxes, separation, _⟩ := distinct.exists_maximal
  let z (i : ℝ) := e ((), i)
  choose f enlarge using fun i => maxes ((), i)
  let b (i : ℝ) : Branch N := ⟨Y ((), i), f i, G.g (z i)⟩
  have ein i : (b i).X.Einstein 0 ∞ := (enlarge i).2.1
  have reg i : (b i).X.Regular ∞ := (ein i).toRegular

  -- Retention in these maximal enlargements
  have retains {p T δ} (win : Detects G p T δ) (i : ℝ) :
      Retains G p T δ (z i) (b i).X (b i).mark :=
    win.persists _ _ _ (reg i) (enlarge i).1
  have pair {i j : ℝ} (ne : i ≠ j) : ((), i) ≠ ((), j) :=
    fun eq => ne (congrArg Prod.snd eq)

  refine ⟨G.D, b, L, good.proper, good.subset, ?_,
    (fun _ _ ne => separation (pair ne)), typical, ?_⟩
  · intro i
    obtain ⟨l, hl⟩ := typical.nonempty
    obtain ⟨_, _, win, _⟩ := detects l hl
    exact {
      vacuum := ⟨(ein i).ricciFlat, (enlarge i).2.2.1⟩
      maximal := fun Z hZ => (enlarge i).2.2.2 Z hZ.einstein hZ.connected
      embedding := (retains win i).isoEmb
      proper := (retains win i).proper
      subextension := ⟨(good.einstein (z i)).ricciFlat, good.connected⟩
      agree := (good.agree (z i)).mono subset_union_left
      strong := good.strong (z i)
      past := good.past (z i)
      horizon := good.horizon_eq (z i) _ mg.cauchy
      inclusion := (enlarge i).1 }

  -- Now observe in every maximal enlargement.
  intro l hl
  unfold Witnesses
  intro p
  obtain ⟨T, δ, win, _⟩ := detects l hl
  have cross := (pl.crosses _ _).mpr win.cross
  have exit i : (b i).X.g.Lives (b i).X.U ((b i).observer p) T :=
    (retains win i).crossing.lives ⟨cross.pos.le, (lt_add_of_pos_right _ win.pos).le⟩

  refine ⟨T, δ, win.pos, cross, win.end_time, cf.receives _ _ (cf.cross _ _ cross), ?_, ?_⟩
  · intro i
    have rX := reg i
    exact {
      passage := win.crossing (z i)
      point := congrArg Tangent.base (win.common (z i)).1
      crossing := (retains win i).crossing
      carriage := Regular.carriage rX (exit i).base_mem
      rest := (retains win i).rest
      smooth := fun v => (Regular.smooth_tide rX _ ((b i).vector p v)).contDiffAt
        ((rX.two.isOpen_life _).mem_nhds (exit i)) }

  intro i j ne v hv
  have limit (m : ℝ) := jet_limit mg.toRegular (b m) (retains win m).isoEmb (reg m)
    cross.pos win.life (exit m) v
  refine ⟨fun n => tendsto_nhds_unique (limit i n) (limit j n), fun t ht => ?_⟩
  have distinguish := win.finite (z i) (z j) (e.injective.ne (pair ne)) v v hv hv t ht
  filter_upwards [distinguish, (isOpen_Ioo.eventually_mem ht).filter_mono nhdsWithin_le_nhds]
    with s hne hs
  have rec_eq (m : ℝ) : (b m).record p v s = tide (G.region (z m)) p v s :=
    (retains win m).tide_eq _ _ ⟨(cross.pos.trans hs.1).le, hs.2.le⟩
  rw [rec_eq, rec_eq]
  exact hne

lemma collapse {f s w strong}
    (mg : g.MG M σ) (prog : Programmed r f s w strong N g M σ) :
    Collapse r N g M σ := by
  obtain ⟨P, c, S, h, B, D, F, a, γ, hA⟩ := prog
  refine ⟨P, c, S, h, B, D, F, a, γ, {
    causal := hA.causal
    past := hA.complete
    visible := hA.visible
    noTrap := hA.noTrap
    signed := ?_
    ends := hA.ends
    cylinder := hA.cylinder
    transverse := hA.nullEnd
    futures := futures mg hA.causal hA.placement
    vanishes := (hA.further.vanishes _ hA.causal.sky.frame).1
    canonical := hA.further.canonical
    affine := hA.further.affine }⟩
  intro i s hs
  have em := hA.causal.emitters i
  exact (em.winds rfl).signedK mg.toRegular.two (fun t => em.mem t) hs

/-! ## Both problems for the same catalogue -/

public theorem of_programmable_visibility (prog : ProgrammableVisibility) (ce : NewsCEAPI) :
    Joint := by
  intro r hr
  obtain ⟨f, hf, program⟩ := (prog r hr).exists_of
  obtain ⟨s, hs, ha, hb⟩ := hf.exists_script
  obtain ⟨w, d₀, j₀, sweeps⟩ := program s hs ha hb
  obtain ⟨c, hc⟩ := sweeps (max j₀ 100) (le_max_left ..)
  obtain ⟨⟨pos, _, mem, _⟩, _⟩ := hc.reference
  refine ⟨_, le_max_right j₀ 100, c.wide, ⟨hc.wide_open, ⟨_, mem⟩, ?_⟩, ?_⟩
  · intro d hd
    obtain ⟨mg, data, story⟩ := hc.outcome d hd
    exact ⟨_, _, _, _, mg, data, collapse mg story⟩
  obtain ⟨F, cube, recov, _⟩ := hc.cubes 0 0 (fun i => Fin.elim0 i)
  refine ⟨_, _, c.recover, hc.incoming_nonempty, hc.incoming_open, hc.pulse, ?_,
    ⟨_, F, pos, cube, recov⟩⟩
  intro news hnews
  obtain ⟨wide, _, _, radiates⟩ := hc.recovered news hnews
  refine ⟨wide, ?_⟩
  intro _ _ _ _ mg data
  obtain ⟨X, e, universal, early⟩ := radiates mg data
  exact ⟨X, e, universal, ce.equations universal.1.collar, early⟩

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
