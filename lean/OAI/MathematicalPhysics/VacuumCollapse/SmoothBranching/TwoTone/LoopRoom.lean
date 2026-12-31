module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.Loop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone.LoopBed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Score

/-!
# Reference and cabinet, playback schedule

The bridge module. `Hall`: what we want from paired reference
stages, including apertures (`Room`). `Cabinet`: what we want from
a calibrated family in the effective equation. Playback schedules
the loop when such a family is available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone

set_option autoImplicit false
noncomputable section

section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-!
# Aperture in paired chambers

An open condition (near fixed-period echoes), with positive room at
spherical stages. Here no separate winding cut is needed: both chambers
have the tests of a bare course further controlling the away branches.
-/

@[expose] public section

open Geometry Cyl PRS

def Aperture (r : ℝ) (f : Fabric) (h : Sheet) :=
  Sector.WideAt 1e-50 r (gi f) ∧
  Sector.Round r f ∧ Sector.I r (fun _ _ => 1) h (gi f)

structure Room (r : ℝ) (g : Fabric) : Prop where
  bare : Course.Bare 0 1 g
  pos : 0 < r
  tiny : r < 1e-60
  sectors (b) : Aperture r (PRS.face b g) (Flight.sheet g b)

namespace Room

class API : Prop where
  mono {r g} (h : Room r g) {r'} (hp : 0 < r') (hle : r' ≤ r) : Room r' g
  stable {r g} (h : Room r g) :
    ∃ ε > 0, ∀ g', Echo 1 g' → cdGauge 5 (g' - g) ε → Room r g'
  cd {r g} (h : Room r g) (b) : ContDiffOn ℝ 5 (PRS.face b g) X
  only {r g} (h : Room r g) (b) : (Flight.sheet g b).Only (gi (PRS.face b g)) (shell 0 Sector.R)

export API (mono stable cd only)

end Room

end

/-!
# Full reference assumptions

We request a line at each sufficiently high order separately;
nothing like convergence across orders is needed. The station
hypothesis also follows from the motor reference Plot; included
since it is naturally available.
-/

@[expose] public section

namespace Bed

open PRS

structure Hall (L : Bed) (n : ℕ) : Prop extends L.Rich n, L.Opening where
  room (p) : ∃ r, Room r (L.y p).1
  lit (p) : Vacuum.Lit (L.y p).1
  station (p) : Cone.GasGood 1 (L.y p)

class HallAPI : Prop where
  hall : ∀ᶠ n in atTop, ∃ L : Bed, L.Hall n

end Bed

end

/-!
# A cabinet of stationary settings and the loop

The calibrated gas seeds need to be available just for small positive
steering amplitude (individually near each setting with amplitude zero).
Pick a continuous primary-dependent amplitude allowance, then run the paired
tempo schedule.
-/

section

open Sphere PRS Render Cyl Geometry

@[expose] public section

namespace Cabinet

variable (c : Cabinet)

structure Tuned (k : ℕ) (u : Console) : Prop where
  cont : (seedC (gasMode 2) k).Tendsto c.seed (𝓝 u) (c.seed u)
  gas : Vacuum.MacroSeed k (c.seed u)
  lit : Vacuum.Lit (c.g u)
  room : Room u.1.2 (c.g u)
  held (b) : Cadence.Held (gi (PRS.face b (c.g u))) (Flight.sheet (c.g u) b)
  star (b) : (Flight.sheet (c.g u) b).Star (gi (PRS.face b (c.g u))) (c.κ b u)
    (Tempo.rates u.2.1 (μ u)) (c.κ b u + μ u * u.2.2) (μ u)
  sheet (b) : TendsCOn 1 (𝓝 u) (fun v => (Flight.sheet (c.g v) b).state)
    (Flight.sheet (c.g u) b).state {y | rad y.2 = 1}

structure Valid (k : ℕ) : Prop where
  pitch : Pitch c.β
  cont (b) : Continuous (c.cost b)
  small (p) : ∀ d ∈ stops, ∀ᶠ u in 𝓝 ((p, 0), d), 0 < u.1.2 → c.Tuned k u

class API : Prop where
  make (k) : ∃ c : Cabinet, c.Valid k

end Cabinet
end

namespace Cabinet

variable {c : Cabinet} {k j a S : ℕ}

lemma allowance (h : c.Valid k) :
    ∃ m : ℝ → ℝ, Continuous m ∧ (∀ p, 0 < m p) ∧
      ∀ p, ∀ l ∈ Ioc 0 (m p), ∀ d ∈ stops, c.Tuned k ((p, l), d) := by
  apply Sphere.small_width
  intro p
  have he : ∀ᶠ x in 𝓝 (p, 0), ∀ d ∈ stops, 0 < x.2 → c.Tuned k (x, d) :=
    stops_compact.eventually_forall_of_forall_eventually (h.small p)
  rw [nhds_prod_eq] at he
  filter_upwards [he.filter_mono (prod_mono le_rfl nhdsWithin_le_nhds),
    tendsto_snd self_mem_nhdsWithin] with x hx hl d hd
  exact hx d hd hl

def set (t : Tempo.Schedule) (u : ℝ) : Console := ((t.loop u, t.l (t.loop u)), t.d, t.e)

open SmoothBranching.Frame
variable [Room.API]

lemma along {t : Tempo.Schedule} {m}
    (ht : ∀ b, t.Meets (c.β b) (c.cost b) m a S)
    (hj : 2 ≤ j) (hy : 100 ≤ S) (hs : common a ≤ 0.0001)
    (ha : ((j + 3 : ℕ) : ℝ) * common a ≤ 0.01)
    (h : ∀ u, c.Tuned k (set t u)) :
    ∃ v : Loop, v.Valid k j a S := by
  have hb := ht false
  have hc : Continuous (set t) :=
    (hb.loop_continuous.prodMk (hb.l_continuous.comp hb.loop_continuous)).prodMk continuous_const
  have hp : Function.Periodic (set t) 1 := fun u => by simp only [set, hb.loop_periodic u]
  obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ := (hp.compact_of_continuous one_ne_zero hc).exists_isMinOn
    (range_nonempty _) continuous_fst.snd.continuousOn
  have hr := (h u₀).room
  refine ⟨⟨fun u => c.seed (set t u), fun b => t.band (c.β b) (c.cost b), (set t u₀).1.2⟩,
    hp.comp c.seed, fun u => congrArg c.seed (by simp only [set, hb.loop_even u]),
    fun u ε he => (hc.tendsto u).eventually ((h u).cont ε he),
    fun u => (h u).gas, fun u => (h u).lit, fun u => (h u).room.bare,
    ?_, hr.pos, hr.tiny, fun b u _ hr hle => ((h u).room.mono hr
      (hle.le.trans (hu₀ (mem_range_self u)))).sectors b⟩
  intro b
  exact ⟨hj, hy, hs, ha, (ht b).cycle,
    fun u => (h u).room.bare.base b,
    fun u => ((h u).room.cd b).of_le (by decide),
    fun u => (h u).held b,
    fun u => (h u).star b,
    fun u _ hx => ((h u).sheet b _ hx).reindex (hc.tendsto u),
    hp.comp (fun u => Flight.sheet (c.g u) b)⟩

public theorem playback [API] : LoopAPI where
  loop k j hj := by
    obtain ⟨c, h⟩ := API.make k
    obtain ⟨m, cm, pm, hm⟩ := allowance h
    have hc : Tendsto common atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have ha : Tendsto (fun a => ((j + 3 : ℕ) : ℝ) * common a) atTop (𝓝 0) := by
      simpa using hc.const_mul (((j + 3 : ℕ) : ℝ))
    filter_upwards [Tempo.schedule_pair h.pitch.cont h.pitch.pos h.pitch.tiny h.cont
      (fun b => (h.pitch.cross b).imp fun _ => Or.inl) cm pm,
      hc.eventually (ge_mem_nhds (show (0:ℝ) < 0.0001 by norm_num)),
      ha.eventually (ge_mem_nhds (show (0:ℝ) < 0.01 by norm_num))]
      with a ht hs ha
    filter_upwards [ht, eventually_ge_atTop 100] with S ⟨t, ht⟩ hy
    apply along ht (le_trans (by decide) hj) hy hs ha
    intro u
    have hb := ht false
    exact hm _ _ (Ioo_subset_Ioc_self (hb.l_mem _)) _
      ⟨abs_le.mp hb.d_small.le, abs_le.mp hb.e_small.le⟩

end Cabinet

end

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.TwoTone.Cabinet.playback

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TwoTone
