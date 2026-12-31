module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Fills
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.CE.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.NewsConeWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.IntegralAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace.Reheat
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace.Ripple
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Quiet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsCut

/-!
# The family of fillings

We feed the news solver chopped data plus a small perturbation in
the Schwartz topology. The chop radius sets the blending scale of
the solve; for fixed chop this scale is not varied.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-! ## Feeding differences through the conormal estimate -/

section
open SmoothBranching.Cartan SmoothBranching.Ultra SmoothBranching.NP.G SmoothBranching.NP.SE

variable [SampleAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI] [GaugeAPI]
  [Profile] [ProfileAPI] [YMAPI] [IndicialAPI]

variable {r : Rig} {k : Reference}
variable {P : WP.Buffer r} {a₀ : SE.Seed r k} {b₀ : Batch}
  {ε : Hy ℝ} {a : Hy (SE.Seed r k)} {b : Hy Batch}
  (h : Ripple P ε a a₀ b b₀)
include h

lemma heat : WP.Buffer.AllEarly (b.u - b₀.u) ε := by
  intro t ht
  refine ⟨_, _, WP.Buffer.front_input (h.left.mono fun hl => hl.reached.mono ht.2.le)
    (h.right.reached.mono ht.2.le) (.of_forall ⟨ht.1, le_rfl⟩) ht.2 h.pos h.tiny ?_⟩
  intro d x hx
  let s : View r 3.8 d := ⟨id, x, P.rig, hx⟩
  exact ⟨(h.gauge_gap s).diff.cost.jet, fun _ => (h.representatives s).cost.jet⟩

end

open SmoothBranching.Cartan SmoothBranching.Ultra SmoothBranching.NP.G SmoothBranching.NP.SE SmoothBranching.NP.WP SmoothBranching.News

/-! ## Extracting neighborhoods -/

variable {r : Rig} {k : Reference}

lemma conv {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {u : ι → Filling} {b : Filling}
    (h : ∀ x : Hy ι, Near l x → Filling.Conv r uf (fun i => u (@x i)) b) :
    Filling.Conv r l u b := by
  obtain ⟨x, hx⟩ := exists_near l
  have b := h x hx
  constructor
  · intro z hz
    obtain ⟨hg, ho, hd⟩ := b.bulk z hz
    exact ⟨.of_near hg.contDiffAt (fun _ hx => ((h _ hx).bulk z hz).1),
      .of_near ho.contDiffAt (fun _ hx => ((h _ hx).bulk z hz).2.1),
      .of_near hd.contDiffAt (fun _ hx => ((h _ hx).bulk z hz).2.2)⟩
  · intro j m hm he z ht hn hz
    have a := b.face j m hm he z ht hn hz
    exact .of_near a.contDiffAt fun _ hx => (h _ hx).face j m hm he z ht hn hz

lemma saturate {f : Hy News} {ρ : Hy ℝ} (hp : Ev (0 ≤ ρ)) (hρ : Near (𝓝 0) ρ)
    (h : ∀ k (e : ℝ), 0 < e → Ev (Control k 3.9 f e)) :
    ∃ ε : Hy ℝ, Ev (0 < ε) ∧ ε ≺ 1 ∧ (∀ k, Ev (Control k 3.9 f ε)) ∧ ρ ≺ ε ^ 10 := by
  let e (n : ℕ) := 1 / ((n : ℝ) + 1)
  have he n : 0 < e n := by unfold e; positivity
  obtain ⟨N, hN, hf⟩ := overspill
    (fun n => Control n 3.9 f (e n) ∧ ρ ≤ e n * (e n) ^ 10)
    (fun n => (h n _ (he n)).and (hρ.mem (ge_mem_nhds (mul_pos (he n) (pow_pos (he n) _)))))
  have t := near_zero_iff.mp (hN.map tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨e N, .of_forall (he _), t, fun k => ?_,
    (Bound.of_le hp (hf.mono And.right)).trans_strict ?_⟩
  · exact (hf.and (near_atTop.mp hN k)).mono fun hu => hu.1.1.lower hu.2 le_rfl
  · simpa only [one_mul] using! t.mul_bound (Bound.refl ((e N) ^ 10))
      (.of_forall (pow_pos (he _) _).ne')

/-! ## Parameter prescription -/

structure Base (r : Rig) where
  k : Reference
  P : Buffer r

variable (d : Base r)

def seed (p : ℝ × News) : SE.Seed r d.k := ⟨Flux.cut p.1 d.k.f + p.2, p.1⁻¹⟩

structure Base.Good : Prop where
  ref : d.k.Valid r
  quiet : ∃ t, ∀ p ∈ cyl, p 0 < t → d.k.f p = 0

lemma Base.Good.sym {d : Base r} (h : d.Good) : Flux.Has 4 4 d.k.f :=
  Flux.initial h.ref.smooth h.ref.control

lemma base [ReducedAPI] [SampleAPI] [GeometryAPI] [YMAPI] [GAPI] (hr : r.Good) :
    ∃ d : Base r, d.Good := by
  obtain ⟨_, h⟩ := hr.developed
  obtain ⟨k, hk, _, _, _, _, u, hu⟩ := Quiet.marked ⟨hr, h⟩
  obtain ⟨P⟩ := exists_buffer hr
  exact ⟨⟨k, P⟩, hk, u, hu⟩

lemma family (h : d.Good)
    {p : Hy (ℝ × News)} (hp : Near (atTop ×ˢ newsSmall) p) :
    ∃ ε : Hy ℝ, SE.Family ε (seed d p) := by
  have hR := hp.map tendsto_fst
  have hs := hp.map tendsto_snd
  have hr := hR.ev (eventually_ge_atTop 1)
  have hr' := hr.mono fun hr => inv_pos.mpr (zero_lt_one.trans_le hr)
  have ha := hr.mono fun hr => h.sym.pulse (by norm_num) h.ref.smooth hr
  have hb := hs.ev eventually_newsSmall_schwartz
  have hc k (e : ℝ) (he : 0 < e) : Ev (Control k 3.9 ((seed d p).f - d.k.f) e) := by
    have a := h.sym.approx (by norm_num) k (by norm_num : (3.9:ℝ) < 4) (half_pos he)
    filter_upwards [ha, hb, hR.ev a,
      hs.ev (eventually_newsSmall_control k 3.9 (half_pos he))] with _ ha hb hy hz
    change Control k 3.9 (_ + _ - _) _
    rw [add_sub_right_comm, ← add_halves e]
    exact hy.add hz (ha.toSmooth.sub h.ref.smooth) hb.toSmooth
  obtain ⟨ε, he, ht, hc, hw⟩ := saturate (hr'.mono le_of_lt) (hR.map tendsto_inv_atTop_zero) hc
  exact ⟨ε, ⟨d.P.rig, h.ref⟩, (ha.and hb).mono (fun h => h.1.add h.2), he, ht, hc, hr', hw⟩

lemma drift (R : ℝ) (s : News) {t : Hy News} (ht : Near newsSmall t) :
    ∃ ε : Hy ℝ, Drift ε (seed d (R, s + t)) (seed d (R, s)) := by
  obtain ⟨ε, hp, hε, hc, _⟩ := saturate (.of_forall le_rfl) (Near.const 0)
    (fun k _ he => ht.ev (eventually_newsSmall_control k 3.9 he))
  refine ⟨ε, .of_forall rfl, hp, hε, fun k => ?_⟩
  simpa [seed] using hc k

/-! ## The family -/

variable [Profile]

def batch (p : ℝ × News) := Classical.epsilon (Stored d.P (seed d p))

def Holds (p : ℝ × News) := Stored d.P (seed d p) (batch d p)

def launch (p : ℝ × News) := (batch d p).fill (seed d p)

variable [SampleAPI] [RefAPI] [IntegralAPI] [GAPI] [ReducedAPI] [GaugeAPI]
  [ProfileAPI] [YMAPI] [IndicialAPI]
  [SubsidiaryAPI] [CE.API] [ConeWaveAPI]

lemma holds (h : d.Good) : ∀ᶠ p in atTop ×ˢ newsSmall, Holds d p := by
  refine eventually_iff_near.mpr fun p hp => ?_
  obtain ⟨_, hf⟩ := family d h hp
  obtain ⟨_, _, hb⟩ := store hf d.P
  exact hb.mono fun hb => Classical.epsilon_spec ⟨_, hb⟩

variable [GeometryAPI]

omit [SubsidiaryAPI] [ConeWaveAPI] in
lemma varies {R : ℝ} {s : News} (h : ∀ᶠ t in newsSmall, Holds d (R, s + t)) :
    Filling.Conv r newsSmall (fun t => launch d (R, s + t)) (launch d (R, s)) := by
  have h₀ : Holds d (R, s) := by simpa using pure_le_newsSmall h
  refine conv (fun t ht => ?_)
  obtain ⟨_, hd⟩ := drift d R s ht
  exact (contrast_varies (ht.ev h) h₀ (heat ⟨hd, ht.ev h, h₀⟩)).conv

lemma ideal (h : d.Good) :
    Filling.Conv r (atTop ×ˢ newsSmall) (launch d) (center r d.k).fill := by
  refine conv fun p hp => ?_
  obtain ⟨_, hf⟩ := family d h hp
  exact (contrast_ideal hf (hp.ev (holds d h))).conv

public theorem makeFillsAPI [SurfaceAPI] [Lor.PathTheory] [Lor.LimitAPI] : FillsAPI where
  make {r} hr := by
    obtain ⟨d, h⟩ := base hr
    obtain ⟨_, hl, _, ht, hprod⟩ := eventually_prod_iff.mp (holds d h)
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp hl
    obtain ⟨U, hU, ho, h0⟩ := exists_newsOpen_subset ht
    let R (n : ℕ) := max r₀ (max 1 (n : ℝ))
    have hpos n : 1 ≤ R n := (le_max_left ..).trans (le_max_right ..)
    have hlim : Tendsto R atTop atTop :=
      tendsto_atTop_mono (fun _ => (le_max_right ..).trans (le_max_right ..))
        tendsto_natCast_atTop_atTop
    have store (n) {s} (hs : s ∈ U) : Holds d (R n, s) :=
      hprod (hr₀ _ (le_max_left ..)) (hU hs)
    refine ⟨⟨d.k.z, U, (center r d.k).fill,
      fun n s => launch d (R n, s)⟩, {
      centered := ⟨rfl, rfl⟩
      center := (sound_center hr h.ref).good
      pulse n := by
        change News.Schwartz (_ + 0) ∧ News.CompactTime (_ + 0)
        rw [add_zero]
        exact ⟨h.sym.pulse (by norm_num) h.ref.smooth (hpos n), Flux.cut_compact (hpos n) _⟩
      match_chop T := ?_
      origin := h0
      open_news := ho
      solve n _ hs := (store n hs).sound.good
      add n s _ := by
        change _ = _ + 0 + s
        rw [add_zero]
        rfl
      ideal := (ideal d h).reindex (hlim.prodMap tendsto_id)
      varies n _ hs := varies d ((ho _ hs).2.mono (fun _ ht => store n ht))
    }⟩
    filter_upwards [hlim.eventually (h.sym.dataS_cut (by norm_num) h.quiet T)] with n hn p hp ht
    change dataS (_ + 0) p = _
    rw [add_zero]
    exact hn p hp ht

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Pulse.Old.Furnace.makeFillsAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Furnace
