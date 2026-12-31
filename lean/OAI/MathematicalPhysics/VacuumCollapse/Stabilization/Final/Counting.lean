module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Public.StatementClaims
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.FinalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Stability.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Distinguish.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraDesign
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Multiplicity for examples realizing root designs

We start with the A+B example (`Track` interface), choosing a root
design as the return data. `PeriodBranch` then solves and classifies
a fixed-residual problem near marginality, in the prescribed gauge.
We upgrade this to counting nearby *spacetimes*:

* `Regauge` upgrades exhaustion to all vacuum competitors up to
  changes of coordinates, using one neighborhood of marginality.
* The advice in `Track` identifies the branch solutions themselves
  as genuine spacetimes as in the headline and identifies their spectra.
* `Distinguish` tells them apart up to unmarked isometry by a
  spectral determinant. This is where we use root designs separating
  traces (not just indices).
* `Stability` gives nonlinear attraction on branches of index zero.

This assembly is pointwise, with estimates, so we only have to handle
ultra sequences at the last step (to run the solver and then extract
uniform neighborhoods).
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra Stabilization.Public Stabilization.PeriodBranch Stabilization.Regauge SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha
open scoped Topology Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "m" => Example.searchOrder

variable {d : ℕ} {θ : Turf} {γ : ℕ} {β : ℝ} {R : East.Reader d}

private theorem frame_attracts [Stability.API]
    {P : ℝ} {k : ℕ} {s : Setup} {u : U}
    (hf : East.Frame θ γ P k s u β R)
    (neg : β < 0) (idx : ReturnIndex 0 ((East.ret γ P β s u).action R))
    (vac : ∀ t x, x ∈ East.core → (s.expand 0).F u t x = 0)
    {j : ℕ} (lo : 600000 ≤ j) (hi : j+40 ≤ k) :
    Attracts s u j := by
  exact Stability.API.attracts hf.toBase vac (by omega) hi
    (Stability.API.frame_stable hf neg idx (by omega))

private theorem core_sub : East.core ⊆ DE.disk :=
  fun _ hx => hx.1

private theorem vacuum
    {P : ℝ} {k : ℕ} {s : Setup} {u : U} [ClipAPI] [GeometryAPI]
    (hf : East.Frame θ γ P k s u β R)
    (vac : ∀ z, sp z ∈ DE.disk → weft .e u z = 0) :
    Vacuum u := by
  intro z hz
  have hw := vac z (le_trans (show (0.123 : ℝ) ≤ 0.130 by norm_num) hz)
  have hk : 2 ≤ k := (by decide : 2 ≤ 600000).trans hf.low
  have hc : ContDiffAt ℝ 2 u.uncurry z := hf.hall.profile.cd.contDiffAt.of_le
    (show (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) from Nat.cast_le.mpr hk)
  have hg : Reduced.Good (u.uncurry z) := ClipAPI.safe_good (hf.ready _ _ (mem_univ _))
  exact (weft_ricci hc hg).mp hw

private theorem fixed_root
    {P : ℝ} {k : ℕ} {s : Setup} {u v : U} {ε : ℝ}
    (hf : East.Frame θ γ P k s u β R)
    (h : Fixed (m - 2000) γ P s u ε v) :
    Root γ P 600000 s u v := by
  refine ⟨⟨?_, ?_, h.candidate.periodic.sub hf.hall.periodic, ε, h.size⟩, h.ready, h.eqn⟩
  · exact fun t _ => (h.candidate.profile.per t).sub (hf.hall.profile.per t)
  · exact fun t x hx => sub_eq_zero.mpr (h.candidate.inner t x hx)

variable {ex : Example d} {G : Network}
  {A : V d →L[ℝ] V d} {Q : V d →L[ℝ] V d →L[ℝ] V d}

namespace Track
open scoped SmoothBranching.Ultra.UPar

private theorem ample (tr : Track ex A Q θ γ β R) :
    m ≤ branchLevel θ := by
  unfold Example.searchOrder
  upar at tr.center.frame.valid.tower

variable [East.BaseAPI] [ClipAPI] [GeometryAPI]

private theorem station (tr : Track ex A Q θ γ β R)
    (claims : ex.Claims G A Q) {σ : ℝ} (hσ : σ ∈ ex.interval) :
    Regauge.Station m γ ex.P 0.196 (ex.cyl σ).east (ex.cyl σ).v := by
  have hf := tr.frame σ hσ
  have le : m ≤ level θ := tr.ample.trans (Nat.sub_le ..)
  obtain ⟨_, _, h⟩ := claims.expansion
  exact ⟨(hf.toBase.mono (by decide) le).hall, hf.ready, hf.no_alloc, tr.czero σ hσ,
    vacuum hf (h σ hσ).1.sound.east.vacuum⟩

variable [Stability.API] [Regauge.API] [Distinguish.API]
  {ι : Type} {indices : ι → ℕ} {y : ι → V d}

private theorem package (tr : Track ex A Q θ γ β R)
    (claims : ex.Claims G A Q) (design : RootDesign A Q indices y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ {η C σ v},
      η ≤ δ → σ ∈ ex.interval →
      Family θ γ ex.P (branchLevel θ) (ex.cyl σ).east (ex.cyl σ).v
        β R indices y ε C σ v →
      Close m (ex.cyl 0).east (ex.cyl 0).v δ (ex.cyl σ).east (ex.cyl σ).v →
      (∀ i, Iso (branchLevel θ) univ (v i - (ex.cyl 0).v) r) →
      ex.ListAt indices η C σ v := by
  -- Three uniform neighborhoods.
  have hf := tr.center.frame
  have armor : Regauge.Armor θ ex.P 0.196 (ex.cyl 0).east (ex.cyl 0).v :=
    ⟨hf.valid, hf.damped, hf.zephyr, hf.armored⟩
  have top : m ≤ θ.S :=
    tr.ample.trans ((Nat.sub_le ..).trans (Nat.div_le_self ..))
  obtain ⟨δ, hδ, exhausts⟩ := Regauge.API.exhausts (by decide) top
    (tr.station claims ⟨le_rfl, claims.pos⟩) armor hε
  obtain ⟨a, ha, advice⟩ := tr.advice
  obtain ⟨b, hb, persist⟩ := Distinguish.API.persist hf.toBase tr.noKilling
  refine ⟨δ, hδ, min a b, lt_min ha hb, ?_⟩

  intro η C σ v hη hσ fam close near
  have prof (i) := ((fam.frame i).toBase.mono (by decide) tr.ample).hall.profile
  have info (i) := advice σ hσ (v i) (Iso_valid.mono (near i) (min_le_left ..))
    (fam.root i) (fam.frame i)
  have vac (i) : ∀ z, sp z ∈ DE.disk → weft .e (v i) z = 0 := by
    obtain ⟨_, _, replies, _⟩ := (info i).2
    exact replies.sound.east.vacuum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨prof i, (fam.frame i).hall.periodic, ?_, ?_, vacuum (fam.frame i) (vac i)⟩
    · exact fun t x => ClipAPI.safe_good ((fam.frame i).ready t x (mem_univ x))
    · exact fun t x hx => sub_eq_zero.mp ((fam.root i).tube.safe t x hx)
  · obtain ⟨i, hi⟩ := (design.roots 0).mp (by simp)
    exact ⟨i, fam.zero i (.inr hi.symm)⟩
  · exact fun i => Iso_of_le (fam.size i) (by rw [tr.size]; upar at hf.valid.tower)
  · intro q candidate size
    refine exhausts (tr.station claims hσ) close ?_ q candidate (Iso_valid.mono size hη)
    intro w fixed
    obtain ⟨i, rfl⟩ := fam.all (fixed_root (tr.frame σ hσ) fixed) fixed.size
    exact ⟨mem_range_self _, prof i⟩
  · intro pos i
    obtain ⟨r, block, replies, eq⟩ := (info i).2
    exact ⟨_, neg_pos.mpr (mul_neg_of_neg_of_pos tr.center.neg (zero_lt_one.trans_le claims.period)),
      r, block, replies, eq.symm ▸ fam.index i pos⟩
  · intro pos i j iso
    have asym := persist (fam.frame i).toBase (Iso_of_le
      (Iso_valid.mono (near i) (min_le_right ..)) ((by decide : 4 ≤ m).trans tr.ample))
    have eq := Distinguish.API.abs_det (fam.frame i) (fam.frame j)
      (info i).1 (info j).1 (fun z hz => vac i z (core_sub hz))
      (fun z hz => vac j z (core_sub hz)) asym iso
    rw [abs_of_pos (fam.det_pos i), abs_of_pos (fam.det_pos j)] at eq
    exact fam.det_inj pos eq
  · intro pos i zero j lo hi
    rw [Example.top, tr.size] at hi
    obtain ⟨_, _, replies, _⟩ := (info i).2
    exact frame_attracts (fam.frame i) tr.center.neg (zero ▸ fam.index i pos)
      (fun t x hx => (replies.sound.east.solves t x (core_sub hx)).2) lo
      (by upar at hf.valid.tower [hi])

variable [PeriodBranch.API] [Finite ι]

set_option synthInstance.maxSize 2048 in -- instance for `Sheet`
private theorem list_near (tr : Track ex A Q θ γ β R)
    (claims : ex.Claims G A Q) (design : RootDesign A Q indices y)
    {η C' σ : Hy ℝ} (hη : Near (𝓝 0) η) (hc : Near atTop C')
    (hσ : Ev (σ ∈ ex.interval)) (hz : Near (𝓝 0) σ) :
    Ev (∃ v, ex.ListAt indices η C' σ v) := by
  have cl := tr.close hσ hz
  have lin : ‖(East.ret γ ex.P β (ex.cyl σ).east (ex.cyl σ).v).action R - 1 - σ • A‖ ≺₀ σ := by
    intro c cp
    filter_upwards [hσ] with i hi
    rw [tr.linear _ hi, add_sub_cancel_left, sub_self, norm_zero, abs_zero]
    exact mul_nonneg cp.le (abs_nonneg _)
  obtain ⟨ε, he, C, _, solve⟩ :=
    tr.center.solve design (hσ.mono fun h => h.1) (near_zero_iff.mp hz).little cl lin
  obtain ⟨δ, hd, r, hr, count⟩ := tr.package claims design he

  have size : Ev (C * σ ≤ r / 2) :=
    (hz.tendsto.const_mul C).eventually
      (ge_mem_nhds (by rw [mul_zero]; exact half_pos hr))
  have sheet := (tr.center.frame.hubNear cl).lit.calm.sheet
  have wire := Score_valid.evValid.little_one.mp sheet δ hd
  have field := Iso_valid.evValid.little_one.mp cl.field (min δ (r / 2))
    (lt_min hd (half_pos hr))
  have mle := tr.ample.trans (Nat.sub_le ..)
  filter_upwards [hσ, solve, hη.ev (ge_mem_nhds hd), hc.ev (eventually_ge_atTop C),
    cl.keys, wire, field, size] with n hn sol small large keys setup field size
  obtain ⟨v, fam⟩ := sol
  refine ⟨v, count small hn (fam.mono hn.1 le_rfl large) ?_ ?_⟩
  · exact ⟨keys, score_of_le setup mle,
      Iso_valid.mono (Iso_of_le field mle) (min_le_left ..)⟩
  · intro i
    have first := Iso_valid.mono (fam.size i) size
    have next := Iso_valid.mono field (min_le_right ..)
    have both := Iso_valid.add first (Iso_of_le next (Nat.sub_le ..))
    rwa [sub_add_sub_cancel, add_halves] at both

public theorem many (tr : Track ex A Q θ γ β R)
    (claims : ex.Claims G A Q) (design : RootDesign A Q indices y) :
    ex.Many indices := by
  have ev : ∀ᶠ x in 𝓝[>] 0 ×ˢ (atTop ×ˢ 𝓝[ex.interval] 0),
      ∃ v, ex.ListAt indices x.1 x.2.1 x.2.2 v := by
    refine eventually_iff_near.mpr fun x hx => ?_
    have hy := (hx.map tendsto_snd).map tendsto_snd
    exact tr.list_near claims design (hx.map tendsto_fst).of_within
      ((hx.map tendsto_snd).map tendsto_fst) hy.mem_of_within hy.of_within
  obtain ⟨η, he, hp⟩ := (ev.curry.and self_mem_nhdsWithin).exists
  obtain ⟨C, hc, hc'⟩ := (he.curry.and (eventually_gt_atTop 0)).exists
  refine ⟨η, hp, C, hc', ?_⟩

  -- For small σ, all representatives are inside.
  have small : ∀ᶠ σ in 𝓝[ex.interval] 0, C * σ ≤ η / 2 :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul C
      (ge_mem_nhds (show C * (0 : ℝ) < _ by rw [mul_zero]; exact half_pos hp))
  have order : m ≤ ⌈0.02 * ex.S⌉₊ := by
    rw [tr.size]
    unfold Example.searchOrder
    upar at tr.center.frame.valid.tower
  have cont := (claims.continuous 0 ⟨le_rfl, claims.pos⟩).2.1 _ (half_pos hp)
  filter_upwards [hc, small, cont] with σ ⟨v, list⟩ size near
  refine ⟨v, list, fun i => ?_⟩
  have first := Iso_valid.mono (list.size i) size
  have both := Iso_valid.add first near
  refine Iso_of_le ?_ order
  rwa [sub_add_sub_cancel, add_halves] at both

end Track

public theorem headlineC [API] [East.BaseAPI] [ClipAPI] [GeometryAPI]
    [Stability.API] [Regauge.API] [Distinguish.API] [PeriodBranch.API] : Public.TheoremC := by
  intro n indices graph height _ zero
  obtain ⟨i, hi⟩ := zero
  obtain ⟨dim, L, F, _, hd, hurwitz, design, _⟩ := exists_rootDesign indices i hi
  obtain ⟨example', high, claims, _, _, _, _, track⟩ :=
    API.realize graph L F height hd hurwitz design.symm
  exact ⟨dim, L, F, example', hd, hurwitz, design.symm, fun _ => design.quad,
    high, claims, track.many claims design⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Final
