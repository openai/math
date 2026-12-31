module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalConclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TipEnds
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureFull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsLens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Signal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon

/-!
# Observer joins and end alternatives

Alignment for Aa1:

* make explicit the three end alternatives, with affine lengths (Gb4);
* identify “reaches the horizon” with crossing, and “regular” precisely with
  crossing in the smooth passage;
* use every crossing observer as a listener and check first reception;
* take the regular crossings directly into the experiments of `SmoothFutures`;
* recover the Cauchy horizon after experimental changes (before enlargement).

This works on the final spacetime; no shrinking of open sets or change of witnesses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology
open MeasureTheory
open Future

namespace Last

variable {N : Mfd 4}

/-- Endpoint on the horizon. -/
def ToHorizon (p : ℝ → N) (l : Filter ℝ) (H : Set N) : Prop :=
  ∃ x ∈ H, Tendsto p l (𝓝 x)

/-- Endpoint at null infinity, including the cut. -/
def ToSky (p : ℝ → N) (l : Filter ℝ) (F : Sky N) (B : Set N) : Prop :=
  ∃ (u : ℝ) (θ : sph 2), u ≤ F.cut B θ ∧ Tendsto p l (𝓝 (F.e (u, θ)))

/-- End classification with the affine alternatives for nonstationary maximal
causal geodesics. Apply with the tip end in `Lor.Ends`. The three ends are disjoint:
the horizon and sky belong to disjoint sets `P`, `D \ P` (use
`F.cut B θ < F.top`); paths approaching `tip` have no endpoint. -/
structure Alternatives (g : Lor N) (M B : Set N) (H : Set N) (F : Sky N)
    (tip : Filter N) : Prop where
  tip_only (p : ℝ → N) (l : Filter ℝ) (ne : l.NeBot) :
    Tendsto p l tip → ∀ x, ¬ Tendsto p l (𝓝 x)
  paths {s : Set ℝ} (oc : s.OrdConnected) (ne : s.Nonempty) {p : ℝ → N}
      (hc : g.CausalOn p s) (into : MapsTo p s M)
      (inex : ∀ x ∈ M, ¬ Tendsto p (upperEnd s) (𝓝 x)) :
    Tendsto p (upperEnd s) tip ∨ ToHorizon p (upperEnd s) H ∨ ToSky p (upperEnd s) F B
  geodesics {p : Tangent N} (hp : p.base ∈ M) (hc : g.IsCausal p) (nz : p.vec ≠ 0) :
    let l := upperEnd (g.life M p)
    (BddAbove (g.life M p) ∧ (Tendsto (g.pos M p) l tip ∨ ToHorizon (g.pos M p) l H)) ∨
    (ToSky (g.pos M p) l F B ∧ Ici 0 ⊆ g.life M p ∧ g.normSq p = 0)

/-- Ending at x along a launched observer's maximal proper-time interval. -/
def Reaches (g : Lor N) (M : Set N) (σ : V 3 → N) (l : Initial) (x : N) : Prop :=
  let p := g.launch σ l
  Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 x)

/-- Listen on the launched geodesic through crossing (proper time shifted to
zero there). -/
def seat (g : Lor N) (P : Set N) (σ : V 3 → N) (l : Initial) (T : ℝ) :
    Obs.Listener N :=
  Obs.ride (fun t => g.flow P (g.launch σ l) (T + t)) (-T)

/-- This launch makes a listener. Whenever the listener works (as will be the case
on signals from all late emissions), the listener time tested using the conformal
metric gives the very first reception time physically, even if listening the
entire life. -/
def Passenger (g : Lor N) (M : Set N) (σ : V 3 → N) (P : Set N) (h : Lor N) (B : Set N)
    (l : Initial) (T : ℝ) : Prop :=
  let p := g.launch σ l
  let L := seat g P σ l T
  Obs.Observer g M (fun t => g.flow P p (T + t)) (-T) ∧
  ∀ q, L.Read h M B q →
    IsLeast {t ∈ g.life M p | g.Causal M q.base (g.pos M p t)} (T + L.first h B q.base)

/-- The launch listens at the angle of its horizon generator.
For any candidate scar angle (in particular, that of `ArrivalLaw`),
ordinary angle iff regular crossing. -/
def Seated (g : Lor N) (M : Set N) (σ : V 3 → N) (P : Set N) (c : Cylinder N)
    (B : Set N) (F : Sky N) (l : Initial) (T : ℝ) : Prop :=
  let L := seat g P σ l T
  let p := g.launch σ l
  ∃ θ, L ∈ Obs.watch g M c (F.listen B) θ ∧
    ∀ scar, c.e (1, c.star) = F.e (F.cut B scar, scar) →
      (θ ≠ scar ↔ g.pos P p T ∈ c.good)

def scene (g : Lor N) (M S : Set N) (J : Set N) : Scene :=
  ⟨N, M, S, J, g, 0⟩

/-- Recompute dependence and horizon inside a modified extension. -/
structure Homeland (M : Set N) (σ : V 3 → N) (H : Set N)
    (g : Lor N) (E : Set N) : Prop where
  past : g.PastSet E M
  acausal : g.Acausal E (range σ)
  depend_eq : g.depend E (range σ) = M
  horizon_eq : g.horizon E (range σ) = E ∩ H

/-- In particular, in all the resulting experimental extensions (`Family` members,
before maximal enlargement), the retained part of the horizon is again the
Cauchy horizon of the original slice. This covers even the experiments with
padding in the creased theorem: the new metric agrees on a past set M' that
contains M. -/
def KeepsHorizon (g : Lor N) (M : Set N) (σ : V 3 → N) (P H : Set N) : Prop :=
  ∀ (g' : Lor N) (E : Set N), g'.Regular ∞ E → E ⊆ P →
    ∀ M', M ⊆ M' → M' ⊆ E → EqOn g'.cone g.cone M' → g'.PastSet E M' →
      Homeland M σ H g' E

/-- Extra joins for Aa1(1,2,4,5,6). Experiments work using the general
`SmoothFutures` theorem with its chosen inputs, or indeed with any inputs
for which that theorem holds. -/
structure Placement (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P H S J : Set N) (h : Lor N) (B D : Set N) (F : Sky N) : Prop where
  ends : ∀ e, g.EndFacts M P D e → Alternatives g M B H F (Tip.approach e)
  reaches (l) (x) (hx : x ∈ H) :
    Reaches g M σ l x ↔ ∃ T, g.Cross P M H σ l T ∧ g.pos P (g.launch σ l) T = x
  inside (p : Tangent N) : p.base ∈ M → g.UnitTime p →
    ∃ l t, g.Lives M (g.launch σ l) t ∧ g.flow M (g.launch σ l) t = p
  through (p : Tangent N) : p.base ∈ H → g.UnitTime p →
    ∃ l T, g.Cross P M H σ l T ∧ g.flow P (g.launch σ l) T = p
  reaches_all (x) : x ∈ H → ∃ l, Reaches g M σ l x
  regular (l T) : g.Cross S M J σ l T ↔
    g.Cross P M H σ l T ∧ g.pos P (g.launch σ l) T ∈ J
  passenger (l T) : g.Cross P M H σ l T → Passenger g M σ P h B l T
  good : (scene g M S J).Good
  crosses (l T) : g.Cross S M J σ l T ↔ (scene g M S J).Cross (g.launch σ l) T
  home : KeepsHorizon g M σ P H
  available : ∃ R, SmoothFutures R
  games {R} (sf : SmoothFutures R) :
    Simultaneous (scene g M S J) R volume (g.crossings S M J σ) (g.launch σ) ∧
    Prescribes (scene g M S J) R

end Last

class PlacementAPI : Prop where
  place {N : Mfd 4} {g h : Lor N} {M P H S J B D : Set N} {σ : V 3 → N}
      {k : ℕ∞ω} {wind : Bool} {F : Sky N} {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
      (hk : 2 ≤ k) (mg : g.MG M σ)
      (ca : CausalFacts k wind g M σ P H S J h B D F a γ)
      (finite : ∀ p, p.base ∈ M → g.IsCausal p → g.normSq p ≠ 0 → BddAbove (g.life M p)) :
    Last.Placement g M σ P H S J h B D F

end
end

namespace Last

open Filter Set
open scoped ContDiff Topology
open Lor

variable {N : Mfd 4} {g h : Lor N} {M P S B D : Set N} {σ : V 3 → N}
  {r : ℕ} {c : Cylinder N} {F : Sky N} {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N}
  {k : ℕ∞ω} {wind : Bool} {H J : Set N}
  {e : OpenPartialHomeomorph N (V 4)}

/-! ## Exhausting the ends -/

theorem tip_no_limit (he : g.EndFacts M P D e)
    (p : ℝ → N) (l : Filter ℝ) (ne : l.NeBot) (ht : Tendsto p l (Tip.approach e))
    (x : N) (hx : Tendsto p l (𝓝 x)) : False := by
  have disk : World.iCoords ∈ Tip.endI := mem_inf_of_right (mem_principal.mpr Subset.rfl)
  have path : ∀ᶠ t in l, p t ∈ e.symm '' World.iCoords :=
    ht.eventually (image_mem_map disk)
  obtain ⟨q, hq, rfl⟩ := he.closed.mem_of_tendsto hx path
  have hqe := he.target hq
  have hf : Tendsto (fun t => e (p t) 0) l (𝓝 (e (e.symm q) 0)) :=
    (continuous_apply (0 : Fin 4)).continuousAt.tendsto.comp
      ((e.continuousAt (e.map_target hqe)).tendsto.comp hx)
  rw [e.right_inv hqe] at hf
  obtain ⟨b, hb⟩ := exists_gt (q 0)
  have late : ∀ᶠ v in Tip.endI, b ≤ v 0 :=
    mem_inf_of_left (preimage_mem_comap (eventually_ge_atTop b))
  have late' : ∀ᶠ x in Tip.approach e, b ≤ e x 0 := eventually_map.mpr (by
    filter_upwards [disk, late] with v hv h
    rwa [e.right_inv (he.target hv)])
  exact hb.not_ge (ge_of_tendsto hf (ht.eventually late'))

theorem toSky_of_endpoint (sky : F.End g h M B P D)
    {p : ℝ → N} {l : Filter ℝ} [l.NeBot] (hm : ∀ᶠ t in l, p t ∈ M)
    {x} (hx : x ∈ D \ P) (hp : Tendsto p l (𝓝 x)) :
    ToSky p l F B := by
  rw [← sky.frame.image] at hx
  obtain ⟨⟨u, θ⟩, hu, rfl⟩ := hx
  exact ⟨_, _, (sky.corner u hu θ).mp (mem_closure_of_tendsto hp hm), hp⟩

theorem path_ends
    (ca : CausalFacts k wind g M σ P H S J h B D F a γ)
    (he : g.EndFacts M P D e)
    {s : Set ℝ} (oc : s.OrdConnected) (ne : s.Nonempty) {p : ℝ → N}
    (hc : g.CausalOn p s) (into : MapsTo p s M)
    (inex : ∀ x ∈ M, ¬ Tendsto p (upperEnd s) (𝓝 x)) :
    Tendsto p (upperEnd s) (Tip.approach e) ∨
      ToHorizon p (upperEnd s) H ∨ ToSky p (upperEnd s) F B := by
  rcases he.paths oc ne hc into with ⟨x, hx, hp⟩ | ht
  · right
    have := upperEnd_neBot ne
    have hm : ∀ᶠ t in upperEnd s, p t ∈ M := (upperEnd_mem s).mono into
    by_cases hx' : x ∈ P
    · left
      refine ⟨_, ?_, hp⟩
      rw [← ca.full.frontier_eq]
      exact ⟨hx', mem_closure_of_tendsto hp hm, fun h => inex x (interior_subset h) hp⟩
    exact .inr (toSky_of_endpoint ca.sky hm ⟨hx, hx'⟩ hp)
  · exact .inl ht

theorem alternatives [GeoAPI] [PathTheory] (reg : g.Regular 2 M)
    (ca : CausalFacts k wind g M σ P H S J h B D F a γ)
    (finite : ∀ p, p.base ∈ M → g.IsCausal p → g.normSq p ≠ 0 → BddAbove (g.life M p))
    (he : g.EndFacts M P D e) :
    Alternatives g M B H F (Tip.approach e) where
  tip_only := tip_no_limit he
  paths oc ne := path_ends ca he oc ne
  geodesics {p} hp hc nz := by
    have hzero := reg.lives_zero hp
    have ne : (g.life M p).Nonempty := ⟨_, hzero⟩
    have := upperEnd_neBot ne
    have oc := g.life_ordConnected M p
    by_cases hb : BddAbove (g.life M p)
    · rcases path_ends ca he oc ne (reg.causalOn_pos hc) mapsTo_pos
          (fun _ => reg.no_endpoint hp nz (Or.inl rfl)) with ht | ht | ⟨u, θ, hu, hp'⟩
      · exact .inl ⟨hb, .inl ht⟩
      · exact .inl ⟨hb, .inr ht⟩
      · right
        have md : (u, θ) ∈ F.dom := hu.trans_lt (ca.sky.cut_lt _)
        exact ⟨⟨u, θ, hu, hp'⟩, he.edge hp hc (ca.sky.frame.e_mem md) hp'⟩
    · right
      have null : g.normSq p = 0 := Classical.byContradiction fun h => hb (finite p hp hc h)
      have complete : Ici 0 ⊆ g.life M p := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hb x
        exact oc.out hzero hy ⟨hx, hxy.le⟩
      obtain ⟨x, hx, hp'⟩ := ca.exhausts p hp hc nz null complete
      have late : upperEnd (g.life M p) ≤ atTop := by
        refine tendsto_id'.mp (tendsto_atTop.mpr ?_)
        intro b
        obtain ⟨y, hy, hby⟩ := not_bddAbove_iff.mp hb b
        exact (upperEnd_ge hy).mono fun _ h => hby.le.trans h
      exact ⟨toSky_of_endpoint ca.sky ((upperEnd_mem _).mono mapsTo_pos) hx
        (hp'.mono_left late), complete, null⟩

/-! ## Reach and cross -/

theorem reaches_iff [GeoAPI] [ObserverAPI]
    {H : Set N} (ctx : g.ObserverCtx P M σ) (front : P ∩ frontier M = H)
    (l : Initial) (x) (hx : x ∈ H) :
    Reaches g M σ l x ↔ ∃ T, g.Cross P M H σ l T ∧ g.pos P (g.launch σ l) T = x := by
  let p := g.launch σ l
  have hp : p.base ∈ M := ctx.initial ⟨_, rfl⟩
  have h0 : 0 ∈ g.life M p :=
    (ctx.regular.mono ctx.isOpen ctx.subset).lives_zero hp
  have ne : (g.life M p).Nonempty := ⟨_, h0⟩
  have agree : g.pos P p =ᶠ[upperEnd (g.life M p)] g.pos M p :=
    (upperEnd_mem _).mono fun _ ht => Lives.pos_mono ht ctx.regular ctx.subset
  constructor
  · intro reach
    have nz : p.vec ≠ 0 := (ctx.regular.good _ (ctx.subset hp)).ne_zero (ctx.unit l).1
    have := upperEnd_neBot ne
    have oc := g.life_ordConnected M p
    have hxx := front.symm ▸ hx
    have outside : x ∉ M := fun hx => hxx.2.2 (ctx.isOpen.interior_eq.symm ▸ hx)
    have hp' : Tendsto (g.pos P p) (upperEnd (g.life M p)) (𝓝 x) :=
      Tendsto.congr' agree.symm reach
    obtain ⟨T, ht, lives, eq⟩ := ctx.regular.endpoint nz oc ne
      (fun _ hs => Lives.mono hs ctx.subset) (.inl rfl) hxx.1 hp'
    have pos : 0 < T := by
      refine lt_of_le_of_ne (ge_of_tendsto ht (upperEnd_ge h0)) ?_
      rintro rfl
      rw [← eq, pos_zero] at outside
      exact outside hp
    have pre (s) (hs : s ∈ Ico 0 T) : g.pos P p s ∈ M := by
      obtain ⟨u, hu, hsu⟩ := ((upperEnd_mem _).and (ht.eventually (lt_mem_nhds hs.2))).exists
      have alive : g.Lives M p s := oc.out h0 hu ⟨hs.1, hsu.le⟩
      rw [alive.pos_mono ctx.regular ctx.subset]
      exact alive.pos_mem
    rw [← eq] at outside hx
    exact ⟨T, ⟨pos, lives, pre, outside, hx⟩, eq⟩
  · rintro ⟨T, cross, rfl⟩
    have times : g.life M p ∩ Ici 0 = Ico 0 T := by
      ext s
      exact ⟨fun h => ⟨h.2, (cross.lives_iff ctx h.2).mp h.1⟩,
        fun h => ⟨(cross.lives_iff ctx h.1).mpr h.2, h.1⟩⟩
    have end_eq : upperEnd (g.life M p) = 𝓝[<] T := by
      rw [← upperEnd_inter_Ici h0, times, upperEnd_Ico cross.pos]
    apply Tendsto.congr' agree
    rw [end_eq]
    exact (cross.lives.continuousAt_path ctx.regular).continuousWithinAt

theorem crosses_here [GeoAPI] [ObserverAPI] [PathTheory] [LimitAPI]
    (ctx : g.ObserverCtx P M σ) (pa : g.Passage k M σ P H)
    (p : Tangent N) (hp : p.base ∈ H) (unit : g.UnitTime p) :
    ∃ l T, g.Cross P M H σ l T ∧ g.flow P (g.launch σ l) T = p := by
  have reg := ctx.regular
  have hb : p.base ∈ P ∩ frontier M := pa.frontier_eq.symm ▸ hp
  have out : p.base ∉ M := ctx.isOpen.interior_eq ▸ hb.2.2
  have hc : g.IsCausal p := (reg.good _ hb.1).causal_of_time unit.1
  have nz : p.vec ≠ 0 := (reg.good _ hb.1).ne_zero unit.1
  -- Negative times are already in the development.
  have into {s} (hs : g.Lives P p s) (hs0 : s < 0) : g.pos P p s ∈ M := by
    have reach := hs.chron_past reg unit.1 hs0
    obtain ⟨x, rx, hx⟩ := (mem_closure_iff_nhds.mp hb.2.1) _
      (reach.eventually_right reg.toGoodOn reg.isOpen)
    exact pa.past (rx.causal reg.toGoodOn) hx
  -- Take the maximal geodesic as a line in P. It meets Σ.
  obtain ⟨f, line, f0, fe, _, mono⟩ := reg.line_pos hb.1 hc nz
  have lives_f (s) : g.Lives P p (f s) := fe.subset (mem_range_self s)
  have dm := into (lives_f (-1)) ((mono (by norm_num : (-1 : ℝ) < 0)).trans_eq f0)
  rw [← pa.depend_eq] at dm
  obtain ⟨s, meet⟩ := dm.2 _ line ⟨-1, rfl⟩
  have hs := lives_f s
  change g.pos P p (f s) ∈ range σ at meet
  have neg : f s < 0 := by
    by_contra! sn
    exact out (pa.past (hs.causal reg hc sn) (ctx.initial meet))
  obtain ⟨l, hl⟩ := ObserverAPI.exists_launch ctx.slice reg ctx.range_subset
    meet (hs.unitTime reg unit)
  have lives : g.Lives P (g.launch σ l) (-f s) := hl.symm ▸ hs.back reg
  have eq : g.flow P (g.launch σ l) (-f s) = p := hl.symm ▸ hs.flow_back reg
  refine ⟨l, _, ⟨neg_pos.mpr neg, lives, ?_, ?_, ?_⟩, eq⟩
  · rintro t ⟨ht0, ht⟩
    rw [hl]
    have h : g.Lives P (g.flow P p (f s)) t :=
      (hs.back reg).of_mem (mem_uIcc.mpr (.inl ⟨ht0, ht.le⟩))
    rw [pos, ← hs.flow_add reg h]
    exact into (hs.add reg h) (by linarith)
  · rwa [pos, eq]
  · rwa [pos, eq]

theorem launch_inside [GeoAPI] [ObserverAPI] [PathTheory] [LimitAPI]
    (ctx : g.ObserverCtx P M σ) (ca : g.Cauchy M (range σ))
    (p : Tangent N) (hp : p.base ∈ M) (unit : g.UnitTime p) :
    ∃ l t, g.Lives M (g.launch σ l) t ∧ g.flow M (g.launch σ l) t = p := by
  have reg := ctx.regular.mono ctx.isOpen ctx.subset
  have hc : g.IsCausal p := (reg.good _ hp).causal_of_time unit.1
  have nz : p.vec ≠ 0 := (reg.good _ hp).ne_zero unit.1
  obtain ⟨t, ht, hm⟩ := ca.exists_pos_mem reg hp hc nz
  obtain ⟨l, hl⟩ := ObserverAPI.exists_launch ctx.slice reg ctx.initial hm (ht.unitTime reg unit)
  exact ⟨l, -t, hl.symm ▸ ht.back reg, hl.symm ▸ ht.flow_back reg⟩

/-! ## The seat -/

theorem earliest [GeoAPI] [ObserverAPI] [PathTheory] [Obs.LensAPI]
    {H : Set N} (ctx : g.ObserverCtx P M σ)
    (sky : F.End g h M B P D)
    {l : Initial} {T} (cross : g.Cross P M H σ l T) (q : Tangent N)
    (hr : (seat g P σ l T).Read h M B q) :
    let p := g.launch σ l
    IsLeast {t ∈ g.life M p | g.Causal M q.base (g.pos M p t)}
      (T + (seat g P σ l T).first h B q.base) := by
  intro p
  let L := seat g P σ l T
  let v := L.first h B q.base
  have hin : v ∈ Ioo (-T) 0 := by
    rw [← interior_Ico]
    exact hr.inside
  have hv : T + v ∈ Ioo 0 T :=
    ⟨neg_lt_iff_pos_add'.mp hin.1, add_lt_of_neg_right _ hin.2⟩
  have atv := cross.before _ ⟨hv.1.le, hv.2⟩
  have live := (cross.lives_iff ctx hv.1.le).mpr hv.2
  have reg := ctx.regular
  have same := sky.frame.same
  refine ⟨⟨live, ?_⟩, ?_⟩
  · obtain ⟨r, ray⟩ := hr.reads.exists_ray
    have finish : (r 1).base = g.pos P p (T + v) := ray.finish
    have into : MapsTo (fun u => (r u).base) (Icc 0 1) M := by
      rintro u ⟨z, e⟩
      rcases e.eq_or_lt with rfl|hu
      · change (r 1).base ∈ M
        rw [finish]
        exact atv
      exact ray.mem u ⟨z, hu⟩
    have hca := (Obs.LensAPI.causalOn ray).causal zero_le_one into
    rw [← same.causal_rel, ray.start, finish, live.pos_mono reg ctx.subset] at hca
    exact hca
  · rintro t ⟨ht, hca⟩
    by_contra! he
    -- Listen also a bit before the claimed first reception.
    obtain ⟨u, lo, hi⟩ := exists_between (max_lt he hv.1)
    obtain ⟨htu, hu0⟩ := max_lt_iff.mp lo
    have hut := hi.trans hv.2
    have su := (cross.lives_iff ctx hu0.le).mpr hut
    have sub := (g.life_ordConnected M p).out ht su
    have hc : g.IsCausal p :=
      (reg.good p.base (ctx.range_subset ⟨_, rfl⟩)).causal_of_time (ctx.unit l).1
    have causal := (reg.mono ctx.isOpen ctx.subset).causalOn_pos hc
    have hca' := hca.trans ((causal.mono sub).causal htu.le (mapsTo_pos.mono_left sub))
    have inc : M ⊆ B := by rw [sky.eq]; exact inter_subset_left
    have heard : u - T ∈ L.heard h B q.base := by
      refine ⟨⟨neg_le_sub_iff_le_add.mpr ?_, sub_neg.mpr hut⟩, ?_⟩
      · simpa using hu0.le
      change h.Causal B q.base (g.pos P p (T + (u - T)))
      rw [add_sub_cancel, ← same.causal_rel, su.pos_mono reg ctx.subset]
      exact hca'.mono inc
    exact hi.not_ge (le_sub_iff_add_le'.mp (hr.least.2 heard))

theorem passenger [GeoAPI] [ObserverAPI] [PathTheory] [Obs.LensAPI]
    (ctx : g.ObserverCtx P M σ)
    (sky : F.End g h M B P D)
    (l : Initial) (T : ℝ) (cross : g.Cross P M H σ l T) :
    Passenger g M σ P h B l T := by
  unfold Passenger
  intro p L
  -- Seat follows the flow.
  have start : 0 ∈ g.life P p := ctx.regular.lives_zero (ctx.range_subset ⟨_, rfl⟩)
  let f (t : ℝ) := g.flow P p (T + t)
  have live {t} (ht : t ∈ Icc (-T) 0) : g.Lives P p (T + t) :=
    (g.life_ordConnected P p).out start cross.lives
      ⟨neg_le_iff_add_nonneg'.mp ht.1, add_le_of_nonpos_right ht.2⟩
  have obs : Obs.Observer g M f (-T) := {
    neg := neg_neg_of_pos cross.pos
    geo := (ctx.regular.geoOn_flow p).shift T (fun _ ht => live ht)
    mem t ht := cross.before _ ⟨neg_le_iff_add_nonneg'.mp ht.1,
      add_lt_of_neg_right _ ht.2⟩
    time _ ht := ((live ht).unitTime ctx.regular (ctx.unit l)).1
  }
  exact ⟨obs, earliest ctx sky cross⟩

public theorem Placement.seated (hplace : Placement g M σ P c.image S J h B D F)
    (sky : F.End g h M B P D)
    (cyl : c.IsNull h r)
    (nullEnd : c.NullEnd F.Ω D (range (fun θ => F.e (F.cut B θ, θ))))
    (l : Initial) (T : ℝ) (cross : g.Cross P M c.image σ l T) :
    Seated g M σ P c B F l T := by
  unfold Seated
  intro L p
  let f (t : ℝ) := g.flow P p (T + t)
  have obs : Obs.Observer g M f (-T) := (hplace.passenger l T cross).1
  -- Label by generator endpoint.
  obtain ⟨⟨t, φ⟩, ht, he⟩ := cross.atH
  change t < 1 at ht
  change c.e (t, φ) = g.pos P p T at he
  obtain ⟨θ, hθ⟩ := Set.ext_iff.mp nullEnd.end_eq (c.e (1, φ)) |>.mp ⟨φ, rfl⟩
  change F.e (F.cut B θ, θ) = c.e (1, φ) at hθ
  have watch : L ∈ Obs.watch g M c (F.listen B) θ := by
    have center : (f 0).base = c.e (t, φ) := by unfold f; rw [add_zero, he]
    exact ⟨_, _, obs, ⟨t, φ, ht, center, hθ.symm⟩, rfl⟩
  refine ⟨θ, watch, ?_⟩
  intro scar hs
  constructor
  · intro ne
    refine ⟨⟨t, φ⟩, ⟨ht, ?_⟩, he⟩
    change φ ≠ c.star
    rintro rfl
    exact ne (congrArg Prod.snd (sky.frame.inj_e
      (sky.cut_lt θ) (sky.cut_lt scar) (hθ.trans hs)))
  · rintro ⟨⟨u, ψ⟩, ⟨hu, ne⟩, eq⟩ rfl
    have inj : InjOn c.e Cylinder.domain := injOn_iff_injective.mpr cyl.embedding.injective
    have e : (u, ψ) = (t, φ) := inj hu.le ht.le (eq.trans he.symm)
    have e' : ((1 : ℝ), φ) = (1, c.star) :=
      inj (le_refl (1 : ℝ)) (le_refl (1 : ℝ)) (hθ.symm.trans hs.symm)
    exact ne ((congrArg Prod.snd e).trans (congrArg Prod.snd e'))

/-! ## Horizons in the resulting experiments -/

theorem keepsHorizon [PathTheory] [LimitAPI]
    (mg : g.MG M σ)
    (ca : CausalFacts k wind g M σ P H S J h B D F a γ) :
    KeepsHorizon g M σ P H := by
  intro g' E reg ep M' sub inc eq old
  have le (x) (hx : x ∈ M') (v) : g'.causal x v → g.causal x v := by
    rw [causal, causal, eq hx]
    exact id
  have leM := fun x (hx : x ∈ M) => le x (sub hx)
  have past : g'.PastSet E M := by
    intro x y hc hy
    have inM' := old.causal hc (sub hy)
    exact ca.full.past ((inM'.change le).mono (inc.trans ep)) hy
  have d : g'.PastDev E M (range σ) :=
    ⟨reg.toGoodOn, reg.isOpen, mg.isOpen, sub.trans inc, past, mg.cauchy.subset,
      fun _ hx _ hy _ h₁ h₂ => mg.cauchy.acausal hx hy (h₁.change leM) (h₂.change leM),
      fun _ lp => mg.cauchy.meets ⟨lp.causalOn.change (fun _ _ => leM _ (lp.mem _)),
        lp.mem, lp.future, lp.past⟩⟩
  -- Illumination by an escaping family is preserved.
  have tr {x y} (hc : g.Chron M x y) : g'.Chron M x y :=
    hc.change fun _ hx _ => by rw [time, time, eq (sub hx)]; exact id
  have fr : E ∩ frontier M = E ∩ H := by
    rw [← ca.full.frontier_eq, ← inter_assoc, inter_eq_left.mpr ep]
  have s := ca.signals true
  have s' : g'.Signal M σ E (E ∩ H) B (a true) (γ true) := by
    refine ⟨fun K hc hk => s.escape K hc (hk.trans (union_subset_union_left _ ep)), ?_, ?_⟩
    · filter_upwards [s.late] with t ht
      obtain ⟨x, hx, hc⟩ := ht
      exact ⟨x, hx, tr hc⟩
    · intro t ht y hy
      -- Reach y through a nearby point z in its new past (hence in M).
      have vac := ca.full.vacuum
      have lit := (s.reach t ht y hy.2).eventually_right vac.toGoodOn vac.isOpen
      have step := (d.good.frequent_chron (d.op.mem_nhds hy.1)).2
      obtain ⟨z, zy, lit⟩ := (step.and_eventually lit).exists
      rw [← fr] at hy
      obtain ⟨w, zw, hw⟩ :=
        mem_closure_iff_nhds.mp hy.2.1 _ (zy.eventually_right d.good d.op)
      have hz := past (zw.causal d.good) hw
      exact ((tr (ca.full.past.chron vac.toGoodOn lit hz)).mono d.sub).trans zy
  have dep := s'.depend_eq d fr (ca.emitters true).neg
  refine ⟨past, d.acausal, dep, ?_⟩
  rw [d.acausal.horizon_eq d.good d.op _ _, dep, fr]
  · rw [dep]; exact d.om
  · rw [dep]; exact past

/-! ## Take the scene for experiments -/

open Future

public theorem makePlacementAPI [GeoAPI] [ObserverAPI] [PathTheory] [LimitAPI]
    [Obs.LensAPI] [Zone.TrialAPI] [SmoothAPI] : PlacementAPI where
  place {N g h M P H S J B D σ k wind F a γ} hk mg ca finite := by
    have reg := mg.toRegular.two
    have start := mg.cauchy.subset
    have slice : g.InitialSlice σ :=
      ⟨fun x => mg.cd.of_le (by decide) x trivial, mg.spacelike⟩
    have ctx : g.ObserverCtx P M σ :=
      ⟨slice, ca.full.vacuum.toRegular.of_le hk, mg.isOpen,
        start, ca.full.subset⟩
    have ctx' : g.ObserverCtx S M σ :=
      ⟨slice, ca.smooth.vacuum.toRegular.two, mg.isOpen, start, ca.smooth.subset⟩
    have hs : J ⊆ S :=
      ca.smooth.frontier_eq ▸ inter_subset_left
    have good : (scene g M S J).Good :=
      ⟨⟨mg.isOpen, ca.smooth.subset, hs, ca.panels, ca.smooth.vacuum.einstein⟩,
        mg.connected, ca.smooth.strong,
        by
          change ∃ x ∈ M, g.kretsch x ≠ 8 * 0 ^ 2 / 3
          rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
          exact ca.nonflat⟩
    have forward {l T} (cross : g.Cross S M J σ l T) :
        (scene g M S J).Cross (g.launch σ l) T :=
      ⟨ctx.unit l, cross.pos, cross.lives, cross.before, cross.atH⟩
    obtain ⟨_, hR⟩ := Zone.TrialAPI.get
    refine {
      ends := fun _ => alternatives reg ca finite
      reaches := reaches_iff ctx ca.full.frontier_eq
      inside := launch_inside ctx mg.cauchy
      through := crosses_here ctx ca.full
      reaches_all := by
        intro x hx
        have xp : x ∈ P ∩ frontier M := ca.full.frontier_eq.symm ▸ hx
        obtain ⟨v, hv⟩ := (ctx.regular.good _ xp.1).exists_time_unit
        obtain ⟨l, T, cross, eq⟩ := crosses_here ctx ca.full ⟨x, v⟩ hx hv
        exact ⟨l, (reaches_iff ctx ca.full.frontier_eq _ _ hx).mpr
          ⟨T, cross, congrArg Tangent.base eq⟩⟩
      regular := ?_
      passenger := passenger ctx ca.sky
      good := good
      crosses := ?_
      home := keepsHorizon mg ca
      available := ⟨_, SmoothAPI.result hR⟩
      games := ?_ }
    · intro l T
      constructor
      · intro cross
        rw [cross.lives.pos_mono ctx.regular ca.smaller]
        exact ⟨ca.cross _ _ cross, cross.atH⟩
      · rintro ⟨cross, mem⟩
        have reach := (reaches_iff ctx ca.full.frontier_eq _ _ cross.atH).mpr ⟨T, cross, rfl⟩
        obtain ⟨_, cross', _⟩ := (reaches_iff ctx' ca.smooth.frontier_eq _ _ mem).mp reach
        exact (ca.cross _ _ cross').unique cross ▸ cross'
    · intro l T
      refine ⟨forward, fun cross => ⟨cross.pos, cross.lives, cross.before, ?_, cross.atH⟩⟩
      have mem : g.pos S (g.launch σ l) T ∈ J := cross.atH
      rw [← ca.smooth.frontier_eq] at mem
      exact (mg.isOpen.interior_eq ▸ mem.2.2)
    · intro R sf
      have typical := ca.smooth.observers.typical
      refine ⟨sf.simultaneous good ⟨typical.isOpen, typical.full⟩
        (ObserverAPI.isEmbedding_launch slice reg start mg.embedding).continuous.continuousOn ?_,
        sf.prescribes good⟩
      rintro _ ⟨T, cross⟩
      exact ⟨T, forward cross⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Last.makePlacementAPI

end Last

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
