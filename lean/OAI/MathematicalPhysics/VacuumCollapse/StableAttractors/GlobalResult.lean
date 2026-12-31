module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results.GlobalStatements

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTIso
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTPullData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalDeploy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalDiamond
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedPrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RAssembly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RDifferent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab.GlobalREarlyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityReception
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Bridge.RInfinityResult
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.IntrinsicGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IntrinsicRecovery
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MaximalSelect

-- end internal

/-!
# Proof of Theorems A–C

From the local theorem get seeds, for a range of global dilation classes.
Use these in AF and closed constructions. Final theorem: `theorems_A_B_C`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Results
open scoped Price

open Set Filter Cyl Global ClosedPrep

variable {M J : ℕ} {Λ : ℝ}
variable {O I : Set ℝ}

/-! ## Choosing models -/

/-- What we get from each stable model and AF construction, for
both the asymptotically flat and closed-universe arguments. -/
structure Seed (M J : ℕ) (O : Set ℝ) where
  σ : Pattern
  pattern : σ.Good M J
  ν : σ.record.ν ∈ O
  clock : 0 < σ.model.c
  lo : ℝ
  hi : ℝ
  hi_lt : hi < 2
  exponent_eq : σ.record.ν = exponent hi
  echoes {Λ : ℝ} {S : ST} {base : Set S} {P : CollapsePatch S} :
    S.Regular 40 → P.Embedded base → P.Rooted base →
    Tracked M J σ.model Λ P.early →
    ∃ es, P.Echoes base es σ.model.c lo hi ∧ σ.record.Fits es ∧ P.Ejection es σ.model.c hi
  plan : Deployment M J σ.model

theorem seed_of_model (lvl : Levels M J)
    {m : Model} {p : Orbit} {κ δ : ℝ} (hm : LocalModel m p M J κ δ)
    (st : Stable m M J) (hκ : κ ∈ Ioo (0 : ℝ) 0.001) (hδ : δ ∈ Ioo 0 κ)
    (away : AwayGap (m.g .inner) p)
    (target : Icc (exponent (κ - δ)) (exponent (κ + δ)) ⊆ O) :
    Nonempty (Seed M J O) := by
  -- Marked rate and profile
  have high := lvl.high
  obtain ⟨R, hR, hν, period, generate⟩ := hm.ejection (by omega) hκ hδ away
  let σ : Pattern := ⟨m, R⟩
  have hup := (lt_min_iff.mp hm.rate.2).1
  have hlo := (max_lt_iff.mp hm.rate.1).1
  have hK : κ + δ < 2 := by price only [hκ.2, hδ.2]
  have hK' := hup.trans hK
  obtain ⟨plan⟩ := deploy lvl hm hκ st
  refine ⟨{
    σ := σ
    pattern := ⟨hR, p, κ, hκ, δ, hδ, hm, hν, period⟩
    ν := target (hν.symm ▸ ⟨exponent_mono hK' hlo.le, exponent_mono hK hup.le⟩)
    clock := (by norm_num : (0 : ℝ) < 0.99).trans hm.clock.1
    lo := κ - δ
    hi := p.κ / m.c
    hi_lt := hK'
    exponent_eq := hν
    echoes := ?_
    plan := plan
  }⟩
  intro Λ S base P reg emb roots h
  have sound := h.sound lvl
  obtain ⟨l, t, ht, he, _, hl⟩ := h
  exact generate hl ht reg he sound.toRegular emb roots

def Seeds (M J : ℕ) (I : Set ℝ) : Prop :=
  ∀ O ⊆ I, IsOpen O → O.Nonempty → Nonempty (Seed M J O)

theorem select_interval (lvl : Levels M J) (localResult : GapLocalResult M J) :
    ∃ x y : ℝ, 2 < x ∧ x < y ∧ y ≤ 2 + 4 / J ∧ Seeds M J (Ioo x y) := by
  obtain ⟨a, b, hab, loc⟩ := localResult
  have h : ∀ κ ∈ Ioo a b, 0 < κ ∧ κ ≤ 1 ∧ κ ≤ 2 / J := by
    intro κ hκ
    obtain ⟨⟨hpos, hsmall⟩, h, -⟩ := loc κ hκ
    refine ⟨hpos, hsmall.le.trans (by norm_num), ?_⟩
    price only [h, hpos, lvl.high]
  obtain ⟨x, y, hx, hxy, hy, select⟩ := exists_interval hab h
  rw [← mul_div_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at hy
  refine ⟨x, y, hx, hxy, hy, ?_⟩
  intro O hsub ho hne
  obtain ⟨κ, hκ, tolerance⟩ := select O ho hne hsub
  obtain ⟨range, -, model⟩ := loc κ hκ
  obtain ⟨δ, hδ, target⟩ := tolerance κ range.1
  obtain ⟨_, _, hm, st, away⟩ := model δ hδ.1
  exact seed_of_model lvl hm st range hδ away target

theorem levelCoords {S : ST} {base : Set S} {P : CollapsePatch S} {m : Model}
    (lvl : Levels M J) (hs : S.Regular 40) (he : P.Embedded base)
    (track : Tracked M J m Λ P.early) : LevelCoords J P := by
  intro x hx
  have h := track.sound lvl
  have md := interior_subset hx
  apply ST.levelChart_of_coordIso hs he.regular hx (he.isoEmb.isoAt md)
  exact h.hAt (le_trans (by decide) lvl.high) (h.domain_open.1 md)

lemma retain {S : ST} {base : Set S} {σ : Pattern} {P es region U e}
    (lvl : Levels M J) (stage : S.Stage base Λ J) (c : Collapse M J Λ σ S base P es)
    (d : S.Departs base Λ J region U e) : CanRetainMaximal Λ J e := by
  refine canRetainMaximal (le_trans (by decide) lvl.high) stage.regular stage.open_ ?_ d.good d.tidal
  have h := c.emitters.ray
  obtain ⟨t, gt, ht⟩ := ((h.high (8 * Λ ^ 2 / 3)).and_eventually
    (eventually_mem_set.mpr (Ico_mem_nhdsLT h.life))).exists
  exact ⟨_, (h.geodesic.tangent t ht).mem.self_of_nhdsWithin ht, gt.ne'⟩

/-! ## Asymptotically flat construction -/

/-- From a scaled AF slab in MG to all the AF conclusions. -/
theorem af_finish (lvl : Levels M J) (s : Seed M J O)
    {D : Dev space} (stage : D.Stage D.base 0 J)
    {C : Pieces} {P : CollapsePatch D.toST} (slab : AFSlab D C P J)
    (track : Tracked M J s.σ.model 0 P.early) :
    AFConclusion M J s.σ D.toST D.base := by
  have hJ : 200 ≤ J := le_trans (by decide) lvl.high
  -- Collapse, bridge geometry and infinity.
  obtain ⟨es, echoes, profile, eject⟩ := s.echoes stage.regular slab.embedded slab.rooted track
  obtain ⟨boundary, ⟨B, _, sea⟩, incomplete, toTip⟩ := slab.after s.clock echoes
  obtain ⟨I, visible, beyond⟩ := sea.visibility stage hJ
  have collapse : Collapse M J 0 s.σ D.toST D.base P es :=
    ⟨slab.embedded, boundary, track, echoes.good, profile,
     levelCoords lvl stage.regular slab.embedded track⟩
  -- Intrinsic recovery.
  have sharp := ST.sharp stage s.clock s.hi_lt slab.rooted echoes eject toTip
  rw [← s.exponent_eq] at sharp
  have hin := sharp.intrinsic stage s.pattern.profile profile
  refine ⟨incomplete, P, es, I, collapse, hin, visible, ?_, beyond⟩
  -- Full measure passage and different futures.
  have portal := sea.toPortal
  obtain ⟨edge, ok, e, future⟩ := differentFutures hJ stage (fun _ : Unit => B)
    (fun _ => portal) (fun _ _ h => False.elim (h (Subsingleton.elim ..)))
  have all : D.tan.Null 6 (D.launch D.base \ B.landings D.base B.edge) := by
    apply echoes.nil.mono
    rintro u ⟨hu, h⟩
    exact ⟨hu, (sea.lands u hu).resolve_left fun hits => h ⟨hu, hits⟩⟩
  obtain ⟨ho, hne, full⟩ := ok ()
  have sub : B.region ⊆ D.pts := by
    rw [sea.exhaust]
    exact ST.J_subset
  have he := future () _ sub
  exact ⟨B.landings D.base (edge ()), portal.open_landings stage ho,
    portal.nonempty_landings stage ho.1 hne, portal.full_landings stage all full,
    fun _ hu => portal.receives stage sea.toReaches hu sub,
    e, he, retain lvl stage collapse he⟩

theorem theorem_B (lvl : Levels M J) (seed : Seeds M J I) : B M J I where
  invariant _ _ hs _ ht _ _ _ hf := hf.W_eq hs ht
  basins O hsub ho hne := by
    obtain ⟨s⟩ := seed O hsub ho hne
    obtain ⟨U, basin, main⟩ := s.plan.af (AFConclusion M J s.σ)
      (fun _ stage => af_finish lvl s stage)
    refine ⟨s.σ, U, ⟨s.pattern, basin, main⟩, s.ν, fun d hd D h => ?_⟩
    obtain ⟨-, -, -, _, _, _, -, hin, -⟩ := (main d hd).conclusion D h
    exact ⟨hin.here.minimizer.nonempty, hin.here.exponent.symm ▸ s.ν⟩

/-! ## Closed universes -/

variable {N : Atlas 3}

theorem weaken {refData d : CData (X 3)} {a b : ℝ}
    (h : MatchBall J Λ a refData d) (hab : a ≤ b) : MatchBall J Λ b refData d :=
  { h with close := h.close.trans_le hab }

open EarlySlab (disc)

theorem sub_ball : disc ⊆ ball 1 := fun _ hx =>
  le_trans (le_of_lt hx) (show (0.46 : ℝ) ≤ 1 by norm_num)

theorem chart_disc (good : N.Good ⊤) {e : Chart 3 N}
    (he : e ∈ N.charts) (sub : disc ⊆ e.box) (d : CData N) :
    (Atlas.euclid disc).Embedding N ⊤ e.pt ∧
    EqOn ((Atlas.euclid disc).pullData N e.pt d).eval (e.data d).eval disc := by
  have h := (good.isChart he).inner good (relOpen_inter EarlySlab.isOpen_disc)
  have box : (e.inner disc).box = disc := inter_eq_right.mpr sub
  rw [← box]
  exact ⟨h.embedding_pt good, fun _ hx => h.pullData_pt good hx d⟩

theorem closed_piece (lvl : Levels M J) (s : Seed M J O)
    {d : CData N} {D : Dev N}
    (n : N.ClosedConn) (mg : D.MG Λ d)
    {c : ℝ} (hc : 0 < c) (small : |c ^ 2 * Λ| < s.plan.a)
    {e : Chart 3 N} (he : e ∈ N.charts) (sub : disc ⊆ e.box)
    (hd : MatchBall J (c ^ 2 * Λ) s.plan.a s.plan.v.data (rescale e c d)) :
    ∃ P es,
      Collapse M J Λ s.σ D.toST D.base P es ∧
      ClosedSlab D e.pt P Λ J ∧
      P.bridge.Portal D.base Λ J ∧ P.bridge.Reaches es.Event := by
  -- Collapse in the insert has local units c; return to global units.
  obtain ⟨E, h, data⟩ := s.plan.localize small hd
  have track := h.scale hc
  obtain ⟨emb, eq⟩ := chart_disc n.good he sub d
  have scaled : EqOn (E.scale c).data.eval (e.data d).eval disc := by
    rw [EarlySlab.scale_data _ hc]
    intro x hx
    have cancel : (rescale e c d).scale c = e.data d := by
      change ((e.data d).scale c⁻¹).scale c = _
      rw [CData.scale_scale, mul_inv_cancel₀ hc.ne', CData.scale_one]
    rw [← cancel]
    exact CData.eval_scale_congr (data (sub_ball hx)) c
  -- Place the slab, then get emitters, bridge geometry and access to the edge.
  have high : 100 ≤ J := le_trans (by decide) lvl.high
  obtain ⟨P, slab, early⟩ := closed_slab n.good n.isOpen n.connected.nonempty mg high
    (track.sound lvl) emb (scaled.trans eq.symm)
  rw [← early] at track
  obtain ⟨es, echoes, profile, -⟩ := s.echoes mg.reg slab.embedded slab.rooted track
  obtain ⟨portal, reaches, boundary, -⟩ := slab.after s.clock echoes
  exact ⟨P, es, ⟨slab.embedded, boundary, track, echoes.good, profile,
    levelCoords lvl mg.reg slab.embedded track⟩, slab, portal, reaches⟩

theorem theorem_C (lvl : Levels M J) (seed : Seeds M J I) : C M J I := by
  intro N n Λ k hk O ho
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- Choose a seed for each target; prepare simultaneous insertions.
  let s (i) : Seed M J (O i) :=
    Classical.choice (seed (O i) (ho i).1 (ho i).2.1 (ho i).2.2)
  obtain ⟨j, tol⟩ := Finite.exists_min fun i => (s i).plan.a
  obtain ⟨c, e, U, hc, small, he, sub, sep, basin, matchData⟩ :=
    prepare lvl.high n Λ (fun i => (s i).plan.v) (fun i => (s i).plan.ref) (s j).plan.apos
  refine ⟨fun i => (s i).σ, fun i => ⟨(s i).pattern, (s i).ν⟩, U, basin, ?_⟩
  intro d hd
  have := n.secondCountable
  apply inMG lvl.high n.good n.isOpen n.connected (by infer_instance) (basin.valid d hd) id
  intro D mg stage

  -- Deploy in each region.
  replace sub : ∀ i, disc ⊆ (e i).box := fun i => sub_ball.trans (sub i)
  choose P es collapse slab portal reaches using fun i =>
    closed_piece lvl (s i) n mg hc (small.trans_le (tol i)) (he i) (sub i)
      (weaken (matchData d hd i) (tol i))

  -- The regions are causally unrelated; get distinguishable futures.
  have inside (i) : (e i).pt '' disc ⊆ (e i).dom :=
    ((n.good.valid (he i)).inv_maps.mono_left (sub i)).image_subset
  have disj : Pairwise fun i j => Disjoint ((e i).pt '' disc) ((e j).pt '' disc) :=
    fun {i j} h => (sep i j h).mono (inside i) (inside j)
  have regions : Pairwise fun i j => Disjoint (P i).bridge.region (P j).bridge.region := by
    intro i j h
    rw [(P i).bridge_region, (P j).bridge_region]
    exact (slab i).disjoint (slab j) (disj h)
  have high : 200 ≤ J := le_trans (by decide) lvl.high
  obtain ⟨edge, ok, e, future⟩ := differentFutures high stage _ portal regions
  have dep i := future i _ (P i).bridge_region.subset
  refine ⟨P, es, _, collapse,
    fun i j h => (slab i).unrelated (slab j) (disj h), ?_, e,
    dep, retain lvl stage (collapse j) (dep j)⟩
  intro i
  obtain ⟨ho, hne, -⟩ := ok i
  exact ⟨(portal i).open_landings stage ho,
    (portal i).nonempty_landings stage ho.1 hne,
    fun _ hu => ((portal i).last_and_receives stage (reaches i) hu).symm⟩

end Results
end

-- end internal

open Set Filter Results

/-- Visible collapse and continuation; distinct basins at fixed
regularity; local collapse on closed Cauchy surfaces. -/
public theorem theorems_A_B_C : Results.ABC := /-impl-/ by
  filter_upwards [Cyl.gap_attraction, eventually_ge_atTop 201000] with M localResult hm
  filter_upwards [localResult, eventually_ge_atTop (10 * M)] with J loc hj
  have lvl : Levels M J := ⟨hm, hj⟩
  obtain ⟨x, y, hx, hxy, hy, seeds⟩ := select_interval lvl loc
  have b := theorem_B lvl seeds
  obtain ⟨σ, basin, hA, _⟩ := b.basins _ Subset.rfl isOpen_Ioo (nonempty_Ioo.mpr hxy)
  exact ⟨⟨σ, basin, hA⟩, x, y, hx, hxy, hy, b, theorem_C lvl seeds⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
