module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Sample
import OAI.Geometry.PlaneColoring.Fan.RailClusters

/-!
# The rim clauses: one center views another along their common hexagon
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

open Filter _root_.Topology

private abbrev v (d : D) := T.m.point () (rootV.step d)
private abbrev w (d : D) (b : Bool) := T.m.point () (rimNext d b)
private abbrev cluster (d : D) (b : Bool) := Cluster T.H (T.v d) (T.f.angle (step d b))

@[expose]
def rim : Rim (stage l i) where
  toSample := T.sample
  seen _ d b := ∃ t p, letter p ∧ T.sample.B () (rootV.step d) (step d b) t p

variable {d : D}

private lemma v_dist (hd : d.ok l) : dist (T.v d) T.x = 1 := by
  rw [v, T.point_rim hd, dist_add_ray']

private lemma w_dist (hd : d.ok l) (b : Bool) : dist (T.w d b) T.x = 1 := by
  have e : d < 48 → rimNext d b = rootV.step (if b then d.rot else d.rotBack) := by
    clear hd; revert d b; decide +kernel
  rw [w, e hd.1]
  split
  · exact T.v_dist hd.rot
  · exact T.v_dist hd.rotBack

private lemma w_eq (hd : d.ok l) (b : Bool) :
    T.w d b = T.v d + ray (T.f.angle (step d b)) := by
  have hs : (rootV.step d).safe := by
    unfold V.safe V.safeAt SafeCoeff
    clear hd; revert d; decide +kernel
  have he : (step d b).ok l := by
    cases b
    · exact hd.rotBack.rotBack
    · exact hd.rot.rot
  exact T.m.point_step () hs he

private lemma miss (hd : d.ok l) (b : Bool) (a : Color) :
    ∃ t p, T.cluster d b t p ∧ a ∉ p := by
  by_contra! hn
  let θ := T.f.angle (step d b)
  have reg : ∀ᶠ u in 𝓝 θ, ∀ p, T.H.Reading (T.v d) u p → a ∈ p := by
    rw [eventually_all]
    intro p
    by_contra! hf
    rcases cluster_or (hf.mono (fun _ h => h.1)) with h | h <;>
      exact hf.exists.choose_spec.2 (hn _ p h)
  have arc : ∀ᶠ u in 𝓝 θ, a ∈ T.H.M (T.v d + ray u) := by
    filter_upwards [eventually_eventually_nhds.mpr reg] with u hu
    have sub := (continuous_const.add continuous_ray).continuousAt.eventually
      (T.H.eventually_M_subset (T.v d + ray u))
    obtain ⟨z,hz,ha,hsub⟩ := ((T.H.frequently_regular (T.v d) u).and_eventually (hu.and sub)).exists
    exact hsub (ha _ hz)
  have hx : a ∈ T.H.M T.x := by rw [T.full]; exact Finset.mem_univ _
  have hw := T.w_dist hd b
  rw [T.w_eq hd] at hw
  have hv := T.v_dist hd
  rcases T.H.arc_radial arc hx hw with e|e
  · simp [e] at hv
  · rw [e] at hv
    norm_num [norm_smul] at hv

private lemma shared (hd : d.ok l) (b : Bool) (a : Color)
    (hv : a ∈ T.H.M (T.v d)) (hw : a ∈ T.H.M (T.w d b)) :
    3 ≤ (T.H.M (T.w d b)).card := by
  have extra (c : Color) : ∃ z ∈ T.H.M (T.w d b), a ≠ z ∧ c ≠ z := by
    obtain ⟨t,p,hp,hc⟩ := T.miss hd b c
    have live := T.H.live_singleton hv
    have ns : ¬ p ⊆ {a} := fun s => hp.letter.not_live (live.mono s)
    obtain ⟨z,hz,hne⟩ := Finset.not_subset.mp ns
    rw [T.w_eq hd]
    exact ⟨z,hp.live.subset hz, Ne.symm (by simpa using hne), ne_of_mem_of_not_mem hz hc |>.symm⟩
  obtain ⟨c,hc,hac,_⟩ := extra a
  obtain ⟨z,hz,haz,hcz⟩ := extra c
  have sub : ({a,c,z} : Palette) ⊆ T.H.M (T.w d b) := by simp [Finset.insert_subset_iff,hw,hc,hz]
  simpa [hac,haz,hcz] using Finset.card_le_card sub

private lemma blocker_of_seen (b) (h : T.rim.seen () d b) :
    ∃ p, T.H.Blocker (T.v d) p ∧ ∃ t, T.cluster d b t p := by
  obtain ⟨t,p,hp,(hc : T.cluster d b t (palette p))⟩ := h
  exact ⟨_, ⟨hc.letter,(letter_iff.mp hp).1⟩, t,hc⟩

lemma rim_rules : RimRules T.rim where
  prev := T.sample_rules
  rim_hard d hd _ a _ := ⟨T.x, T.v_dist hd, by rw [T.full]; exact Finset.mem_univ _⟩
  rim_two d hd _ :=
    T.H.two_le_of_nested_unit_pair (T.v_dist hd) (by rw [T.full]; exact Finset.subset_univ _)
  rim_core d b c hd _ h₀ h₁ := by
    obtain ⟨t,p,hp,hc⟩ := T.miss hd b (color c)
    cases t
    · exact hc (h₀ p hp)
    · exact hc (h₁ p hp)
  seen_def d b _ _ := Bool.exists_bool
  seen_four d b _ _ h := by
    obtain ⟨p,hp,_⟩ := T.blocker_of_seen b h
    exact (Nat.add_le_add_right hp.card_ge 2).trans hp.two_more
  seen_three d b hd _ h := by
    obtain ⟨p,hp,t,hc⟩ := T.blocker_of_seen b h
    obtain ⟨a,ha⟩ := hp.letter.nonempty
    exact T.shared hd b a (hp.subset ha) (by rw [T.w_eq hd]; exact hc.live.subset ha)
  unseen d b c hd _ := by
    obtain ⟨t,p,hp,hc⟩ := T.miss hd b (color c)
    rcases hp.letter.singleton_or_blocker with ⟨a,ha,rfl⟩|hb
    · refine .inr (.intro a (Ne.symm (by simpa using hc)) ?_)
      change color (codeC a) ∈ T.H.M (T.w d b) ∧ color (codeC a) ∉ T.H.M (T.v d)
      rw [color_codeC, T.w_eq hd]
      exact ⟨hp.live.subset (by simp), ha⟩
    · obtain ⟨q,rfl⟩ := palette_surjective p
      exact .inl ⟨t,q,letter_iff.mpr ⟨hb.card_ge,hb.card_le⟩,hp⟩
  rim_shared d b c hd _ := T.shared hd b (color c)
