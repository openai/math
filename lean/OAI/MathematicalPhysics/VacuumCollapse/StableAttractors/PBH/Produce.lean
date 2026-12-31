module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondMarkerForward
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Finite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondHomeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duet.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Repair -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationCommit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailUpgrade -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Converting forced wedge trials into station cubes

The station cubes for [V] J1–2 are produced here by the repair construction.
Both probes (`Duet.approximate`) and markers (tiny profile perturbations,
triggering `Station.forward_marker`) fit.
See `Repair.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

open Source (Config)
open Beat Station Wedge
open Cyl (Rates)

variable {c : Config}

/-- Eligibility for the dimension minimizations (`PBH.Theorem`). -/
structure Eligible (b : Rates) (R : ℝ) (s : Station c) : Prop where
  rates : s.v = b
  good : s.Good
  enhanced : s.Enhanced
  controlled : s.Controlled
  lobby : s.Lobby R

/-- A concert of eligible stations. The concert estimates and coordinates enable
continuation of dark vectors starting at a minimizer. Eventually, the entire
cube can also participate in the minimization. -/
structure Performance (b : Rates) (R : ℝ) (s : Station c) (D : Drum) (K : Scale)
    (δ : ℋ ℝ) (q : ℋ (Cube (Station c))) : Prop where
  concert : s.Concert D R K δ q
  eligible : Ev (∀ i j, Eligible b R (q i j))

variable {b : Rates} {R : ℝ} {s : Station c} [c.Ready]

-- begin internal

open Set Repair Aug

section

variable {K J : Scale} {D : Drum} {B : Set (X 3)}

/-- Before choosing the deck, set aside a support box covering also the controls. -/
private theorem seed (hs : Eligible b R s) :
    ∃ (n : ℕ) (g : Grid c n) (B : Set (X 3)),
      s.CommonGrid g ∧ IsCompact B ∧ (∀ x ∈ B, X.tail x ≠ 0) ∧
      tsupport s.profile ⊆ B ∧ ∀ z, tsupport (g.knob z) ⊆ B := by
  obtain ⟨n, g, hg⟩ := hs.good.commonGrid hs.controlled
  obtain ⟨_, hc, ho, hk⟩ := hg.works.off_box
  have hp := hs.good.profile
  exact ⟨n, g, _, hg, hp.compact.isCompact.union hc,
    fun _ hx => hx.elim (hp.offAxis _) (ho _), subset_union_left,
    fun z => (hk z).trans subset_union_right⟩

private theorem performance {p : ℋ (Cube (Play c))} {q : ℋ (Cube (Station c))}
    (hs : Eligible b R s) (hd : s.Deck D) (hp : ForcedCube s D B K J p)
    (h : Repaired s D K J p R q) :
    Performance b R s D K (Duet.step J) q := by
  refine ⟨h.concert hp hd, corners (fun i j => ?_)⟩
  evt [(h.corner i j).good] with hg
  obtain ⟨hd, he, hc, hl, hv⟩ := hg
  exact ⟨hv.trans hs.rates, hd.good, he, hc, hl⟩

private theorem next_scale (K : Scale) : ∃ J, IsStep K (Duet.step J) := by
  obtain ⟨J, hj, _⟩ := K.exists_bigger (fun _ => True) (.const _) (by simp)
  exact ⟨J, by evt []; exact inv_pos.mpr J.pos,
    .of_boost hj J.val_mag.inv.bd (by norm_num)⟩

private theorem constant (hd : s.Deck D) (hb : tsupport s.profile ⊆ B)
    (h : IsStep K (Duet.step J)) :
    ForcedCube s D B K J (fun _ _ => s.deckPlay D) where
  isStep := h
  center := .all rfl
  fixed := .all fun _ _ => ⟨rfl, rfl, rfl⟩
  solves := .all fun _ _ => hd.host.solves
  profile := .all fun _ _ => ⟨hd.good.profile, hb⟩
  msg i j hn n := by
    simp only [Cube.diff_const, ite_eq_right (not_and_or.mpr hn)]
    exact ⟨0, .zero, .all .zero⟩
  force i j := by
    refine ⟨0, .zero, ?_⟩
    evt []
    rw [Cube.diff_const]
    split <;> exact CBd.zero
  metric i j hn := by
    simp only [Cube.diff_const, ite_eq_right (not_and_or.mpr hn)]
    exact ⟨0, .zero, .all .zero⟩
  tail i j hn := by
    simp only [Cube.diff_const, ite_eq_right (not_and_or.mpr hn)]
    exact ⟨0, .zero, .all .zero⟩
  sym i j _ _ hy hc :=
    fixed_sym (deck_pull hd) isOpen_interior (.all rfl) hy hc i j

omit [c.Ready] in
private theorem transfer_tuned {p : ℋ (Cube (Play c))} {q : ℋ (Cube (Station c))}
    (h : Duet.Transfer D K J p (fun i j => (q i j).orbit.pull)) {v} (he : Tuned q v) :
    Duet.Transfer D K J p v.metric where
  smooth := by evt [he, h.smooth] with he h; rw [he]; exact h
  tiny i j x y hy hc b := by
    refine (h.tiny i j x y hy hc b).congr ?_
    evt [he]; rw [he]
  low i j x hx := by
    refine (h.low i j x hx).congr ?_
    evt [he]; rw [he]

end

-- end internal

/-- Marker insertion on an eligible station.
At some corner there is no nonzero unstable mode represented as in
`Station.NoHomothety` (infinitesimal coordinate change plus rescaling). -/
theorem marker (hs : Eligible b R s) :
    ∃ D K δ q, Performance b R s D K δ q ∧
      Ev (∃ i j, (q i j).NoHomothety) := /-impl-/ by
  -- Fix the controls first, then the marker, then the deck.
  obtain ⟨n, g, B, hg, hc, ho, hb, hk⟩ := seed hs
  obtain ⟨φ, hv, r, hr, hm⟩ := forward_marker hs.good hc ho
  obtain ⟨D, deck, _, packed⟩ := hs.good.exists_home_deck (hc.union hv.compact)
    (fun _ hx => hx.elim (ho _) (hv.offAxis _)) zero_lt_one
  have hd : Prep s D R (B ∪ tsupport φ) g :=
    ⟨deck, hs.enhanced, hs.lobby, hc.union hv.compact, fun x hx => packed x (.inl hx), hg,
      fun z => (hk z).trans subset_union_left⟩

  -- Start with the constant cube; use the repair construction with marker.
  let K := Ep.K
  obtain ⟨J, h⟩ := next_scale K
  have hp := constant (B := B ∪ tsupport φ) hd.deck (hb.trans subset_union_left) h
  obtain ⟨q, hq, he⟩ := hp.repair hd (Psy.pack c _ φ)
  refine ⟨D, K, _, q, performance hs hd.deck hp hq, ?_⟩

  -- This corner has nonzero marker coefficient.
  have ht := hq.corner (some false) none
  have hsft := ht.cvg.soft hs.good
    (ht.good.mono fun hg => hg.1.good) (ht.good.mono fun hg => hg.2.2.2.2) r hr
  evt [he, ht.good, ht.cvg.period, hsft, markCoeff_ne h] with he hg hl hsft ha
  refine ⟨some false, none, hm _ hg.1.good hg.2.1 hl hsft _ ha ?_⟩
  obtain ⟨z, hz⟩ := he (some false) none
  rw [hz, Psy.fun_pack hv subset_union_right, add_right_comm, add_sub_cancel_right]
  exact (tsupport_add _ _).trans (union_subset hb (hk z))

/-- Probe insertion on an eligible station.
Assume beat setups available with the box including any given off-axis compact.
For some such setup and any given positive tolerance `ε`, produce a cube achieving the
desired waveforms. Here `Tuned` just says to use the pullback metrics of the performance. -/
theorem perform (hs : Eligible b R s) {m : Mode} {r : Trip}
    (hp : ∀ B : Set (X 3), IsCompact B → (∀ x ∈ B, X.tail x ≠ 0) →
      ∃ a : Setup s, a.Good R m r ∧ B ⊆ a.box)
    {t : Bool → Target} (ht : r.Aims s t) :
    ∃ a : Setup s, a.Good R m r ∧ ∀ ε > 0, ∃ K δ q,
      Performance b R s a.D K δ q ∧
      (m = .forward → Fades s K δ q r.z) ∧
      ∀ v : ℋ (Cube Dark), Tuned q v → Waveforms s m r t a.phase a.F ε K δ v.metric := /-impl-/ by
  obtain ⟨n, g, B, hg, hc, ho, _, hk⟩ := seed hs
  obtain ⟨a, ha, hb⟩ := hp B hc ho
  obtain ⟨_, hw⟩ := (ha.testable false).scene
  have hd : Prep s a.D R a.box g :=
    ⟨ha.deck, hs.enhanced, hs.lobby, hw.compact, hw.packed, hg, fun z => (hk z).trans hb⟩
  refine ⟨a, ha, fun ε he => ?_⟩
  let K := Ep.K
  obtain ⟨J, p, hp⟩ := Duet.approximate ha ht he K
  have hf := hp.toForcedCube
  obtain ⟨q, hq, _⟩ := hf.repair hd 0
  have tr := hq.transfer hf hd.deck
  exact ⟨K, Duet.step J, q, performance hs hd.deck hf hq, hp.fades tr,
    fun _ hv => hp.wave (transfer_tuned tr hv)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
