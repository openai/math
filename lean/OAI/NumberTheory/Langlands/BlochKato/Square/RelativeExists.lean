module

public import OAI.NumberTheory.Langlands.BlochKato.Square.RelativeAdd
public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowTest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PlaybackMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Approximation and playback give relative cutters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {M : Age.Score G} {f : Age G}

open Set _root_.Filter Topology

private theorem vol_tendsto {w : ZIdx → Width} {v : Width}
    (h : Tendsto w thinU.f (𝓝 v)) : Tendsto (fun j => vol (w j)) thinU.f (𝓝 (vol v)) := by
  rw [tendsto_pi_nhds] at h
  exact ((h false).max tendsto_const_nhds).mul ((h true).max tendsto_const_nhds)

namespace Post

variable (Q) (h : A.Seams) {F : ZIdx → Packets G ι}
include h

theorem slot_drift (p : Tendsto (fun j => weight (F j)) thinU.f (𝓝 0)) (i X) :
    Tendsto (fun j => ((Q.cut (F j)).slot A i X).gap (Q.slot A i X)) thinU.f (𝓝 0) := by
  let U : Packets G ι := Pi.single i X
  have t : Tendsto (fun j => Q.w - weight (F j + U)) thinU.f (𝓝 (Q.w - weight U)) := by
    simpa [weight_add] using (tendsto_const_nhds (x := Q.w)).sub (p.add_const (weight U))
  have k := (vol_tendsto t).const_sub (vol (Q.w - weight U))
  rw [sub_self] at k
  apply k.congr
  intro j
  rw [Q.slot_cut h, ← Q.kernel_single h,
    ← Q.cost_kernel h, ← Q.cost_kernel h,
    (Q.box A).gap_eq_size_sub_size,
    inf_eq_right.mpr (Q.kernel_mono h le_add_self)]
  change _ = (Q.box A).size (Q.kernel A (F j + U)) - (Q.box A).size (Q.kernel A U)
  ring

private theorem rel_of_cut (K) (ha : Epic A P (Q.cut K) a) :
    a.Rel (P.box A) (Q.box A) :=
  Cut.Rel.mk ha.rel.dom_le ha.rel.ran_le ha.rel.lo_le_ker
    ((Q.has_kernel h K).1.trans ha.rel.lo_le_mulVal)

end Post

variable [Infinite ι]

/-- Playback of epics into a vanishing perturbation of target width. -/
theorem play_epic [A.DetectionLaws] (h : A.Seams) (L : PlayFilter S)
    {F : ZIdx → Packets G ι} (hf : Tendsto (fun j => weight (F j)) thinU.f (𝓝 0))
    {s : ZIdx → Cut S} (hs : ∀ j, Epic A P (Q.cut (F j)) (s j)) :
    ∀ᶠ p in L.f, ∃ a, p.Plays s a ∧ Epic A P Q a := by
  have tile (i X) : ∀ᶠ p in L.f, ∀ a, p.Plays s a →
      a.image (P.slot A i X) ≤ Q.slot A i X := by
    filter_upwards [L.ev_const (P.slot A i X),L.ev_const (Q.slot A i X)] with p hp hq
    intro a pa
    apply (pa.image hp).le_of_gap hq
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (Q.slot_drift h hf i X) (fun _ => Cut.gap_nonneg ..)
      (fun j => Cut.gap_mono_left ((hs j).slot ..) _)
  obtain ⟨T,d,c⟩ := h.tests
  have tests : ∀ᶠ p in L.f, ∀ i X, X ∈ T → ∀ a, p.Plays s a →
      a.image (P.slot A i X) ≤ Q.slot A i X :=
    eventually_countable_forall.mpr fun i =>
      (eventually_countable_ball c).mpr (fun X _ => tile i X)
  have rel (j) := Post.rel_of_cut Q h _ (hs j)
  have framed : Framed s := Framed.of_le fun j => (rel j).2
  filter_upwards [L.ev_constI (P.box A), L.ev_constI (Q.box A), L.ev_exists framed,
    tile false 0,tests] with p hp hq ex m tests'
  obtain ⟨a,pa⟩ := ex
  have r := pa.rel hp hq (.of_forall rel)
  have v := m a pa
  rw [P.slot_zero,Q.slot_zero,r.image_lo] at v
  have hm : a.Hom (P.box A) (Q.box A) :=
    ⟨r,pa.dom.eq hp.hi (.of_forall fun j => (hs j).hom.dom),
      le_antisymm v r.lo_le_mulVal⟩
  exact ⟨a,pa,arrow_test h d hm (fun i X hx => tests' i X hx a pa),
    pa.ran.eq hq.hi (.of_forall fun j => (hs j).ran)⟩

theorem exists_weight [T2Space G] {w : Width} (hw : 0 ≤ w) :
    ∃ F : Packets G ι, weight F = w := by
  choose F e _ using fun i => Post.exists_mp G (Classical.ofNonempty : ι) (hw i)
  exact ⟨F,funext e⟩

namespace Payload

open Langlands

variable [T2Space G] (h : Payload A M) (t : HasTwins A)
include h t

private theorem approx [A.SectionLaws]
    (hf : 0 ≤ f) (hn : M.Null f)
    (hw : Q.w = P.w - Surface.moment f)
    (n : ℕ) {w : Width} (pos : ∀ i, 0 < w i) (room : ∀ i, w i < Q.w i) :
    ∃ (F : Packets G ι) (a : Cut S), weight F = w ∧ Epic A P (Q.cut F) a ∧
      P.tri A (f.trunc n).toProfile ≤ a.ker := by
  have w0 : 0 ≤ w := fun i => (pos i).le
  have m0 := Surface.moment_mono hf
  rw [map_zero] at m0
  obtain ⟨F,e⟩ := exists_weight (G := G) (ι := ι) w0
  obtain ⟨X,v⟩ := exists_weight (G := G) (ι := ι) (add_nonneg m0 w0)
  have up (i) : (X i).mass < (P.get i).width := by
    change weight X i < P.w i
    rw [v, Pi.add_apply, ← lt_sub_iff_add_lt', ← Pi.sub_apply, ← hw]
    exact room i
  have lo (i) : Surface.moment f i < (X i).mass := by
    change _ < weight X i
    rw [v]
    exact lt_add_of_pos_right _ (pos i)
  obtain ⟨k,lt,nk⟩ := ((h.price_strict hf hn (lo false) (lo true)).and (eventually_ge_atTop n)).exists
  obtain ⟨a,ar,ran,ker⟩ := h.toScene.exists_section P.ne.symm _ _ _ (up true) (up false) lt
  have ep : Epic A P (P.cut X) a :=
    ⟨arrow_iff_flip.mpr ar, by rw [← (P.cut X).box_v]; exact ran⟩
  have widths : (P.cut X).w = (Q.cut F).w := by rw [P.w_cut,Q.w_cut,e,v,hw,sub_sub]
  obtain ⟨b,hb⟩ := t widths
  refine ⟨F,_,e,ep.seq hb.epic,?_⟩
  exact (A.tri_mono _ _ (trunc_profile_mono f (by exact_mod_cast nk))).trans
    (ker.trans (Cut.ker_le_seq a b))

theorem hasCutters [A.SectionLaws] [A.DetectionLaws]
    (hf : 0 ≤ f) (hn : M.Null f) : HasCutters A f := by
  intro P Q hw hq
  let w (j : ZIdx) : Width := fun i => min (Q.w i / 2) (zMass j)
  have pos j i : 0 < w j i := lt_min (half_pos (hq i)) (zMass_pos j)
  have room j i : w j i < Q.w i :=
    (min_le_left ..).trans_lt (half_lt_self (hq i))
  choose F s e ep ker using fun j => approx h t hf hn hw (zCount j) (pos j) (room j)
  have tend : Tendsto (fun j => weight (F j)) thinU.f (𝓝 0) := by
    simp_rw [e]
    exact tendsto_pi_nhds.mpr fun i =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_zMass
        (fun j => (pos j i).le) (fun j => min_le_right ..)
  let L := h.sat.play
  have plays : ∀ᶠ p in L.f, ∃ a, Epic A P Q a ∧ P.triAge A f ≤ a.ker := by
    let k (n : ℕ) := P.tri A (f.trunc n).toProfile
    have ev : ∀ᶠ p in L.f, ∀ n, p.Plays (fun _ => k n) (k n) :=
      eventually_countable_forall.mpr fun n => L.ev_const _
    filter_upwards [play_epic h.toSeams L tend ep,ev] with p ex pk
    obtain ⟨a,pa,ha⟩ := ex
    refine ⟨a, ha, Cut.span_le fun n => (pk n).le pa.ker ?_⟩
    filter_upwards [tendsto_zCount.eventually (eventually_ge_atTop n)] with j hj
    exact (A.tri_mono _ _ (trunc_profile_mono f (by exact_mod_cast hj))).trans (ker j)
  obtain ⟨_,a,ha,k⟩ := plays.exists
  exact ⟨a,ha,ha.ker_eq_triAge h hf hw k,hw,hq⟩

end Payload

end OAI.NumberTheory.Langlands.BlochKato.Square
