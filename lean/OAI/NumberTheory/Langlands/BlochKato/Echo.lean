module

public import OAI.NumberTheory.Langlands.BlochKato.Bend
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI
public import OAI.NumberTheory.Langlands.BlochKato.Cast
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI
import OAI.NumberTheory.Langlands.BlochKato.Allows
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

/-!
## Singling out slots

Unifying two tilt languages: sorted plans by beam vs gestures by slot.
Each short slot is seen by at most one beam, and at a fixed corner each
beam sees at most one slot since slots are separate. Inactive slots
should be dropped rather than used as zero scalar multiples.
-/

section

variable {p : Nat.Primes} {m : Mesh} {A : Lab finiteKit}

namespace Surface

@[expose]
def sights (B : Surface G) (z : PhasePair G p) : Beam → LHom B.D ℝ
  | .h => B.readAxis false p z.1
  | .v => B.readAxis true p z.2
  | .leg n => B.readRel (phaseLeg (B.phi p) n z)

variable {z : PhasePair G p}

lemma beam_eq (s : Script B.D A) (a) : s.beam z a = s.see (B.sights z a) := by
  cases a <;> rfl

lemma Slot.sight_single {d} (hd : B.Slot d) {i k}
    (hi : B.sights z i d ≠ 0) (hk : B.sights z k d ≠ 0) : i = k := by
  cases hd with
  | axis h =>
    cases h <;> cases i <;> cases k <;>
      first | rfl | simp [sights, readAxis_apply, readRel_apply] at hi hk
  | rel _ hw =>
    cases i <;> cases k <;> simp [sights, readRel_apply, readAxis_apply] at hi hk
    obtain ⟨a,b,h,hf⟩ := hw
    apply congrArg
    have low : 1/10 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    exact phaseLeg_unique p _ _ (h.trans_le (low.trans (log_two_le_logPrime p)))
      (not_not.mp (fun hn => hi (hf _ hn))) (not_not.mp (fun hn => hk (hf _ hn)))

lemma foot_by_sights (s d) :
    B.foot z s d =
      B.sights z .h d * B.contact z .h s +
      B.sights z .v d * B.contact z .v s +
      ∑ᶠ n, B.sights z (.leg n) d * B.contact z (.leg n) s := by
  simp [foot, rayPull, sights, contact, readAxis_apply, readRel_apply, rayFactor, mul_comm]

lemma Slot.foot_active {d} (hd : B.Slot d) {i} (hi : B.sights z i d ≠ 0) (s) :
    B.foot z s d = B.sights z i d * B.contact z i s := by
  have h (k) (hn : k ≠ i) : B.sights z k d = 0 :=
    not_not.mp fun hk => hn (hd.sight_single hk hi)
  rw [foot_by_sights]
  cases i with
  | leg n =>
    rw [finsum_eq_single _ n, h .h (by simp), h .v (by simp)]
    · simp
    · intro k hk
      rw [h _ (by simpa), zero_mul]
  | h =>
    simp [h .v (by simp), fun n => h (.leg n) (by simp)]
  | v =>
    simp [h .h (by simp), fun n => h (.leg n) (by simp)]

lemma curve_missed {d} (h : ∀ i, B.sights z i d = 0) :
    B.footCurve m z d = 0 := by
  simp [footCurve, foot_by_sights, h]
  rfl

end Surface

namespace Script.Chart

variable (C : Chart B A)

def seen (z : PhasePair G p) : Finset C.ι := by
  classical exact Finset.univ.filter fun i => ∃ a, B.sights z a (C.d i) ≠ 0

lemma mem_seen {z : PhasePair G p} {i} :
    i ∈ C.seen z ↔ ∃ a, B.sights z a (C.d i) ≠ 0 := by
  classical simp [seen]

variable {C}

lemma Good.allows {X : Type} [Zero X] [Dist X] (h : C.Good)
    {rate} {t : Bend G m p A} (ht : t.Valid rate C.script)
    {z} (hz : z ∈ t.active) (f : Tone A → X)
    (flat : ∀ {I : Type} [Fintype I] {L : I → Lab finiteKit} (p : Parts A L),
      Gesture.Flat (rate ∘ L) (f ∘ Tone.ofParts p)) :
    Gesture.Allows (fun i : C.seen z => B.footCurve m z (C.d i)) (fun i => f (C.t i))
      (fun j => f (t.target j z)) (t.twice z) := by
  choose b hb using fun i : C.seen z => C.mem_seen.mp i.2
  refine (ht.can z hz).allows f (@flat) (x := fun i : C.seen z => C.t i) b ?_
    (fun i => B.sights z (b i) (C.d i)) ?_ ?_ ?_ ?_
  · intro i j e
    by_contra hn
    exact hb i (h.alone _ (e.symm ▸ hb j) (hn ∘ Subtype.ext))
  · exact fun i => lt_of_le_of_ne ((B.sights z _).nonneg (h.nonneg _)) (Ne.symm (hb i))
  · intro i k

    simpa [Surface.footCurve, Surface.factors] using (h.slot i).foot_active (hb i) k
  · intro i
    rw [Surface.beam_eq]
    exact h.see_eq _ (hb i)
  · intro a ha
    rw [Surface.beam_eq, script, see_chart]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : B.sights z a (C.d i) = 0 := by
      by_contra hn
      let j : C.seen z := ⟨i,C.mem_seen.mpr ⟨a,hn⟩⟩
      exact ha ⟨j,(h.slot i).sight_single (hb j) hn⟩
    rw [this, zero_smul]

end Script.Chart
end

/-!
## Ghost load

Omit missed slots of the stage; they don't contribute any footprint.
-/

section

variable {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}
  {p : Nat.Primes} {m : Mesh} {C : Script.Chart B A}

lemma Script.Chart.Good.splitOver (h : C.Good) (s : Finset C.ι) :
    Section.Split Finset.univ (fun i : s => C.d i) where
  nonneg i _ := h.nonneg i
  apart _ _ _ _ hn := h.sep (fun e => hn (Subtype.ext e))

namespace Kit

open Analysis.Langlands

open scoped Classical

variable (K)

lemma depth_deep (hp : p ∈ B.good) (i) :
    B.depth p (B.side i K.deepSlot) = 0 := by
  rw [deepSlot, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro ⟨j,q⟩ _
  exact B.depth_far_zero fun e => q.2 (e.2 ▸ hp)

def ghost (C : Script.Chart B A) (s : Finset C.ι) :=
  (∑ i ∈ sᶜ, C.d i) + K.deepSlot

lemma ghost_nonneg (h : C.Good) (s) : 0 ≤ K.ghost C s :=
  add_nonneg ((h.split.mono (Finset.subset_univ _)).total) K.deepSlot_nonneg

lemma compact_ghost (h : C.Good) (s) : (B.age (K.ghost C s)).Compact := by
  rw [ghost, map_add, age_deepSlot, add_zero, map_sum]
  exact Finset.sum_induction _ _ (fun _ _ => Age.Compact.add) .zero
    (fun i _ => (h.slot i).age_compact)

lemma ghost_curve (C : Script.Chart B A) (hp : p ∈ B.good) (z : PhasePair G p) :
    B.footCurve m z (K.ghost C (C.seen z)) = 0 := by
  refine Surface.curve_missed fun a => ?_
  rw [ghost, map_add, map_sum]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [Finset.sum_eq_zero]
  · cases a <;> simp [Surface.sights, Surface.readRel_apply, Surface.readAxis_apply,
      K.depth_deep hp]
  · intro i hi
    exact not_not.mp fun hn => (Finset.mem_compl.mp hi) (C.mem_seen.mpr ⟨a,hn⟩)

variable {K}
  [F.Sound] [Fam.BasicAPI] {S : K.Snap A}

lemma Snap.Valid.near_ghost (v : S.Valid) (h : C.Good) (z) (s) :
    Near (K.ghost C s) (S.cast C z) (paste F.free Finset.univ (fun i : s => C.d i)
      fun i => S.coat (C.d i) (C.t i)) := by
  have ph := paste_spec (h.splitOver s)
    (X := fun i : s => S.coat (C.d i) (C.t i))
    (fun i _ => v.near_coat (h.slot i) (h.tone i))
  refine (ph.residual (K.ghost_nonneg h s) ?_ (fun i _ => v.here_cast h z i)).symm
  rw [ghost, Finset.sum_coe_sort, ← add_assoc, Finset.sum_add_sum_compl]
  exact v.near_cast h z

end Kit
end

end OAI.NumberTheory.Langlands.BlochKato
