module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Press
public import OAI.NumberTheory.Langlands.BlochKato.Log
public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.NumberTheory.Langlands.BlochKato.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.Both
import OAI.NumberTheory.Langlands.BlochKato.LogWorks
import OAI.NumberTheory.Langlands.BlochKato.FamilyBasic

/-!
# Energy upper bound: one word width

Inputs to pressure motion: a two-objective plan seen as a pair of offices.
For the bounds take
* A = v + ε h,
* B = h + ε A;

ε will eventually tend to zero after all differential limits.
Here we set up the records and their cost bounds under mixing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open EN Lab

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}
  {Y Z : Lab finiteKit} {ι : Type} [Fintype ι]

def mixA (ε h v : ℝ) := ε * h + v
def mixB (ε h v : ℝ) := (1 + ε^2) * h + ε * v

lemma posB (ε : ℝ) : 0 < 1 + ε^2 := by positivity
lemma mixB_eq (ε h v : ℝ) : mixB ε h v = h + ε * mixA ε h v := by
  unfold mixB mixA; ring

variable (E : Engine B) (P : Plan E.remote (Y.prod Z))

/-- An axis as office. -/
def arm (L : P.Log) (j : Bool) : Office E.X (Y.prod Z) :=
  ⟨E.free.side j, L.test E j, L.refs E j⟩

/-- A good word-width model. `mass` is per-axis *total* reference longitude;
Γ is the flip-displacement bound, per-wire, per-axis. -/
structure Ready (m : State E.X Z) (ε s R C χ : ℝ)
    (mass : Bool → ℝ) (Γ : ι → Bool → ℝ) : Prop where
  sound : E.Sound
  split : Split E.X
  rate : E.X.rate Y = R
  valid : P.Valid
  passive : ∃ z, P.rig = E.remote.tens z 0
  coerce : ∀ y, y ⊗ₑ 0 ∈ (E.obj P).dom →
    (E.obj P).mix (1 + ε^2) ε (y ⊗ₑ 0) ≤ s * lon y
  pay : χ ≤ E.cost P
  error (L : P.Log) : L.Good → ∀ j, (L.near E j).error (L.heat E j) 0 ≤ C
  cap (L : P.Log) : L.Good → ∀ j, (L.test E j).capacity (L.refs E j) = mass j
  swaps (L : P.Log) : L.Good →
    ∃ e, Swaps e m ∧
      ∀ i j, ((arm E P L j).ghost (Z.prod Z)).cost (e {i}) ≤ Γ i j

/-! ### Mixed estimates -/

section
variable (L : P.Log)

/-- A mixture as office. -/
def arms (u v : ℝ) : Office E.X (Y.prod Z) :=
  ⟨E.free.mix u v, (L.test E false).both (L.test E true) u v,
    (L.test E false).bothRefs (L.test E true) u v (L.refs E false) (L.refs E true)⟩
end

section
variable {X : Geo finiteKit} {A : Lab finiteKit}

private lemma error_both (T U : Test X) (u v : ℝ) (r s : (T.both U u v).Refs A) :
    (T.both U u v).error r s =
      u * T.error (fun i => r (.inl i)) (fun i => s (.inl i)) +
      v * U.error (fun i => r (.inr i)) (fun i => s (.inr i)) := by
  unfold Test.error
  change ∑ _ : T.ι ⊕ U.ι, _ = _
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun _ _ => mul_assoc ..))
    (Finset.sum_congr rfl (fun _ _ => mul_assoc ..))

lemma error_append (T U : Test X) (r s : (T.append U).Refs A) :
    (T.append U).error r s =
      T.error (fun i => r (.inl i)) (fun i => s (.inl i)) +
      U.error (fun i => r (.inr i)) (fun i => s (.inr i)) :=
  Fintype.sum_sum_type _

lemma error_self (T : Test X) (r : T.Refs A) : T.error r r = 0 := by
  simp [Test.error]
end

lemma arms_cost (L : P.Log) (u v : ℝ) (D e) :
    ((arms E P L u v).ghost D).cost e =
      u * ((arm E P L false).ghost D).cost e + v * ((arm E P L true).ghost D).cost e :=
  error_both _ _ _ _ _ _

namespace Ready

variable {E P} {m : State E.X Z} {ε s R C χ : ℝ} {mass : Bool → ℝ}
  {Γ : ι → Bool → ℝ} (h : Ready E P m ε s R C χ mass Γ)

variable {L : P.Log} (hl : L.Good)
include h hl

lemma works (j) : (arm E P L j).Works := h.sound.log_works L hl j

lemma objective (j) : (arm E P L j).obj = (E.obj P).side j :=
  (h.sound.objective L hl j).symm

lemma buffer (j) : (arm E P L j).Buffered C := by
  obtain ⟨z,hz⟩ := h.passive
  let w : (L.test E j).Refs Y := (E.remote.test j).concat (L.near E j) (z j) 0
  refine ⟨w, ?_⟩
  change (L.test E j).error _ _ ≤ _
  refine (error_append _ _ _ _).trans_le ?_
  change (E.remote.test j).error (P.rig j) ((E.remote.tens z 0) j) +
    (L.near E j).error (L.heat E j) ((L.near E j).tens 0 0) ≤ _
  have he : ((L.near E j).tens (A := Y) (B := Z) 0 0) = 0 :=
    funext fun _ => zero_tens_zero ..
  rw [hz, error_self, zero_add, he]
  exact h.error _ hl j

variable {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
include hu hv

lemma arms_works : (arms E P L u v).Works :=
  Family.Works.mix (h.works hl false) (h.works hl true) hu hv

lemma arms_obj : (arms E P L u v).obj = (E.obj P).mix u v := by
  have ext {X : Type} [MetricSpace X] {d d' : DegreePair X}
      (hh : d.h = d'.h) (hv : d.v = d'.v) : d = d' := by
    cases d; cases d'; congr
  have he : E.obj P = E.free.aug (L.test E false) (L.test E true)
      (L.refs E false) (L.refs E true) :=
    ext (h.objective hl false).symm (h.objective hl true).symm
  rw [he]
  exact (Family.Works.aug_mix (h.works hl false) (h.works hl true) hu hv _ _).symm

lemma arms_buffer : (arms E P L u v).Buffered (u * C + v * C) := by
  obtain ⟨z,hz⟩ := h.buffer hl false
  obtain ⟨w,hw⟩ := h.buffer hl true
  refine ⟨(L.test E false).bothRefs (L.test E true) _ _ z w, ?_⟩
  exact (error_both ..).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left hz hu.le) (mul_le_mul_of_nonneg_left hw hv.le))

end Ready

namespace Ready

variable {E P} {m : State E.X Z} {ε s R C χ : ℝ} {mass : Bool → ℝ}
  {Γ : ι → Bool → ℝ} (h : Ready E P m ε s R C χ mass Γ)

include h

lemma lip (j) (x x') :
    |E.ordinary P j x - E.ordinary P j x'| ≤ C * dist x x' := by
  obtain ⟨L,hl⟩ := h.valid.exists_log
  have w := (h.works hl j).testLaw
  have law : (L.near E j).Law :=
    ⟨fun i => w.law (.inr i), fun i => w.nonneg (.inr i)⟩
  rw [h.sound.ordinary L hl, h.sound.ordinary L hl]
  exact (law.lip_value _ _ _).trans (mul_le_mul_of_nonneg_right (h.error _ hl j) dist_nonneg)

private lemma remote_value (j) (y : State E.X Y) (z z' : State E.X Z) :
    E.remote.value j P.rig (y ⊗ₑ z') = E.remote.value j P.rig (y ⊗ₑ z) := by
  obtain ⟨w,hw⟩ := h.passive
  rw [hw]
  unfold Remote.value Test.value
  refine Finset.sum_congr rfl fun p _ => congrArg (_ * ·) ?_
  exact ((h.sound.remote j p).passive_left y z' (w j p)).trans
    ((h.sound.remote j p).passive_left y z (w j p)).symm

lemma warm_hidden {y} (hy : y ⊗ₑ m ∈ (E.obj P).dom) (u : ℝ) :
    warm y u ⊗ₑ m ∈ (E.obj P).dom ∧
    ∀ j, (E.obj P).side j (warm y u ⊗ₑ m) - (E.obj P).side j (y ⊗ₑ m) =
      u * mass j + (E.ordinary P j (y ⊗ₑ warm m (-u)) - E.ordinary P j (y ⊗ₑ m)) := by
  obtain ⟨L,hl⟩ := h.valid.exists_log
  have := h.sound.cone
  have free (j) :
      let f := E.free.side j
      warm y u ⊗ₑ m ∈ (f _).dom ∧
      f _ (warm y u ⊗ₑ m) = f _ (y ⊗ₑ m) := by
    have w := h.sound.log_works L hl j
    obtain ⟨hy',hm⟩ := (w.adds.dom y m).mp (((E.free _).mem_dom_iff_side _).mp hy j)
    obtain ⟨hd,he⟩ := w.law.map_warm hy' u
    refine ⟨(w.adds.dom _ _).mpr ⟨hd,hm⟩, ?_⟩
    rw [w.adds.value hd hm, w.adds.value hy' hm, he]
  refine ⟨⟨(free false).1,(free true).1⟩, fun j => ?_⟩
  have w := h.sound.log_works L hl j
  rw [h.sound.objective L hl, w.admits.aug_apply w.testLaw,
    w.admits.aug_apply w.testLaw, (free j).2, add_sub_add_left_eq_sub]
  have he := w.testLaw.value_warm (L.refs E j) (y ⊗ₑ warm m (-u)) u
  rw [warm_tens, warm_warm, neg_add_cancel, warm_zero,
    h.cap _ hl j] at he
  rw [he, ← h.sound.extra L hl, ← h.sound.extra L hl]
  unfold Engine.extra
  rw [h.remote_value _ _ m]
  ring

end Ready

end OAI.NumberTheory.Langlands.BlochKato.SW
