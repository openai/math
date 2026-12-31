module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Ice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.RowPair
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Pi
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Levels
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Resolve

/-!
# Evaporation

Our goal here is to conclude that an expression f (e.g., the difference
in an equation) is zero on all tame vectors satisfying certain
stable constraints. Hybrid:

* cost-exhaustion by balls;
* amplification by row blocks.

For the latter take uniform balls in the inputs. If on such Rows of samples
f always *evaporates* (lies on ice at inverse pitch), in particular its
output Rows lie in every fixed positive-radius ball.
Thus the block-amplified cost of imposing each output ball is zero, hence
also the cost on individual samples; then use separation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Scale Filter Amp
open scoped ENNReal NNReal

variable {tick : Unit} [Epoch tick] {E : Point}
  (U : Zoom E) (I : ℕ → Type) [∀ n, Finite (I n)]

private lemma below_std {k : HR} (q : QP k) {t : ℝ} (ht : 0 < t) :
    k * pitch⁻¹ ≤ uf.std t := by
  have p : 0 < uf.std t := by simpa only [uf.std_zero] using uf.std_lt.mpr ht
  have h : QP (k / uf.std t) := by
    rw [div_eq_mul_inv, ← uf.std_inv]
    exact q.mul (qp_std _)
  have g := (qp_hush h).trans (hush_room.trans room_pitch)
  rw [← div_eq_mul_inv, div_le_iff₀ pitch_pos, mul_comm, ← div_le_iff₀ p]
  exact (g.ltO.lt pitch_pos.le).le

variable {V : Type} [AddCommGroup V] [Module E.R V] (C : ACloud E V)

abbrev sampleBlock (X : Type) [AddCommGroup X] [Module E.R X] :=
  Chorus U I (fun _ => X)

abbrev blockCloud (n) := ACloud.pi (fun _ : I n => C)

/-- On the environment, with samples indexed by I, the samples w
are represented by a Zoom element on inverse-pitch ice. -/
def Evaporates (w : ∀ ω, I (U.idx ω) → V) : Prop :=
  ∃ y : sampleBlock U I V, y ∈ U.ice (blockCloud I C) pitch⁻¹ ∧
    ∀ᶠ ω in U.env, ∀ i, U.rep y ω i = w ω i

private theorem evaporates_ball {w} (e : Evaporates U I C w) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᶠ ω in U.env, ∀ i, w ω i ∈ C.ball t := by
  obtain ⟨y, hy, rep⟩ := e
  obtain ⟨_, -, q, yk⟩ := (U.mem_ice _).mp hy
  have h := U.floe_mono _ (below_std q (t := (t : ℝ)) ht) yk
  rw [uf.std_def, U.floe_cls, U.mem_set] at h
  filter_upwards [h, rep] with ω h e
  simp only [Real.toNNReal_coe] at h
  intro i; rw [← e]
  exact h i

variable {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  (size : ∀ᶠ n in uf.f, n+1 ≤ Nat.card (I n))

include size

private lemma evaporate_on
    (D : ℝ≥0 → Set X) (s : ∀ r, E.Stable (D r)) (f : X → V) (ef : E.Equivar f) {x : X}
    (hx : ∀ c, 0 < c → ∃ r, E.cost {m | m • x ∈ D r} ≤ c)
    (h : ∀ r (z : sampleBlock U I X), Rows U (fun _ => D r) z →
      Evaporates U I C (fun ω i => f (U.rep z ω i))) :
    f x = 0 := by
  rw [← Set.mem_singleton_iff, ← C.sep]
  apply C.right
  intro t ht
  apply C.fee_zero_iff.mp
  refine nonpos_iff_eq_zero.mp (le_of_forall_gt_imp_ge_of_dense ?_)
  intro c hc
  obtain ⟨r, hr⟩ := hx c hc
  let Q := f ⁻¹' C.ball t
  have sq : E.Stable Q := by
    intro m x h
    change f _ ∈ C.ball t
    rw [ef]
    exact C.stable t m h
  have vanish : E.h (D r) Q = 0 := by
    apply Airlift.resolve U I (D r) Q (s r) sq size
    intro z hz
    exact evaporates_ball U I C (h r z hz) ht
  rw [← add_zero c]
  refine E.payBind hr fun m hm => ?_
  refine E.payMono ((E.le_h hm Q).trans vanish.le) fun n hn => ?_
  rw [← ef, mul_smul]
  exact hn

/-- Amplify a one-input equation. -/
theorem evaporate
    (A : ACloud E X) (P : Set X) (s : E.Stable P) (f : X → V) (ef : E.Equivar f)
    {x} (hx : x ∈ A.tame) (p : x ∈ P)
    (h : ∀ r (z : sampleBlock U I X),
      Rows U (fun _ => A.ball r) z → Rows U (fun _ => P) z →
      Evaporates U I C (fun ω i => f (U.rep z ω i))) :
    f x = 0 := by
  apply evaporate_on U I C size (fun r => A.ball r ∩ P)
    (fun _ m _ h => ⟨A.stable _ m h.1, s m h.2⟩) f ef
  · intro c hc
    obtain ⟨r, hr⟩ := hx c hc
    exact ⟨r, E.payMono hr fun m hm => ⟨hm, s m p⟩⟩
  intro r z hz
  apply h r z
  · filter_upwards [hz] with ω h i using (h i).1
  · filter_upwards [hz] with ω h i using (h i).2

/-- Amplify a two-input equation. -/
theorem evaporate_pair
    (A : ACloud E X) (B : ACloud E Y) (P : Set (X × Y)) (s : E.Stable P)
    (f : X × Y → V) (ef : E.Equivar f)
    {x y} (hx : x ∈ A.tame) (hy : y ∈ B.tame) (p : (x, y) ∈ P)
    (h : ∀ r (u : sampleBlock U I X) (v : sampleBlock U I Y),
      Rows U (fun _ => A.ball r) u → Rows U (fun _ => B.ball r) v →
      (∀ᶠ ω in U.env, ∀ i, (U.rep u ω i, U.rep v ω i) ∈ P) →
      Evaporates U I C (fun ω i => f (U.rep u ω i, U.rep v ω i))) :
    f (x, y) = 0 := by
  refine evaporate_on U I C size (fun r => A.ball r ×ˢ B.ball r ∩ P)
    ?_ f ef ?_ ?_
  · exact fun _ m _ h => ⟨⟨A.stable _ m h.1.1, B.stable _ m h.1.2⟩, s m h.2⟩
  · intro c hc
    have hc' := ENNReal.half_pos hc.ne'
    obtain ⟨r, hr⟩ := hx _ hc'
    obtain ⟨r', hr'⟩ := hy _ hc'
    refine ⟨max r r', le_trans (E.payBoth hr hr' ?_) (ENNReal.add_halves c).le⟩
    exact fun m h k => ⟨⟨A.mono (le_max_left ..) h, B.mono (le_max_right ..) k⟩, s m p⟩
  intro r z hz
  obtain ⟨u, v, rfl⟩ : ∃ u v, pairRows U u v = z :=
    ⟨_, _, pair_left_rightRows U z⟩
  rw [rows_pair_iff] at hz
  have bu : Rows U (fun _ => A.ball r) u := by
    filter_upwards [hz] with ω h i using (h i).1.1
  have bv : Rows U (fun _ => B.ball r) v := by
    filter_upwards [hz] with ω h i using (h i).1.2
  obtain ⟨y, hy, e⟩ := h r u v bu bv (by filter_upwards [hz] with ω h i using (h i).2)
  refine ⟨y, hy, ?_⟩
  filter_upwards [rep_pairRows U u v, e] with ω q e i
  rw [q, e]

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
