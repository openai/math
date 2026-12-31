module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.Twin
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.Joint
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Triangle guard at high leaf widths

Assemble pieces; total central mark cost is fixed (large enough for
joint detection), giving arbitrarily small bounds for the image length
of increase by the guard. Add unary marks on spectators as needed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace TriProof

open scoped ENNReal
variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

variable {E : Point} {F : Fabric E.R (Twist P S)} {t : Bed P S ℝ} {a : Roads S}
  {κ : Finset ℕ → ℝ} {l : Route P S} {I : Finset ℕ} {d e g : Twist P S}
  {i j k : ℕ} {x y : S}

open Filter
open scoped Topology

/-- Auxiliary guards in disjoint pieces with arbitrary total central
mass and arbitrary precision per piece. -/
def Pieces (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ) (i j k : ℕ)
    (x y : S) (g : Twist P S) : Prop :=
  ∀ ⦃ε m : ℝ⦄, 0 < ε → 0 ≤ m →
    ∃ (n : ℕ) (p : Fin n → P), (∑ s, t.pole (p s)) = m ∧
      Pairwise (fun s u => p s ⊓ p u = 0) ∧ ∀ s, ∃ q r, Piece F t i j k x y g ε (p s) q r

namespace Crew

variable (C : Crew F t a κ) (H : Fork P a i j k x y) (pieces : Pieces F t i j k x y g)
  (h : d ≤ e) (le : d + g ≤ e) (wx : t.mass x ≤ t.w e j) (wy : t.mass y ≤ t.w e k)
include C H pieces le wx wy

lemma full (hl : Paid a l I) (hi : i ∉ I) (hj : j ∉ I) (hk : k ∉ I)
    (he : e.axes ⊆ insert j (insert k (insert i I))) :
    (F.up (arms i j k x y l).cuts h).H 0 = 0 := by
  have legal := H.legal hl hj hk
  have fresh : i ∉ (arms i j k x y l).pay := by
    simp [arms,hl.pay,H.x_ok.1.symm,H.y_ok.1.symm,hi]
  obtain ⟨b,detect⟩ := joint C.loom C.bounds legal fresh e
  let coeff (ε : ℝ) := κ (insert j (insert k (insert i I))) * l.fee t *
    (t.mass x * t.mass y - max (t.mass x - ε) 0 * max (t.mass y - ε) 0)
  have hx : 0 ≤ t.mass x := by simpa using C.loom.ok.mass_mono H.x_ok.2.1
  have hy : 0 ≤ t.mass y := by simpa using C.loom.ok.mass_mono H.y_ok.2.1
  have cont : Continuous (fun ε => coeff ε * max b 0) := by unfold coeff; fun_prop
  have limit : Tendsto (fun ε => coeff ε * max b 0) (𝓝[>] 0) (𝓝 0) := by
    have hz : coeff 0 * max b 0 = 0 := by simp [coeff,max_eq_left hx,max_eq_left hy]
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [hz] using cont.tendsto 0
  refine zero_of_signal (C.fin legal e) (C.ston legal e) (ge_of_tendsto limit ?_)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  obtain ⟨n,p,mass,dis,each⟩ := pieces hε (le_max_right b 0)
  choose q r piece using each
  have jt := detect p (fun s => (piece s).p0) dis (by rw [mass]; exact le_max_left ..)
  refine (signal_le_parts h _ jt ?_).trans ?_
  · intro s
    rw [arms_tag]
    refine C.fin (H.legal (hl.tag hi (piece s).p0) ?_ ?_) _
    · simp [hj,H.x_ok.1]
    · simp [hk,H.y_ok.1]
  · rw [← mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ =>
      C.piece H hl hi hj hk h he wx wy le hε.le (piece s)

lemma high (hl : Paid a l I) (hi : i ∉ I) (hj : j ∉ I) (hk : k ∉ I) :
    (F.up (arms i j k x y l).cuts h).H 0 = 0 := by
  induction u : (e.axes \ insert j (insert k (insert i I))).card using Nat.strong_induction_on
    generalizing I l with
  | h n ih =>
    by_cases he : e.axes ⊆ insert j (insert k (insert i I))
    · exact C.full H pieces h le wx wy hl hi hj hk he
    obtain ⟨m,m1,m2⟩ := Finset.not_subset.mp he
    obtain ⟨mj,mk,mi,hm⟩ : m ≠ j ∧ m ≠ k ∧ m ≠ i ∧ m ∉ I := by simpa using m2
    have fresh : m ∉ (arms i j k x y l).pay := by simp [arms,mj,mk,hl.pay,hm]
    obtain ⟨b,inj⟩ := C.loom.cut_far C.bounds (H.legal hl hj hk) fresh e
    obtain ⟨p,hp,-,mass⟩ := C.loom.ok.fresh 0 _ le_rfl (le_max_right b 0)
    have lt : (e.axes \ insert j (insert k (insert i (insert m I)))).card < n := by
      rw [Finset.insert_comm i m, Finset.insert_comm k m, Finset.insert_comm j m,
        ← u, Finset.sdiff_insert]
      exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨m1,m2⟩)
    have zero := ih _ lt (hl.tag hm hp) (by simp [mi.symm,hi]) (by simp [mj.symm,hj])
        (by simp [mk.symm,hk]) rfl
    rw [← arms_tag] at zero
    refine LinearMap.ext (fun x => inj hp (by rw [mass]; exact le_max_left ..) ?_)
    rw [cut_comp, zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Crew

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
