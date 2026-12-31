module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Stamp
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Counter.Roster
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Pair.TriangleLower
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinTest
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.Profile.ZoomBasic

/-!
# Sampling the scalar caps

For small enough positive target masses choose an identity strip z.
By Jordan regularity pack each *dual* cap with inner strips testing
successfully against z. The packs are disjoint across the motif;
collect their test rectangles to exhibit a large sample rectangle
in the pool (see Stamp).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} {S : Space} {A : Slots G J S}
  {M : Motif G (Cut S)} {η : ℝ}

private lemma collect (Q : Chart G J) (i : J) (p : Pack) (h : A.Pair p.chart Q)
    (s : Strip G) (b : M.ι → StripPack G)
    (d : Pairwise fun l m => Disjoint (b l).profile (b m).profile)
    (test : ∀ l j, Test (M.lane l).cap.toProfile.dual s ((b l).strip j)) :
    sample A Q i s.profile p (∑ l, (b l).profile) ≤ pool M A Q i s.profile p := by
  let U := pool M A Q i s.profile p
  have r := h.rect_join_left (r := (· ≤ U)) le_sup_left sup_le (.single i s.profile)
  refine roster_collect i (fun X => A.rect p.chart Q X (.single i s.profile) ≤ U)
    r.zero r.sup d ?_
  intro l
  refine le_trans ?_ ((Finset.le_sup (Finset.mem_univ l)).trans le_sup_right)
  apply le_inf _ (stamp_le h.mds Q i s.profile (h.mds.has_slot _ _))
  have h' : A.Pair Q p.chart := ⟨h.mds, h.mobile, h.sep.symm⟩
  have t := h'.test_rect s (b l) (test l) (Set.mem_univ i)
  rw [Slots.rect_comm, ← Slots.tri, Slots.tri_dual] at t
  exact t

variable [T2Space G] [SecondCountableTopology G]

private lemma samples_thin (A : Slots G J S) (h : M.Fits) (hη : 0 < η) :
    ∀ᶠ s in thin (1 : TimeGroup G), Samples M A s.profile η := by
  let g (l) := (M.lane l).cap.toProfile.dual
  let ε := η / (Fintype.card M.ι + 1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  have ht (l) := exists_pack_test (f := g l)
    (by unfold g; rw [← Age.toProfile_check]; exact Age.jordan_toProfile _) 1 he
  simp only [inv_one, Profile.right_one] at ht
  choose b le mass test using ht
  filter_upwards [eventually_all.mpr test] with s hs
  have d : Pairwise fun l m => Disjoint (b l).profile (b m).profile := by
    intro l m e
    apply Disjoint.mono (le l) (le m)
    have z : (M.lane l).cap.toProfile ⊓ (M.lane m).cap.toProfile = 0 :=
      disjoint_iff.mp (caps_split h e)
    unfold g
    rw [disjoint_iff, ← Profile.dual_inf, z]
    simp
    rfl
  refine ⟨_, ?_, fun Q i p pair => collect Q i p pair s b d hs⟩
  have r (l) : (M.lane l).cap.V - ε ≤ (b l).profile.mass := by
    rw [← Age.moment_toProfile (h.lanes l).compact (h.lanes l).nonneg, ← Profile.mass_dual]
    exact (mass l).le
  rw [Motif.cap, map_sum, Profile.mass_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun l _ => r l)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [show ε * (Fintype.card M.ι + 1 : ℝ) = η from div_mul_cancel₀ _ (by positivity)]

lemma sample_crops (A : Slots G J S) (h : M.Fits) (hη : 0 < η) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ z : Profile G, z.mass = c ∧ Samples M A z η := by
  by_contra hn
  have f := frequently_cell_mass_thin (G := G) (z := 1)
    (P := fun _ => True) (by exact (Eventually.of_forall fun _ => True.intro).frequently)
    (not_eventually.mp hn)
  obtain ⟨s, ⟨-, hs⟩, hr⟩ := (f.and_eventually (samples_thin A h hη)).exists
  exact hs ⟨_, rfl, hr⟩

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
