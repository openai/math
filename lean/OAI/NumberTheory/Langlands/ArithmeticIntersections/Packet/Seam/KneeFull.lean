module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeSeed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeAligned
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# All knees after comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {α ι : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

namespace Seam

open Langlands

variable {d e : ℝ} {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}
variable {X' Y' : α → MP G ι} {X₁ Y₁ : MP G ι}
variable {S : RankPP Mat} {b : Band l z f m}
  {D : α → Cut S} {K : α → MP G ι → MP G ι → Cut S}

private theorem clamp (k : Knee l z m d e X Y X₀ Y₀) :
    Knee l z m d e (fun a => X a ⊓ X₀) (fun a => Y a ⊓ Y₀) X₀ Y₀ where
  tendsto_left := by simpa using k.tendsto_left.inf_nhds (tendsto_const_nhds (x := X₀))
  tendsto_right := by simpa using k.tendsto_right.inf_nhds (tendsto_const_nhds (x := Y₀))
  left := k.left.mono fun _ h => h.trans (sub_le_sub_left (MP.mass_le_mass inf_le_left) _)
  right := k.right.mono fun _ h => h.trans (sub_le_sub_left (MP.mass_le_mass inf_le_left) _)

/-- Uniform remainder gap for knees with fixed finite support. -/
def EventuallyUniform (l : Filter α) (D : α → Cut S) (K : α → MP G ι → MP G ι → Cut S) :
    Prop :=
  ∀ t : Finset ι, ∀ᶠ a in l, ∀ {X Y X' Y' : MP G ι},
    X.support ⊆ t → Y.support ⊆ t → X'.support ⊆ t → Y'.support ⊆ t →
    X.mass = X'.mass → Y.mass = Y'.mass →
    (D a).gap (K a X Y) = (D a).gap (K a X' Y')

namespace Seed

variable [l.NeBot] (s : Seed b d e D K)
  (u : EventuallyUniform l D K)
  {U : MP G ι} (ju : U.Jordan) (mu : U.mass = 1)

include s u ju mu

theorem full_loss (k : Knee l z m d e X Y X₀ Y₀) :
    b.isScale.Match
      (fun a => (D a).gap (K a (X a) (Y a)))
      (fun a => target z d e X₀ Y₀ * m a) := by
  classical
  obtain ⟨X', Y', X₁, Y₁, k', hx, hy, hx₀, hy₀, xs, ys⟩ := exists_model ju mu (clamp k)
  refine ⟨?_, s.lower k⟩
  apply (s.law.loss k').le.transfer
  filter_upwards [u (U.support ∪ (X₀.support ∪ Y₀.support))] with a ha
  rw [← ha ?_ ?_ ((xs a).trans Finset.subset_union_left)
    ((ys a).trans Finset.subset_union_left) (hx a) (hy a), target, target, hx₀, hy₀]
  · exact sub_le_sub_right (Cut.gap_mono le_rfl (s.mono _ inf_le_left inf_le_left)) _
  · exact (Finsupp.support_mono inf_le_right).trans
      (Finset.subset_union_left.trans Finset.subset_union_right)
  · exact (Finsupp.support_mono inf_le_right).trans
      (Finset.subset_union_right.trans Finset.subset_union_right)

private theorem separate (k : Knee l z m d e X Y X₀ Y₀)
    (k' : Knee l z m d e X' Y' X₁ Y₁) :
    b.isScale.Le
      (fun a => (K a (X a) (Y a)).gap (K a (X' a) (Y' a)))
      (fun a => ((X₀ - X₁).mass + scale z * (Y₀ - Y₁).mass) * m a) := by
  apply ((s.full_loss u ju mu (k.inf k')).le.add (s.full_loss u ju mu k).ge).transfer
  refine .of_forall fun a => ?_
  rw [Cut.gap_of_ge (s.inside ..), Cut.gap_of_ge (s.inside ..), MP.mass_sub, MP.mass_sub]
  unfold target
  have h : (K a (X a) (Y a)).gap (K a (X' a) (Y' a)) ≤
      (K a (X a) (Y a)).rk - (K a (X a ⊓ X' a) (Y a ⊓ Y' a)).rk := by
    rw [← Cut.gap_of_ge (s.mono _ inf_le_left inf_le_left)]
    exact Cut.gap_mono le_rfl (s.mono _ inf_le_right inf_le_right)
  linear_combination h

omit s u ju mu [l.NeBot] in
private theorem tri {A B C : α → Cut S} {r t : ℝ}
    (h : b.isScale.Le (fun a => (A a).gap (B a)) (fun a => r * m a))
    (h' : b.isScale.Le (fun a => (B a).gap (C a)) (fun a => t * m a)) :
    b.isScale.Le (fun a => (A a).gap (C a)) (fun a => (r+t) * m a) := by
  simp only [add_mul]
  exact (b.isScale.of_eventually (.of_forall fun _ => Cut.gap_triangle ..)).trans (h.add h')

variable [SecondCountableTopology G]

omit s u ju mu [l.NeBot] in
private theorem approx (hd : 0 < d) (hx : X₀.mass ≤ d) :
    ∃ F : ℕ → MP G ι, Tendsto F atTop (𝓝 X₀) ∧ ∀ᶠ n in atTop, (F n).Jordan ∧ (F n).mass < d := by
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨c, hc⟩ := exists_seq_tendsto (𝓝[<] (1 : ℝ≥0))
  obtain ⟨g, gj, -, gm, -, gt⟩ := MP.exists_smoothing G ι
  refine ⟨fun n => c n • g n X₀, ?_, ?_⟩
  · simpa using (hc.mono_right nhdsWithin_le_nhds).smul (gt X₀)
  · filter_upwards [hc.eventually self_mem_nhdsWithin] with n hn
    exact ⟨(gj n X₀).smul _, smul_lt hd (by rw [gm]; exact hx) hn⟩

theorem full_gap (k : Knee l z m d e X Y X₀ Y₀)
    (k' : Knee l z m d e X' Y' X₁ Y₁) :
    b.isScale.Le
      (fun a => (K a (X a) (Y a)).gap (K a (X' a) (Y' a)))
      (fun a => (combine z X₀ Y₀ - combine z X₁ Y₁).mass * m a) := by
  obtain ⟨A, ha, ha'⟩ := approx s.pos_left (k.left_le b)
  obtain ⟨B, hb, hb'⟩ := approx s.pos_right (k.right_le b)
  obtain ⟨C, hc, hc'⟩ := approx s.pos_left (k'.left_le b)
  obtain ⟨E, he, he'⟩ := approx s.pos_right (k'.right_le b)
  have lim : Tendsto (fun n =>
      ((X₀ - A n).mass + scale z * (Y₀ - B n).mass) +
      (combine z (A n) (B n) - combine z (C n) (E n)).mass +
      ((C n - X₁).mass + scale z * (E n - Y₁).mass)) atTop
      (𝓝 (combine z X₀ Y₀ - combine z X₁ Y₁).mass) := by
    have mass {F F₀} (t : Tendsto F atTop (𝓝 (F₀ : MP G ι))) :
        Tendsto (fun n : ℕ => (F n).mass) atTop (𝓝 F₀.mass) :=
      (MP.continuous_mass.tendsto _).comp t
    simpa using (((mass (ha.const_sub X₀)).add
      ((mass (hb.const_sub Y₀)).const_mul (scale z))).add
      (mass ((tendsto_combine ha hb z).sub (tendsto_combine hc he z)))).add
      ((mass (hc.sub_const X₁)).add ((mass (he.sub_const Y₁)).const_mul (scale z)))
  refine b.isScale.le_of_close_right lim ?_
  filter_upwards [ha', hb', hc', he'] with n an bn cn en
  have ab := Bend.const (p := True) b an.2 bn.2 (fun _ => an.1) (fun _ => bn.1)
  have ce := Bend.const (p := True) b cn.2 en.2 (fun _ => cn.1) (fun _ => en.1)
  exact tri (b := b) (tri (b := b) (s.separate u ju mu k ab.toKnee) (s.law.gap ab ce))
    (s.separate u ju mu ce.toKnee k')

theorem full_of_eventually : Law b d e D K False where
  loss k := s.full_loss u ju mu k.toKnee
  gap {_ _ _ _} k {_ _ _ _} k' := s.full_gap u ju mu k.toKnee k'.toKnee

omit u ju mu in
theorem full (w : Uniform D K) {V : MP G ι} (jv : V.Jordan) (mv : V.mass = 1) :
    Law b d e D K False :=
  s.full_of_eventually (fun _ => .of_forall fun a _ _ _ _ _ _ _ _ => w a) jv mv

end Seed

end Seam

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
