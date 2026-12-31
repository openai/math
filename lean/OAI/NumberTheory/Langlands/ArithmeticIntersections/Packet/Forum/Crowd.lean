module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.WallPay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum.WallBack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Seed upper bound for a crowd of votes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

namespace Forum

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

/-- The band sample can finance stock D. -/
structure Crowd (T : Forum G ι S) (p q : Pack) (z : TimeGroup G) (l : Filter α)
    (m : α → ℝ) (D : α → Cut S) where
  cover : Prop
  book : T.Book cover q
  t : α → Strip G
  thinward : Tendsto t l (thin z)
  tax : α → ℝ
  slack : α → ℝ
  small : Tendsto slack l (𝓝 0)
  finance : ∀ᶠ i in l, (t i).mass = m i ∧ 0 ≤ tax i ∧ 0 ≤ slack i ∧
    (¬cover → book.err (t i) * m i ≤ tax i * slack i) ∧
    ∃ u : Set (Vote G ι), (∀ v ∈ u, Test (t i).profile v.s v.t) ∧
      T.slots.Sparse p.chart q.chart (tax i) u ∧ D i ≤ T.slots.draw p.chart q.chart u

namespace Crowd

open Langlands

variable [Nonempty ι] [NoMaxOrder ι] [NoMinOrder ι] [SecondCountableTopology G] [T2Space G]
variable {T : Forum G ι S} {p q : Pack} {D : α → Cut S} (c : T.Crowd p q z l m D)
variable (b : Band l z f m) (w : p.wire ≠ q.wire) (weak : T.Weak)
variable {F : Cut S} {g : MP G ι}

include c w weak

private theorem wall' (x : T.Wall p q z F g) {r} (hr : 0 ≤ r) (e : r < g.mass ∨ r = 0) :
    b.isScale.Le (fun i => (D i).gap F) (fun i => (p.size + scale z * q.size - r) * m i) := by
  let ε i := c.book.err (c.t i)
  let v i := (c.t i).profile.moment / (c.t i).mass
  let K i := (p.size + v i * q.size + (1 + p.size) * ε i) * (1 + 2 * c.slack i) -
    r * (1 - 3 * ε i)
  have hε : Tendsto ε l (𝓝 0) := (c.book.tendsto_err z).comp c.thinward
  have hv : Tendsto v l (𝓝 (scale z)) := (Strip.tendsto_moment_div_mass z).comp c.thinward
  have hK : Tendsto K l (𝓝 (p.size + scale z * q.size - r)) := by
    simpa only [mul_zero, add_zero, sub_zero, mul_one] using
      ((((hv.mul_const q.size).const_add p.size).add (hε.const_mul (1 + p.size))).mul
        ((c.small.const_mul 2).const_add 1)).sub (((hε.const_mul 3).const_sub 1).const_mul r)
  refine ((b.isScale.of_eventually ?_).trans (b.isScale.of_tendsto hK).le)
  filter_upwards [c.finance, c.thinward.eventually (x.estimate w weak c.book hr e),
    c.small (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i fin est sl
  obtain ⟨eq, tax, slack, miss, u, test, sp, le⟩ := fin
  rw [← eq] at miss ⊢
  have k := est _ _ tax slack sl miss u test sp
  have vm : (c.t i).profile.moment = v i * (c.t i).mass :=
    (div_mul_cancel₀ _ (c.t i).mass_pos.ne').symm
  rw [Wall.cap, vm] at k
  refine (Cut.gap_mono_left le F).trans ?_
  unfold K ε
  linear_combination k

theorem wall (x : T.Wall p q z F g) :
    b.isScale.Le (fun i => (D i).gap F) (fun i => (p.size + scale z * q.size - g.mass) * m i) := by
  have id : Tendsto (fun r => r) (𝓝[<] g.mass) (𝓝 g.mass) := tendsto_id.mono_right nhdsWithin_le_nhds
  rcases (MP.mass_nonneg g).eq_or_lt with e | e
  · rw [← e]
    exact c.wall' b w weak x le_rfl (Or.inr rfl)
  apply b.isScale.le_of_close_right (id.const_sub _)
  filter_upwards [self_mem_nhdsWithin, id (le_mem_nhds e)] with r hr pos
  exact c.wall' b w weak x pos (Or.inl hr)

theorem upper {X Y X' Y' : MP G ι}
    (x : X.Jordan) (y : Y.Jordan) (u : X.mass < p.size) (v : Y.mass < q.size)
    (x' : X'.Jordan) (y' : Y'.Jordan) (u' : X'.mass < p.size) (v' : Y'.mass < q.size) :
    b.isScale.Le
      (fun i => (D i).gap
        (T.slots.lost p.chart q.chart (D i) X Y ⊓ T.slots.lost p.chart q.chart (D i) X' Y'))
      (fun i => (p.size + scale z * q.size - (Seam.combine z X Y ⊓ Seam.combine z X' Y').mass)
        * m i) := by
  refine ((b.isScale.of_eventually ?_).trans (c.wall b w weak
    ((T.wall_back w z x y u v).inf (T.wall_back w z x' y' u' v'))))
  refine .of_forall fun i => ?_
  change (D i).gap ((D i ⊓ T.back p q X Y) ⊓ (D i ⊓ T.back p q X' Y')) ≤ _
  rw [inf_inf_inf_comm, inf_idem, Cut.gap, ← inf_assoc, inf_idem]
  exact le_rfl

/-- Lower alone suffices. -/
theorem seed
    (lower : ∀ {X Y : α → MP G ι} {X₀ Y₀},
      Knee l z m p.size q.size X Y X₀ Y₀ →
      b.isScale.Le (fun i => Seam.target z p.size q.size X₀ Y₀ * m i)
        (fun i => (D i).gap (T.slots.lost p.chart q.chart (D i) (X i) (Y i)))) :
    Seam.Seed b p.size q.size D (fun i => T.slots.lost p.chart q.chart (D i)) where
  pos_left := p.size_pos
  pos_right := q.size_pos
  inside _ _ _ := inf_le_left
  mono i {X Y X' Y'} x y := by
    apply inf_le_inf le_rfl
    change T.back p q X Y ≤ T.back p q X' Y'
    rw [T.back_eq, T.back_eq]
    exact sup_le_sup
      (Cut.tensor_mono ((T.slotMDS.atPack_interp p).mono x) le_rfl)
      (Cut.tensor_mono le_rfl ((T.slotMDS.atPack_interp q).mono y))
  lower := lower
  upper := c.upper b w weak

end Crowd
end Forum
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
