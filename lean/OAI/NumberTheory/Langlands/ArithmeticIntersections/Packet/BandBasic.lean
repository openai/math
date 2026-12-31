module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ThinLimits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric

/-!
# Band and knee API
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {α ι : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
variable {β : Type} {l' : Filter β} {σ : β → α}

namespace Band

variable (b : Band l z f m)
include b

theorem pos : ∀ᶠ a in l, 0 < m a := by
  obtain ⟨s, -, h⟩ := b.outer
  filter_upwards [h] with a ha
  rw [← ha.2]
  exact (s a).mass_pos

theorem tendsto : Tendsto m l (𝓝 0) := by
  obtain ⟨s, hs, h⟩ := b.outer
  exact ((Strip.tendsto_mass_thin z).comp hs).congr' (h.mono fun _ ha => ha.2)

theorem moment : Tendsto (fun a => (f a).moment / m a) l (𝓝 (scale z)) := by
  obtain ⟨s, hs, h⟩ := b.outer
  have hm : Tendsto (fun a => (f a).mass / (s a).mass) l (𝓝 1) := by
    apply b.mass.congr'
    filter_upwards [h] with a ha using by rw [ha.2]
  apply (tendsto_moment_div_mass hs (h.mono fun _ ha => ha.1) hm).congr'
  filter_upwards [h] with a ha using by rw [ha.2]

theorem comp (h : Tendsto σ l' l) : Band l' z (f ∘ σ) (m ∘ σ) where
  jordan := h.eventually b.jordan
  outer := by
    obtain ⟨s, hs, h'⟩ := b.outer
    exact ⟨_, hs.comp h, h.eventually h'⟩
  mass := b.mass.comp h

theorem scale_mul : Tendsto (fun a => scale z * m a) l (𝓝 0) := by
  simpa using b.tendsto.const_mul (scale z)

omit b in
theorem thin (z : TimeGroup G) : Band (thin z) z Strip.profile Strip.mass where
  jordan := .of_forall fun s => s.jordan_profile
  outer := ⟨_, tendsto_id, .of_forall fun _ => ⟨le_rfl, rfl⟩⟩
  mass := tendsto_const_nhds.congr fun s => (div_self s.mass_pos.ne').symm

end Band

namespace Knee

open Langlands

variable {d e : ℝ} {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}

theorem comp (k : Knee l z m d e X Y X₀ Y₀) (h : Tendsto σ l' l) :
    Knee l' z (m ∘ σ) d e (X ∘ σ) (Y ∘ σ) X₀ Y₀ where
  tendsto_left := k.tendsto_left.comp h
  tendsto_right := k.tendsto_right.comp h
  left := h.eventually k.left
  right := h.eventually k.right

variable (k : Knee l z m d e X Y X₀ Y₀) (b : Band l z f m)
include k

theorem left_mass : Tendsto (fun a => (X a).mass) l (𝓝 X₀.mass) :=
  (MP.continuous_mass.tendsto _).comp k.tendsto_left

theorem right_mass : Tendsto (fun a => (Y a).mass) l (𝓝 Y₀.mass) :=
  (MP.continuous_mass.tendsto _).comp k.tendsto_right

include b

theorem left_le [l.NeBot] : X₀.mass ≤ d :=
  sub_nonneg.mp <| le_of_tendsto_of_tendsto b.scale_mul
    (tendsto_const_nhds.sub k.left_mass) k.left

theorem right_le [l.NeBot] : Y₀.mass ≤ e :=
  sub_nonneg.mp <| le_of_tendsto_of_tendsto b.tendsto
    (tendsto_const_nhds.sub k.right_mass) k.right

theorem ev_left_lt : ∀ᶠ a in l, (X a).mass < d := by
  filter_upwards [b.pos, k.left] with a h ha
  exact sub_pos.mp ((mul_pos (scale_pos _) h).trans_le ha)

theorem ev_right_lt : ∀ᶠ a in l, (Y a).mass < e := by
  filter_upwards [b.pos, k.right] with a h ha
  exact sub_pos.mp (h.trans_le ha)

omit k

theorem const (hx : X₀.mass < d) (hy : Y₀.mass < e) :
    Knee l z m d e (fun _ => X₀) (fun _ => Y₀) X₀ Y₀ where
  tendsto_left := tendsto_const_nhds
  tendsto_right := tendsto_const_nhds
  left := b.scale_mul.eventually (ge_mem_nhds (sub_pos.mpr hx))
  right := b.tendsto.eventually (ge_mem_nhds (sub_pos.mpr hy))

theorem zero (hd : 0 < d) (he : 0 < e) :
    Knee l z m d e (fun _ => (0 : MP G ι)) (fun _ => 0) 0 0 :=
  const b (by simpa) (by simpa)

omit b
include k

theorem inf {X' Y' X₁ Y₁} (k' : Knee l z m d e X' Y' X₁ Y₁) :
    Knee l z m d e (fun a => X a ⊓ X' a) (fun a => Y a ⊓ Y' a)
      (X₀ ⊓ X₁) (Y₀ ⊓ Y₁) where
  tendsto_left := k.tendsto_left.inf_nhds k'.tendsto_left
  tendsto_right := k.tendsto_right.inf_nhds k'.tendsto_right
  left := k.left.mono fun _ h => h.trans (sub_le_sub_left (MP.mass_le_mass inf_le_left) _)
  right := k.right.mono fun _ h => h.trans (sub_le_sub_left (MP.mass_le_mass inf_le_left) _)

omit k

theorem add_left {U V : MP G ι}
    (k : Knee l z m (d - U.mass) (e - V.mass) X Y X₀ Y₀) :
    Knee l z m d e (fun a => U + X a) (fun a => V + Y a) (U + X₀) (V + Y₀) where
  tendsto_left := tendsto_const_nhds.add k.tendsto_left
  tendsto_right := tendsto_const_nhds.add k.tendsto_right
  left := by simpa [← sub_sub] using k.left
  right := by simpa [← sub_sub] using k.right

end Knee

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
