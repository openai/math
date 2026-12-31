module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Angles
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sounds
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Valid.Hinge
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Slice

/-!
# Infinity crop laws

Arch only; single-coordinate lanes. Restricting the definition to
compatible lanes makes it independent of choice of page. The cuts
cohere with each other, and on blind lanes detect the lane.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk

open Studio Filter
open Finsupp (single)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open scoped Classical
local notation "∞ₚ" => Place.infinite (K := ℚ) default

variable {D : Cadre K} {dye : D.Pigment} {B : Braid D dye} {T : TanShift D.E}

section

variable (he : B.Endorsed T)
  {i : ℕ} {a a' p p' : Pole K}
  {v v' d d' w w' : ℕ →₀ Pole K}
include he

private lemma id_cut (s : BoxSplit D.b i a p v d w) (x) :
    B.cut T v d w (B.rise T d v x) = x :=
  (he.cut_iff s _ _).mpr (by rw [sub_self]; exact Submodule.zero_mem _)

-- When a bigger-box test discards at least the same wing,
-- prompt reduction to a smaller-box test.
private lemma via_cut
    (s : BoxSplit D.b i a p v d w)
    (s' : BoxSplit D.b i a' p' v' d' w')
    (le : v ≤ v') (lt : w ≤ w')
    {x y} (e : B.cut T v d w x = y) :
    B.cut T v' d' w' (B.rise T v v' x) = B.cut T v' d' w' (B.rise T d v' y) := by
  obtain ⟨z, f⟩ := (he.cut_iff s _ _).mp e
  rw [← sub_eq_zero, ← map_sub]
  refine (he.cut_iff s' _ _).mpr ⟨B.rise T w w' z, ?_⟩
  rw [map_zero, sub_zero, ← he.rise_trans s.high s.le le, ← map_sub, ← f,
    he.rise_trans s.symm.high s.symm.le le, he.rise_trans s.symm.high lt s'.symm.le]

end

namespace Valid

variable {d d' : Desk K} {x : ℕ} {z : d.Ray B T x}
  (h : d.Valid) (g : ∞ₚ ∈ d.S) (e : D.b = d.b) (he : B.Endorsed T)
  {t u : ℝ} {i k : ℕ}

include h g e he

private lemma via_crop (ht : 0 ≤ t)
    {a p v b w} (s : BoxSplit D.b x a p v b w)
    (le : d.dome x k t ≤ v)
    (wle : d.dome x k t - single x (glow K t) ≤ w)
    (z : B.Plot T (d.page x k)) :
    B.cut T v b w (B.rise T _ v z)
      = B.cut T v b w (B.rise T _ v (d.cropAt B T x t k z)) := by
  rw [← he.rise_trans (h.page_high e x k) (d.page_le_dome x k ht) le]
  exact via_cut he (h.crop_split g e x k ht) s le wle rfl

private lemma via_crop_le (c : d.Clips B T x z)
    (ht : 0 ≤ t) (hi : t ≤ days i) (ik : i ≤ k) :
    d.cropAt B T x t k (z k) = d.cropAt B T x t i (z i) := by
  have a := h.slice_split e x (d.nice_run i) (d.run_mono ik)
  have b := h.crop_split g e x k ht
  have l := d.page_le_dome x k ht
  have l' := d.dome_mono x ik (le_refl t)
  have r : glow K t ≤ d.run i :=
    (glow_le_banner K _ g ht).trans (banner_mono _ hi)
  exact (via_cut he a b l (sub_le_sub l (Finsupp.single_le_single.mpr r))
    (c ik)).trans <|
    (h.via_crop g e he ht b l' (sub_le_sub_right l' _) (z i)).trans (id_cut he b _)

omit h g e he in
private lemma ceil_good (t : ℝ) : t ≤ days ⌈t⌉₊ := by
  have ge (k : ℕ) : k ≤ dy k := (Nat.lt_two_pow_self).le
  have one (k : ℕ) : (1 : ℝ) ≤ dy k := by
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ 2) : 1 ≤ dy k)
  exact (Nat.le_ceil t).trans ((Nat.cast_le.mpr (ge _)).trans
    (le_self_pow₀ (one _) (by decide)))

lemma crop_at (c : d.Clips B T x z) (ht : 0 ≤ t) (hk : t ≤ days k) :
    d.crop B T x t z = d.cropAt B T x t k (z k) := by
  rw [crop_def]
  rcases le_total k ⌈t⌉₊ with le | le
  · exact h.via_crop_le g e he c ht hk le
  · exact (h.via_crop_le g e he c ht (ceil_good t) le).symm

theorem crop_eq (c : d.Clips B T x z) (ht : 0 ≤ t) (hk : t ≤ days k) :
    d.crop B T x t z =
      B.cut T (d.dome x k t) (d.sun x t) (d.dome x k t - single x (glow K t))
        (B.rise T (d.page x k) (d.dome x k t) (z k)) := by
  rw [h.crop_at g e he c ht hk, cropAt, LinearMap.comp_apply]

theorem crop_cut (c : d.Clips B T x z) (ht : 0 ≤ t) (tu : t ≤ u) :
    B.cut T (d.sun x u) (d.sun x t) (d.sun x u - single x (glow K t))
      (d.crop B T x u z) = d.crop B T x t z := by
  have hu := ht.trans tu
  let k := ⌈u⌉₊
  have ku : u ≤ days k := ceil_good u
  rw [h.crop_at g e he c hu ku, h.crop_at g e he c ht (tu.trans ku)]
  have a := h.glow_split e x ht tu
  have b := h.dome_glow_split g e x k ht tu
  -- Compare after transport into one big test.
  have l := d.sun_le_dome x k u
  have m := d.dome_mono x (le_refl k) tu
  have a₁ := h.via_crop g e he ht b m (sub_le_sub_right m _) (z k)
  have a₂ := h.via_crop g e he hu b le_rfl
    (sub_le_sub_left (Finsupp.single_le_single.mpr (glow_mono K tu)) _) (z k)
  have a₃ := via_cut he a b l (sub_le_sub_right l _) (x := d.cropAt B T x u k (z k)) rfl
  rw [id_cut he b] at a₁ a₃
  exact a₃.symm.trans (a₂.symm.trans a₁)

theorem crop_tame (ht : 0 ≤ t) (hz : ∀ k, z k ∈ (B.cloud T _).tame) :
    d.crop B T x t z ∈ (B.cloud T _).tame := by
  rw [crop_def, cropAt, LinearMap.comp_apply]
  exact he.cut_tame (h.crop_split g e x _ ht) (he.rise_tame (h.page_high e x _)
    (d.page_le_dome x _ ht) (hz _))

theorem crop_rise (ht : 0 ≤ t) (s : d.Shared x d') (z : d.Ray B T x) :
    d'.crop B T x t (fun k => B.rise T _ _ (z k)) =
      B.rise T _ _ (d.crop B T x t z) := by
  let k := ⌈t⌉₊
  rw [crop_def, crop_def, cropAt, LinearMap.comp_apply]
  rw [he.rise_trans (h.page_high e x k) (s.page k) (d'.page_le_dome x k ht)]
  have b := (s.valid h).crop_split (s.pins ▸ g) (e.trans s.basis) x k ht
  have l := s.dome_le k t
  refine (h.via_crop g e he ht b l (sub_le_sub_right l _) (z k)).trans ?_
  rw [← he.rise_trans (h.gleam_high e x ht) (s.sun_gleam_le t) b.le]
  exact id_cut he b _

/-! ### Detection -/

omit g in
lemma blind_window (c : d.Clips B T x z) (b : d.Blind B T x z) (k : ℕ) :
    d.slicer (B.cut T) x (banner (window d.S) (days k)) (d.run k) (z k) = 0 := by
  let w : Pole K := banner (window d.S) (days k)
  have hd : 0 ≤ days k := by unfold days; positivity
  have lw : w ≤ d.run k := window_le _ hd
  have nw : d.Nice w := ⟨banner_nonneg _ hd, _, lw⟩
  let t := days k + d.width x
  have lt : w ≤ d.flush x t := h.window_le_flush x _
  have ht : d.width x ≤ t := le_add_of_nonneg_left hd
  obtain ⟨j, lj, kj⟩ := ((h.nice_flush ht).le_run.and (eventually_ge_atTop k)).exists
  have a := h.slicer_trans e he x nw (d.nice_run k) lw (d.run_mono kj) (z j)
  have a' := h.slicer_trans e he x nw (h.nice_flush ht) lt lj (z j)
  rw [b ht lj, map_zero] at a'
  have p : d.slicer (B.cut T) x (d.run k) (d.run j) (z j) = z k := c kj
  rw [p] at a
  exact a.trans a'.symm

lemma blind_day (c : d.Clips B T x z) (b : d.Blind B T x z)
    (k : ℕ) (hz : d.crop B T x (days k) z = 0) :
    z k = 0 := by
  let w : Pole K := banner (window d.S) (days k)
  have hd : 0 ≤ days k := by unfold days; positivity
  have lw : w ≤ d.run k := window_le _ hd
  have nw : d.Nice w := ⟨banner_nonneg _ hd, _, lw⟩
  have s := h.slice_split e x nw lw
  have a := (he.cut_iff s (z k) 0).mp (h.blind_window e he c b k)
  erw [map_zero, sub_zero] at a
  obtain ⟨y, py⟩ := a
  have r : B.rise T (d.chamber x w (d.run k)) (d.page x k) y = z k := py

  have q := h.window_dome_split g e x k s.symm.high
  have f := h.via_crop g e he hd q le_rfl le_rfl (z k)
  rw [← h.crop_at g e he c hd le_rfl, hz, map_zero, map_zero, ← r] at f
  have le : d.chamber x w (d.run k) ≤ d.page x k := s.symm.le
  rw [he.rise_trans s.symm.high le (d.page_le_dome x k hd), id_cut he q] at f
  rw [← r, f, map_zero]

theorem crop_zero (c : d.Clips B T x z) (b : d.Blind B T x z)
    (hz : ∀ n : ℕ, 0 < n → d.crop B T x n z = 0) :
    z = 0 := by
  funext k
  refine h.blind_day g e he c b k ?_
  rw [days, ← Nat.cast_pow]
  exact hz _ (by unfold dy; positivity)

end Valid
end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk
