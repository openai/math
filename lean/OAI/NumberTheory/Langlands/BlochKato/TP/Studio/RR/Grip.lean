module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Biting
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Sieve
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Tile

/-!
Sum tests and scale (strict) tests have identical kernels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {L : Type*} [ConditionallyCompleteLattice L] [Ranked L] [OrderBot L] [Valley L]
variable {t : Weight} {W : Box (Pole K) → L} {i j : ℕ} {B C : Box (Pole K)}

open scoped NNReal
open TimeGroup

variable {f : TimeGroup K → ℝ} {X Y : Anchor K} {z : L}
variable {p q : Seam K}

theorem rake_sum (h : TwinRect f X Y) {s t : ℝ≥0} (st : s+t ≤ 1) :
    SumRect f (s • X) (t • Y) := by
  intro a b ha hb
  have hx := pos_of_mul_pos_right ha s.coe_nonneg
  have hy := pos_of_mul_pos_right hb t.coe_nonneg
  obtain ⟨l,r⟩ := h.2.2 _ _ hx hy
  change (s:ℝ) * X a + (t:ℝ) * Y b / _ ≤ _
  rw [mul_div_assoc]
  have d := (div_le_iff₀ (scale_pos _)).mpr (r.trans_eq (mul_comm ..))
  refine (add_le_add (mul_le_mul_of_nonneg_left l s.coe_nonneg)
    (mul_le_mul_of_nonneg_left d t.coe_nonneg)).trans ?_
  rw [← add_mul]
  exact mul_le_of_le_one_left (hx.le.trans l) st

theorem rake_grip (h : TwinRect p X Y) {s t : ℝ≥0} (st : s+t ≤ 1) :
    p.Grip (rake s X) (rake t Y) :=
  grip_iff.mpr ⟨_, _, (rake_nn s h.1).2, (rake_nn t h.2.1).2, rfl, rfl, rake_sum h st⟩

abbrev soak (W : Box (Pole K) → L) (i j : ℕ) (p : Seam K) := sieve W i j p.Grip

omit [Ranked L] [Valley L] in
theorem soak_flip (W : Box (Pole K) → L) (i j) (p : Seam K) :
    soak W i j p = soak W j i p.flip :=
  sieve_swap (fun _ _ => ⟨fun h => h.flip, fun h => by simpa using h.flip⟩)

omit [Ranked L] [Valley L] in
theorem soak_anti (le : p ≤ q) : soak W i j q B ≤ soak W i j p B :=
  sieve_inc (fun _ _ g => g.mono le)

variable [T2Space K] [HaveEdgeGeometry]

namespace Rect
variable (h : Rect t W)
include h

theorem read_sum (ne : i ≠ j) (le : z ≤ W B)
    (hit : ∀ X Y, TwinRect f X Y → ∀ s t : ℝ≥0, s+t < 1 → z ≤ pane W B i j (rake s X) (rake t Y))
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (sum : SumRect f X Y) :
    z ≤ pane W B i j (Pole.anchor X) (Pole.anchor Y) := by
  refine h.tiles ne le ((HaveEdgeGeometry.geom K).sumRect hx hy sum) ?_
  rintro _ _ _ _ ⟨X',Y',s,t,hf,st,rfl,rfl⟩
  exact hit _ _ hf _ _ st

theorem soak_into (ne : i ≠ j) (le : z ≤ W B)
    (hit : ∀ X Y, TwinRect p X Y → ∀ s t : ℝ≥0, s+t < 1 → z ≤ pane W B i j (rake s X) (rake t Y)) :
    z ≤ soak W i j p B := by
  refine le_sieve.mpr ⟨le, fun x y hp => ?_⟩
  obtain ⟨X,Y,hx,hy,rfl,rfl,sum⟩ := grip_iff.mp hp
  exact h.read_sum ne le hit hx hy sum

theorem reads_hit (ne : i ≠ j) {F : Profile K} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (s : SumRect F X Y) :
    sieve W i j (Reads F) B ≤ pane W B i j (Pole.anchor X) (Pole.anchor Y) :=
  h.read_sum ne sieve_le
    (fun X' Y' hf u v uv => sieve_hit ⟨_,_,_,_, ⟨_,_,twinRect_iff.mp hf,rfl,rfl⟩, uv,
      rake_eq u X', rake_eq v Y'⟩) hx hy s

theorem sieve_profile (ne : i ≠ j) (p : Seam K) (hp : 0 ≤ p) (hb : ∃ T, p.InBox T) :
    sieve W i j (Reads (p.profile hp hb)) B = soak W i j p B := by
  refine le_antisymm (le_sieve.mpr ⟨sieve_le, fun x y g => ?_⟩) (sieve_inc ?_)
  · obtain ⟨X,Y,hx,hy,rfl,rfl,s⟩ := grip_iff.mp g
    exact h.reads_hit ne hx hy s
  · rintro _ _ ⟨_,_,u,v,⟨X,Y,hf,rfl,rfl⟩,uv,rfl,rfl⟩
    rw [← rake_eq, ← rake_eq]
    exact rake_grip (twinRect_iff.mpr hf) uv.le

theorem soak_sup (ne : i ≠ j) {r : Seam K} (le : ∀ z, r z ≤ max (p z) (q z)) :
    soak W i j p B ⊓ soak W i j q B ≤ soak W i j r B := by
  refine h.soak_into ne (inf_le_left.trans sieve_le) (fun X Y hr s t st => ?_)
  have hm : TwinRect ((p : TimeGroup K → ℝ) ⊔ q) X Y := by
    refine ⟨hr.1,hr.2.1,fun a b ha hb => ?_⟩
    obtain ⟨u,v⟩ := hr.2.2 _ _ ha hb
    exact ⟨u.trans (le _), v.trans (mul_le_mul_of_nonneg_left (le _) (scale_pos _).le)⟩
  refine h.tiles_scale ne (inf_le_left.trans sieve_le)
    ((HaveEdgeGeometry.geom K).sup p.continuous q.continuous hm)
      ((le_self_add (b := t)).trans st.le) ((le_add_self (a := t)).trans st.le) ?_
  rintro _ _ _ _ (f|g)
  · exact inf_le_left.trans (sieve_hit (rake_grip f st.le))
  · exact inf_le_right.trans (sieve_hit (rake_grip g st.le))

theorem soak_zero (ne : i ≠ j) : soak W i j 0 = W := by
  funext B
  have hb : ∃ T, (0 : Seam K).InBox T := ⟨0, fun _ ne => (ne rfl).elim⟩
  rw [← h.sieve_profile ne 0 le_rfl hb]
  refine le_antisymm sieve_le (le_sieve.mpr ⟨le_rfl, fun x y r => ?_⟩)
  rcases reads_zero_or r with rfl|rfl <;> unfold pane <;> rw [cut_zero]
  · exact le_sup_left
  exact le_sup_right

end Rect

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
