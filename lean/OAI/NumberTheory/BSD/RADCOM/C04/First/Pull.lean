module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Arrow

/-!
# Elementary pull calculus
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

variable {L L' L'' : Type*} [RankLat L] [RankLat L'] [RankLat L'']
variable {ι : Sort*}

namespace Pull

variable (r : Pull L L')

theorem map_le_iff {x y} : r.map x ≤ y ↔ x ≤ r.comap y := r.adj _ _

theorem le_comap_map (x) : x ≤ r.comap (r.map x) := r.map_le_iff.mp le_rfl

theorem map_comap_le (y) : r.map (r.comap y) ≤ y := r.map_le_iff.mpr le_rfl

theorem map_eq_bot_iff {x} : r.map x = ⊥ ↔ x ≤ r.ker :=
  le_bot_iff.symm.trans r.map_le_iff

theorem ker_le (y) : r.ker ≤ r.comap y := r.comap_mono bot_le

@[simp] theorem map_ker : r.map r.ker = ⊥ := r.map_eq_bot_iff.mpr le_rfl

@[simp] theorem map_bot : r.map ⊥ = ⊥ := r.adj.l_bot
@[simp] theorem comap_top : r.comap ⊤ = ⊤ := r.adj.u_top

theorem map_sup (x y) : r.map (x ⊔ y) = r.map x ⊔ r.map y := r.adj.l_sup
theorem comap_inf (x y) : r.comap (x ⊓ y) = r.comap x ⊓ r.comap y := r.adj.u_inf

theorem map_iSup (f : ι → L) : r.map (⨆ i, f i) = ⨆ i, r.map (f i) := r.adj.l_iSup

theorem comap_iInf (f : ι → L') : r.comap (⨅ i, f i) = ⨅ i, r.comap (f i) := r.adj.u_iInf

theorem gap_map_le (x y) : gap (r.map x) (r.map y) ≤ gap x y := by
  rw [r.gap_map]
  exact gap_anti_right x (r.le_comap_map y)

theorem gap_comap_le (x y) : gap (r.comap x) (r.comap y) ≤ gap x y := by
  rw [← r.gap_map]
  exact gap_mono_left (r.map_comap_le x) y

theorem dist_map_le (x y) : dist (r.map x) (r.map y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (r.gap_map_le ..) (r.gap_map_le ..)

theorem dist_comap_le (x y) : dist (r.comap x) (r.comap y) ≤ dist x y := by
  rw [dist_eq_d1, dist_eq_d1]
  exact add_le_add (r.gap_comap_le ..) (r.gap_comap_le ..)

theorem lipschitz_map : LipschitzWith 1 r.map :=
  LipschitzWith.of_dist_le_mul (by simpa using r.dist_map_le)

theorem lipschitz_comap : LipschitzWith 1 r.comap :=
  LipschitzWith.of_dist_le_mul (by simpa using r.dist_comap_le)

theorem len_map (x) : len (r.map x) = len x - len (x ⊓ r.ker) := by
  have := r.gap_map x ⊥
  rwa [gap_of_ge bot_le, len_bot, sub_zero] at this

theorem len_map_le (x) : len (r.map x) ≤ len x :=
  (r.len_map x).le.trans (sub_le_self _ (len_nonneg _))

theorem len_map_top : len (r.map ⊤) = total L - len r.ker := by
  simp [r.len_map]

theorem len_comap (y) : len (r.comap y) = len r.ker + len (r.map ⊤ ⊓ y) := by
  have := r.gap_map ⊤ y
  rw [gap_eq, gap_of_ge le_top, r.len_map_top, len_top] at this
  linarith

theorem map_inf_comap (x y) : r.map (x ⊓ r.comap y) = r.map x ⊓ y := by
  apply eq_of_len_eq (le_inf (r.map_mono inf_le_left) (r.map_le_iff.mpr inf_le_right))
  rw [r.len_map, inf_assoc, inf_eq_right.mpr (r.ker_le y)]
  have := r.gap_map x y
  rw [gap_eq, gap_eq, r.len_map] at this
  linarith

theorem map_comap (y) : r.map (r.comap y) = r.map ⊤ ⊓ y := by
  simpa using r.map_inf_comap ⊤ y

theorem comap_sup_map (y x) : r.comap (y ⊔ r.map x) = r.comap y ⊔ x := by
  symm
  apply eq_of_len (sup_le (r.comap_mono le_sup_left) (r.map_le_iff.mp le_sup_right))
  have := r.gap_comap_le (y ⊔ r.map x) y
  rw [gap_of_ge (r.comap_mono le_sup_left), gap_sup', r.gap_map, gap_eq_sup, sup_comm x] at this
  linarith

theorem comap_map (x) : r.comap (r.map x) = r.ker ⊔ x := by
  simpa [ker] using r.comap_sup_map ⊥ x

theorem len_map_eq {x} : len (r.map x) = len x ↔ Disjoint x r.ker := by
  rw [r.len_map, sub_eq_self, len_eq_zero, disjoint_iff]

theorem len_map_eq_of_le {x y} (h : x ≤ y) (hy : len (r.map y) = len y) :
    len (r.map x) = len x :=
  r.len_map_eq.mpr ((r.len_map_eq.mp hy).mono_left h)

/-- If map loses no length on z, reflects order inside z. -/
theorem map_le_iff_of_le {z x y} (h : len (r.map z) = len z) (hx : x ≤ z) (hy : y ≤ z) :
    r.map x ≤ r.map y ↔ x ≤ y := by
  refine ⟨fun hmap => sup_eq_right.mp (eq_of_len_eq le_sup_right ?_).symm, fun h => r.map_mono h⟩
  rw [← r.len_map_eq_of_le hy h, ← r.len_map_eq_of_le (sup_le hx hy) h, r.map_sup,
    sup_eq_right.mpr hmap]

theorem map_congr {r r' : Pull L L'} (h : ∀ x, r.map x = r'.map x) (y) :
    r.comap y = r'.comap y :=
  (ext r r' h) ▸ rfl

def comp (q : Pull L' L'') (r : Pull L L') : Pull L L'' where
  map := q.map ∘ r.map
  comap := r.comap ∘ q.comap
  gap_map _ _ := (q.gap_map ..).trans (r.gap_map ..)

@[simp] theorem comp_map (q : Pull L' L'') (x) : (q.comp r).map x = q.map (r.map x) := rfl
@[simp] theorem comp_comap (q : Pull L' L'') (y) : (q.comp r).comap y = r.comap (q.comap y) := rfl

namespace Epi
variable {r} (h : r.Epi)
include h

theorem top : r.map ⊤ = ⊤ := h

theorem len_ker : len r.ker = total L - total L' := by
  rw [← len_top (L := L'), ← h.top, r.len_map_top, sub_sub_cancel]

theorem len_comap (y) : len (r.comap y) = len r.ker + len y := by
  rw [r.len_comap, h.top, top_inf_eq]

theorem map_comap (y) : r.map (r.comap y) = y := by
  rw [r.map_comap, h.top, top_inf_eq]

theorem comap_le_comap {x y} : r.comap x ≤ r.comap y ↔ x ≤ y := by
  rw [← r.map_le_iff, h.map_comap]

theorem comap_sup (x y) : r.comap (x ⊔ y) = r.comap x ⊔ r.comap y := by
  simpa only [h.map_comap] using r.comap_sup_map x (r.comap y)

theorem comap_iSup [Nonempty ι] (f : ι → L') :
    r.comap (⨆ i, f i) = ⨆ i, r.comap (f i) := by
  have := r.comap_map (⨆ i, r.comap (f i))
  have hle : r.ker ≤ ⨆ i, r.comap (f i) := le_iSup_of_le (Classical.arbitrary _) (r.ker_le _)
  rw [r.map_iSup, sup_eq_right.mpr hle] at this
  simpa only [h.map_comap] using this

theorem gap_comap (x y) : gap (r.comap x) (r.comap y) = gap x y := by
  rw [← r.gap_map, h.map_comap]

theorem dist_comap (x y) : dist (r.comap x) (r.comap y) = dist x y := by
  simp only [dist_eq_d1, d1_eq, h.gap_comap]

end Epi

namespace Mono
variable {r} (h : r.Mono)
include h

theorem bot : r.ker = ⊥ := h

theorem comap_map (x) : r.comap (r.map x) = x := by
  rw [r.comap_map, h.bot, bot_sup_eq]

theorem len_map (x) : len (r.map x) = len x := by
  rw [r.len_map_eq, h.bot]; exact disjoint_bot_right

end Mono

end Pull

namespace Paid

variable {h : L → ℝ≥0∞} {h' : L' → ℝ≥0∞} (r : Paid h h')

theorem pay_map (hb : h' ⊥ = 0) (x) :
    h (x ⊓ r.ker) + h' (r.map x) ≤ h x := by
  simpa [Pull.ker, hb] using r.pay x ⊥

theorem cost_map_le (hb : h' ⊥ = 0) (x) : h' (r.map x) ≤ h x :=
  le_add_self.trans (r.pay_map hb x)

theorem cost_comap_le (ht : h ⊤ = 0) (y) : h (r.comap y) ≤ h' y := by
  have := r.pay ⊤ y
  rw [top_inf_eq, ht, zero_add] at this
  exact le_self_add.trans this

theorem cost_ker (ht : h ⊤ = 0) (hb : h' ⊥ = 0) : h r.ker = 0 :=
  nonpos_iff_eq_zero.mp ((r.cost_comap_le ht ⊥).trans_eq hb)

theorem cost_comap (he : r.Epi) (ht : h ⊤ = 0) (hb : h' ⊥ = 0) (y) : h (r.comap y) = h' y := by
  refine le_antisymm (r.cost_comap_le ht y) ?_
  simpa only [he.map_comap] using r.cost_map_le hb (r.comap y)

theorem cost_map (hm : r.Mono) (ht : h ⊤ = 0) (hb : h' ⊥ = 0) (x) : h' (r.map x) = h x := by
  refine le_antisymm (r.cost_map_le hb x) ?_
  simpa only [hm.comap_map] using r.cost_comap_le ht (r.map x)

end Paid
end OAI.NumberTheory.BSD.RADCOM.First
