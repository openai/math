module
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Image
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkedFlag

/-!
# Transport across a length-scaled map

Along a link of stacks, transport good permutation data by
transporting the flag and retaining the permutations.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Map

variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
  {M : C.Map D} [M.PP]
  {ι : Type*} [Finite ι] {I : Type*}
  {s : D.Stack ι} {p : ι → M.Link} {w : M.Link}
  {c : ℝ}

namespace PermObj

noncomputable def send (P : PermObj C ι I) (s : D.Stack ι) (w : M.Link) : PermObj D ι I :=
  ⟨s, P.π, w.flagTo s.total P.F⟩

variable {P : PermObj C ι I}

theorem Shift.send {L} (h : P.Shift L) (l : LinkedStack P.X s p w) (g : M.ScaleLen c) :
    (P.send s w).Shift L := by
  intro i j t
  simp only [PermObj.send, event]
  rw [(l.via g).cut, (l.via g).cut, ← l.arr_diagInd,
    ← w.cut_map w]
  · exact w.cut_mono (h i j t)
  · rw [l.src]; wt

variable [Fintype I] [DecidableEq I]

theorem dispersion_send (l : LinkedStack P.X s p w) (g : M.ScaleLen c) :
    (P.send s w).dispersion = c * P.dispersion := by
  simp only [dispersion, send, l.dispSign_sq g]
  rw [Finset.mul_expect]

theorem pooledWidth_send (l : LinkedStack P.X s p w) (g : M.ScaleLen c) (n : ℕ) :
    (P.send s w).pooledWidth n = c * P.pooledWidth n := by
  simp only [pooledWidth, send, l.width g]
  rw [Finset.mul_expect]

theorem GoodWidth.send {K γ n} (h : P.GoodWidth K γ n) (l : LinkedStack P.X s p w)
    (g : M.ScaleLen c) (hc : 0 < c) :
    (P.send s w).GoodWidth K γ n where
  pos := (l.rk_total g).symm ▸ mul_pos hc h.pos
  simple := (l.via g).simple h.simple
  bound := (l.via g).inCap h.bound
  dispersion_le := by
    rw [dispersion_send l g]
    change _ ≤ _ * s.total.rk
    rw [l.rk_total g, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.dispersion_le hc.le
  width_ge := by
    rw [pooledWidth_send l g]
    change _ * s.total.rk ≤ _
    rw [l.rk_total g, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.width_ge hc.le

theorem GoodSep.send {K γ n} (h : P.GoodSep K γ n) (l : LinkedStack P.X s p w)
    (g : M.ScaleLen c) (hc : 0 < c) :
    (P.send s w).GoodSep K γ n :=
  ⟨h.toGoodWidth.send l g hc, h.shift.send l g⟩

end PermObj

theorem HasPerm.send [M.Total] (h : HasPerm C) (g : M.ScaleLen c) (hc : 0 < c) :
    HasPerm D := by
  obtain ⟨K, hK, γ, hγ, h⟩ := h
  refine ⟨K, hK, γ, hγ, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨R, hR, Λ, f, P, w, p⟩ := hn
  have l := M.linkedStack_send P.X (fun _ => by wt)
  refine ⟨R, hR, Λ, f, _, w.send l g hc, fun i => ?_⟩
  exact (l.rk_part g i).symm ▸ mul_pos hc (p i)

theorem HasPerm.mapService : HasPerm.MapService where
  transfer F _ _ _ h := h.send F.scaleLen_one one_pos

end OAI.NumberTheory.BSD.RADCOM
