module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.MeshRank
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Slices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Fired

/-!
# Avalanche inequality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


open scoped ENNReal

def mass (he : Fray e) (n : ℕ) (d : Paint K) (ht : 0 ≤ t) (u : Duet p) : ℝ≥0∞ :=
  mr (B.op a he n d ht u)

private lemma commute
    (i : (B.F n).To (B.cuts a e t) d (B.cuts a f t) d')
    (j : (B.F m).To (B.cuts a e t) d (B.cuts a f t) d')
    (c : digit p n →+ digit p m)
    (z) :
    B.coeff a f t d' c (i.map.cycles 0 z) =
      j.map.cycles 0 (B.coeff a e t d c z) := by
  suffices ∀ x,
      (B.S.spools.slot c (B.cuts a f t) d').f (i.map.f x) =
        j.map.f ((B.S.spools.slot c (B.cuts a e t) d).f x) from
    Subtype.ext (this _)
  intro x
  obtain ⟨x,rfl⟩ := (B.F n).rf_surj _ _ x
  rw [i.map_rf, Spools.slot_rf, Spools.slot_rf, j.map_rf]
  rfl


lemma burst (P : B.Firing) (he : Fray e) (hf : Fray f) {g : Seam K} (hg : Fray g)
    (eq : g = e + f) (n) (ht : 0 ≤ t) (hd : P.high a d) (u v : Duet p) :
    B.mass a hg (n+1) d ht (u*v) ≤ B.mass a hf 1 d ht u +
      (B.mass a he (n+1) (d - a.cut f) ht v + B.mass a hg n d ht v) := by
  have hs := P.hot (P.sub hd f)
  obtain ⟨i,-⟩ := B.seam_ses a he hf eq (n+1) ht hs
  obtain ⟨j,k,hjk⟩ := B.seam_ses a he hf eq 1 ht hs
  refine (mr.burst
    ((B.op a hf 1 d ht u).comp ((k.map.cycles 0).comp (B.lower a g n t d)))
    ((i.map.cycles 0).comp (B.op a he (n+1) _ ht v))
    ((B.higher a g n t d).comp (B.op a hg n d ht v)) ?_).trans
      (add_le_add (mr.right ..) (add_le_add (mr.left ..) (mr.left ..)))
  intro z hz
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← B.op_to _ hg ht hf ht k le_rfl, lower,
    ← B.op_coeff] at hz
  obtain ⟨x,hx⟩ := (hjk.ex _).mp hz
  obtain ⟨x,rfl⟩ := (B.digit_ses a he n ht hs).surj x
  rw [lower, ← commute _ _ i] at hx
  have hy : B.lower a g n t d (B.op a hg (n+1) d ht u z - i.map.cycles 0 x) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr hx.symm
  obtain ⟨y,hy⟩ := ((B.digit_ses a hg n ht (P.hot hd)).ex _).mp hy
  refine ⟨x,y,?_⟩
  have le : d - a.cut f ≤ d := sub_le_self _ (seam_nonneg hf.nn)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, B.op_to _ he ht hg ht i le,
    higher, B.op_coeff, ← map_add, show _ = _ - _ from hy, add_sub_cancel,
    mul_comm u, map_mul]
  rfl

lemma dead (n : ℕ) (hz : n = 0 ∨ e = 0) (z : B.H a e n t d) : z = 0 := by
  rcases hz with rfl|rfl
  · have h := B.kill_op a (e:=e) 0 t d
    rw [pow_zero] at h
    exact DFunLike.congr_fun h z
  · have h := (B.F n).guard_mem (K:=B.cuts a 0 t)
      (show (0 : Paint K) ∈ _ by simp [cuts]) le_rfl
    apply Subtype.ext
    have hv := h.zero (d:=d) le_rfl (by simp) z.val
    rwa [Fabric.up_self] at hv

lemma mass_dead (he : Fray e) (n d) (ht : 0 ≤ t) (hz : n = 0 ∨ e = 0) (u) :
    B.mass a he n d ht u = 0 := by
  unfold mass mr
  rw [show LinearMap.range (B.op a he n d ht u) = ⊥ from
    bot_unique (fun z _ => Submodule.mem_bot _ |>.mpr (B.dead a n hz z)), Point.length_bot]

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
