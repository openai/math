module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Shift

/-!
# Isometry of canonical isomorphisms
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.AG.Line

open CategoryTheory Space

variable {X Y : Space KB} [X.Group] [Y.Group] {L M : Line X}
variable {s : X.Fn} {r : RP}

theorem Canonical.of_pic (h : L.Canonical) (e : L.pic = M.pic) : M.Canonical := by
  rw [← sub_add_cancel M L]
  obtain ⟨s,hs,u⟩ := pic_eq_zero.mp (show (M-L).pic = 0 by rw [map_sub, e, sub_self])
  exact (of_unit hs u).add h

theorem Canonical.finsum {ι : Type*} {L : ι → Line X} (h : ∀ i, (L i).Canonical) :
    (∑ᶠ i, L i).Canonical := by
  classical
  by_cases h' : (Function.support L).Finite
  · rw [finsum_eq_sum_of_support_subset (s := h'.toFinset)
      _ (by simpa only [Set.Finite.coe_toFinset] using Set.Subset.rfl)]
    exact sum (fun i _ => h i)
  · rw [finsum_of_infinite_support h']
    exact zero

private theorem rigidOrigin (h : L.Rigid 0 s) :
    s (0 : X (LR.self KB)) = 1 :=
  congrArg (Fn.eval (⟨⟩ : pt KB (LR.self KB))) h.comap_eq

variable [X.ProperConnected] [Y.ProperConnected] [X.ValProper] [Y.ValProper]

theorem Rigid.size (h : L.Rigid 0 s) (v : Abs r) (x : X (LR.self KB)) :
    L.size v s x = 1 := size_rigid h.mem h.isUnit (rigidOrigin h) v x

theorem Rigid.gauge (h : (M-L).Rigid 0 s) (v : Abs r) (x : X (LR.self KB)) :
    v.abs (s x) * M.gauge v x = L.gauge v x :=
  gauge_rigid h.mem h.isUnit (rigidOrigin h) v x

theorem Rigid.size_mul (h : (M-L).Rigid 0 s) (v : Abs r) (t : X.Fn) (x : X (LR.self KB)) :
    M.size v (s*t) x = L.size v t x :=
  size_rigid_mul h.mem h.isUnit (rigidOrigin h) v t x

namespace Ready

theorem size_canon (h : L.Ready 0) (v : Abs r) (x : X (LR.self KB)) :
    L.size v (L.canon 0) x = 1 := h.rigid.size v x

theorem size_canon_mul (h : (M-L).Ready 0) (v : Abs r) (s : X.Fn) (x : X (LR.self KB)) :
    M.size v ((M-L).canon 0 * s) x = L.size v s x := h.rigid.size_mul v s x

theorem size_cpull {P : Line Y} {f : Y ⟶ X}
    (h : (P - L.pull f).Ready 0) (hL : L.Canonical) (hf : f.Additive)
    (v : Abs r) (s : X.Fn) (y : Y (LR.self KB)) :
    P.size v (L.cpull f P 0 s) y = L.size v s (f y) := by
  rw [cpull_def, h.size_canon_mul, hL.size_pull hf]

theorem size_shift_nsmul {n : ℕ} {t : pt KB ⟶ X}
    (h : (L - M.pull (n • 𝟙 X)).Ready 0) (hM : M.Canonical) (ht : n • t = 0)
    (v : Abs r) (s : X.Fn) (x : X (LR.self KB)) :
    L.size v (L.shift (M.pull (n • 𝟙 X)) t s) x = L.size v s (translate t x) := by
  rw [shift_def', h.size_canon_mul, ← h.symm.size_canon_mul]
  simp only [size, Hom.comap_apply, hM.gauge_pull (Hom.Additive.id.nsmul n)]
  rw [← Space.comp_apply, translate_nsmul ht]

end Ready

end OAI.NumberTheory.BSD.RADCOM.AG.Line
