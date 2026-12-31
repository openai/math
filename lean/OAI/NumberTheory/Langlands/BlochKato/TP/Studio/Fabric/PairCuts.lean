module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps

/-!
# Forest monicity for pairs
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R : Type} [Ring R]

section
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D} {a b : D}

theorem Monic.hinge (h : F.Monic {b} a) (hb : 0 ≤ b) (d) :
    F.w (d+a) ⊓ F.w (d+b) ≤ F.w d := by
  have h := (F.monic_iff h.nonneg _).mp h (d+b+a)
  rwa [F.den_singleton hb, F.den_singleton hb, add_sub_cancel_right, add_sub_cancel_right,
    add_right_comm, add_sub_cancel_right, inf_comm] at h

theorem Monic.back (h : F.Monic {b} a) (hb : 0 ≤ b) : F.Monic {a} b :=
  monic_singleton_left hb h.nonneg (fun d ↦ by rw [inf_comm]; exact h.hinge hb d)

theorem Monic.regular (h : F.Monic {b} a) (hb : 0 ≤ b) : F.Reg {a,b} :=
  reg_pair h.nonneg hb (h.hinge hb)

end

namespace Loom

variable {P S B : Type}
  [AddCommGroup P] [AddCommGroup S] [AddCommGroup B]
  [Lattice P] [PartialOrder S] [Turn S] [Lattice B]
  [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
variable (h : F.Loom t a)
include h

theorem monic_fresh (c d : Job P S) (hc : c.Legal a) (hd : d.Legal a)
    (fresh : c.payer ∉ d.used) : F.Monic {d.val} c.val := by
  by_cases z : c.val = 0
  · rw [z]; exact (crt_zero_left hd.nonneg).monic
  let l : Route P S := .cons d .nil
  have new : c.payer ∉ l.used := by simpa [l]
  have cuts : l.cuts = {d.val} := by simp [l]
  rw [← cuts]
  exact (h.reg ⟨.cons c l,⟨hc,new,by simp [l,hd]⟩,rfl⟩).monic (Job.notMem_cuts z new)

variable {i j k l : ℕ} {p q : P} {x y : S}

theorem monic_marks (ij : i ≠ j) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    F.Monic {mark j q} (mark i p) :=
  h.monic_fresh (.tag i p) (.tag j q) hp hq (by simpa)

theorem monic_seam (ij : i ≠ j) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (ax : a i j x) (ax' : a j i (turn x)) :
    F.Monic {mark k p} (seam i j x) := by
  by_cases e : i = k
  · rw [← e, ← seam_turn]
    exact h.monic_fresh (.edge j i _) (.tag i p) ⟨ij.symm, turn_nonneg.mpr hx, ax'⟩ hp
      (by simpa using ij.symm)
  exact h.monic_fresh (.edge i j x) (.tag k p) ⟨ij,hx,ax⟩ hp (by simpa)

theorem monic_skew (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ax : a i j x) (ay : a k l y) :
    F.Monic {seam k l y} (seam i j x) :=
  h.monic_fresh (.edge i j x) (.edge k l y) ⟨ij,hx,ax⟩ ⟨kl,hy,ay⟩ (by simp [ik,il])

theorem monic_fork (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ax : a j i (turn x)) (ay : a i k y) :
    F.Monic {seam i k y} (seam i j x) := by
  rw [← seam_turn j i]
  exact h.monic_skew ij.symm ik ij.symm jk (turn_nonneg.mpr hx) hy ax ay

end Loom
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
