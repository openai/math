module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TriProof.Stabilize
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Cover

/-!
# Triangle on all sections by CRT
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace TriProof

open scoped ENNReal
variable {P S : Type} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]

variable {E : Point} {F : Fabric E.R (Twist P S)} {t : Bed P S ℝ} {a : Roads S}
  {κ : Finset ℕ → ℝ} {l : Route P S} {I : Finset ℕ} {d e g : Twist P S}
  {i j k : ℕ} {x y : S}

private lemma raise (Ok : t.OK) (pos : F.Pos) (cov : F.Covered)
    {L : Set (Twist P S)} (finite : L.Finite) (reg : F.Reg L)
    (i : ℕ) (r : ℝ) (h : d ≤ e)
    (high : ∀ z (hz : e ≤ z), r ≤ t.w z i → (F.up L (h.trans hz)).H 0 = 0) :
    (F.up L h).H 0 = 0 := by
  obtain ⟨p,hp,-,mp⟩ := Ok.fresh 0 _ le_rfl (le_max_right (r - t.w e i) 0)
  obtain ⟨q,hq,dis,mq⟩ := Ok.fresh p _ hp (le_max_right (r - t.w e i) 0)
  have mv := (cov i dis).square finite reg e
  refine LinearMap.ext (fun x => ?_)
  obtain ⟨y,hy⟩ := (F.slot L e).mkH_surjective 0 ((F.up L h).H 0 x)
  have aux (s : P) (hs : e ≤ e + mark i s) (ms : t.pole s = max (r - t.w e i) 0) :
      (F.up L hs).f y = 0 := by
    have w : r ≤ t.w (e + mark i s) i := by
      rw [t.w_add,t.shift_mark,Finsupp.single_eq_same,ms,add_comm]
      exact sub_le_iff_le_add.mp (le_max_left ..)
    have hcomp : (F.up L hs).H 0 ((F.up L h).H 0 x) = 0 :=
      (to_comp (F.to_up L h) (F.to_up L hs) _ _).trans
        (DFunLike.congr_fun (high _ hs w) _)
    rw [← hy,DC.Hom.H_mkH] at hcomp
    exact congrArg Subtype.val ((pos.slot _ _).inj (hcomp.trans (map_zero _).symm))
  have : y = 0 := Subtype.ext (mv.inj (aux _ _ mq) (aux _ _ mp))
  rw [← hy,this,map_zero,LinearMap.zero_apply]

lemma Crew.zero (C : Crew F t a κ) (H : Fork P a i j k x y)
    (pieces : Pieces F t i j k x y g)
    (h : d ≤ e) (le : d + g ≤ e) :
    (F.up {seam j i x, seam k i y} h).H 0 = 0 := by
  have nil : Paid a (.nil : Route P S) ∅ := ⟨trivial,rfl,rfl⟩
  have legal := H.legal nil (by simp) (by simp)
  let L := (arms i j k x y (.nil : Route P S)).cuts
  have fin := legal.forest.finite
  have reg := C.loom.reg legal.forest
  have eq : {seam j i x, seam k i y} = L := by ext; simp [L,arms]
  rw [eq]
  refine raise C.loom.ok C.loom.pos C.loom.covered fin reg j (t.mass x) h ?_
  intro z hz w
  refine raise C.loom.ok C.loom.pos C.loom.covered fin reg k (t.mass y) _ ?_
  intro u hu w'
  exact C.high H pieces _ (le.trans (hz.trans hu)) (w.trans (C.loom.ok.w_mono hu j)) w'
    nil (by simp) (by simp) (by simp)

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
