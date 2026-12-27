module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Display

/-!
# Whiskering

For robustness it suffices to prove readiness after whiskering by
an arbitrary word just on the right; by permutation coherence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y u v : Wrd I} {a : WAtom x y} {b : WAtom u v}

lemma ready_op (h : a.WFAt p)
    {f : WOp x y} (hf : f.Ready S) (hs : f.Single a.key) (hd : f.cost ≤ a.cost)
    (hm : ∀ g, f.mat p g = a.mat p (a.key.label g)) :
    a.Ready S := by
  refine ⟨h,(fun ps => (f.eval S ps).relax ((STw.ofTT p).monotone' hd)),?_⟩
  constructor
  · intro ps qs h hl
    rw [Sat.descend_relax,(hs.heard hf hl).descend h]
  · intro r g hg
    refine Sense.Display.relax ?_ _
    have eq g : f.testMat p S.n g = a.testMat p S.n (a.key.label g) := by
      rw [WOp.testMat,hm]
      rfl
    by_cases h0 : a.key = .glob
    · rw [← eq]
      rw [h0] at hs
      exact hs.display_glob hf _
    · apply hf.display_zone (hs.fits hg.fits) (hg.fits.wfAt h.key h0)
      intro t ht
      exact (eq t).trans (hg.eq t ht)

lemma ready_weave (h : a.WFAt p) (hb : b.Ready S)
    (src : WW.Weave x u) (dst : WW.Weave y v)
    (hk : b.key = a.key) (hd : b.cost ≤ a.cost)
    (hm : ∀ g i j, b.mat p g (dst.e i) (src.e j) = a.mat p g i j) :
    a.Ready S := by
  have hb' : b.op.Ready S := hb
  refine ready_op h (((WOp.uniform_avail src.uniform).ready S).comp
    (hb'.comp ((WOp.uniform_avail dst.symm.uniform).ready S)))
      (by simp [hk]) (by simpa) ?_
  intro g
  simp only [WOp.mat_comp,op_eq,WOp.mat_atom,coeff_mat,hk]
  rw [show dst.symm.mat.castInt _ = _ from dst.symm.map_mat _,
    show src.mat.castInt _ = _ from src.map_mat _, MIso.val_perm_mul,
    ← MIso.symm_perm,MIso.val_symm,MIso.mul_inv_perm]
  ext i j
  exact hm _ _ _

open WW.Weave in
lemma robust_of_right (h : a.WFAt p) (r : ∀ w, (a.right w).Ready S) :
    a.Robust S := by
  refine Stable.robust (P := fun a => a.WFAt p ∧ ∀ w, (a.right w).Ready S) ?_ ⟨h,r⟩
  constructor
  · rintro x y a ⟨ha,hr⟩
    refine ready_weave ha (hr 1) (rUnit x).symm (rUnit y).symm rfl le_rfl ?_
    intro g i j
    rw [right_mat]
    change a.mat p g i j * (1 : Matrix Unit Unit _) () () = _
    simp
  · rintro x y a ⟨ha,hr⟩ w
    refine ⟨ha.left w,fun z => ?_⟩
    refine ready_weave ((ha.left _).right _) (hr (w*z))
      ((assoc w x z).trans (leftSwap ..)) ((assoc w y z).trans (leftSwap ..))
      rfl le_rfl ?_
    rintro g ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
    simp only [right_mat,left_mat]
    change a.mat p g j m * (1 : Matrix (w.ι × z.ι) _ _) (i,k) (l,n) =
      ((1 : Matrix w.ι _ _) i l * a.mat p g j m) * (1 : Matrix z.ι _ _) k n
    by_cases i = l <;> simp [Matrix.one_apply, *]
  · rintro x y a ⟨ha,hr⟩ w
    refine ⟨ha.right w, fun z =>
      ready_weave ((ha.right _).right _) (hr (w*z)) (assoc ..) (assoc ..) rfl le_rfl ?_⟩
    rintro g ⟨⟨i,j⟩,k⟩ ⟨⟨l,m⟩,n⟩
    simp only [right_mat]
    change a.mat p g i l * (1 : Matrix (w.ι × z.ι) _ _) (j,k) (m,n) = _
    by_cases j = m <;> simp [Matrix.one_apply, *]


lemma ready_vacuous (h : a.WFAt p) (hy : IsEmpty y.ι) :
    a.Ready S := by
  refine ⟨h,(fun _ => 0),?_⟩
  constructor
  · exact fun _ _ => Sat.descend_zero ..
  · intro r g _
    rw [show a.testMat _ _ _ = 0 by ext i; exact (hy.false i).elim]
    exact Sense.Display.zero ((show a.op.WF from h.wf).lit p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom
