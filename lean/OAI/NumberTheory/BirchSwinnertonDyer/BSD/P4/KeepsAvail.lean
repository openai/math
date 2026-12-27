module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Atlas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DisplayEta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Collapse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WExtend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Loom

/-!
# From lattice-preservation to availability

A global matrix preserving all meromorphic lattices with leg fee is
available. Indeed lattice-preservation descends to the truncated sensor
phase rings (where pointwise preservation is enough). At this finite level
the splice construction then gives the corresponding sheaf map compatible
with η. This is exactly a `Display`.

As the criterion itself respects tensors and reindexing of axes, we get
the requisite stability as well.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 Disk SharedCat _root_.MeasureTheory MeasureTheory
open BirchSwinnertonDyer.MeasureTheory.SimpleFunc (evalRingHom)
open scoped Kronecker

variable {R : Realization} {p : Nat.Primes} {I : Type} {x y : Wrd I}

lemma slope_descends {m n : Type} {k : ℕ}
    {A : Matrix m n (phasePeriod p k).L}
    (h : ∀ q : Phase p, (A.map (evalRingHom q)).Descends WLoc.ι) :
    A.Descends (phasePeriod p k).incl :=
  .of_entry fun i j => (phasePeriod_integral _).mpr fun q => (h q).entry i j

private lemma caste {m n : Type} (F : Matrix m n ℤ) {A B : Type} [Ring A] [Ring B]
    (f : A →+* B) : (F.castInt A).map f = F.castInt B :=
  Matrix.ext fun i j => map_intCast f (F i j)

private lemma pushSmul {m n A B : Type} [Ring A] [Ring B] (f : A →+* B) (r : A)
    (M : Matrix m n A) : (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j => map_mul f r (M i j)

lemma Keeps.grid {F : Matrix y.ι x.ι ℤ} {l : I → Leg} (h : Keeps p x y F l)
    (S : Sense R p I) (i : I) :
    (((S.grid y l i)⁻¹).val * F.castInt S.per.L * (S.basis x i).val).Descends S.per.incl := by
  apply slope_descends
  intro q
  have he := (h i q).map_of_comm (f' := WLoc.ι)
    (WInt.map p S.n) (Mer.toWLoc p S.n)
    (RingHom.ext fun x => (Mer.toWLoc_of ..).trans (WLoc.ι_map x).symm)
  rw [S.grid_inv, S.legScale_def, inv_inv, Matrix.smul_mul, Matrix.smul_mul,
    S.basis_def, S.basis_def]
  change (((Leg.xiL p S.n (l i)).val •
      ((y.phaseAxis p S.n i).inv * F.castInt S.per.L * (x.phaseAxis p S.n i).val)).map
      (evalRingHom q)).Descends _
  rw [pushSmul, Matrix.map_mul, Matrix.map_mul, caste,
    ← MIso.val_map, ← MIso.inv_map, ← WW.maple_toWLoc, ← WW.maple_toWLoc]
  rw [pushSmul, Matrix.map_mul, Matrix.map_mul,
    caste] at he
  exact he

namespace Sense
open LegTwist

section
variable [R.World] [Finite I] [LinearOrder I]

private lemma by_global (S : Sense R p I) (F : Matrix y.ι x.ι ℤ)
    (l : I → Leg) (h : Keeps p x y F l) :
    ∃ f : Sat (S.X x) (S.X y) (legs l), S.DisplayX f (F.castInt _) := by
  obtain ⟨f,hf⟩ := S.exists_global x y F l (h.grid S)
  obtain ⟨i,hi⟩ := (S.basis x).clear
  obtain ⟨j,hj⟩ := (S.basis y).clear
  let k := i+j
  have hx : (S.basis x).Clears k := hi.mono le_self_add
  have hy : (S.basis y).Clears k := hj.mono le_add_self
  refine ⟨f,(displayX_iff_η hx hy).mpr ⟨F,rfl,?_⟩⟩
  obtain ⟨b,hb,hlb⟩ : STw.Lit (p := p) (legs l) := .of_twist le_rfl
  have hle : (S.net.cost k).val ≤ legs l + (S.net.cost k).val + b.val := by
    rw [add_right_comm]
    exact le_add_of_nonneg_left hlb
  refine ⟨b,hb,hle,fun t => .ctor hle ?_⟩
  let L := l + b.val.leg
  have hL : 0 ≤ L := hlb.2
  have hl : l ≤ L := le_add_of_nonneg_right b.2.2
  have hu : (legs L : STw p I) + (S.net.cost k).val ≤ legs l + (S.net.cost k).val + b.val := by
    rw [add_right_comm (legs l)]
    exact add_le_add ⟨hlb.1,le_rfl⟩ le_rfl
  have he := hf L hL hl k hx hy t
  rw [Sat.relax_comp_left] at he
  exact congrArg (Sat.relax · hu) he

end
end Sense

namespace WAtom

section
variable [R.World] [Finite I] [LinearOrder I]

private lemma robust_keeps {a : WAtom x y} (S : Sense R p I)
    (ha : a.WF) (hk : a.key = .glob)
    (F : Matrix y.ι x.ι ℤ)
    (hF : a.mat p 1 = F.castInt _)
    (h : Keeps p x y F a.cost.leg) :
    a.Robust S := by
  refine Stable.robust (P := fun {x y} a => a.WF ∧ a.key = .glob ∧
    ∃ F : Matrix y.ι x.ι ℤ, a.mat p 1 = F.castInt _ ∧ Keeps p x y F a.cost.leg)
    ?_ ⟨ha,hk,F,hF,h⟩
  constructor
  · rintro x y a ⟨ha,hk,F,hF,h⟩
    obtain ⟨f,hf⟩ := S.by_global F _ h
    have le : LegTwist.legs a.cost.leg ≤ STw.ofTT p a.cost :=
      ⟨map_nonneg _ ha.twist_nonneg,le_rfl⟩
    refine ready_glob ha hk (f := f.relax le) ?_
    rw [testMat,hF,caste]
    exact (Sense.displayX_iff.mp hf).relax le
  · rintro x y a ⟨ha,hk,F,hF,h⟩ w
    refine ⟨(wf_left ..).mpr ha,hk,_,?_,h.left w⟩
    rw [left_mat,hF, Matrix.castInt_kronecker, Matrix.castInt_one]
  · rintro x y a ⟨ha,hk,F,hF,h⟩ w
    refine ⟨(wf_right ..).mpr ha,hk,_,?_,h.right w⟩
    rw [right_mat,hF, Matrix.castInt_kronecker, Matrix.castInt_one]

end

lemma availAt_keeps {a : WAtom x y}
    (ha : a.WF) (hk : a.key = .glob)
    (F : Matrix y.ι x.ι ℤ)
    (hF : a.mat p 1 = F.castInt _)
    (h : Keeps p x y F a.cost.leg) :
    a.op.AvailAt p where
  wfAt := ha.wfAt hk p
  all S σ hσ := by
    apply robust_keeps (a := a.reaxis σ) S (ha.reaxis hσ) (by simp [hk]) F hF
    rw [show (a.reaxis σ).cost.leg = Function.extend σ a.cost.leg 0
      from congrArg LegTwist.leg (cost_reaxis a ⟨σ,hσ⟩)]
    exact h.reaxis hσ (fun _ => hσ.extend_apply ..)
      (fun _ hj => Function.extend_apply' _ _ _ hj)

end WAtom

lemma Keeps.coeff_availAt {F : Matrix y.ι x.ι ℤ} (h : Keeps p x y F 0) :
    (WAtom.coeff x y F).op.AvailAt p :=
  WAtom.availAt_keeps (by simp) rfl F rfl h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
