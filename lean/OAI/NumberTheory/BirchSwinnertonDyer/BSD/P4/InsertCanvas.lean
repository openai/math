module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.GridShot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.SpliceZero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.KeepsMacro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.PartsMatrix

/-!
# White coordinates in the frame of a whole word

In the crossing test we measure the white window output in the
basis of the *whole* representation, to have the scalar walk
available directly (with no appeal to factor prices). We give
the change from the word's tensor-white coordinates, with
restriction and column formulas.

For a positive letter, as in the clients of the leg calculations,
there is no change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory Disk _root_.MeasureTheory MeasureTheory SimpleFunc
namespace WW
variable (w : WW Unit) (p : Nat.Primes) (n : ℕ) (c : ℝ)

def Elastic : Prop := ∃ m : ℕ, (w.coeff.localRep p).DRWeights 0 m

def twirl : MIso w.ι w.ι (phasePeriod p n).A :=
  Classical.epsilon fun u =>
    u.map (phasePeriod p n).incl =
      ((w.coeff.matRep p).phaseEt n c).symm * w.phaseEt p n (fun _ => c)

lemma map_twirl :
    (w.twirl p n c).map (phasePeriod p n).incl =
      ((w.coeff.matRep p).phaseEt n c).symm * w.phaseEt p n (fun _ => c) := by
  let X := w.coeff.localRep p
  let D (j) := w.diskBasis p (fun _ => j)
  have h (j) : X.IsFrame j (D j) := w.isFrame_diskBasis p j
  have descend (j) :=
    (((h j).isDR.isFrame j).sameLattice (h j)).descends.map_of_comm
      (f' := WLoc.ι) (WInt.map p n) (Mer.toWLoc p n)
      (RingHom.ext (fun x => (Mer.toWLoc_of ..).trans (WLoc.ι_map x).symm))
  choose d hd using descend
  refine Classical.epsilon_spec (p := fun u => MIso.map u (phasePeriod p n).incl =
    ((w.coeff.matRep p).phaseEt n c).symm * w.phaseEt p n (fun _ => c)) ?_
  refine ⟨MIso.ofSimple ((freq p c).map d), MIso.simple_ext (fun q => ?_)⟩
  change ((MIso.ofSimple _).map (mapRingHom WLoc.ι)).map _ = _
  rw [MIso.eval_map_simple, MIso.eval_ofSimple, map_apply, hd]
  rw [MIso.map_mul, MIso.map_mul, MIso.map_symm, MIso.map_symm,
    MatRep.phaseEt_eval,phaseEt_eval,MIso.symm_mul,MIso.mul_assoc,MIso.symm_mul_mul]
  rfl

lemma twirl_plus (A : Primary) :
    (WW.atom (.plus A) ()).twirl p n c = 1 := by
  apply MIso.map_injective phasePeriod_injective
  dsimp only
  rw [map_twirl, MIso.map_one]
  exact MIso.symm_mul_self _

lemma hull {I : Type} (w : WW Unit) (i : I) (c : ℝ) : (w.focus i c).axes ⊆ {i} :=
  w.focused_axes_here ..

end WW

namespace Sense
variable {R : Realization} {p : Nat.Primes} {I : Type} (S : Sense R p I)
variable (w : WW Unit) (i : I) (c : ℝ)

lemma canvas_localize (hw : w.Elastic p) :
    ((w.twirl p S.n c).inv * (w.coeff.matRep p).globalShoot S.n c).map S.per.incl =
      ((S.basis (w.focus i c) i)⁻¹).val := by
  obtain ⟨m,h⟩ := hw
  have hg : ((w.coeff.matRep p).globalShoot S.n c).map S.per.incl =
      ((w.coeff.matRep p).phaseEt S.n c).inv := MatRep.DRWeights.globalShoot h _ _
  rw [Matrix.map_mul, ← MIso.inv_map, w.map_twirl, MIso.inv_mul,
    hg, MIso.inv_symm, Matrix.mul_assoc, MIso.val_inv,
    Matrix.mul_one, basis_def, WW.phaseAxis_focus]
  rfl

lemma clears_canvas (hw : w.Elastic p) : (S.basis (w.focus i c))⁻¹.Clears 0 := by
  intro j
  rw [Pi.zero_apply, Pi.inv_apply]
  by_cases h : j = i
  · subst j
    apply Period.Clears.of_map
    rw [pow_zero, one_smul]
    exact S.canvas_localize w i c hw
  · rw [S.unary_basis _ _ (w.hull i c) j h, inv_one, Units.val_one]
    exact Period.Clears.of_map (by rw [Matrix.map_one, pow_zero, one_smul] <;> simp)

end Sense

namespace Repaint
open Category Limits Preadditive
variable {C : Type*} [Category* C] [Preadditive C] {A X : C}
variable {I : Type*} [Fintype I] [DecidableEq I] (P : Parts (fun _ : I => X) A)
variable (M : MIso I I (End X))

/-- Change coordinates by a matrix. -/
def parts : Parts (fun _ : I => X) A where
  ι i := P.lift (fun j => M.inv j i)
  π j := P.desc (fun i => M.val j i)
  ι_π i := by
    rw [P.lift_desc]
    change (M.val * M.inv) i i = 1
    simp
  ι_π_ne {i j} h := by
    rw [P.lift_desc]
    change (M.val * M.inv) j i = 0
    simp [h.symm]
  sum_id := by
    refine ⟨.univ,P.ι_ext (fun i => P.π_ext (fun j => ?_))⟩
    simp only [comp_sum,sum_comp,P.ι_desc_assoc,assoc,P.lift_π,id_comp]
    change (M.inv * M.val) j i = _
    rw [M.inv_val,Matrix.one_apply]
    split
    · subst j; exact (P.ι_π i).symm
    · next h => exact (P.ι_π_ne (Ne.symm h)).symm

lemma parts_one : parts P 1 = P := by
  have hi : (parts P 1).ι = P.ι := by
    funext i
    refine P.π_ext (fun j => ?_)
    simp only [parts,P.lift_π,MIso.inv_one,Matrix.one_apply]
    split
    · subst j; exact (P.ι_π i).symm
    · next h => exact (P.ι_π_ne (Ne.symm h)).symm
  have hp : (parts P 1).π = P.π := by
    funext j
    refine P.ι_ext (fun i => ?_)
    simp only [parts,P.ι_desc,MIso.val_one,Matrix.one_apply]
    split
    · subst j; exact (P.ι_π i).symm
    · next h => exact (P.ι_π_ne (Ne.symm h)).symm
  generalize parts P 1 = Q at *
  cases P; cases Q; congr

variable {P} {B Y : C} {Q : Parts (fun _ : I => Y) B} (N : MIso I I (End Y))

lemma mirror {f g} (h : P.Mirror Q f g)
    (e : ∀ i j, g ≫ N.val i j = M.val i j ≫ g) :
    (parts P M).Mirror (parts Q N) f g := by
  refine (Parts.mirror_iff_π ..).mpr (fun i => P.ι_ext (fun j => ?_))
  rw [parts,parts]
  simp only [h.ι_assoc,P.ι_desc_assoc,Q.ι_desc,e]

end Repaint

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type} [Finite I] [LinearOrder I]
variable (S : Sense R p I) {ps qs : List (Cut (STw p I))}
variable (w : WW Unit) (i : I) (c : ℝ) (bg : Option (Wrd I)) (m : S.Moored ps i)

def canvas : Parts (fun _ : w.ι => S.slot (bg.getD 1) ps)
    (S.slot ((w.focus i c).onRight bg) ps) :=
  Repaint.parts (S.white (w.focus i c) bg (w.hull ..) m)
    ((w.twirl p S.n c).map ((S.sky _).act i (m.live _)))

lemma canvas_eq (A : Primary) :
    S.canvas (.atom (.plus A) ()) i c bg m =
      S.white (.ins (.plus A) i c) bg (by simp) m := by
  rw [canvas, WW.twirl_plus, MIso.map_one, Repaint.parts_one]
  rfl

lemma res_canvas (h : S.Restr ps qs) :
    (S.canvas w i c bg m).Mirror (S.canvas w i c bg (m.res h)) (S.res _ h) (S.res _ h) :=
  Repaint.mirror _ _ ((Parts.mirror_iff_π ..).mpr (S.res_white_π _ bg (w.hull i c) m h))
    (fun _ _ => TowerEnd.res_slot _ _ _ (m.live _) (h _))

lemma canvas_column (hw : w.Elastic p) (j k) :
    QSlot.map ps ((S.addOn (w.focus i c) bg).back0 (S.clears_canvas w i c hw) j) ≫
      (S.canvas w i c bg m).π k =
    (S.sky _).act i (m.live _) ((w.coeff.matRep p).globalShoot S.n c k j) := by
  let P := S.white (w.focus i c) bg (w.hull i c) m
  let α := (S.sky (bg.getD 1)).act i (m.live _)
  let U := w.twirl p S.n c
  let M := (w.coeff.matRep p).globalShoot S.n c
  have h (k) : QSlot.map ps ((S.addOn _ bg).back0 (S.clears_canvas w i c hw) j) ≫ P.π k =
      α ((U.inv * M) k j) :=
    ((S.addOn _ bg).strip i (S.unary_basis _ _ (w.hull i c))).back0_π
      (m.live _) (m.live _) _ j k _ (congrFun (congrFun (S.canvas_localize w i c hw) k) j)
  change _ ≫ P.desc (fun l => α (U.val k l)) = α (M k j)
  rw [P.via]
  simp only [h, P.ι_desc]
  have e : α ((U.val * (U.inv * M)) k j) = α (M k j) := by rw [U.val_inv_mul]
  rw [Matrix.mul_apply,map_sum] at e
  simp only [_root_.map_mul] at e
  exact e

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
