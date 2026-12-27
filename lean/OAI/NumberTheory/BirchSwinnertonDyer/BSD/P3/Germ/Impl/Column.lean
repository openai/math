module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Pivot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.ColumnDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.FilteredEntropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
open _root_.CategoryTheory CategoryTheory Limits Vol Vol.Ban Precision
open TopologicalSpace ArcCat PV

variable {S : Probe.{0}} [S.Saturated] {U : Opens ℂ} (i : Index) {D : Disk} {P Q : Idx}
  {A B : ArcCat U S} (f : A ⟶ B)

/-- Closure of the union of kernels going forward. -/
def dead (P : Charts D) : (M P.val f).Space :=
  ⨆ Q : Charts D, ⨆ a : P ⟶ Q, Ban.ker (mmove f (into_of_le a.le))

namespace Fine
variable {f} (m : Fine f)
include m

lemma asSub_dead (P : Charts D) (hp : P.val.disk.set ⊆ U) :
    asSub i (dead f P) = kernelSubobject (Germs.ι P.property (MD i f)) := by
  have e := Probe.kernel_comp_colimit (i := P)
    (Germs.isColimit D (MD i f)) (𝟙 _)
  simp only [Category.id_comp, Functor.comp_map, MD_map] at e
  rw [dead, iSup_sigma', asSub_iSup i (m.finite hp), iSup_sigma]
  refine Eq.trans ?_ e.symm
  exact iSup_congr fun _ => iSup_congr fun _ => (kernel_map i (m.finite hp) _).symm

end Fine

lemma forward_mmove (h : Into P Q) (n : ℕ) :
    ∃ g, forward P f n ≫ mmove f h = mmove f h ≫ g := by
  let step := P.relC Q • 𝟙 _ + (P.relR Q : ℂ) • forward Q f 1
  have e : forward P f 1 ≫ mmove f h = mmove f h ≫ step := by
    rw [← cancel_epi (K P f).π, π_forward_assoc, π_mmove, shift_one_move_assoc h, π_mmove_assoc]
    simp [step, aff, π_forward]
  induction n with
  | zero =>
    use 𝟙 _
    rw [forward_zero,Category.id_comp,Category.comp_id]
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g ≫ step, ?_⟩
    rw [forward_add, Category.assoc, e, ← Category.assoc,hg, Category.assoc]

lemma dead_forward (P : Charts D) (n : ℕ) :
    (dead f P).push (forward P.val f n) ≤ dead f P := by
  simp only [dead, Space.push_iSup]
  refine iSup_mono fun Q => iSup_mono fun a => ?_
  obtain ⟨_,e⟩ := forward_mmove f (into_of_le a.le) n
  rw [Space.push_le_iff_le_pull, ← Ban.ker_comp, e]
  rw [Ban.ker_comp]
  simpa using Space.pull_mono (mmove f (into_of_le a.le)) (show ⊥ ≤ Ban.ker _ from bot_le)

variable {W : Ban ℝ S} (hW : W.Finite) (h : ArcCat.of W.complex ⟶ B)

def term (P : Idx) : W ⟶ (M P f).real := W.ofRe ≫ (col P h ≫ (K P f).π).real

@[reassoc] lemma term_move (hp : Guard P h) (k : Into P Q) :
    term f h P ≫ (mmove f k).real = term f h Q := by
  rw [term, Category.assoc, ← Ban.comp_real, Category.assoc,
    π_mmove, hp.col_move_assoc k]
  rfl

/-- Candidate real kernel. -/
def realKer (D : Disk) : W.Space :=
  ⨆ P : {P : Idx // P.Over D ∧ P.disk.set ⊆ U}, Ban.ker (term f h P.val)

lemma antitone_realKer : Antitone (realKer f h) :=
  fun _ _ he => iSup_le fun P => le_iSup_of_le ⟨_,P.2.1.mono he,P.2.2⟩ le_rfl

lemma shrink {J : Type*} [Nonempty J] {E : J → Disk}
    (hd : Directed (· ≥ ·) E) (he : (⋂ j, (E j).set) = D.set) :
    realKer f h D = ⨆ j, realKer f h (E j) := by
  refine le_antisymm ?_ (iSup_le fun j => antitone_realKer f h
    (Disk.le_iff_subset.mpr (he.ge.trans (Set.iInter_subset _ j))))
  refine iSup_le fun P => ?_
  obtain ⟨j,hp⟩ := P.2.1.some hd he.le
  exact le_iSup₂_of_le j ⟨_,hp,P.2.2⟩ le_rfl

lemma term_dead (hh : Column h) (P : Charts D) (hp : P.val.disk.set ⊆ U) :
    realKer f h D ≤ Ban.ker (term f h P.val ≫ (dead f P).π.real) := by
  refine iSup_le fun Q => ?_
  let Q' : Charts D := ⟨Q.val,Q.2.1⟩
  obtain ⟨R,k,l⟩ := exists_ge_ge P Q'
  let e := into_of_le k
  refine le_trans (b := Ban.ker (term f h R.val)) ?_ ?_
  · rw [← term_move f h ⟨Q.2.2,hh⟩ (into_of_le l), Ban.le_ker_iff]
    rw [ker_ι_comp_assoc,zero_comp]
  · rw [← term_move f h ⟨hp,hh⟩ e,Ban.ker_comp,Ban.ker_comp]
    apply Space.pull_mono
    rw [Ban.ker_real,Ban.ker_real,Space.ker_π]
    have hk : Ban.ker (mmove f e) ≤ dead f P := le_iSup₂_of_le R (homOfLE k) le_rfl
    exact hk

lemma col_range (hh : Column h) (P : Charts D) (hp : P.val.disk.set ⊆ U) :
    range ((realKer f h D).ι.complex ≫ col P.val h ≫ (K P.val f).π) ≤ dead f P := by
  apply (Space.comp_π_eq_zero_iff ..).mp
  apply complex_hom_ext
  simpa [term, ofRe_complex_assoc] using Ban.le_ker_iff.mp (term_dead f h hh P hp)

variable (ht : Tame (realKer f h D).ι.complex)

lemma poly_range (hh : Column h) (P : Charts D) (hp : P.val.disk.set ⊆ U) (n : ℕ) :
    jAt P.val n (Entire.const ht) ≫ poly P.val h n ≫ (K P.val f).π ≫
      (dead f P).π = 0 := by
  apply pi_ext'
  intro j
  rw [jAt_const, ι_mapPi_assoc, ι_poly_assoc, ← π_forward_assoc, comp_zero]
  simp only [← Category.assoc]
  rw [Space.comp_π_eq_zero_iff, range_comp]
  refine (Space.push_mono _ ?_).trans (dead_forward ..)
  rw [Category.assoc]
  exact col_range f h hh P hp

/-- The column map to the cokernel on real constants. -/
def realTo (hd : D.set ⊆ U) :
    (asFunctor i).obj W ⟶ cokernel ((sheaf i D hd).map f) :=
  asOfRe i W ≫ const i D (Entire.of W.complex) ≫
    (sheaf i D hd).map h ≫ cokernel.π _

namespace Lens

variable {f h} (m : Lens f)

abbrev realKernel (h : ArcCat.of W.complex ⟶ B) (D : Disk) :=
  realKer m.upstairs h D

variable (hd : D.set ⊆ U) (hh : Column h)
include hh

lemma realTo_comparison (a : P.Over D) (hp : P.disk.set ⊆ U) :
    realTo i f h hd ≫ (m.comparison i hd).hom =
      (asFunctor i).map (term m.upstairs h P) ≫ Germs.ι a (MD i m.upstairs) := by
  have e : constJet i P (Entire.of W.complex) ≫ asMap i (good_poly P h) =
      (asFunctor i).map (col P h) := by
    rw [constJet_def, ← asMap_comp, asFunctor_map]
    exact asMap_congr fun _ => by simp [ι_poly]
  rw [realTo, ← constJet_ι i a, ι_app]
  simp only [Category.assoc]
  rw [m.comparison_hom,ι_project_sheaf i m.upstairs hd hh a hp]
  rw [← Category.assoc (constJet ..), e, ← Category.assoc ((asFunctor i).map _),
    ← Functor.map_comp, term, Functor.map_comp _ W.ofRe, Category.assoc]
  rfl

open _root_.CategoryTheory.Subobject CategoryTheory.Subobject

include hW in
theorem realKernel_eq :
    asSub i (m.realKernel h D) = kernelSubobject (realTo i f h hd) := by
  rw [← kernelSubobject_comp_mono (realTo i f h hd) (m.comparison i hd).hom,
    realKernel, realKer, asSub_iSup i hW]
  simp_rw [← kernel_map i hW]
  refine le_antisymm (iSup_le fun P => ?_) ?_
  · simp only [m.realTo_comparison i hd hh P.2.1 P.2.2]
    exact kernelSubobject_comp_le ..
  let R := Classical.arbitrary (Charts D)
  obtain ⟨P,a,hp,-⟩ := common hd R.property R.property
  simp only [m.realTo_comparison i hd hh a hp]
  refine (Probe.kernel_comp_colimit (i := (⟨P,a⟩ : Charts D))
    (Germs.isColimit D (MD i m.upstairs)) _).trans_le (iSup₂_le fun Q e => ?_)
  rw [Functor.comp_map, MD_map]
  have q := into_of_le e.le
  refine le_iSup_of_le
    (⟨Q.val,Q.property,q.subset.trans hp⟩ : {Q : Idx // Q.Over D ∧ Q.disk.set ⊆ U}) ?_
  have E : (asFunctor i).map (term m.upstairs h P) ≫
      (asFunctor i).map (mmove m.upstairs q).real =
      (asFunctor i).map (term m.upstairs h Q.val) := by
    rw [← term_move m.upstairs h ⟨hp,hh⟩ q, Functor.map_comp]
  exact (congrArg (fun x => kernelSubobject x) E).le

open SharedCat in
omit hh in
private lemma rank_bound (H : W.Space) {Y : (i.site S).RAb}
    (q : (asFunctor i).obj W ⟶ Y) (hq : asSub i H = kernelSubobject q) :
    H.quot.rank ≤ elen Y := by
  have eq : erk ((asFunctor i).map H.π) = erk q := by
    rw [← Category.id_comp ((asFunctor i).map H.π),← Category.id_comp q,
      erk_comp_eq_edefect, erk_comp_eq_edefect, kernel_map_π,hq]
  rw [erk_of_epi, elen_obj] at eq
  exact eq.le.trans (erk_le_elen_target _)

include hW hh hd in
lemma realKernel_rank :
    (m.realKernel h D).quot.rank ≤ m.fine.w D.set := by
  exact (rank_bound default _ _ (m.realKernel_eq default hW hd hh)).trans
    (m.pivot default hd).2.le

theorem realKernel_zero (ht : Tame (m.realKernel h D).ι.complex) :
    (O i D).map (Entire.const ht) ≫
      (sheaf i D hd).map h ≫ cokernel.π ((sheaf i D hd).map f) = 0 := by
  rw [← cancel_mono (m.comparison i hd).hom, Category.assoc, Category.assoc, zero_comp,
    m.comparison_hom]
  refine glob_ext (A := ArcCat.of _) i hd ?_
  intro P a hp
  rw [leg, ← NatTrans.naturality_assoc, ι_app, ι_project_sheaf _ _ _ hh a hp, comp_zero,
    ← Category.assoc, ← Category.assoc]
  rw [← image_le_kernel_iff, ← m.fine.asSub_dead i ⟨P,a⟩ hp, ← kernel_map_π, image_le_kernel_iff]
  simp only [Category.assoc, asJet_map, asFunctor_map, ← asMap_comp]
  exact (asMap_congr fun _ => poly_range m.upstairs h ht hh ⟨P,a⟩ hp _).trans (asMap_zero ..)

end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
