module

public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import Mathlib.Topology.NoetherianSpace
public import OAI.NumberTheory.Langlands.AG.QIdeal.Ops
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.QIdeal.Defines.DefinedRange
import OAI.NumberTheory.Langlands.AG.QIdealDescent

/-!
# Thickening a closed branch by a finite type quasi-coherent ideal

On V affine fp over X, with noetherian topology (also on its pair space)
and all ideals approximable from below by FG, any closed Z ↪ V mapping
as a branch to X thickens to an fp one. On pair space, remove the
off-diagonal of Z; on that open, the two pulled ideals sum to at least
the diagonal ideal. By fp-ness of the diagonal this persists already on
some FG subideal of Z's ideal, which we can arrange defines the same
locus. Thus its subscheme W also has open diagonal, and is finite by
UC.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Branch.Thicken

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

public abbrev Slice (I : QIdeal X) := {J : QIdeal X // J ≤ I ∧ J.FG}
@[expose] public def Approximable (X : Space k) : Prop :=
  ∀ I : QIdeal X, (⨆ J : Slice I, J.val) = I

@[expose] public def Holds (I J : QIdeal X) (x : X.Pt) : Prop :=
  ∃ (A : CommAlgCat.{0} k) (u : X A), IsChart u ∧ x ∈ Set.range (point u) ∧ I.val u ≤ J.val u

set_option backward.isDefEq.respectTransparency.types false in
public lemma check {I J : QIdeal X} (h : ∀ x, Holds I J x) : I ≤ J := by
  choose A u hu hm he using h
  have hj : ZarJoint (fun x => ofPoint (u x)) :=
    .of_open hu fun x => ⟨x, (range_ptMap_ofPoint _).symm.subset (hm x)⟩
  refine hj.fpqc.ideal_le (fun x => QIdeal.le_def.mpr (fun _ y => ?_))
  rw [QIdeal.val_pull, QIdeal.val_pull, ofPoint_app, I.naturality, J.naturality]
  apply Ideal.map_mono
  exact he x

lemma compact [IsScheme X] [CompactSpace X.Pt] {I : QIdeal X} (hf : I.FG)
    {ι : Type*} [Nonempty ι] (J : ι → QIdeal X) (d : Directed (· ≤ ·) J)
    (h : I ≤ ⨆ i, J i) : ∃ i, I ≤ J i := by
  let s i := {x | Holds I (J i) x}
  obtain ⟨i, hi⟩ : ∃ i, Set.univ ⊆ s i := isCompact_univ.elim_directed_cover s
    (fun i => by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨A, u, hu, hm, he⟩
      exact ⟨Set.range (point u), fun _ h => ⟨A, u, hu, h, he⟩,
        by rw [← range_ptMap_ofPoint]; exact hu.isOpen, hm⟩)
    (by
      intro x _
      obtain ⟨A, u, hu, hm⟩ := IsScheme.exists_chart x
      have hc := (isCompactElement_iff_le_of_directed_sSup_le _).mp
        ((Submodule.fg_iff_compact _).mp (hf u))
      have dd : Directed (· ≤ ·) (fun i => (J i).val u) := fun a b =>
        (d a b).imp fun _ h => ⟨QIdeal.le_def.mp h.1 u, QIdeal.le_def.mp h.2 u⟩
      have hx := QIdeal.le_def.mp h u
      rw [QIdeal.val_iSup] at hx
      obtain ⟨_, ⟨i, rfl⟩, he⟩ := hc _ (Set.range_nonempty _) dd.directedOn_range hx
      exact Set.mem_iUnion.mpr ⟨i, A, u, hu, hm, he⟩)
    (by
      have mono i j (h : J i ≤ J j) : s i ⊆ s j := by
        rintro x ⟨A, u, hu, hm, he⟩
        exact ⟨A, u, hu, hm, he.trans (QIdeal.le_def.mp h u)⟩
      exact fun a b => (d a b).imp fun _ h => ⟨mono _ _ h.1, mono _ _ h.2⟩)
  exact ⟨i, check (fun _ => hi (Set.mem_univ _))⟩

lemma fg_iff [IsScheme Y] {g : X ⟶ Y} {I : QIdeal Y} (h : I.Defines g) :
    I.FG ↔ FinitePresentation g := by
  constructor
  · intro hf
    refine TargetLocal.of_chart FinitePresentation h.closedImm.representable.relZariski ?_
    intro A y _
    obtain ⟨B, φ, i, sq⟩ := h.closedImm.affine.exists_sq (ofPoint y)
    apply BaseStable.factor FinitePresentation sq _ (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)
    refine (finitePresentation_spec _).mpr
      (.of_surjective _ ((closedImm_spec φ).mp (h.closedImm.base sq)) ?_)
    exact (h.val_ker y sq) ▸ hf y
  · intro hp A y
    obtain ⟨B, φ, i, sq⟩ := h.closedImm.affine.exists_sq (ofPoint y)
    let := φ.hom.toAlgebra
    have : Algebra.FinitePresentation A B := (finitePresentation_spec _).mp (hp.base sq)
    rw [h.val_ker y sq]
    exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B)
      ((closedImm_spec φ).mp (h.closedImm.base sq))


variable {Z : Space k} {j : Z ⟶ Y} {v : Y ⟶ X} {I : QIdeal Y}

def pairIdeal (U : Set (pb v v).Pt) (I : QIdeal Y) : QIdeal ((pb v v).onSet U).space :=
  I.pull (((pb v v).onSet U).ι ≫ pb.fst _ _) ⊔ I.pull (((pb v v).onSet U).ι ≫ pb.snd _ _)

variable {D : QIdeal (pb v v)}

abbrev Inside (D : QIdeal (pb v v)) (U : Set (pb v v).Pt) (I : QIdeal Y) :=
  D.pull ((pb v v).onSet U).ι ≤ pairIdeal U I

abbrev pairMap (v : Y ⟶ X) (j : Z ⟶ Y) :=
  diagMap (show j ≫ v = (j ≫ v) ≫ 𝟙 _ by simp)

lemma start (hv : Separated v) (hD : D.Defines (Space.diagonal v))
    (hi : I.Defines j) (hb : Branch (j ≫ v)) :
    ∃ U : Set (pb v v).Pt, IsOpen U ∧
      Set.range (ptMap (Space.diagonal v)) ⊆ U ∧ Inside D U I := by
  let s := Set.range (ptMap (Space.diagonal (j ≫ v)))
  let U := (ptMap (pairMap v j) '' sᶜ)ᶜ
  have sep : UniversallyClosed (pairMap v j) :=
    .of_comp (g := pb.fst v v)
      (show UniversallyClosed (pb.fst _ _ ≫ j) from
        (hb.finiteMap.pb_fst _).universallyClosed.comp hi.closedImm.finiteMap.universallyClosed)
      (hv.pb_fst _)
  refine ⟨U, (sep.isClosedMap _ hb.diagonal.isOpen.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · intro p hp
    rintro ⟨q, hq, rfl⟩
    exact hq ((diag_sq (show j ≫ v = (j ≫ v) ≫ 𝟙 _ by simp)
      (fun e _ => (Space.mono_iff_injective _).mp hi.mono _ e)).flip.range_ptMap.symm.subset hp)
  · apply QIdeal.zeros_le_iff.mp
    rintro A ⟨⟨⟨x, y⟩, e⟩, hu⟩ h
    obtain ⟨hx, hy⟩ := sup_eq_bot_iff.mp (show I.val x ⊔ I.val y = ⊥ from h)
    obtain ⟨a, rfl⟩ := (hi.mem x).mpr hx
    obtain ⟨b, rfl⟩ := (hi.mem y).mpr hy
    obtain ⟨z, hz⟩ := hb.diagonal.exists_lift_point ⟨(a, b), e⟩
      (fun p => by
        by_contra hn
        exact hu p ⟨_, hn, rfl⟩)
    obtain rfl : a = b := (congrArg (fun t => t.1.1) hz).symm.trans (congrArg (fun t => t.1.2) hz)
    exact (hD.mem _).mp ⟨_, rfl⟩

lemma finish (hD : D.Defines (Space.diagonal v)) (hi : I.Defines j)
    {U} (ho : IsOpen U) (hu : Set.range (ptMap (Space.diagonal v)) ⊆ U) (h : Inside D U I) :
    OpenImm (Space.diagonal (j ≫ v)) := by
  have : Mono (Space.diagonal (j ≫ v)) :=
    (Space.mono_iff_injective _).mpr fun _ => diagonal_injective _
  refine OpenImm.of_open _ (ho.preimage (continuous_ptMap (pairMap v j))) ?_
  intro A p
  constructor
  · rintro ⟨x, rfl⟩ q
    exact hu ⟨point (j.app x) q, rfl⟩
  · intro hp
    obtain ⟨⟨a, b⟩, e⟩ := p
    let t : pb v v A := ⟨(j.app a, j.app b), e⟩
    have hx (x) := (hi.mem (A := A) _).mp ⟨x, rfl⟩
    have hd : D.val t = ⊥ :=
      QIdeal.zeros_le_iff.mpr h (x := ⟨t, hp⟩) (sup_eq_bot_iff.mpr ⟨hx a, hx b⟩)
    obtain ⟨z, hz⟩ := (hD.mem t).mpr hd
    obtain rfl : a = b := (Space.mono_iff_injective _).mp hi.mono _
      ((congrArg (fun t => t.1.1) hz).symm.trans (congrArg (fun t => t.1.2) hz))
    exact ⟨_, rfl⟩


open TopologicalSpace

lemma chooseSlice [NoetherianSpace Y.Pt] [NoetherianSpace (pb v v).Pt] [IsScheme (pb v v)]
    (ap : Approximable Y) (d : D.FG)
    {U} (ho : IsOpen U) (h : Inside D U I) :
    ∃ J : Slice I, I.vanishing = J.val.vanishing ∧ Inside D U J.val := by
  have : Nonempty (Slice I) := ⟨⊥, bot_le, fun _ _ => Submodule.fg_bot⟩
  let union (a b : Slice I) : Slice I :=
    ⟨a.val ⊔ b.val, sup_le a.2.1 b.2.1, a.2.2.sup b.2.2⟩
  obtain ⟨a, ha⟩ := (NoetherianSpace.isCompact I.good).elim_directed_cover
    (fun j : Slice I => j.val.good) (fun _ => QIdeal.isOpen_good _)
    (by rw [← QIdeal.good_iSup, ap])
    (fun a b => ⟨union a b, QIdeal.good_mono le_sup_left, QIdeal.good_mono le_sup_right⟩)
  have o := openImm_onSet ho
  have := o.representable.scheme
  have : CompactSpace ((pb v v).onSet U).space.Pt :=
    ⟨o.pt.isCompact_iff.mpr (NoetherianSpace.isCompact _)⟩
  have m : Monotone (pairIdeal U) :=
    fun _ _ e => sup_le_sup (QIdeal.pull_mono _ e) (QIdeal.pull_mono _ e)
  obtain ⟨b, hb⟩ := compact (d.pull ((pb v v).onSet U).ι) (fun j : Slice I => pairIdeal U j.val)
    (fun a b => ⟨union a b, m le_sup_left, m le_sup_right⟩)
    (by simpa only [pairIdeal, iSup_sup_eq, ← QIdeal.pull_iSup, ap I, Inside] using h)
  exact ⟨union a b, compl_injective (Set.Subset.antisymm
    (ha.trans (QIdeal.good_mono le_sup_left)) (QIdeal.good_mono (union a b).2.1)),
    hb.trans (m le_sup_right)⟩

public lemma thicken [NoetherianSpace Y.Pt] [NoetherianSpace (pb v v).Pt] [IsScheme X]
    (va : Affine v) (vp : FinitePresentation v) (ap : Approximable Y)
    (hj : ClosedImm j) (hb : Branch (j ≫ v)) :
    ∃ (W : Space k) (a : Z ⟶ W) (w : W ⟶ Y), a ≫ w = j ∧
      Function.Surjective (ptMap a) ∧ ClosedImm w ∧ FinitePresentation w ∧
      Branch (w ≫ v) := by
  have vs := va.separated
  have fst := pb.isPullback v v
  have := va.representable.scheme
  have := (va.base fst).representable.scheme
  obtain ⟨I, hi⟩ := hj.exists_ideal
  obtain ⟨D, hd⟩ := vs.diagonal.exists_ideal
  have dg : D.FG := by
    apply (fg_iff hd).mpr
    apply FinitePresentation.of_comp _
      (vp.pb_fst v).finiteType.locallyFiniteType (vp.pb_fst v).quasiSeparated
    exact FinitePresentation.of_isIso (𝟙 _)
  obtain ⟨U, ho, hu, h⟩ := start vs hd hi hb
  obtain ⟨⟨J, hj', fg⟩, he, h'⟩ := chooseSlice ap dg ho h
  have qw := J.defines_zeros
  obtain ⟨a, ha⟩ := (qw.lift j).mpr (le_bot_iff.mp ((QIdeal.pull_mono j hj').trans
    ((hi.lift j).mp ⟨𝟙 _, Category.id_comp _⟩).le))
  have sur : Function.Surjective (ptMap a) := by
    have rg : Set.range (ptMap j) = Set.range (ptMap J.zeros.ι) := by
      rw [hi.pt_range, qw.pt_range]
      exact he
    intro p
    obtain ⟨q, hq⟩ := rg.symm.subset (Set.mem_range_self p)
    exact ⟨q, qw.closedImm.pt.injective (by rw [← ptMap_comp, ha, hq])⟩
  have fp := (fg_iff qw).mp fg
  have uc : UniversallyClosed (J.zeros.ι ≫ v) :=
    .of_surjective (by rw [← Category.assoc, ha]; exact hb.finiteMap.universallyClosed) sur
  exact ⟨_, a, _, ha, sur, qw.closedImm, fp,
    (uc.integralMap (qw.closedImm.affine.comp va)).finiteMap_of
      (fp.comp vp).finiteType.locallyFiniteType, finish hd qw ho hu h'⟩

end OAI.NumberTheory.Langlands.AG.Branch.Thicken
