module

import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.ECy.Top
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.SupMul.SupEuler
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
public import OAI.NumberTheory.Langlands.AG.QIdeal.Span
public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.ValEnv
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.FreeRank

/-!
# A persistent-support Euler formula under a valuative hypothesis

We want to use the residual formula relating
* a product for a tuple of functions
* a self-intersection for a section of a line

via a common factor of powers of the functions. The ideal of powers needn't be
principal on the given space; sometimes we only have a valuative comparison.
The formula nevertheless holds on cycles that lift to suitable modifications
(e.g. in top degree).

For the P4 "well" intersection calculation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC SupMul QIdeal

namespace Well

variable {k : Type} [Field k] {X Y : Space k}

/-- For the formula under ValEnv probes: modification principalizing the
combined ideal, then curves through every point. -/
class Inputs (k : Type) [Field k] : Prop where
  changeSpace {X : Space k} (hx : PerfectQP X) (I : QIdeal X) (hi : I.FG)
      (U : Set X.Pt) (hu : IsOpen U) (hg : U ⊆ I.good) :
    ∃ (Y : Space k) (f : Y ⟶ X), PerfectQP Y ∧ PQPProper f ∧ IsoAbove f U ∧
      Dense (ptMap f ⁻¹' U) ∧ ∃ s : Stamp Y, s.Regular ∧ s.ideal = I.pull f
  curve {Y : Space k} (hy : PerfectQP Y) (V : Set Y.Pt) (hv : IsOpen V) (hd : Dense V)
      (p : Y.Pt) :
    ∃ (A : ValEnv k) (y : Y A.R) (q : PrimeSpectrum A.R),
      point y ⊥ ∈ V ∧ point y q = p

/-- Compare ideals on curves generically meeting U. -/
def Agree (U : Set X.Pt) (I J : QIdeal X) : Prop :=
  ∀ (A : ValEnv k) (x : X A.R), point x ⊥ ∈ U → I.val x = J.val x

lemma Agree.pull {U I J} (h : Agree U I J) (f : Y ⟶ X) :
    Agree (ptMap f ⁻¹' U) (I.pull f) (J.pull f) := by
  intro A y hy
  exact h A (f.app y) (by rwa [Set.mem_preimage, ptMap_point] at hy)

open IsLocalRing

def Through (U Z : Set X.Pt) (I J : QIdeal X) : Prop :=
  ∀ (A : ValEnv k) (x : X A.R), point x ⊥ ∈ U → point x (closedPoint _) ∈ Z →
    I.val x = J.val x

lemma Through.pull {U Z I J} (h : Through U Z I J) (f : Y ⟶ X) :
    Through (ptMap f ⁻¹' U) (ptMap f ⁻¹' Z) (I.pull f) (J.pull f) := by
  intro A y hy hZ
  rw [Set.mem_preimage, ptMap_point] at hy hZ
  exact h A _ hy hZ

private def Covers {M : QC X} (t : M ⟶ QC.unit X) (s : Stamp X) (Z : Set X.Pt) : Prop :=
  ∃ g, g ≫ s.e = t ∧ Z ⊆ surjLocus g

private lemma Covers.ideal {M : QC X} {t : M ⟶ QC.unit X} {s : Stamp X}
    (h : Covers t s Set.univ) : imageIdeal t = s.ideal := by
  obtain ⟨g, rfl, hg⟩ := h
  have : Surjective g := fun _ x =>
    (s.L.isLine.isBundle.isFinite.surj_iff g x).mpr fun _ => hg trivial
  exact this.imageIdeal_comp s.e

private lemma Covers.iso {t s : Stamp X} {Z : Set X.Pt}
    (h : Covers t.e s Z) (f : Y ⟶ X) (hf : Set.range (ptMap f) ⊆ Z) :
    Nonempty ((t.pull f).L.sheaf ≅ (s.pull f).L.sheaf) := by
  obtain ⟨g, -, hg⟩ := h
  have hs : Surjective ((QC.pull f).map g) :=
    (s.L.isLine.isBundle.isFinite.surjective_pull_iff g f).mpr
      fun y => hg (hf ⟨y, rfl⟩)
  have : IsIso ((QC.pull f).map g) := by
    apply isIso_of_app_bijective
    intro A y
    exact ⟨(t.L.isLine (f.app y)).injective_of_surjective (s.L.isLine (f.app y))
      (show Function.Surjective (g.appL (f.app y)) from hs y), hs y⟩
  have e := asIso ((QC.pull f).map g)
  exact ⟨e⟩

private lemma covers [Inputs k] (hx : PerfectQP X) {U Z} (hu : IsOpen U) (hd : Dense U)
    (hz : IsClosed Z) (s : Stamp X) (hs : s.Regular) (hg : U ⊆ s.ideal.good)
    {M : QC X} (t : M ⟶ QC.unit X) (ht : imageIdeal t ≤ s.ideal)
    (ha : Through U Z (imageIdeal t) s.ideal) : Covers t s Z := by
  obtain ⟨g, rfl⟩ := hs.factor t ht
  refine ⟨g, rfl, ?_⟩
  intro p hp
  obtain ⟨A, x, q, hx', rfl⟩ := Inputs.curve hx U hu hd p
  have ec := ha A x hx'
    (((specializes_closedPoint q).map (continuous_point x)).mem_closed hz hp)
  have en := (s.ideal.mem_good x ⊥).mp (hg hx')
  obtain ⟨b⟩ := Line.Frame.nonempty s.L x
  rw [s.val_frame b, Ideal.span_singleton_le_iff_mem] at en
  change s.e.app x b.vec ≠ 0 at en
  refine (s.L.isLine.isBundle.isFinite.surj_iff g x).mp ?_ q
  intro v
  have : s.e.app x v ∈ (imageIdeal (g ≫ s.e)).val x := by rw [ec]; exact ⟨v, rfl⟩
  obtain ⟨m, hm⟩ := this
  refine ⟨m, b.coeff_injective (mul_right_cancel₀ en ?_)⟩
  rw [← s.app_frame, ← s.app_frame]
  exact hm

lemma detect [Inputs k] (hx : PerfectQP X) {U} (hu : IsOpen U) (hd : Dense U)
    (s : Stamp X) (hs : s.Regular) (hg : U ⊆ s.ideal.good)
    {M : QC X} (t : M ⟶ QC.unit X) (ht : imageIdeal t ≤ s.ideal)
    (ha : Agree U (imageIdeal t) s.ideal) :
    imageIdeal t = s.ideal := by
  exact (covers hx hu hd isClosed_univ s hs hg t ht (fun A x h _ => ha A x h)).ideal

private lemma covered [Inputs k] (hx : PerfectQP X) {U Z} (hu : IsOpen U) (hz : IsClosed Z)
    (t : Stamp X) (hg : U ⊆ t.ideal.good)
    {M : QC X} (d : M ⟶ QC.unit X) (hd : (imageIdeal d).FG)
    (ha : Through U Z (imageIdeal d) t.ideal) :
    ∃ (Y : Space k) (f : Y ⟶ X), PerfectQP Y ∧ PQPProper f ∧ IsoAbove f U ∧
      Dense (ptMap f ⁻¹' U) ∧ ∃ s : Stamp Y, s.Regular ∧
        Covers ((QC.pull f).map d) s (ptMap f ⁻¹' Z) ∧
        Covers (t.pull f).e s (ptMap f ⁻¹' Z) := by
  have h := hg.trans (good_mono (show t.ideal ≤ imageIdeal d ⊔ t.ideal from le_sup_right))
  obtain ⟨Y, f, hy, hf, hi, hv, s, hs, e⟩ := Inputs.changeSpace hx _ (hd.sup t.fg) U hu h
  have hv' := hu.preimage (continuous_ptMap f)
  have hg' : ptMap f ⁻¹' U ⊆ s.ideal.good := by
    rw [e, good_pull]
    exact Set.preimage_mono h
  have hz' := hz.preimage (continuous_ptMap f)
  have ha' := ha.pull f
  have h1 : Through (ptMap f ⁻¹' U) (ptMap f ⁻¹' Z) ((imageIdeal d).pull f) s.ideal := by
    rw [e, pull_sup]
    intro A y hg hz₀
    rw [val_sup, ha' A y hg hz₀, sup_idem]
  have h2 : Through (ptMap f ⁻¹' U) (ptMap f ⁻¹' Z) (t.pull f).ideal s.ideal :=
    fun A y hg hz₀ ↦ (ha' A y hg hz₀).symm.trans (h1 A y hg hz₀)
  rw [pull_sup] at e
  have e1 := covers hy hv' hv hz' s hs hg' ((QC.pull f).map d) (e.symm ▸ le_sup_left) h1
  have e2 := covers hy hv' hv hz' s hs hg' (t.pull f).e (e.symm ▸ le_sup_right) h2
  exact ⟨Y, f, hy, hf, hi, hv, s, hs, e1, e2⟩

lemma joint [Inputs k] (hx : PerfectQP X) {U} (hu : IsOpen U)
    (t : Stamp X) (hg : U ⊆ t.ideal.good)
    {M : QC X} (d : M ⟶ QC.unit X) (hd : (imageIdeal d).FG)
    (ha : Agree U (imageIdeal d) t.ideal) :
    ∃ (Y : Space k) (f : Y ⟶ X), PerfectQP Y ∧ PQPProper f ∧ IsoAbove f U ∧
      Dense (ptMap f ⁻¹' U) ∧ (t.pull f).Regular ∧ (imageIdeal d).pull f = (t.pull f).ideal := by
  obtain ⟨Y, f, hy, hf, hi, hv, s, hs, e1, e2⟩ :=
    covered hx hu isClosed_univ t hg d hd (fun A x h _ => ha A x h)
  exact ⟨Y, f, hy, hf, hi, hv, hs.transfer e2.ideal, e1.ideal.trans e2.ideal.symm⟩

/-- A comparison valid for probes centered in Z implies that after
modification the lines agree over Z. -/
lemma joint_through [Inputs k] (hx : PerfectQP X) {U Z} (hu : IsOpen U) (hz : IsClosed Z)
    (t d : Stamp X) (hg : U ⊆ t.ideal.good)
    (ha : Through U Z d.ideal t.ideal) :
    ∃ (Y : Space k) (f : Y ⟶ X), PerfectQP Y ∧ PQPProper f ∧ IsoAbove f U ∧
      Dense (ptMap f ⁻¹' U) ∧ ∀ {W} (g : W ⟶ Y), Set.range (ptMap (g ≫ f)) ⊆ Z →
        Nonempty ((d.L.pull (g ≫ f)).sheaf ≅ (t.L.pull (g ≫ f)).sheaf) := by
  obtain ⟨Y, f, hy, hf, hi, hv, s, -, e1, e2⟩ := covered hx hu hz t hg d.e d.fg ha
  refine ⟨Y, f, hy, hf, hi, hv, ?_⟩
  intro W g he
  have he' : Set.range (ptMap g) ⊆ ptMap f ⁻¹' Z := by
    rintro _ ⟨w, rfl⟩
    exact he ⟨w, ptMap_comp ..⟩
  obtain ⟨a⟩ := Covers.iso (t := d.pull f) e1 g he'
  obtain ⟨b⟩ := e2.iso g he'
  exact ⟨a.trans b.symm⟩

variable {ι : Type}

lemma zeros_eq_empty {L : Line X} (r : ι → L.sheaf.Sec)
    (h : Surjective (freeLift r)) (l : List ι) (hl : ∀ i, i ∈ l) :
    zeros r l = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p
  induction p using Pt.inductionField with
  | point K x =>
    intro hp
    have span := (surjective_freeLift r).mp h x
    obtain ⟨b⟩ := Line.Frame.nonempty L x
    have hbot : (⊤ : Submodule (CommAlgCat.of k K) (L.sheaf.obj x)) ≤ ⊥ := by
      rw [← span, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (Sec.zeroSet_field _ x).mp ((mem_zeros ..).mp hp i (hl i))
    have eq : b.vec = 0 := hbot Submodule.mem_top
    have e := b.coeff_vec
    rw [eq, Line.Frame.coeff_zero] at e
    exact zero_ne_one e

lemma makeCommon (L : Line X) (D : L.sheaf.Sec) (hd : (Stamp.ofSec L D).Regular)
    (x : ι → (QC.unit X).Sec) (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (he : QIdeal.span (fun i ↦ x i ^ n i) = (Stamp.ofSec L D).ideal)
    (l : List ι) (hl : ∀ i, i ∈ l) :
    ∃ (r : ι → L.dual.sheaf.Sec), Nonempty (Common L L.dual D x r n) ∧ zeros r l = ∅ := by
  let d := freeLift (fun i ↦ x i ^ n i)
  let q := hd.div d he.le
  let r (i) := Sec.map q (freeGen X i)
  refine ⟨r, ⟨⟨tensorComm _ _ ≪≫ L.evalIso, hn, ?_⟩⟩, zeros_eq_empty _ (L := L.dual)
    (by erw [freeLift_map_gen]; exact hd.surjective_div d he) _ hl⟩
  intro i
  have h : Sec.map (Stamp.ofSec L D).e (r i) = x i ^ n i := by
    erw [show r i = Sec.map (hd.div d he.le) _ from rfl, ← Sec.map_comp, Stamp.Regular.div_e]
    exact freeLift_gen _ i
  rw [← h]
  ext
  rfl

variable [ChowBM k] [Biv (Space k)]
variable [ChartChow k] [ECyAPI k] [ChartDimAPI k]

open locus

lemma lift_top {m : ℤ} (hx : PerfectQP X) (hd : DimLE X m) {U} (hu : IsOpen U)
    (htop : ∀ p, HasDim p m → p ∈ U)
    {f : Y ⟶ X} (hy : PerfectQP Y) (hf : PQPProper f) (hi : IsoAbove f U)
    (hden : Dense (ptMap f ⁻¹' U)) {z : CH X} (hz : z ∈ grade X m) :
    ∃ y : CH Y, push f y = z := by
  have hx' := hx.charted
  have hy' := hy.charted
  let V := ptMap f ⁻¹' U
  have s := locus.pb f U
  have a : OpenImm (incl U) := openImm_onSet hu
  have b : OpenImm (incl V) := openImm_onSet (hu.preimage (continuous_ptMap f))
  have ca := hx'.openImm a
  have cb := hy'.openImm b
  have := hi.base_isIso s (range_ptMap_onSet _).le
  have hd' := cb.dimLE_etale hx' ((OpenImm.of_isIso (preMap f U)).etale.comp a.etale) hd
  have dr : DenseRange (ptMap (incl V)) := hden.mono (range_ptMap_onSet V).ge
  obtain ⟨θ, rfl⟩ := ECy.exists_eval_id hx hz
  obtain ⟨η, e⟩ := ECy.pull_surjective hy' cb b.etale
    (cb.dimLE_dense hy' dr hd') b.injective
    (ECy.pull (preMap f U) (ECy.pull (incl U) θ))
  have h : ECy.push f η = θ := by
    apply ECy.pull_injective hx' ca a.etale hd
      (fun p hp ↦ (range_ptMap_onSet _).ge (htop p hp))
    rw [ECy.pull_push hf a.etale s, e, ECy.push_pull_iso]
  rw [← h, ECy.eval_push hf hx.chart (.id_horiz f)]
  exact ⟨_, rfl⟩

variable [Orientation k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [EulerOnAPI k] [ChernAPI k]

omit [ChartChow k] [ECyAPI k] [ChartDimAPI k] [EulerOnAPI k] [ChernAPI k] in
private lemma base_act (L : Line X) (D : L.sheaf.Sec) {s} (hs : IsClosed s)
    (hd : D.zeroSet ⊆ s) (c : A X) (f : Y ⟶ X) {t} (ht : ptMap f ⁻¹' s = t) :
    (SupMul.act c (eulerOn D s)).base (pbEq f ht) =
      SupMul.act (A.pull f c) (eulerOn (D.pull f) t) := by
  subst t
  rw [← eulerOn_base L.isLine D f hs hd]
  exact Op.thenAs_base _ _ (.id _) (proper hs).rep (.id_vert f) _
    (Category.comp_id _) _

/-- Compare Euler classes on a top-dimensional cycle by the
valuative criterion of common factor. -/
theorem residual [Inputs k] [Finite ι] [Good X] {m : ℤ}
    (hx : PerfectQP X) (hd : DimLE X m) {U} (hu : IsOpen U)
    (htop : ∀ p, HasDim p m → p ∈ U) {z : CH X} (hz : z ∈ grade X m)
    (L : Line X) (D : L.sheaf.Sec) (hg : U ⊆ D.nonvanishing)
    (x : ι → (QC.unit X).Sec) (n : ι → ℕ) (hn : ∀ i, 0 < n i) (l : List ι)
    (hall : ∀ i, i ∈ l) (hl : l ≠ [])
    (ha : Agree U (QIdeal.span (fun i ↦ x i ^ n i)) (Stamp.ofSec L D).ideal)
    (hs : D.zeroSet ⊆ zeros x l) :
    (((l.map n).prod : ℚ) • eulerList x l).eval z =
      (SupMul.act ((-c1 L) ^ (l.length - 1)) (eulerOn D (zeros x l))).eval z := by
  let d := freeLift (fun i ↦ x i ^ n i)
  obtain ⟨Y, f, hy, hf, hi, hv, hD, e⟩ := joint hx hu (Stamp.ofSec L D)
    ((Stamp.good_ofSec L D).symm ▸ hg) d (fg_span _) ha
  obtain ⟨y, rfl⟩ := lift_top hx hd hu htop hy hf hi hv hz
  let X' (i) : (QC.unit Y).Sec := (x i).pull f
  have ep : (fun i ↦ (X' i) ^ n i) = (fun i ↦ (x i ^ n i).pullUnit f) :=
    funext fun _ ↦ (map_pow (Sec.pullAlgHom f) _ _).symm
  obtain ⟨r, ⟨c⟩, hr⟩ := makeCommon (L.pull f) (D.pull f) hD X' n hn (ep.symm ▸ e) l hall
  have := hy.good
  have hp := hf.bproper_of_target hx
  let ee := (zeros_pull x l f).symm
  let sq := pbEq f ee
  suffices ∀ α β : Op (incl (zeros x l)), α.base sq = β.base sq →
      α.eval (push f y) = β.eval (push f y) by
    apply this
    have h1 := (Line.one X).isLine
    have hs' := closed_zeros h1.isBundle x l
    change Op.baseₗ sq (_ • _) = _
    rw [map_smul]
    change _ • Op.base _ _ = _
    erw [base_act L D hs' hs _ f ee, map_pow, map_neg, ← c1_pull, eulerList_pull h1 x l f]
    exact c.residual l hl hr
  intro α β e
  have nh (γ : Op (incl (zeros x l))) :=
    γ.natural sq (.id_horiz _) hp (Category.comp_id _) (Category.comp_id _) sq.w y
  refine (nh α).trans (Eq.trans ?_ (nh β).symm)
  rw [← α.base_eval sq, ← β.base_eval sq, e]

end Well
end OAI.NumberTheory.Langlands.AG
