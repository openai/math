module
public import OAI.NumberTheory.Langlands.AG.ByList
import OAI.NumberTheory.Langlands.AG.Immersion

public import OAI.NumberTheory.Langlands.AG.ModelIdeal
public import OAI.NumberTheory.Langlands.AG.Extra
public import OAI.NumberTheory.Langlands.AG.DescentAPI
import OAI.NumberTheory.Langlands.AG.Patching
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.Bears

/-! # Patch local height models via the universal property -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open QIdeal VHeight

variable {k : Type} [Field k] {X : Space k}
variable {ι : Type*} {U : ι → Space k} {f : ∀ i, U i ⟶ X}

lemma VHeight.Regular.etale_eq {G : GD X} {t : Parameter G} {h h' : VHeight t}
    (r : h.Regular) (r' : h'.Regular)
    (c : FpqcJoint f) (he : ∀ i, Etale (f i))
    (e : ∀ i, h.over (f i) = h'.over (f i)) :
    h = h' := by
  funext A ⟨x, hx⟩
  obtain ⟨i, y, ey⟩ := c.pt (point x (IsLocalRing.closedPoint _))
  obtain ⟨B, j, b, eb, -⟩ := A.etale_ext (he i) x y ey
  have hb : t.val ((f i).app b) ≠ 0 := by
    rw [eb, ← t.map]; exact j.ne_r hx
  rw [r.map j eb.symm hx hb, r'.map j eb.symm hx hb]
  exact congrFun (congrFun (e i) B) ⟨b, hb⟩

variable [ChartedAPI k] [BlowupAPI]

private lemma stamp_desc {I : QIdeal X} (hx : Charted X) (fg : I.FG) (d : Dense I.good)
    (c : FpqcJoint f) (hu : ∀ i, Charted (U i)) (he : ∀ i, Etale (f i))
    (p : ∀ i, (I.pull (f i)).Principal) :
    ∃ D : Stamp X, D.ideal = I := by
  obtain ⟨Y, g, hg⟩ := hx.exists_blowup fg
  have := hx.fpqcSheaf
  have := hg.domain.fpqcSheaf
  choose a ea _ using fun i => hg.universal (f i) (hu i).blowTest (p i)
    (by rw [QIdeal.good_pull]; exact d.preimage (he i).etOpenMap)
  have compat (i j : ι) : pb.fst (f i) (f j) ≫ a i = pb.snd _ _ ≫ a j :=
    hg.hom_ext (by rw [Category.assoc, Category.assoc, ea, ea, (pb.isPullback ..).w])
      ((hu i).pb (hu j) hx _ _).blowTest (by
        rw [Category.assoc, ea, QIdeal.good_pull]
        exact d.preimage (((he j).base (pb.isPullback ..).flip).comp (he i)).etOpenMap)
  obtain ⟨b, eb, -⟩ := (relFpqc g).exists_desc (g := 𝟙 X) c a
    (fun i => (ea i).trans (Category.comp_id _).symm) compat
  obtain ⟨E, eE, -⟩ := hg.exists_stamp
  exact ⟨E.pull b, show E.ideal.pull b = I from by rw [eE, ← QIdeal.pull_comp, eb]; rfl⟩

namespace VHeight

variable [RowsAPI k] {G : GD X} {t : Parameter G} {h : VHeight t}

lemma Seal.descend (hx : Charted X) (hn : NormalP X) (d : Dense t.genSet) (r : h.Regular)
    (c : FpqcJoint f) (hu : ∀ i, Charted (U i)) (he : ∀ i, Etale (f i))
    (l : ∀ i, ∃ D, Seal (h.over (f i)) D) :
    ∃ D, Seal h D := by
  choose D s using l
  have ss (i) {Y} (a : Y ⟶ U i) : Seal (h.over (a ≫ f i)) ((D i).pull a) := (s i).over a
  have compat (i j : ι) : ((D i).ideal.pull (pb.fst (f i) (f j))) =
      (D j).ideal.pull (pb.snd _ _) := by
    let sq := pb.isPullback (f i) (f j)
    have et := ((he j).base sq.flip).comp (he i)
    exact (ss i _).eq_ideal (D := (D i).pull _) (C := (D j).pull _)
      (by rw [sq.w]; exact ss j _) ((hu i).pb (hu j) hx _ _) (hn.etale et)
      (by rw [t.over_gen]; exact d.preimage et.etOpenMap)
  obtain ⟨I, e⟩ := c.exists_ideal_pb _ compat
  have v : t.genSet ⊆ I.good := by
    intro x
    obtain ⟨i, y, rfl⟩ := c.pt x
    have sub := (s i).vertical
    rw [t.over_gen, ← e, QIdeal.good_pull] at sub
    exact sub (a := y)
  have fg := c.ideal_fg (I := I) (fun i => by rw [e]; exact (D i).fg)
  obtain ⟨E, rfl⟩ := stamp_desc hx fg (d.mono v) c hu he
    (fun i => by rw [e]; exact (D i).principal)
  have sub : E.ideal.vanishing ⊆ t.sec.zeroSet := Set.compl_subset_compl.mp v
  refine ⟨E, v, (ofIdeal_regular fg sub).etale_eq r c he (fun i => ?_)⟩
  change ofIdeal _ (E.ideal.pull (f i)) = _
  rw [e]
  exact (s i).heq

variable [AmpleAPI] [ChartedNormalizationAPI k]
variable {V : ι → Space k} {g : ∀ i, V i ⟶ U i}

omit [BlowupAPI] in
private lemma transition (hx : Charted X) (cu : ∀ i, PQPChart (f i))
    (m : ∀ i, (h.over (f i)).IsModel (g i)) (i j) :
    ∃ b, b ≫ g j = pb.snd (g i ≫ f i) (f j) := by
  let a := pb.fst (g i ≫ f i) (f j)
  let b := pb.snd (g i ≫ f i) (f j)
  have sq : IsPullback a b _ _ := pb.isPullback ..
  have e := (cu j).etale.base sq.flip
  have uj := (cu j).domain.charted
  have cw := (m i).charted.pb uj hx (g i ≫ f i) (f j)
  have d : Dense (t.over (g i ≫ f i)).genSet := by
    change Dense ((t.over (f i)).over (g i)).genSet
    rw [Parameter.over_gen]; exact (m i).dense
  have dd : Dense (t.over (b ≫ f j)).genSet := by
    rw [← sq.w]
    change Dense ((t.over (g i ≫ f i)).over a).genSet
    rw [Parameter.over_gen]; exact d.preimage e.etOpenMap
  have r : Represented (h.over (b ≫ f j)) := by
    rw [← sq.w]
    exact (m i).polarized.represented.pull
      (((t.over (f i)).over (g i)).over_away a)
  exact ((m j).modelLift uj cw ((m i).normal.etale e) dd ((t.over (f j)).over_away b) r).exists

variable [AmpleDescent] [ChartedExtra k] [Finite ι]

theorem patchModel (hx : Charted X) (hr : h.Regular) (c : FpqcJoint f)
    (cu : ∀ i, PQPChart (f i)) (m : ∀ i, (h.over (f i)).IsModel (g i))
    (s : ∀ i, ∃ D, Seal ((h.over (f i)).over (g i)) D) :
    ∃ (Y : Space k) (a : Y ⟶ X), h.IsModel a := by
  have := hx.fpqcSheaf
  have : ∀ i, FpqcSheaf (V i) := fun i => (m i).charted.fpqcSheaf
  obtain ⟨Y, a, sh, n, iso, d, b, sq⟩ := NormalP.patch (s := t.genSet) c (fun i => (cu i).etale)
    (fun i => (m i).proper.separated) (fun i => (m i).normal)
    (fun i => by rw [← t.over_gen]; exact (m i).iso)
    (fun i => by rw [← t.over_gen]; exact (m i).dense)
    (transition hx cu m)
  have hs := FpqcLocal.of_joint Separated (relFpqc a) c (fun i =>
    BaseStable.factor _ (sq i) (m i).proper.separated (pb.isPullback ..) _ (Category.id_comp _))
  have hc := FpqcLocal.of_joint UniversallyClosed (relFpqc a) c (fun i =>
    BaseStable.factor _ (sq i) (m i).proper.universallyClosed (pb.isPullback ..) _ (Category.id_comp _))
  have vb (i) : PQPChart (b i) :=
    ⟨(m i).proper.rep.domain (cu i).domain, (cu i).etale.base (sq i).flip⟩
  have bc : FpqcJoint b := c.base (fun i => (sq i).flip)
  have hy : Charted Y := by
    obtain ⟨_, _, pqp, -⟩ := hx.atlas
    obtain ⟨p, _, _, _, -⟩ := pqp.domain
    refine Charted.of_charts p sh
      (Diag.comp Immersion hs.diagonal.immersion hx.diagonal) ⟨?_⟩ (fun y => ?_)
    · have ranges : ⋃ i, Set.range (ptMap (b i)) = Set.univ :=
        Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (bc.pt y)
      rw [← ranges]
      exact isCompact_iUnion fun i => by
        have := (vb i).domain.qcSepScheme
        exact isCompact_range (continuous_ptMap _)
    · obtain ⟨i, hi⟩ := bc.pt y
      exact ⟨_, _, vb i, hi⟩
  have dY : Dense (t.over a).genSet := by rw [t.over_gen]; exact d
  have sb (i) : ∃ D, Seal ((h.over a).over (b i)) D := by
    change ∃ D, Seal (h.over (b i ≫ a)) D
    rw [(sq i).w]; exact s i
  obtain ⟨D, hD⟩ := Seal.descend hy n dY (hr.pull (t.over_away a)) bc
    (fun i => (m i).charted) (fun i => (vb i).etale) sb
  have ample : RelAmple a D.L := by
    refine RelAmple.of_fpqcJoint (relFpqc a) c (fun i =>
      RelAmple.factor (sq i) ?_ (pb.isPullback ..) _ (Category.id_comp _))
    have pol : Polarized (h.over (b i ≫ a)) (g i) := by rw [(sq i).w]; exact (m i).polarized
    exact (hD.over (b i)).ample pol (m i).charted (m i).normal
      (by rw [Parameter.over_gen]; exact dY.preimage (vb i).etale.etOpenMap)
  refine ⟨Y, a, hy, n, ⟨?_, hs, hc⟩, iso, d, hD.polar ample⟩
  intro A B _ _ _ sq' hB
  obtain ⟨L, hL⟩ := hB.exists_ample
  obtain ⟨_, ha⟩ := ((ample.base sq').eventually_ample hL).exists
  exact (hy.pullback hB.charted hx sq').perfectQP ha

end VHeight
end OAI.NumberTheory.Langlands.AG
