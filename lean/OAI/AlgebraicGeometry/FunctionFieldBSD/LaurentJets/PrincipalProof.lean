module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.ViewBoundary
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.ViewSections
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EventualExtension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection

/-!
# Principal parts: conclusion

Do the two surjectivity arguments via Serre vanishing. We now have
the full principal-parts system.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}

open ModSh Filter Scheme

/-- Restriction to a closed subscheme is surjective on sections at
large twists. -/
lemma _root_.OAI.NumberTheory.Transcendence.ModSh.Map.IsBC.eventually_surjective_twist
    {S X Y : Scheme.{0}} [IsLocallyNoetherian S] [IsAffine S]
    {M : X.Mod} {N : Y.Mod} {L : X.Line} {i : Y ⟶ X} [IsClosedImmersion i]
    {u : Map i.map𝒪 M N} (hu : u.IsBC) (hm : M.FP) (hn : N.QC)
    (f : X ⟶ S) [IsProper f] (ha : L.IsAmple) :
    ∀ᶠ j : ℤ in atTop, Function.Surjective (u.twist (L ^ j)).sections := by
  filter_upwards [u.transpose.eventually_surjective_twist hu.surjective_transpose_closed hm
    (hn.fwd i) f ha] with j hj
  intro v
  obtain ⟨w,rfl⟩ := ((N.isPush_counit i).twist (L ^ j)).bijective_sections.surjective v
  obtain ⟨s,rfl⟩ := hj w
  refine ⟨s,?_⟩
  ext y
  exact (u.counitMod_transpose y _).symm

variable [ExpansionLaw] {I : Type} [Fintype I] [DecidableEq I] {E : (P.D n).TB I}

omit [ExpansionLaw] in
private lemma twice : Tendsto (fun j : ℕ ↦ ((2*j : ℕ) : ℤ)) atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop b.toNat] with j hj using by omega

omit [ExpansionLaw] [IsAlgClosed k] in
private lemma ample : (P.HD n).IsAmple :=
  P.surface.ample.pull_affine (P.ι n)

lemma viewBoundary_surjective (he : E.Neutral) :
    Function.Surjective (P.viewBoundary E) := by
  obtain ⟨j,hj⟩ := (twice.eventually (he.vb.fp.eventually_acyclic (P.baseD n) (ample P))).exists
  rw [zpow_natCast] at hj
  intro a
  obtain ⟨v,rfl⟩ := (P.poleMap_thin he.vb j).res_surjective (hj 1 (by decide)) a
  exact ⟨P.view E j v, P.viewBoundary_eq he (by simp)⟩

lemma image_cut_mer (he : E.Neutral) {m} (h : m ≤ n) :
    (P.mer E).map (cutVec h) = P.mer (E.pull (P.X.thickIncl P.F.x h)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact P.mer_cut h hx
  intro z hz
  let i := P.X.thickIncl P.F.x h
  obtain ⟨j,⟨v,hv,rfl⟩,sur⟩ := ((P.eventually_global_of_mer (he.pull i) hz).and
    (twice.eventually ((he.isBC_pull i).eventually_surjective_twist he.vb.fp
      (he.pull i).vb.fp.qc (P.baseD n) (ample P)))).exists
  rw [zpow_natCast] at sur
  have h' : m ≤ 1*n := by simpa
  have vl : i.lineMap (P.poleLine n j) = P.poleLine m j := by
    have t := P.poleLine_tilt (Tilt.id P) h' j
    rw [one_mul] at t
    exact t
  have hv' : ((E.pull i).sheaf.twist (i.lineMap (P.poleLine n j))).sheets.Global v := by
    rw [vl]; exact hv
  obtain ⟨s,hs⟩ := sur (Sheets.mkGlobal _ _ hv')
  let w : E.sheaf.Raw := fun x ↦ s x ()
  have ew : (E.pullSheafMap i).rawMap w = v :=
    funext fun x ↦ congrArg (fun t ↦ t x ()) hs
  refine ⟨P.view E j w, P.mer_of_global he s.isGlobal, ?_⟩
  have := P.view_tilt he (Tilt.id P) (Tilt.id_over P) h' j w
  rw [one_mul, Jet.inflate_one] at this
  rw [← ew]
  exact this.symm

omit [ExpansionLaw] in
instance principalLaw : PrincipalLaw where
  nonempty P := ⟨{
    injective := P.view_injective
    range := P.view_range
    cut_mer := P.image_cut_mer
    δ := P.viewBoundary
    surjective := P.viewBoundary_surjective
    ker := P.viewBoundary_ker
    hom h k := P.viewBoundary_hom h k
    tilt := P.viewBoundary_tilt
  }⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
