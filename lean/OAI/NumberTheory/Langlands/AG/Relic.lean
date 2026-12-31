module

public import OAI.NumberTheory.Langlands.AG.EssentialAPI.Essential
public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.Net
public import OAI.NumberTheory.Langlands.AG.RegSmoothAPI.RegSmooth
public import OAI.NumberTheory.Langlands.AG.ChargeIsoAPI.ChargeIso
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.Complete
import OAI.NumberTheory.Langlands.AG.EG.PlainCase
import OAI.NumberTheory.Langlands.PerfModuleKernel
import Mathlib.Data.Int.ConditionallyCompleteOrder
import OAI.NumberTheory.Langlands.AG.StageQP
import OAI.NumberTheory.Langlands.AG.PerfectEquiv.RootEquiv
import OAI.NumberTheory.Langlands.AG.MorphismsBaseChange
import OAI.NumberTheory.Langlands.AG.FrobeniusGeometry
import OAI.NumberTheory.Langlands.AG.InvSystem.Flat
import OAI.NumberTheory.Langlands.PerfModuleSmooth
import OAI.NumberTheory.Langlands.AG.SupCharge
import OAI.NumberTheory.Langlands.AG.ChowHomotopy
import OAI.NumberTheory.Langlands.AG.PerfectionLocal
import OAI.NumberTheory.Langlands.AG.Orbit.Sleek

/-!
# WK class with essential support detected by charge

For use towards fixed-level representability on palettes (Paper 4). A
quotient by an invariant finite type ideal gives an equivariant coherent
class supported on the vanishing locus; it uniquely comes from WK by
regularity of the ambient (use smooth atlas and flatness). Detect its
nonequivariant charge on atlas charts meeting this locus: descend the
ideal to a smooth model, and use that bivariant pull is injective along
perfection up to twist. On the model, use instead injectivity of charge,
reducing to nonvanishing of the Grothendieck class, which follows by
looking at length at a point of maximal support dimension.

Thus essential support: detect away from any smaller closed subset.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Relic

/-! ## Quotient module as equivariant coherent class -/

section

open Space Mesh

section Algebra
variable {A B : Type} [CommRing A] [CommRing B]
variable {f : A →+* B} {I : Ideal A} {J : Ideal B}

def qmap (e : I.map f = J) : (A ⧸ I) →ₛₗ[f] (B ⧸ J) :=
  I.mapQ J f.toSemilinearMap <| (Ideal.map_le_iff_le_comap (f := f)).mp e.le

lemma bc (e : I.map f = J) : IsBC (qmap e) := by
  intro P _ _ g
  let u := LinearMap.toSpanSingleton B P (g (I.mkQ 1))
  have gu (a : A) : u (f a) = g (I.mkQ a) := by
    change f a • g (I.mkQ 1) = _
    rw [← g.map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one]
  have hu : J ≤ LinearMap.ker u := by
    rw [← e, Ideal.map_le_iff_le_comap]
    intro a ha
    change u (f a) = 0
    rw [gu, show I.mkQ a = 0 from Submodule.Quotient.mk_eq_zero _ |>.mpr ha, map_zero]
  refine ⟨J.liftQ u hu, fun a => ?_, fun t ht => LinearMap.ext fun b => ?_⟩
  · obtain ⟨a, rfl⟩ := I.mkQ_surjective a
    exact gu a
  · obtain ⟨b, rfl⟩ := J.mkQ_surjective b
    change t (J.mkQ b) = b • _
    rw [← ht]
    change t (J.mkQ b) = b • t (J.mkQ (f 1))
    rw [map_one, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

lemma fp (i : Submodule.FG I) : Module.FinitePresentation A (A ⧸ I) := by
  exact Module.finitePresentation_of_surjective I.mkQ I.mkQ_surjective
    (I.ker_mkQ.symm ▸ i)

end Algebra

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
variable {I : QIdeal X} {s : Set X.Pt} {t : Set Y.Pt}
variable (keep : G.KeepsIdeal I)

def md (keep : G.KeepsIdeal I) : MD G.mesh where
  obj {A} x := ModuleCat.of A (A ⧸ I.val x)
  map {_ _ φ x _} a :=
    qmap (show (I.val x).map (ring φ) = _ from
      ((I.naturality φ x).symm.trans <| keep.edge (GD.Step.edge a)))
  comp := by
    intro A B C φ ψ x y z a b u
    obtain ⟨u, rfl⟩ := (I.val x).mkQ_surjective u
    rfl

lemma support {A : CommAlgCat.{0} k} [IsLocalRing A] (x : X A)
    (hx : point x (IsLocalRing.closedPoint A) ∉ I.vanishing) :
    Subsingleton (A ⧸ I.val x) :=
  Submodule.Quotient.subsingleton_iff.mpr
    (not_not.mp (fun h => hx (IsLocalRing.le_maximalIdeal h)))

lemma cart : (md keep).Cart := fun _ _ _ _ _ a =>
  bc (((I.naturality _ _).symm.trans <| keep.edge (GD.Step.edge a)))

lemma ok (fg : I.FG) (hs : I.vanishing = s) : EG.Ok G s (md keep).net :=
  ⟨fun _ _ _ _ _ a _ => cart keep a, fun _ x => fp (fg x.val),
    fun _ _ x hx => support x.val (hs.symm ▸ hx)⟩

variable [MeshAPI k]

structure Holds (I : QIdeal X) (x : WK s G.steps) : Prop where
  keep : G.KeepsIdeal I
  fg : I.FG
  hs : I.vanishing = s
  eqn (g : EG.Coh G) : EG.euler g x = Groth.cl _ (md keep).net

lemma Holds.pull {x : WK s G.steps} (h : Holds I x) (g : EG.Coh G)
    {f : Y ⟶ X} (a : H.Map G f) (hf : Flat f) (e : ptMap f ⁻¹' s = t) :
    Holds (I.pull f) (WK.pullG a e.subset x) where
  keep := h.keep.map a
  fg := fun _ y => h.fg (f.app y)
  hs := by rw [QIdeal.vanishing_pull, h.hs, e]
  eqn d := by
    rw [← EG.pull_euler a hf g d, h.eqn g, EG.pull_cl a hf _ (ok h.keep h.fg h.hs)]
    rfl

end

/-! ## Resolution and nonvanishing of the quotient class -/

section

open Space Mesh

variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt} {I : QIdeal X}

/-- Euler suffices to represent the quotient class. -/
structure Sound [MeshAPI k] (G : GD X) : Prop where
  coh : EG.Coh G
  bij (s : Set X.Pt) : Function.Bijective (EG.euler (s := s) coh)

section
variable [MeshAPI k] {G : GD X}

lemma exists_holds (g : Sound G)
    (keep : G.KeepsIdeal I) (fg : I.FG) (hs : I.vanishing = s) :
    ∃ x : WK s G.steps, Holds I x := by
  obtain ⟨x, hx⟩ := (g.bij s).2 (Groth.cl _ (md keep).net)
  exact ⟨x, keep, fg, hs, fun _ => hx⟩

lemma Holds.eq {x y : WK s G.steps} (h : Holds I x) (j : Holds I y) (g : Sound G) :
    x = y := (g.bij s).1 <| by rw [h.eqn g.coh, j.eqn g.coh]

lemma sound (reg : RegAtlas X) (fl : Flat G.src) : Sound G := by
  obtain ⟨A, p, fp, hp, r⟩ := reg
  let x : G.net.pt A := ⟨p.app (𝟙 A), by simpa⟩
  have hx : FpqcSurj (ofPoint x.val) := by simpa [x]
  have c : EG.Coherent A := fun _ _ _ _ => r.submodule_fp
  have g := EG.coh_of_detect ⟨⟨_, _, x.property, hx⟩, fl⟩ (EG.detect x hx) c
  exact ⟨g, fun _ => (EG.regular x hx r).bijective g⟩

end

variable [FTSep X] [GLengthAPI k]

lemma nonzero {M : QC X} (m : M.CohOn s) (ess : s ⊆ M.smallSupport) (hs : s.Nonempty) :
    G.cl s M ≠ 0 := by
  have d := GLengthAPI.dim_finite X
  obtain ⟨n, hn⟩ := exists_dim_le_nat d
  have b : BddAbove (iDim '' s) := by
    use n
    rintro _ ⟨x, _, rfl⟩
    exact (dim_le_nat d _).mp hn (Set.mem_univ x)
  let i := sSup (iDim '' s)
  obtain ⟨x, hx, e⟩ := Int.csSup_mem (hs.image _) b
  have t : s ⊆ dimLE X i := fun y hy => le_csSup b ⟨y, hy, rfl⟩
  have p := ((m.mono t).cycle_support x).mpr ⟨ess hx, e⟩
  intro hz
  rw [← G.cycle_cl (m.mono t), ← G.incl_cl t m, hz, map_zero, map_zero] at p
  simp at p

lemma Holds.ne [MeshAPI k] {x : WK s (GD.discrete X).steps}
    (h : Holds I x) (hs : s.Nonempty) : x ≠ 0 := by
  have d := EG.plain X
  let M := (cart h.keep).eqc.val
  have m0 : EG.md M = md h.keep :=
    (EG.md_val _).trans (cart h.keep).eqc_md
  have m1 : EG.mnet M = (md h.keep).net := congrArg MD.net m0
  have m : M.CohOn s := d.good.mpr (m1.symm ▸ ok h.keep h.fg h.hs)
  have ess : s ⊆ M.smallSupport := by
    rw [← h.hs]
    intro p hp
    induction p using Pt.inductionField with
    | point K y =>
      rw [M.smallSupport_field]
      change Nontrivial (_ ⧸ I.val y)
      rw [← not_subsingleton_iff_nontrivial, Submodule.Quotient.subsingleton_iff]
      rw [I.mem_vanishing] at hp
      exact ne_top_of_le_ne_top (PrimeSpectrum.isPrime _).ne_top hp
  intro hz
  apply nonzero m ess hs
  apply (d.equiv s).injective
  rw [d.cl m, m1, ← h.eqn d.coh, hz, map_zero, map_zero]

end

/-! ## Descend an ideal to a smooth model -/

section

open Space
variable {k : Type} [Field k] {X Y : Space k}

-- As in Branch/Thicken/QThicken.lean (private there).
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

section
variable [AffineSpreadLaw] [TargetLocal (k := k) Affine] [AmpleAPI]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {d : ℕ}

def Modeled (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (d : ℕ) (I : QIdeal X) : Prop :=
  ∃ (Z : Space k) (_ : QP Z) (u : X ⟶ Z) (J : QIdeal Z),
    Smooth (toPt Z) ∧ PureDim Z d ∧ PerfectEquiv p u ∧ Flat u ∧ J.FG ∧ J.pull u = I

lemma modeled [PerfectLocal p X] (s : SmoothModel p X d)
    {I : QIdeal X} (fg : I.FG) : Modeled p d I := by
  obtain ⟨_, Y, _, hy, hd, m, hm⟩ := s
  have := hm.isIso
  have hs (n) : Smooth (toPt (Y.rootStage p n)) := by
    induction n with
    | zero => exact hy
    | succ n ih => exact ih.baseChange (rootTwist p)
  have t := perfection.isAffineLimit p Y
  have := t.law.qcqs
  have c := (I.pull m).defines_zeros
  obtain ⟨n, Z, _, _, sq, hf, h⟩ := AffineSpreadLaw.descend t
    ((fg_iff c).mp (fg.pull m)) AffineSpreadLaw.closedImm c.closedImm
  have q : QP ((Y.rootSystem p).obj n) := QP.rootStage p Y n
  have b := PerfectEquiv.root_proj_n p Y n
  have b₀ := PerfectEquiv.proj p Y
  refine ⟨_, q, inv m ≫ perfection.π p Y n, h.ideal, hs n,
    hd.of_homeo <| (b₀.isHomeomorph.homeomorph _).symm.trans (b.isHomeomorph.homeomorph _),
    (PerfectEquiv.of_isIso _ (inv m)).comp b, ?_, (fg_iff h.defines).mpr hf, ?_⟩
  · refine (show Flat (inv m) from BaseStable.of_iso _ _).comp
      (t.toIsLimit.flat n t.transition ?_)
    intro j hij
    change Flat (Y.rootMap p hij)
    induction hij with
    | refl => rw [rootMap_refl]; exact BaseStable.of_iso Flat _
    | @step a h ih =>
      rw [rootMap_step _ _ h]
      exact (flat_rootProjHom p (hs a)).comp ih
  · have e := (h.defines.pull sq).unique c
    change (h.ideal.pull (perfection.π p Y n)).pull (inv m) = _
    rw [e]
    change I.pull (inv m ≫ m) = I
    rw [IsIso.inv_hom_id]
    rfl

end

lemma reg [QP X] (s : Smooth (toPt X)) : RegAtlas X := by
  obtain ⟨A, u, h, c⟩ := exists_affine_atlas X
  have v : Smooth (Spec.map (fromBase A)) := by
    rw [spec_fromBase, show toPt _ = u ≫ toPt X from Subsingleton.elim _ _]
    exact (h.smooth.comp s).comp ((OpenImm.of_isIso (ptIso k).hom).locally _)
  have : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp (locally_spec.mp v)
  exact ⟨A, u, h.smooth.flat, c, RegCoh.of_smooth k⟩

end

/-! ## Nonvanishing of the charge of O/I -/

section

open Space
variable {k : Type} [Field k] {X : Space k} {s : Set X.Pt} {I : QIdeal X}
variable [MeshAPI k]

lemma discrete_sound (r : RegAtlas X) : Sound (GD.discrete X) :=
  sound r (show Flat (𝟙 X) from BaseStable.of_iso Flat _)

variable [GLengthAPI k]
variable [ChowBM k] [Biv (Space k)] [ChowCharge k] [BMLaws (Space k)]
variable [ChargeIsoAPI k]

lemma Holds.ch_ne [QP X] {x : WK s (GD.discrete X).steps} (h : Holds I x)
    {d : ℕ} (sm : Smooth (toPt X)) (hd : PureDim X d)
    (hs : s.Nonempty) : SupOp.ch s (WK.forget x) ≠ 0 := by
  have c : IsClosed s := h.hs ▸ I.isClosed_vanishing
  intro hz
  apply h.ne hs
  apply WK.discrete.injective
  rw [map_zero]
  apply (ChargeIsoAPI.iso sm hd (Carries.of_closed c)).1
  rw [map_zero]
  exact hz

variable [ChowModelAPI k] [CycleAPI k] [ChargeAPI k]
variable [AffineSpreadLaw] [TargetLocal (k := k) Affine] [AmpleAPI]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma Holds.perf_ne [PerfectLocal p X] {x : WK s (GD.discrete X).steps} (h : Holds I x)
    {d : ℕ} (sm : SmoothModel p X d) (r : RegAtlas X)
    (hs : s.Nonempty) : SupOp.ch s (WK.forget x) ≠ 0 := by
  obtain ⟨Z, _, u, J, m, hd, pe, flat, fg, rfl⟩ := modeled sm h.fg
  have := sm.1
  have g := discrete_sound (reg m)
  obtain ⟨z, hz⟩ := exists_holds g rfl fg rfl
  have e : ptMap u ⁻¹' J.vanishing = s := (J.vanishing_pull u).symm.trans h.hs
  let a := (GD.discrete Z).fromDiscrete u
  rw [h.eq (hz.pull g.coh a flat e) (discrete_sound r), WK.forget_pullG,
    ← SupOp.pull_ch J.isClosed_vanishing u e]
  have inj : Function.Injective (SupOp.pull u e) :=
    (pe.homotopy.bhomotopy.bijective (Carries.of_closed J.isClosed_vanishing).rep
      (EO.change u e)).1
  rw [← map_zero (SupOp.pull u e), Ne, inj.eq_iff]
  rw [← e] at hs
  exact hz.ch_ne m hd (let ⟨_, h⟩ := hs; ⟨_, h⟩)

end

/-! ## Detect a quotient class through its charge -/

section

open Space
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X : Space k} {t : Set X.Pt}
variable [BMLaws (Space k)] [CycleAPI k]

lemma void (ht : t = ∅) (x : SupOp t) : x = 0 := by
  subst t
  apply Op.ext
  intro T U _ u v p sq z
  have : Good U := (Carries.of_closed isClosed_empty).rep sq
  have : IsEmpty U.Pt := ⟨fun y => by
    have h := Set.mem_range_self (f := ptMap (locus.incl ∅)) (ptMap v y)
    rw [locus.incl, range_ptMap_onSet] at h
    exact h⟩
  exact (Cy.classMap_surjective U).subsingleton.elim _ _

variable [Orientation k] [FlatBasic k] [SmoothModelAPI k] [RegSmoothAPI k]
variable [MeshAPI k] [GLengthAPI k] [ChowCharge k] [ChargeIsoAPI k]
variable [ChowModelAPI k] [ChargeAPI k] [WK.StackAPI k]
variable [AffineSpreadLaw] [TargetLocal (k := k) Affine] [AmpleAPI]

public lemma api : EssentialAPI k := by
  constructor
  intro p _ _ _ X G s sm flat I keep fg eqn
  have g := sound (Orbit.liveAtlas sm).reg flat
  obtain ⟨x, hx⟩ := exists_holds g keep fg eqn
  use x
  intro t ht h β e y hy
  by_contra nh
  have hs : IsClosed s := eqn ▸ I.isClosed_vanishing
  obtain ⟨B, u, _, d, et, r, m⟩ := sm.atlas
  obtain ⟨z, rfl⟩ := r y
  obtain ⟨A, v, j, r, sub⟩ := IsScheme.exists_chart_subset
    (ht.isOpen_compl.preimage (continuous_ptMap u)) (p := z) nh
  have : IsPerfect p (Spec B) := PerfectLocal.isPerfect p
  have : IsPerfect p (Spec A) := j.isPerfect p
  have m' := j.bsmooth.smoothModel m
  obtain ⟨C, a, b, c⟩ := exists_affine_atlas (Spec A)
  have reg : RegAtlas (Spec A) :=
    ⟨_, a, b.smooth.flat, c, RegSmoothAPI.regCoh m' b.smooth⟩
  rw [← range_ptMap_ofPoint] at r sub
  let f := ofPoint v ≫ u
  obtain ⟨z, rfl⟩ := r
  have sn : (ptMap f ⁻¹' s).Nonempty :=
    ⟨z, by simpa [f, ptMap_comp] using hy⟩
  have te : ptMap f ⁻¹' t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z => by
    rw [Set.mem_preimage, ptMap_comp]
    exact sub ⟨z, rfl⟩
  have hf : Flat f := j.etale.smooth.flat.comp et.smooth.flat
  apply (hx.pull g.coh (G.fromDiscrete f) hf rfl).perf_ne m' reg sn
  rw [WK.forget_pullG, ← SupOp.pull_ch hs f rfl]
  have u : SupOp.ch s (WK.forget x) = _ := ((e.trans (EO.op_charge hs x))).symm
  rw [u, SupOp.pull_enlarge ht hs h f rfl rfl (Set.preimage_mono h),
    void te (SupOp.pull f rfl β), map_zero]

end

end OAI.NumberTheory.Langlands.AG.Relic
