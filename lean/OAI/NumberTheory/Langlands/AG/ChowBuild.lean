module

public import OAI.NumberTheory.Langlands.AG.EulerPositive
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
public import OAI.NumberTheory.Langlands.AG.EtaleModelAPI.EtaleModel
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.FlatCycles

/-! # Chow input for étale cycles -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y : Space k} {n : ℤ} {f : X ⟶ Y}

lemma PerfectQP.bsmooth [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k]
    (hx : PerfectQP X) (hy : PerfectQP Y) (hf : Etale f) : BSmooth f 0 := by
  obtain ⟨_, _, _, _, _, sq, _, _, h⟩ := EtaleModelAPI.model hx hy hf
  exact h.bsmooth.base sq

variable (k) in
/-- Chart étale pull is the flat orientation. -/
class ChartPullFlat [ChartChow k] : Prop where
  eq {X Y : Space k} [Good Y] (f : X ⟶ Y) : etPull f = (flatOp f).eval

alias etPull_flat := ChartPullFlat.eq

namespace ChartBuild

variable [ChowModelAPI k]

omit [Orientation k] in
private lemma good (hx : PerfectQP X) : Good X := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := hx
  exact (BRep.iso e.hom).source

variable [FlatCyclesAPI k]

private lemma coeff (x : X.Pt) :
    ∃ g : CH X →ₗ[ℚ] ℚ, ∀ (_ : PerfectQP X) (n) (_ : DimLE X n) (_ : HasDim x n),
      ∀ z ∈ Cy.graded X n, g (Cy.classMap X z) = z x := by
  by_cases h : PerfectQP X ∧ DimLE X (iDim x)
  · have := good h.1
    let G := Cy.graded X (iDim x)
    obtain ⟨r, e⟩ := ((Cy.classMap X).comp G.subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (fun v w he => Subtype.ext
        (Cy.classMap_inj (fun y _ => h.2.iDim_le y) v.property w.property he)))
    refine ⟨Finsupp.lapply x ∘ₗ G.subtype ∘ₗ r, fun _ n _ he z hz => ?_⟩
    obtain rfl := he.iDim_eq
    exact congrArg (fun a : G => a.val x) (LinearMap.congr_fun e ⟨z, hz⟩)
  · exact ⟨0, fun hx _ hd he => (h ⟨hx, he.iDim_eq.symm ▸ hd⟩).elim⟩

variable (k) in
lemma exists_data :
    ∃ _ : ChartChow k, ChartPullFlat k ∧ ChartNormalization k := by
  classical
  let : ChartChow k := {
    etPull := fun {_ Y} f => if _ : Good Y then (flatOp f).eval else 0
    topCoeff := fun _ x => (coeff x).choose }
  exact ⟨inferInstance, ⟨by intros; exact dite_eq_left ‹_›⟩, ⟨fun {_} hx {_} hd x h {_} hz =>
    (coeff x).choose_spec hx _ hd h _ hz⟩⟩

omit [Orientation k] [FlatCyclesAPI k] in
private lemma rep (hf : PQPRep f) (hx : Charted X) (hy : Charted Y) : BRep f := by
  have := hx.fpqcSheaf
  have := hy.fpqcSheaf
  obtain ⟨_, _, ⟨⟨p, _, _, _, _⟩, _⟩, _⟩ := hx.atlas
  exact ChowModelAPI.rep_test p (relZariski f)
    (fun _ _ _ _ _ _ sq => good (hf sq (QP.perfection p inferInstance)))

omit [Orientation k] [FlatCyclesAPI k] in
private lemma prop (hf : PQPProper f) (hx : Charted X) (hy : Charted Y) : BProper f :=
  hf.universallyClosed.bproper (rep hf.rep hx hy)

variable [EtaleModelAPI k] [QPFlatAPI k] [ChartChow k] [ChartPullFlat k]

variable (k) in
private lemma chow : ChartChowAPI k where
  good := good
  brep := rep
  bproper := prop
  id hx z := by
    have := good hx
    rw [etPull_flat, flatOp_id, Op.unit_eval]
  comp hx hy hz _ _ ha hb z := by
    have := good hz
    have := good hy
    have sa := (hx.bsmooth hy ha).flat
    have sb := (hy.bsmooth hz hb).flat
    rw [etPull_flat, etPull_flat, etPull_flat, ← flatOp_thenAs sb sa rfl,
      Op.thenAs_eval _ _ _ sa.rep]
  exists_op hx hy _ hf := by
    have sf := (hy.bsmooth hx hf).flat
    refine ⟨flatOp _, by simpa using sf.degree, ?_⟩
    intros
    rw [etPull_flat, flatOp_act sf]

omit [Biv (Space k)] [Orientation k] [ChowModelAPI k] [FlatCyclesAPI k]
   [EtaleModelAPI k] [QPFlatAPI k] [ChartPullFlat k] [ChartChow k] in
private lemma push_sum (z : Cy X) (y : Y.Pt) (s : Finset X.Pt)
    (hs : ∀ x, x ∈ s ↔ ptMap f x = y) :
    Cy.push f z y = ∑ x ∈ s, pushWeight f x * z x := by
  classical
  induction z using Cy.inductionOn with
  | gen x =>
    rw [Cy.push_gen]
    simp [Cy.gen, Finsupp.single_apply, mul_ite, hs]
  | zero => simp
  | add _ _ ha hb => simp [ha, hb, mul_add, Finset.sum_add_distrib]
  | smul _ _ ha => simp [ha, Finset.mul_sum, mul_left_comm]

variable [ChartNormalization k] [ChartDimAPI k]

variable (k) in
lemma top : ChartTopAPI k where
  toChartChowAPI := chow k
  ext hx n hd _ _ hc hd' e := by
    have := good hx
    obtain ⟨z, hz, rfl⟩ := Cy.classMap_surj hc
    obtain ⟨w, hw, rfl⟩ := Cy.classMap_surj hd'
    congr 1
    ext x
    by_cases h : iDim x = n
    · have hh := (hd.hasDim_iff ..).mpr h
      rw [← topCoeff_class hx hd x hh hz, ← topCoeff_class hx hd x hh hw]
      exact e x hh
    · rw [Finsupp.notMem_support_iff.mp (mt (Cy.mem_graded.mp hz x) h),
        Finsupp.notMem_support_iff.mp (mt (Cy.mem_graded.mp hw x) h)]
  exists_coeff {X} hx {n} hd v := by
    classical
    have := good hx
    let z : Cy X := Finsupp.onFinset (hx.charted.finite_hasDim hd).toFinset
      (fun x => if HasDim x n then v x else 0)
      (by intro x; contrapose; simp; tauto)
    have hz : z ∈ Cy.graded X n := Cy.mem_graded.mpr (by
      intro x hx
      contrapose! hx
      simp [z, hd.hasDim_iff, hx])
    refine ⟨_, Cy.classMap_grade hz, fun x h => ?_⟩
    rw [topCoeff_class hx hd x h hz]
    simp [z, h]
  coeff_etPull hx hy f hf _ hd x h := by
    have := good hy
    have := good hx
    have sf := (hx.bsmooth hy hf).flat
    have h' := (hx.charted.hasDim_etale hy.charted hf x).mpr h
    have dx := hx.charted.dimLE_etale hy.charted hf hd
    refine ⟨_, FlatCyclesAPI.pull_pos sf (y := x) rfl (by rw [h'.iDim_eq, h.iDim_eq]; simp), ?_⟩
    intro _ hc
    obtain ⟨z, hz, rfl⟩ := Cy.classMap_surj hc
    rw [etPull_flat, ← Cy.classMap_pull,
      topCoeff_class hx dx x h (by simpa using Cy.pull_graded sf hz),
      topCoeff_class hy hd _ h' hz, Cy.pull_apply sf, mul_comm]
  coeff_push hx hy _ dx dy f hf y h s hs := by
    have := good hy
    have := good hx
    have sf := prop hf hx.charted hy.charted
    have d (x) (m : x ∈ s) := hx.charted.lift_hasDim hy.charted f dx x
      (by rw [(hs x).mp m]; exact h)
    refine ⟨pushWeight f, fun x m => pushWeight_pos sf ?_, ?_⟩
    · rw [(hs x).mp m, h.iDim_eq, (d x m).iDim_eq]
    intro _ hc
    obtain ⟨z, hz, rfl⟩ := Cy.classMap_surj hc
    rw [← Cy.classMap_push sf, topCoeff_class hy dy y h (Cy.push_graded sf hz),
      push_sum z y s hs]
    exact Finset.sum_congr rfl fun x m => by rw [topCoeff_class hx dx x (d x m) hz]

end ChartBuild

end OAI.NumberTheory.Langlands.AG
