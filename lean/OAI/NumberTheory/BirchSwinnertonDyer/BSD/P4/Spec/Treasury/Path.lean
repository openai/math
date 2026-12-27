module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.AnchorsImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Bloch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Lie

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.LocalVolume.LocalVolume
import OAI.NumberTheory.BirchSwinnertonDyer.Independence
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.LatticeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.DetProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Determinant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
open BSDSpec Abelian Ports Ports.Treasury
open Common AnchorImpl

public lemma realIndex_eq (Y : GS ℚ) [Y.IsSemiAV] :
    realIndex Y.spec = Y.realComponents :=
  Y.realComponents_eq_index_two.symm

variable (A : AV ℚ)

public lemma compactLifts {Q m} (h : A.IsBlochMult Q m) :
    CompactLifts (X := (A.bloch (m • Q)).spec) (A := A.spec)
      ((Points.homEquiv _ _).symm (A.blochProj (m • Q))) := by
  let G := A.bloch (m • Q)
  refine ⟨fun p => G.boundedOver ℚ_[p], fun p => ?_, h.local_lift, fun x => ?_⟩
  · let Y := G.bc (algebraMap ℚ ℚ_[p])
    exact ⟨Y.isCompact_bounded, fun _ h => Y.le_bounded h⟩
  · obtain ⟨y, hy, h⟩ := h.global_lift x
    exact ⟨y, h, (G.mem_allBounded y).mp hy⟩

public lemma isHeight (C : Completions ℚ) :
    IsHeight C (Dual.canonical A) (A.height (algebraMap ℚ ℚ)) := by
  intro y l z
  refine Eq.trans ?_ (global_formula C (Extension.selfChart A (fun _ => y)) l z).2
  -- Compare choices of completions, as in [BiHeight](../../../../BiHeight.lean).
  suffices ∀ (x : A.pts ℚ) (y : A.dual.pts ℚ), A.height (algebraMap ℚ ℚ) x y =
      (letI := C.places; A.height (algebraMap ℚ ℚ) x y) from this _ _
  intro x y
  have ht := @AV.height_ringEquiv ℚ ℚ ℚ _ _ _ C.places _ _ (inferInstance : Places ℚ) A
    _ _ (RingEquiv.refl ℚ) rfl x y
  exact (congrArg₂ (A.height _) (A.map_id _) (A.dual.map_id _)).symm.trans ht

variable [s : A.BlochSetup]

public lemma localData (C : Completions ℚ) :
    Nonempty (LocalData C (Lie.ofBasis A.toGS A.basisAb)) :=
  LocalVolume.localData_ex A _ _

@[expose] public def arithmetic : Arithmetic A.spec where
  C := Classical.choice (Completions.nonempty ℚ)
  d := A.dim
  b := Lie.ofBasis A.toGS A.basisAb
  Y := Classical.choice (localData A _)
  dual := Dual.canonical A
  Z := {
    P := A.blochP
    Q := A.blochQ
    height := A.height (algebraMap ℚ ℚ)
    P_basis := A.isMWBasis_blochP
    Q_basis := A.isMWBasis_blochQ
    height_eq := isHeight A _ }

lemma bounded (i : Fin A.rank) : Bounded A.G.spec (A.liftP i) :=
  fun p => ⟨A.G.boundedOver ℚ_[p], (A.G.bc (algebraMap ℚ ℚ_[p])).isCompact_bounded,
    A.G.allBounded_le p (A.liftP_mem_allBounded i)⟩

open Extension in
lemma linked :
    Linked (arithmetic A).dual (arithmetic A).Z.Q A.blochMult (incl A) (proj A) := by
  let E := ofPoint A A.classG
  refine ⟨E.model, E.injective, E.exact, E.surjective, fun i => ?_⟩
  change Fin A.rank at i
  change (ofPoint A A.classG).Push (Pi.single i 1) (ofPoint A fun _ => A.classG i)
  rw [push_iff (selfChart A _) (selfChart A _)]
  simp [selfChart, Pi.single_apply]

lemma neron (p : Nat.Primes) :
    ∃ L : FinData (arithmetic A).b ℚ_[p] (integers ℚ_[p]), L.M = 1 := by
  -- Lift integral basis as in [`index_av`](../../../Common/Neron/Impl/IndexBasic.lean).
  let M := (A.locAV p).localNeron
  let v : Fin A.dim → (A.locAV p).Lie := A.basisAbOver ℚ_[p]
  have hspan : Submodule.span (LocalInt ℚ_[p]) (Set.range v) = M.lie.range :=
    Neron.Impl.basis_spans p A A.isNeronBasis_basisAb
  have hli : LinearIndependent (LocalInt ℚ_[p]) v := by
    apply LinearIndependent.restrict_scalars (K := ℚ_[p])
    · simp [Algebra.smul_def]
    · exact (A.basisAbOver ℚ_[p]).linearIndependent
  let B := (Module.Basis.span hli).map
    ((LinearEquiv.ofEq _ _ hspan).trans M.lieRangeEquiv.symm)
  have he (i) : M.lie (B i) = v i := by
    simp [B, ← Common.GroupModel.lieRangeEquiv_coe, Module.Basis.span_apply]
  refine ⟨⟨Neron.canonical (A.locAV p), Neron.canonical_special (A.locAV p),
    Lie.ofBasis M.scheme B, 1, fun i => ?_⟩, rfl⟩
  change Fin A.dim at i
  change A.spec.lincomb (fun j => (A.basisAb j).val) _ _ =
    M.generic.app _ (M.scheme.spec.extend (algebraMap (LocalInt ℚ_[p]) ℚ_[p]) 1 (B i).val)
  erw [Lie.lincomb, Lie.extend, one_smul]
  change _ = (M.lie (B i)).val
  rw [he]
  change (∑ j, (1 : Matrix (Fin A.dim) _ ℚ_[p]) i j • A.lieExtend ℚ_[p] (A.basisAb j)).val =
    ((A.basisAbOver ℚ_[p]) i).val
  simp [Matrix.one_apply, GS.lieBasisOver_apply]

lemma lie_torus (i : Fin A.rank) : ∃ x : (torus ℚ (Fin A.rank)).Jet,
    (∀ k, (x k).toMul.val = ⟨1, if i = k then 1 else 0⟩) ∧
      (incl A).app _ x = (A.basisG (.inr i)).val := by
  let e := GS.piι (fun _ => GS.Gm ℚ) i
  rw [A.basisG_inr]
  refine ⟨e.app _ (((GS.Gm.dlog ℚ).symm 1).val), fun k => ?_, rfl⟩
  rw [GS.piι_app]
  split
  · next h => rw [← h, Pi.single_eq_same]; exact GS.Gm.dlog_symm_val _
  · next h => rw [Pi.single_eq_of_ne (Ne.symm h)]; rfl

def path (i : A.MarkIdx) : ℝ →+ A.G.pts ℂ where
  toFun t := A.G.expOver ℂ (t • (A.mark i).log ())
  map_zero' := by rw [zero_smul, map_zero]
  map_add' _ _ := by rw [add_smul, map_add]

lemma path_apply (i : A.MarkIdx) (t : ℝ) :
    path A i t = A.G.expOver ℂ (t • (A.mark i).log ()) := rfl

lemma real (i : A.MarkIdx) (t : ℝ) :
    conjugate A.G.spec (path A i t) = path A i t := by
  rw [path_apply, A.mark_log, ← map_smul, A.archFacts.comp_exp]
  change A.G.map (starRingEnd ℂ) _ (A.G.map _ _ _) = A.G.map _ _ _
  rw [A.G.map_map]
  exact A.G.map_congr (RingHom.ext Complex.conj_ofReal) _

lemma kummer (p : Nat.Primes) (i : A.MarkIdx) :
    Kummer (betti A.G) (path A i) p ((A.marking i).z p) := by
  rw [← Marking.bow_z]
  refine ⟨(A.marking i).bow p, fun _ _ => rfl, fun n => ?_⟩
  let v : (A.mark i).shape → ℤ := Pi.single (A.markIdx i) 1
  refine ⟨(A.mark i).endpoint (p.val ^ n) v, ?_, fun g w h => ?_⟩
  · change _ = A.G.mapPts qbarComplex _
    erw [path_apply, ← Complex.coe_smul, OneMotive.map_endpoint]
    unfold v AV.markIdx
    rw [OneMotive.perZ_single, one_smul]
    push_cast
    rfl
  · rw [betti_tate _ _ _ _ _ h, A.bow_marking, OneMotive.diff_single_eval]
    rfl

lemma logs (k : A.MarkIdx) :
    Velocity ℂ (A.G.spec.over ℂ) (path A k)
      (∑ i, A.G.spec.extend (algebraMap ℚ ℂ) (A.perG i k) (A.basisG i).val) := by
  suffices Velocity ℂ (A.G.spec.over ℂ) (path A k) ((A.mark k).log ()).val by
    convert this using 1
    let f := GS.Lie.valHom (A.G.bc (algebraMap ℚ ℂ))
    simp_rw [Lie.extend, ← GS.lieBasisOver_apply, ← A.repr_mark_log _ k ()]
    change ∑ i, f ((A.basisGOver ℂ).repr ((A.mark k).log ()) i • A.basisGOver ℂ i) = _
    rw [← map_sum, Module.Basis.sum_repr]
    rfl
  let G := A.G.bc (algebraMap ℚ ℂ)
  exact (velocity_iff G _ _).mpr (G.isExp_exp _)

lemma heights : HeightBlock (arithmetic A) A.blochMult A.perG := by
  obtain ⟨r,hr,h1,h2⟩ := Periods.rows A
  let b := A.basisGOver ℝ
  let R := Matrix.of fun i k => r i (b k)
  have e i k : (R * A.perG) i k = r i (A.markLog k) := by
    calc
      _ = ∑ j, r i (b.repr (A.markLog k) j • b j) :=
        Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
      _ = _ := by rw [← map_sum, b.sum_repr]
  exact ⟨R, hr, fun i k => (e i (.inl k)).trans (h1 i k),
    fun i k => (e i (.inr k)).trans (h2 i k)⟩

lemma det : |A.perG.det| =
    (arithmetic A).Y.period / realIndex A.spec * (2 * (A.blochMult : ℝ)) ^ A.rank *
    (arithmetic A).Z.regulator := by
  let h := A.spec_isAV.stable
  rw [h.period, h.regulator, A.spec_period, A.spec_regulator, realIndex_eq]
  exact A.abs_det_perG

public lemma frame :
    ∃ f : Frame (arithmetic A) (betti A.G) (incl A) (proj A),
      f.per = A.perG ∧ f.m = A.blochMult ∧
        f.lie = (fun i => (A.basisG i).val) ∧
        f.z = fun p i => (A.marking i).z p :=
  ⟨{
    m := A.blochMult
    multiplier := ⟨A.blochMult_pos, A.even_blochMult⟩
    linked := linked A
    compact := compactLifts A s.good
    lift := A.liftP
    lifts i := ⟨A.projG_liftP i, bounded A i⟩
    neron := neron A
    lie i := (A.basisG i).val
    tangent i := (A.basisG i).reduce_eq_zero
    lie_base i := congrArg GS.Lie.val (A.projG_basisG_inl i)
    lie_torus := lie_torus A
    path := path A
    real := real A
    loops := ⟨A.basisPlus, fun i => AddMonoidHom.ext fun t => by
      erw [path_apply, A.mark_log_basisPlus, betti_path]; rfl⟩
    points i := by erw [path_apply, one_smul, OneMotive.exp_log]; rfl
    z p i := (A.marking i).z p
    kummer := kummer A
    per := A.perG
    logs := logs A
    heights := heights A
    components := by rw [realIndex_eq, realIndex_eq]; exact A.realComponents_G
    det_ne := A.det_perG_ne_zero
    det := det A }, rfl,rfl,rfl,rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
