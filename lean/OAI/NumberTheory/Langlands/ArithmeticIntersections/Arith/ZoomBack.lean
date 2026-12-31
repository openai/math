module

public import OAI.NumberTheory.Langlands.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedNeutrals
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagNRet
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.DiagonalNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
import OAI.NumberTheory.Langlands.EReturn
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProfitUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Zoom return for neutral laws

The base neutrals embed externally into the rational coefficients of a zoom limit.
Lift ports to UI bundles; these give ports on neutrals of an ordinary limit, with
identical values on all base-neutral tests. Return by diagonal externality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Filter Topology Law

section Degrees

variable {R : Arith} (c : {x : ℝ // 0 < x}) (A : R.Bundle) [Coherent R]

theorem Bundle.dPlus_scale (x : ℝ) :
    (A.scale c).dPlus (c * x) = c * A.dPlus x := by
  apply le_antisymm
  · refine (A.scale c).dPlus_le_of_monic fun X f hf => ?_
    change c * R.deg X - ((c:ℝ) * x) * R.rk X ≤ _
    rw [mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (A.monic_le_dPlus hf _) c.2.le
  · rw [mul_comm, ← le_div_iff₀ c.2]
    refine A.dPlus_le_of_monic fun X f hf => ?_
    rw [le_div_iff₀ c.2,mul_comm,mul_sub,← mul_assoc]
    exact (A.scale c).monic_le_dPlus hf _

theorem Bundle.dAbs_scale (x : ℝ) :
    (A.scale c).dAbs (c * x) = c * A.dAbs x := by
  unfold dAbs dNeg
  rw [dPlus_scale,scale_deg,scale_rank]
  ring

end Degrees

variable {I : Type} {U : UFrame I} {R : Arith} {c : I → {x : ℝ // 0 < x}}

namespace ZoomBack

abbrev Unbounded (U : UFrame I) (c : I → {x : ℝ // 0 < x}) :=
  Tendsto (fun i => (c i : ℝ)) U.f atTop

section Unscale

variable [Coherent R] (hc : Unbounded U c)
variable {A : ∀ i, (R.scale (c i)).Bundle}

include hc

theorem tendsto_abs (h : UI U A) :
    Tendsto (fun i => (A i).unscale.dAbs 0) U.f (𝓝 0) := by
  obtain ⟨K,hK⟩ := h.bound_dAbs
  refine squeeze_zero' (Eventually.of_forall fun i => (A i).unscale.dAbs_nonneg _)
    ?_ (tendsto_const_nhds.div_atTop (a := K) hc)
  refine hK.mono fun i hi => ?_
  rw [le_div_iff₀ (c i).2,mul_comm,← Bundle.dAbs_scale,mul_zero]
  exact hi

theorem ui (h : UI U A) : UI U (fun i => (A i).unscale) := by
  refine UI.of_escape h.rank fun ε hε => ⟨0,?_⟩
  simpa only [Bundle.escape, neg_zero, Bundle.dAbs] using
    (tendsto_abs hc h).eventually_le_const hε

theorem neutral (h : UI U A) {S : Arith} [Coherent S]
    {p : Passage U (fun _ => R) S} {B : S.Bundle}
    (b : Bridge p (fun i => (A i).unscale) B) : B.Neutral :=
  B.neutral_iff_dAbs.mpr (tendsto_nhds_unique
    (b.tendsto_dAbs tendsto_const_nhds) (tendsto_abs hc h))

@[instance_reducible]
def unzoom {d : UIClosed U (fun i => R.scale (c i))} {d' : UIClosed U (fun _ => R)}
    (X : UISeq d) : UISeq d' :=
  UISeq.of _ (ui hc (UISeq.ui X))

end Unscale

end ZoomBack

theorem portSurj_rat (R : Arith) : R.ratClass.inclT.toAF.PortSurj := by
  refine AF.portSurj_of_roof (F := R.ratClass.inclT.toAF) (fun X => ⟨X, ⟨.refl _⟩⟩) ?_
  intro (A : R.Bundle) (B : R.Bundle) f
  let g := R.ratClass.gen.map f
  have h : A.Rat B g := Bundle.rat_arrow f
  let D := Bundle.of (A.graph B g).obj
  let u := A.src B g
  let v := A.tgt B g
  have hu : (D.map A u).IsIso :=
    ((D.monic_map_iff _ _).mpr h.src_monic).isIso
      (D.iso.inv_epic.seq ((A.mapIn_epic u).mpr h.src_gen_epic))
  let j := Bundle.Rat.iso (e := hu.iso) (D.rat_map A u)
  refine ⟨D, j, v, rat_faithful ?_⟩
  exact ((Mor.seq_assoc D.iso.inv (A.mapIn u) g).trans
    (congrArg (D.iso.inv ≫ₐ ·) h.roof)).symm

def genReading (R : Arith) : Reading R.B := (reading R.G).pre R.gen

theorem pre_ratClass (R : Arith) :
    (reading R.RatCat).pre R.ratClass.inclT.toAF = R.genReading :=
  Reading.ext (fun _ => rfl) fun f => (rat_scales.rk_eq (R.ratClass.inclT.map f)).symm

theorem pre_nIncl (R : Arith) [NeutralTensor R] :
    R.genReading.pre R.nIncl = reading R.N :=
  Reading.ext (fun _ => rfl) fun f => (nRat_scales.seq_one rat_scales).rk_eq f

theorem pre_bundleT {S : Arith} (m : Map R S) :
    S.genReading.pre m.bundleT.toAF = R.genReading := by
  refine Reading.ext (fun _ => m.rank_eq _) ?_
  intro (A : R.Bundle) (B : R.Bundle) f
  have h : m.g.Scales 1 := AF.scales_one_iff.mpr ⟨m.exactG,m.rank_eq⟩
  exact (congrArg (len S.G).rk (m.bundle_map A B f)).trans (h.rk_eq _)

variable {ι : Type} [Fintype ι]

theorem Passage.tendsto_port_gen {S : I → Arith} (p : Passage U S R)
    (f : Fmt (UISeq p.closed) ι) {A : Ac} (j : AF A (UISeq p.closed)) :
    Tendsto (fun i => (S i).genReading.port (f.map (projB i).toAF) (j.seq (projB i).toAF))
      U.f (𝓝 (R.genReading.port (f.map p.bundleT.toAF) (j.seq p.bundleT.toAF))) := by
  simp only [Reading.port_map]
  suffices h : ∀ {X Y : UISeq p.closed} (g : Mor X Y),
      Tendsto (fun i => (S i).genReading.rk ((projB i).map g)) U.f
        (𝓝 (R.genReading.rk (p.bundleT.map g))) from
    Reading.tendsto_vals _ _ (p.bridge (UISeq.ui _)).tendsto_rank
      (p.bridge (UISeq.ui _)).tendsto_rank fun _ _ => h
  intro X Y g
  let a := p.bridge (UISeq.ui X)
  let b := p.bridge (UISeq.ui Y)
  have t := (a.GenMor_mor b (fun i => (S i).obj.map ((projB i).map g))).range
  have e : a.mor b (fun i => (S i).obj.map ((projB i).map g)) = R.obj.map (p.bundleT.map g) :=
    (Mor.aid_seq _).trans (Mor.seq_aid _)
  rw [e] at t
  exact t.tendsto_rk

namespace ZoomBack

variable [NeutralTensor R]

@[instance_reducible]
def up (R : Arith) [NeutralTensor R] (c : {x : ℝ // 0 < x}) :
    TFun R.N (R.scale c).N where
  obj X := ((Bundle.scale_neutral c _).mpr (R.neutral_ofN X)).inN
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := (TFun.id R.N).mul_nat f g
  assoc X Y Z := (TFun.id R.N).assoc X Y Z
  braid X Y := (TFun.id R.N).braid X Y
  lunit X := (TFun.id R.N).lunit X
  runit X := (TFun.id R.N).runit X

@[instance_reducible]
def embed (U : UFrame I) (R : Arith) [NeutralTensor R] (c : I → {x : ℝ // 0 < x}) :
    TFun R.N (NSeq U (fun i => R.scale (c i))) :=
  (U.seqSub _).liftT (.pi (fun i => up R (c i))) fun X =>
    ⟨len _ X, .of_forall fun _ => le_rfl⟩

variable {M : Arith} [NeutralTensor M]
    (p : Passage U (fun i => R.scale (c i)) M)

abbrev zn : TFun R.N M.N := (embed U R c).seq p.neutralT

abbrev zb : TFun R.N M.based.N := (zn p).seq M.baseNeutrals

abbrev zr : TFun R.N M.based.RatCat := (zb p).seq M.based.nRat

theorem embed_exact : (embed U R c).toAF.Exact := by
  intro X Y Z f g h
  have h' := (AF.pi_exact (F := fun i => (up R (c i)).toAF)
    (fun _ _ _ _ _ _ e => ⟨e.monic, e.exact, e.epic⟩)) h
  exact ⟨h'.monic, h'.exact, h'.epic⟩

theorem scales_zn : (zn p).toAF.Scales 1 :=
  AF.scales_one_iff.mpr ⟨embed_exact.seq p.neutral_exact,
    fun X => tendsto_nhds_unique (p.tendsto_len_neutral (embed U R c X)) tendsto_const_nhds⟩

theorem scales_zb : (zb p).toAF.Scales 1 :=
  (scales_zn p).seq_one (baseNeutrals_scales _)

theorem scales_zr : (zr p).toAF.Scales 1 :=
  (scales_zb p).seq_one nRat_scales

variable {S : Arith} [NeutralTensor S] [Coherent S] [Coherent R]
    (q : Passage U (fun _ => R) S)

theorem exchange (hc : Unbounded U c) (f : Fmt (UISeq p.closed) ι) :
    ∃ g : Fmt S.N ι,
      M.genReading.port (f.map p.bundleT.toAF) ((zn p).toAF.seq M.nIncl) =
        (reading S.N).port g (((U.diagT R.N).seq q.neutralT).toAF) := by
  let f' : Fmt (UISeq q.closed) ι := ⟨unzoom hc f.src, unzoom hc f.tgt, f.arr⟩
  let lift (X : UISeq p.closed) : S.N :=
    ⟨q.bundleT (unzoom hc X),
      neutral hc (UISeq.ui X) (q.bridge (ui hc (UISeq.ui X)))⟩
  let g : Fmt S.N ι := ⟨lift f.src, lift f.tgt, (f'.map q.bundleT.toAF).arr⟩
  let k := ((U.diagT R.N).seq q.neutralT).toAF
  refine ⟨g,?_⟩
  rw [← pre_nIncl]
  refine Eq.trans ?_ (S.genReading.port_map g S.nInclT k)
  exact tendsto_nhds_unique
    (p.tendsto_port_gen f (((embed U R c).toAF).seq (NSeq.incl p.closed)))
    (q.tendsto_port_gen f' (((U.diagT R.N).toAF).seq (NSeq.incl q.closed)))

theorem exchange_rat (hc : Unbounded U c) (hp : p.bundleT.toAF.PortSurj)
    (f : Fmt M.based.RatCat ι) :
    ∃ g : Fmt S.N ι,
      (reading _).port f (zr p).toAF =
        (reading _).port g (((U.diagT R.N).seq q.neutralT).toAF) := by
  obtain ⟨f',⟨e⟩⟩ := portSurj_rat _ f
  obtain ⟨f'',⟨j⟩⟩ := hp (f'.map M.unbase.bundleT.toAF)
  obtain ⟨g,hg⟩ := exchange p q hc f''
  refine ⟨g, ((reading _).vals_iso _ e).symm.trans ?_⟩
  let k := (zb p).toAF.seq M.based.nIncl
  let k' := (zn p).toAF.seq M.nIncl
  refine ((reading _).port_map f' M.based.ratClass.inclT k).trans ?_
  rw [pre_ratClass, ← pre_bundleT M.unbase, ← Reading.port_map]
  rw [← hg]
  let i : AI (k.seq M.unbase.bundleT.toAF) k' :=
    ⟨fun _ => ⟨aid _,aid _,Mor.aid_seq _,Mor.aid_seq _⟩,
      fun f => (Mor.seq_aid (k'.map f)).trans (Mor.aid_seq _).symm⟩
  exact (M.genReading.port_coeff _ i).trans (M.genReading.vals_iso _ j).symm

end ZoomBack

namespace ZoomBack

theorem external_zr [Full R] [Trimmed R] [DiagNRet R] [U.CI]
    [LimitsAPI] [DiagonalAPI] [PortCriterion]
    {M L : Arith} [NeutralTensor M] {t : Map M L}
    (l : ALim U (fun i => R.scale (c i)) t) (hc : Unbounded U c) :
    (zr l.pass).External := by
  obtain ⟨S,_,_,b,_,_,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag b.pass
  have h := (DiagNRet.ret d).external
  rw [TFun.external_iff,realizable_iff_portVal] at h ⊢
  intro n f
  have hp : l.pass.bundleT.toAF.PortSurj := by
    intro _ _ p
    obtain ⟨z,⟨j⟩⟩ := l.portSurj_b p
    exact ⟨z, ⟨⟨⟨j.src.hom,j.src.inv,j.src.hom_inv,j.src.inv_hom⟩,
      ⟨j.tgt.hom,j.tgt.inv,j.tgt.hom_inv,j.tgt.inv_hom⟩,
      fun i => j.intertwine i⟩⟩⟩
  obtain ⟨g,e⟩ := exchange_rat l.pass b.pass hc hp f
  change ((reading _).port f (zr l.pass).toAF).Admissible
  rw [e,Reading.port_coeff _ _ d.neutralTI.toAI]
  exact h g

end ZoomBack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
