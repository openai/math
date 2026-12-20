module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Cloud
public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Install
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Decoupling matrices

Add the cloud and half pins on a separate block of anchors. We use
a single rig at two positions r (corresponding to two shifts). At
both positions:

* pre-installation, no shift on old block;
* post-installation, old block and cloud block split;
* full post-installation covariance varies in r just by the
  extended probe direction, i.e. a shift on an extended frame.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Filter

variable {s : Kit} {D : Type} [Fintype D] {p : Params D} {a : Tune s p} {f : Frame D}

structure Rig (f : Frame D) (a : Tune s p) where
  l : ℝ
  lmem : l ∈ Set.Ioc (0 : ℝ) 1
  n : ℕ
  d : ℝ

namespace Rig

variable (o : Rig f a)

abbrev K := Leaves D o.n
abbrev I := (f.I ⊕ o.K) ⊕ D

abbrev base := f.P.enlarge o.K
abbrev P : Pins o.I := o.base.enlarge D
abbrev R : Pins o.I := Pins.half .inr
abbrev Q : Pins o.I := o.base.dock D

abbrev pe : PinEmb f.P o.P :=
  (f.P.mapEmb .inl).trans (o.base.mapEmb .inl)

abbrev qe : PinEmb f.P o.Q :=
  (f.P.mapEmb .inl).trans (o.base.dockEmb D)

abbrev split : PinSplit o.P o.R o.Q := o.P.split o.R

abbrev spot : o.K ↪ o.I := Function.Embedding.inr.trans .inl


theorem free_pe : o.pe.Free :=
  (f.P.free_mapEmb _).trans (o.base.free_mapEmb _)

theorem free_qe : o.qe.Free :=
  (f.P.free_mapEmb _).trans (o.base.free_dockEmb _)

/-- Dock residual parameter. -/
def v (r : ℝ) : ℝ := o.l ^ 2 * a.w r

/-- Covariance before docking. -/
def pre (r : ℝ) (X : HMat f.I) : HMat o.I :=
  let top := X.block (a.link o.n f.B) (shelf s D o.n o.d r)
  top.block (((2 * o.l * Real.sqrt a.step) • f.B).vcat ((-2 * o.l * a.w r) • repMat D o.n))
    ((4 * (1 - o.v r)) • 1)

/-- Extended probe matrix. -/
def B : QMat o.I D :=
  (f.B.vcat 0).vcat ((2 / (o.l * Real.sqrt a.step)) • 1)

/-- Covariance formula after docking. -/
def post (z : ℝ) (X : HMat f.I) : HMat o.I :=
  let top := X.block 0 (shelf s D o.n o.d a.θ)
  top.block (QMat.vcat 0 ((-2 / o.l) • repMat D o.n)) ((-4 : ℝ) • 1)
    + z • o.B.cov

variable (r : ℝ) (X : HMat f.I)

theorem pre_one : (o.pre 1 X).select Sum.inl = a.sky o.n o.d f.B X := by
  unfold pre Tune.sky; hmat

theorem post_inl :
    (o.post r X).select Sum.inl =
      (X + r • f.B.cov).block 0 (shelf s D o.n o.d a.θ) := by
  unfold post B; hmat


theorem select_old : QMat.select o.pe.anc = QMat.select (Sum.inl : f.I → f.I ⊕ o.K) *
    QMat.select (Sum.inl : f.I ⊕ o.K → o.I) := by
  rw [QMat.select_mul]; rfl

theorem select_spot : QMat.select o.spot = QMat.select (Sum.inr : o.K → f.I ⊕ o.K) *
    QMat.select (Sum.inl : f.I ⊕ o.K → o.I) := by
  rw [QMat.select_mul]; rfl

theorem select_B : QMat.select o.qe.anc * o.B = f.B := by
  change QMat.select o.pe.anc * o.B = _
  rw [o.select_old]; unfold B; hmat

theorem pre_old : (o.pre r X).select o.pe.anc = X := by
  rw [HMat.select,select_old]; unfold pre; hmat

theorem post_old : (o.post r X).select o.qe.anc = X + r • f.B.cov := by
  change (o.post r X).select o.pe.anc = _
  rw [HMat.select,select_old]; unfold post B; hmat

theorem pre_spot : (o.pre r X).select o.spot = shelf s D o.n o.d r := by
  rw [HMat.select,select_spot]; unfold pre; hmat

theorem post_spot : (o.post r X).select o.spot = shelf s D o.n o.d a.θ := by
  rw [HMat.select,select_spot]; unfold post B; hmat

theorem post_shift (z : ℝ) (N : HMat f.I) :
    o.post r X + z • o.B.cov + N.pull (QMat.select o.qe.anc) =
      o.post (r + z) (X + N) := by
  change _ + N.pull (QMat.select o.pe.anc) = _
  rw [o.select_old]; unfold post; hmat

theorem pre_res : o.R.res (o.pre r X) = (o.v r) • (1 : HMat D) := by
  unfold R
  rw [Pins.res,Pins.half_inr_mat]
  unfold pre; hmat

abbrev packet : Solo o.I o.K := probes s o.d o.spot

theorem pre_cross :
    o.packet.cross o.R (o.pre r X) =
      ((o.l * a.w r) • (1 : QMat D D)) * (repMat D o.n).adj := by
  unfold Solo.cross packet R
  rw [probes_asks,select_spot,Pins.half_inr_mat]
  unfold pre; hmat

variable {r X}

theorem v_pos (hr : 1 ≤ r) : 0 < o.v r :=
  mul_pos (pow_pos o.lmem.1 _) (a.w_pos hr)

theorem pre_res_pos (hr : 1 ≤ r) : (o.R.res (o.pre r X)).PosDef := by
  rw [pre_res]
  exact HMat.posDef_one.smul (o.v_pos hr)

theorem scalar_inv {r : ℝ} (h : 0 < r) :
    (r • (1 : HMat D))⁻¹ = r⁻¹ • 1 := by
  apply HMat.ext
  apply QMat.inv_eq_of_mul_eq_one
  hmat [h]

theorem after (hr : 1 ≤ r) (hx : o.P.Legal (o.pre r X)) :
    o.R.after (o.pre r X) = o.post (a.step / a.w r) X := by
  have sq := Real.sq_sqrt a.step_pos.le
  have e : a.w r = r - a.θ := rfl
  rw [Pins.after_eq _ hx.pos (o.pre_res_pos hr), pre_res, scalar_inv (o.v_pos hr)]
  unfold R
  rw [Pins.half_inr_mat]
  unfold pre post Tune.link shelf v B
  hmat [sq, Real.sqrt_pos.mpr a.step_pos, o.lmem.1, a.w_pos hr, e]

theorem pre_legal_mono {Y : HMat f.I} (hx : o.P.Legal (o.pre r X)) (h : X ≤ Y) :
    o.P.Legal (o.pre r Y) :=
  hx.mono <| (HMat.block_le_block _).mpr
    ⟨(HMat.block_le_block _).mpr ⟨h,le_rfl⟩,le_rfl⟩

section
variable {A E : Type} [Finite A] [Finite E] {P : Pins A}

private theorem floor_enlarge (h : P.base.PosDef) :
    (P.enlarge E).floor = P.floor.block 0 (1 : HMat E) := by
  rw [Pins.enlarge, P.floor_map_formula _ h]
  change 1 + (P.floor - 1).pull (QMat.select Sum.inl) = _
  hmat

private theorem legal_swap (h : P.base.PosDef)
    {X : HMat A} {C : QMat A D} {G : QMat A E} {Y : HMat E} {U : QMat E D} {W : HMat D}
    (hx : ((P.enlarge D).enlarge E).Legal ((X.block C W).block (G.vcat U.adj) Y)) :
    ((P.enlarge E).enlarge D).Legal ((X.block G Y).block (C.vcat U) W) := by
  have he : (P.enlarge E).base.PosDef := P.base_map_pos _ h
  rw [Pins.legal_iff, floor_enlarge he, floor_enlarge h]
  refine ⟨(P.enlarge E).base_map_pos _ he, ?_⟩
  have hd : (P.enlarge D).base.PosDef := P.base_map_pos _ h
  have hm := hx.margin
  rw [floor_enlarge hd, floor_enlarge h] at hm
  let S : QMat ((A ⊕ E) ⊕ D) ((A ⊕ D) ⊕ E) :=
    QMat.block (QMat.block 1 0 0 0) (QMat.vcat 0 1) (QMat.hcat 0 1) 0
  have hS : S.IsFullRow := by
    have heq : S * S.adj = 1 := by unfold S; hmat
    intro v hv
    rw [← QMat.mul_one v, ← heq, ← QMat.mul_assoc, hv, QMat.zero_mul]
  exact Eq.mp (congrArg HMat.PosDef (by unfold S; hmat)) (hm.push hS)

end

private def smallCov (f : Frame D) (a : Tune s p) (r l : ℝ) : HMat (f.I ⊕ D) :=
  f.X.block ((2 * l * Real.sqrt a.step) • f.B) ((4 * (1 - l ^ 2 * a.w r)) • 1)

open Topology in
private theorem smallCov_legal (f : Frame D) (a : Tune s p) (r : ℝ) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), (f.P.enlarge D).Legal (smallCov f a r l) := by
  have h0 : (f.P.enlarge D).Legal (smallCov f a r 0) := by
    rw [smallCov, mul_zero,zero_mul,zero_smul,f.legal.enlarge,HMat.posDef_block_iff,HMat.schur]
    refine ⟨f.legal.margin, ?_⟩
    rw [show _ - _ = (3 : ℝ) • (1 : HMat D) by hmat]
    exact HMat.posDef_one.smul (by norm_num)
  have hc : Continuous (smallCov f a r) := by unfold smallCov; fun_prop
  exact hc.continuousWithinAt.eventually h0.eventually

structure Ready : Prop where
  pos : 0 < o.n
  tall : a.Tall o.n o.d
  first : o.P.Legal (o.pre a.r₀ f.X)
  last : o.P.Legal (o.pre 1 f.X)

private theorem tall_legal {r l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    (h : (f.P.enlarge D).Legal (smallCov f a r l)) (n : ℕ) :
    ∀ᶠ d in atTop, let o : Rig f a := ⟨l,hl,n,d⟩; o.P.Legal (o.pre r f.X) := by
  filter_upwards [h.eventually_enlarge
    ((a.link n f.B).vcat ((-2 * l * a.w r) • repMat D n).adj) (shelf s D n 0 r)]
      with d hd
  have e : shelf s D n 0 r + d • 1 = shelf s D n d r := by unfold shelf; hmat
  rw [e, smallCov] at hd
  exact legal_swap f.legal.base_pos hd

open Topology in
theorem exists_ready (f : Frame D) (a : Tune s p) :
    ∃ l, ∃ hl : l ∈ Set.Ioc (0 : ℝ) 1, ∀ n : ℕ, 0 < n →
      ∀ᶠ d in atTop, (⟨l,hl,n,d⟩ : Rig f a).Ready := by
  obtain ⟨l,h0,h1,hl⟩ := ((smallCov_legal f a a.r₀).and
    ((smallCov_legal f a 1).and (Ioc_mem_nhdsGT zero_lt_one))).exists
  refine ⟨l,hl,fun n hn => ?_⟩
  filter_upwards [a.eventually_tall n,tall_legal hl h0 n,tall_legal hl h1 n]
    with d ht he hr using ⟨hn,ht,he,hr⟩

variable {o}

abbrev plane (h : o.Ready) : Frame D where
  I := o.I
  P := o.Q
  B := o.B
  X := o.post p.z f.X
  legal := by
    have hx := o.split.legal_after h.first (o.pre_res_pos a.r₀_one)
    rwa [o.after a.r₀_one h.first, a.shift₀] at hx

abbrev ext (h : o.Ready) : Ext f (plane h) p.z where
  pe := o.qe
  free := o.free_qe
  X_eq := o.post_old _ _
  B_eq := o.select_B

theorem plane_split (h : o.Ready) {C : Type} {c : D → C} (d : f.Split c) :
    ∃ d' : (plane h).Split c, d'.c ∘ (ext h).pe.anc = d.c := by
  have hp : f.P.Half d.pos := d.pins
  let b : o.K → C := c ∘ Prod.fst
  let c' : o.I → C := Sum.elim (Sum.elim d.c b) c
  have hb : o.B.Colored c' c :=
    Geo.colored_vcat (Geo.colored_vcat d.B_color QMat.Graded.zero)
      (Geo.colored_smul _ QMat.Graded.one)
  refine ⟨⟨_, c', (hp.map .inl).dock D, ?_, hb⟩, rfl⟩
  have hj : (repMat D o.n).Colored b c := by
    apply Geo.colored_smul
    exact QMat.Graded.select (fun _ => rfl)
  change (o.post p.z f.X).mat.Colored c' c'
  have hs : (shelf s D o.n o.d a.θ).mat.Colored b b :=
    (Geo.colored_smul _ QMat.Graded.one).sub (Geo.colored_smul _ (hj.mul hj.adj))
  exact (Geo.colored_block (Geo.colored_block d.X_color QMat.Graded.zero hs)
    (Geo.colored_vcat QMat.Graded.zero (Geo.colored_smul _ hj))
    (Geo.colored_smul _ QMat.Graded.one)).add (Geo.colored_smul _ (hb.mul hb.adj))

end Rig
end OAI.NumberTheory.BSD.RADCOM.C10.Wing
