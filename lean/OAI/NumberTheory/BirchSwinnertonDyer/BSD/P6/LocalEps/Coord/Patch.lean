module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.LogAccess

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

open Common Filter Band Module
open scoped TensorProduct Topology

namespace Coord

variable {V W : CRep ℚ_[p] (Gp p)} (c : Coord V) (d : Coord W)

/-!
# Meromorphic patches

Change of coordinates meromorphically on the core. On the
tip by restriction; on de Rham periods by realization.
-/

lemma dense_low : DenseRange c.low := by
  refine Metric.denseRange_iff.mpr fun x r hr => ?_
  choose y hy using fun i => Metric.denseRange_iff.mp (B.dense_center p tip) (x i) r hr
  refine ⟨fun i => B.put p (B.center _ (y i)), (dist_pi_lt_iff hr).mpr fun i => ?_⟩
  change dist (x i) (B.L p (B.put p _)) < r
  rw [B.L_put]
  change dist _ (B.res (core_lo p) _) < _
  rw [B.res_center]
  exact hy i

lemma isometry_inD : Isometry c.inD :=
  fun x y => c.regl_isometry x.val y.val

def intoD {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
    (f : E →L[ℚ_[p]] c.ClearD)
    (h : ∀ x, ∃ y, c.inD y = f x) : E →L[ℚ_[p]] c.D (core p) where
  toFun x := (h x).choose
  map_add' x y := c.inD_inj (by
    rw [map_add c.inD,(h _).choose_spec,(h _).choose_spec,(h _).choose_spec,map_add])
  map_smul' x y := c.inD_inj (by
    rw [map_smul c.inD,(h _).choose_spec,(h _).choose_spec,map_smul]; rfl)
  cont := c.isometry_inD.isEmbedding.continuous_iff.mpr
    (f.continuous.congr (fun x => (h x).choose_spec.symm))

structure Patch where
  dr : Periods p V →ₗ[BDR p] Periods p W
  raw : c.Clear →L[ℚ_[p]] d.Clear
  lip : (c.ι → B.Tip p) →L[ℚ_[p]] (d.ι → B.Tip p)
  gal (g) (x) : dr (Periods.gal (base p) V g x) = Periods.gal (base p) W g (dr x)
  plate (x) : d.view (raw x) = dr (c.view x)
  low (x) : lip (c.low x) = d.low (raw x)

namespace Patch

variable {c d} (P : Patch c d)

lemma mer (g : Gp p) (x) : P.raw (c.mer g x) = d.mer g (P.raw x) :=
  d.view_inj (by rw [plate,view_mer,view_mer,plate,gal])

lemma diag (g : Gp p) (x) : P.lip (c.diag g x) = d.diag g (P.lip x) :=
  c.dense_low.induction_on x (isClosed_eq
    (P.lip.continuous.comp (c.continuous_diag g))
    ((d.continuous_diag g).comp P.lip.continuous))
    (fun y => by rw [← low_mer, low,low,← low_mer,mer])

def block : c.ClearD →L[ℚ_[p]] d.ClearD :=
  (P.raw.comp c.ClearD.subtypeL).codRestrict _ fun x =>
    (d.mem_ClearD _).mpr fun g hg => by
      change d.mer g (P.raw x.val) = P.raw x.val
      rw [← mer,(c.mem_ClearD _).mp x.property _ hg]

def endMap : c.D tip →L[ℚ_[p]] d.D tip :=
  (P.lip.comp (c.D tip).subtypeL).codRestrict _ fun x g hg => by
    change d.diag g (P.lip x.val) = P.lip x.val
    rw [← diag,x.property _ hg]

lemma block_gD (g x) : P.block (c.gD g x) = d.gD g (P.block x) :=
  Subtype.ext (P.mer g x.val)

lemma end_gal (g x) : P.endMap (c.gal g x) = d.gal g (P.endMap x) :=
  Subtype.ext (P.diag g x.val)

lemma block_vD (x) : d.vD (P.block x) = P.dr (c.vD x) :=
  P.plate x.val

lemma block_lD (x) : d.lD (P.block x) = P.endMap (c.lD x) :=
  Subtype.ext (P.low x.val).symm

def stage : DR (base p) V →ₗ[ℚ_[p]] DR (base p) W where
  toFun x := ⟨P.dr x.val, (mem_DR ..).mpr fun g => by rw [← gal,x.property.1]⟩
  map_add' x y := D.ext (map_add P.dr x.val y.val)
  map_smul' a x := D.ext (map_smul (P.dr.restrictScalars ℚ_[p]) a x.val)

def Regular : Prop :=
  ∀ x ∈ Periods.fil p V 0, P.dr x ∈ Periods.fil p W 0

variable (h : P.Regular)

def thread (h : P.Regular) : c.skein →ₗ[ℚ_[p]] d.skein :=
  ((P.stage.comp c.flag).prod (P.block.toLinearMap.comp c.cloth)).codRestrict _
    fun x => by
      change d.vD (P.block (c.cloth x)) + P.dr _ ∈ Periods.fil p W 0
      rw [block_vD,← map_add]
      exact h _ (c.cloth_mem _)

lemma flag_thread (x) : d.flag (P.thread h x) = P.stage (c.flag x) := rfl
lemma cloth_thread (x) : d.cloth (P.thread h x) = P.block (c.cloth x) := rfl

include h in
lemma regular_inD (x) : ∃ y, d.inD y = P.block (c.inD x) := by
  rw [← inD_range, block_vD]
  exact h _ ((c.inD_range _).mpr ⟨_,rfl⟩)

def bind (h : P.Regular) : c.D (core p) →L[ℚ_[p]] d.D (core p) :=
  d.intoD (P.block.comp c.inD) (P.regular_inD h)

lemma bind_spec (x) : d.inD (P.bind h x) = P.block (c.inD x) :=
  (P.regular_inD h x).choose_spec

lemma bind_gal (g x) : P.bind h (c.gal g x) = d.gal g (P.bind h x) :=
  d.inD_inj (by rw [bind_spec, ← gD_inD, ← gD_inD, bind_spec,block_gD])

lemma bind_res (x) :
    d.res (core_lo p) (P.bind h x) = P.endMap (c.res (core_lo p) x) := by
  rw [← lD_inD, bind_spec,block_lD,lD_inD]

lemma bind_phi (x) :
    d.phi (core_hi p) (P.bind h x) = d.rD (P.block (c.inD x)) := by
  rw [← rD_inD,bind_spec]

lemma woven_thread (x) :
    d.woven (P.thread h x) = P.bind h (c.woven x) :=
  d.inD_inj (by rw [woven_spec,cloth_thread,bind_spec,woven_spec,map_sub,block_gD])

lemma short_thread (x) : d.short (P.thread h x) = P.endMap (c.short x) :=
  P.block_lD _

lemma long_thread (x) : d.long (P.thread h x) = d.rD (P.block (c.cloth x)) := rfl

end Patch

/-! ## Weighted sums of patches -/

variable {ι : Type} [Fintype ι]

structure Beam (c : Coord V) (d : Coord W) (ι : Type) where
  pane : ι → Patch c d
  pass (i) : (pane i).Regular

namespace Beam

variable {c d} (F : Beam c d ι)
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] (b : ι → R)

/-- Compatibility on the tip including the Frobenius boundary. -/
def Covers (s t : R) : Prop :=
  ∀ (r : R) x, (∑ i, (b i * t) • Box.tmul r (d.rD ((F.pane i).block x))) =
    ∑ i, (b i * s) • Box.tmul r ((F.pane i).endMap (c.rD x))

def shade :
    R ⊗[ℚ_[p]] DR (base p) V →ₗ[R] R ⊗[ℚ_[p]] DR (base p) W :=
  ∑ i, b i • (F.pane i).stage.baseChange R

def north : Box R (c.D (core p)) →L[R] Box R (d.D (core p)) :=
  ∑ i, b i • Box.right p R ((F.pane i).bind (F.pass i))

def south : Box R (c.D tip) →L[R] Box R (d.D tip) :=
  ∑ i, b i • Box.right p R (F.pane i).endMap

lemma north_v (w : R) (x) :
    F.north b (c.v w _ x) = d.v w _ (F.north b x) := by
  rw [north,sum_apply,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,smul_apply,map_smul,
    right_v _ _ _ _ ((F.pane i).bind_gal _ _)]

lemma south_v (w : R) (x) :
    F.south b (c.v w _ x) = d.v w _ (F.south b x) := by
  rw [south,sum_apply,sum_apply,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,smul_apply,map_smul,
    right_v _ _ _ _ ((F.pane i).end_gal _)]

variable {F b} {s t : R} (h : F.Covers b s t)
include h

lemma horizontal (x) : F.south b (c.u s x) = d.u t (F.north b x) := by
  induction x using Box.induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ i j => rw [map_add,map_add,i,j,map_add,map_add]
  | tmul r x =>
    rw [south,north,sum_apply,sum_apply,map_sum]
    simp_rw [smul_apply,map_smul, Box.right_tmul,u_apply]
    simp_rw [map_sub,map_smul,Box.right_tmul,smul_sub,Finset.sum_sub_distrib]
    simp_rw [Patch.bind_res, Patch.bind_phi, ← rD_inD, ← mul_smul]
    rw [h]

variable (F b) in
def prism (w : R) : c.coker w (core p) →ₗ[R] d.coker w (core p) :=
  c.cokerLift w ((d.qv w _).comp (F.north b).toLinearMap)
    (fun x => show d.qv w _ (F.north b _) = 0 by rw [north_v, qv_v])

namespace Covers

def ray (h : F.Covers b s t) (w : R) : Trio.Hom (c.cube s w) (d.cube t w) where
  f0 := (F.north b).toLinearMap
  f1 := (F.north b).toLinearMap.prodMap (F.south b).toLinearMap
  f2 := (F.south b).toLinearMap
  comm0 x := Prod.ext (F.north_v b w x).symm (horizontal h x).symm
  comm1 x := by
    change d.u t (F.north b x.1) - d.v w _ (F.south b x.2) =
      F.south b (c.u s x.1 - c.v w _ x.2)
    rw [map_sub,horizontal h,south_v]

lemma proj (w : R) (x) : d.proj t w ((h.ray w).h1 x) = F.prism b w (c.proj s w x) := by
  obtain ⟨y,rfl⟩ := (c.cube s w).q1_surjective x
  rfl

lemma f1 (w : R) (x) : (h.ray w).f1 x = (F.north b x.1,F.south b x.2) := rfl

lemma natural {S : Type} [NormedCommRing S] [NormedAlgebra ℚ_[p] S]
  [IsUltrametricDist S]
    (σ : R →ₐ[ℚ_[p]] S) (hσ : Continuous σ)
    {b' : ι → S} (hb : ∀ i, σ (b i) = b' i)
    {w : R} {w' s' t' : S}
    (hw : σ w = w') (hs : σ s = s') (ht : σ t = t')
    (h' : F.Covers b' s' t') :
    (d.cubeMap σ hσ ht hw).comp (h.ray w) =
      (h'.ray w').comp (c.cubeMap σ hσ hs hw) := by
  have u (x) : Box.coeff σ hσ (F.north b x) = F.north b' (Box.coeff σ hσ x) := by
    simp_rw [north,sum_apply,map_sum,smul_apply,Box.coeff_smul,hb, Box.coeff_right]
  have v (x) : Box.coeff σ hσ (F.south b x) = F.south b' (Box.coeff σ hσ x) := by
    simp_rw [south,sum_apply,map_sum,smul_apply,Box.coeff_smul,hb, Box.coeff_right]
  exact Trio.Map.ext (LinearMap.ext u)
    (LinearMap.ext fun x => Prod.ext (u x.1) (v x.2))
    (LinearMap.ext v)

lemma leadRay (r : R) (x : c.skein) :
    (h.ray 0).f1 (c.lead s (r ⊗ₜ x)) =
      d.lead t (∑ i, b i • (r ⊗ₜ (F.pane i).thread (F.pass i) x)) := by
  rw [f1,lead_tmul,map_sum]
  simp_rw [map_smul]
  conv_rhs =>
    arg 2
    ext i
    rw [d.lead_tmul,Patch.woven_thread, Patch.long_thread,Patch.short_thread]
  apply Prod.ext
  · simp only [Prod.fst_sum,Prod.smul_fst,north,sum_apply, smul_apply, Box.right_tmul]
  · rw [south,sum_apply]
    simp only [Prod.snd_sum,Prod.smul_snd, smul_apply,map_sub,map_smul,
      Box.right_tmul,smul_sub,Finset.sum_sub_distrib,← mul_smul]
    rw [h]
    simp_rw [mul_comm s]
    rfl

lemma expRay [IsModuleTopology ℚ_[p] V] [IsModuleTopology ℚ_[p] W]
    [CompleteSpace R] (x) :
    (h.ray 0).h1 (c.exp s x) = d.exp t (F.shade b x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ u v => rw [map_add,map_add,u,v,map_add,map_add]
  | tmul r x =>
    obtain ⟨z,rfl⟩ := c.onto_flag x
    let y := ∑ i, b i • (r ⊗ₜ[ℚ_[p]] (F.pane i).thread (F.pass i) z)
    have e : F.shade b (r ⊗ₜ c.flag z) = d.flag.baseChange R y := by
      rw [shade,LinearMap.sum_apply]
      unfold y
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, map_smul,
        LinearMap.baseChange_tmul,Patch.flag_thread]
    rw [exp_skein,e,exp_ignite, ignite_flag,Trio.Map.h1_q1]
    exact congrArg _ (Subtype.ext (h.leadRay r z))

end Covers
end Beam

namespace Patch

variable {c d} (P : Patch c d) (h : P.Regular)
  {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R]

def beam (h : P.Regular) : Beam c d Unit where
  pane _ := P
  pass _ := h

lemma beam_covers (a : ℚ_[p])
    (ha : ∀ x, d.rD (P.block x) = a • P.endMap (c.rD x))
    (s t : R) (he : a • t = s) : (P.beam h).Covers (fun _ => 1) s t := by
  intro r x
  simp only [beam, Fintype.sum_unique, one_mul]
  rw [ha,Box.tmul_smul_right,Box.smul_t,Box.smul_t,
    smul_comm t a,← he,smul_assoc,Box.smul_t t,Box.smul_t a]

variable (R) in
lemma beam_north : (P.beam h).north (fun _ => (1:R)) =
    Box.right p R (P.bind h) := by simp [Beam.north,beam]

variable (R) in
lemma beam_south : (P.beam h).south (fun _ => (1:R)) =
    Box.right p R P.endMap := by simp [Beam.south,beam]

omit [IsUltrametricDist R] in
lemma beam_shade (r : R) (x) :
    (P.beam h).shade (fun _ => (1:R)) (r ⊗ₜ x) = r ⊗ₜ P.stage x := by
  rw [Beam.shade, Fintype.sum_unique,one_smul,LinearMap.baseChange_tmul]
  rfl

end Patch
end Coord
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
