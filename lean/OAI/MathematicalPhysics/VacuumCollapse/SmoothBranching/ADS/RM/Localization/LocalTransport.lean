module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Page
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalSob
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Physical meaning of localization

The L² representation correspondence in the patches; cutoff algebra.
First part of the proof of LocalSobAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Localization

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed
open Filter MeasureTheory

open Set Matrix
open scoped Topology

open SmoothBranching.Extensions
open Micro

variable {n : ℕ} {I J : Type}

/-! ## Torus representatives -/

def testTor (k : Λ n × I) (x : V n) : Arr I := osc k.1 x • unit k.2

lemma analyze_mul_const (f : V n → ℂ) (k) (c : ℂ) :
    analyze (fun x => f x * c) k = analyze f k * c := by
  rw [show (fun x => f x * c) = c • f from funext (fun x => mul_comm _ _),
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma vanalyze_smul_const (f : V n → ℂ) (q : Λ n × I) (v : Arr I) :
    vanalyze (fun x => f x • v) q = analyze f q.1 * v q.2 :=
  (vanalyze_apply _ _).trans (analyze_mul_const _ _ _)

lemma torDiffOp_eq (i : Fin n) :
    torDiffOp (I := I) i = MatOp.diag (fun k => Complex.I * Micro.freq k.1 i) :=
  rfl

lemma dag_torDiffOp (i : Fin n) :
    (torDiffOp (I := I) i)† = -torDiffOp i := by
  rw [torDiffOp_eq, MatOp.dag_diag, ← map_neg]
  apply congrArg
  funext k
  change conj _ = -_
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

lemma torScalarOp_eq [DecidableEq I] (f : V n → ℂ) :
    torScalarOp (I := I) f = torMatrixOp (fun x => f x • 1) := by
  apply MatOp.ext
  intro j i
  change _ * _ = analyze (fun x => f x * (1 : Matrix I I ℂ) j.2 i.2) _
  rw [analyze_mul_const, unit_apply, Matrix.one_apply]

lemma torMatrixOp_pack [Fintype I] (f : V n → Matrix J I ℂ) :
    torMatrixOp f = MatOp.pack (vmulOp f) := by
  apply MatOp.ext
  rintro ⟨l,j⟩ ⟨k,i⟩
  rw [MatOp.pack_get, mat_vmulOp, manalyze_apply]; rfl

section Tor
variable [Fintype I] [Fintype J]
  {u v : FSeq n I} {f g : V n → Arr I}

lemma tor_unit (k : Λ n × I) : TorRep (unit k) (testTor k) where
  per := (tper_osc k.1).map (· • unit k.2)
  memLp := memLp_tvol ((continuous_osc _).smul continuous_const) 2
  vanalyze_eq := by
    funext q
    unfold testTor
    rw [vanalyze_smul_const, analyze_osc]
    exact (unit_prod k.1 k.2 q.1 q.2).symm

lemma tor_fits (hf : TorRep u f) : Fits 1 u := by
  rw [← hf.vanalyze_eq]
  exact fits_vanalyze hf.memLp

lemma tor_eq (hf : TorRep u f) (hg : TorRep v g) (e : ∀ x, f x = g x) : u = v := by
  rw [← hf.vanalyze_eq, ← hg.vanalyze_eq, funext e]

lemma tor_ae_eq (hf : TorRep u f) (hg : TorRep u g) : f =ᵐ[volume] g :=
  (hf.per.map₂ hg.per Eq).ae ((vanalyze_inj hf.memLp hg.memLp).mp
    (hf.vanalyze_eq.trans hg.vanalyze_eq.symm))

lemma tor_vsynth (hu : Summable u) : TorRep u (vsynth u) :=
  ⟨tper_vsynth u, memLp_tvol (continuous_vsynth hu) _, vanalyze_vsynth' hu⟩

lemma tor_matlp {M : V n → Matrix J I ℂ} (hM : MemLp M ⊤ tvol) : MatLp M ⊤ :=
  fun j i => hM.mono
    ((continuous_id.matrix_elem j i).comp_aestronglyMeasurable hM.aestronglyMeasurable)
    (.of_forall fun _ => norm_entry_le_entrywise_sup_norm _)

lemma tor_matrix (hf : TorRep u f)
    {M : V n → Matrix J I ℂ} (hp : TPer M) (hM : MemLp M ⊤ tvol) :
    TorRep (torMatrixOp M u) (fun x => M x *ᵥ f x) where
  per := hp.map₂ hf.per (· *ᵥ ·)
  memLp := (tor_matlp hM).mulVec hf.memLp
  vanalyze_eq := by
    have h := tor_matlp hM
    rw [torMatrixOp_pack, MatOp.pack_ap (maps_vmulOp_mem h) (tor_fits hf),
      ← hf.vanalyze_eq, vmulOp_vanalyze (h.mono le_top) hf.memLp]

lemma tor_matrix_maps {M : V n → Matrix J I ℂ} (hM : MemLp M ⊤ tvol) :
    MMaps 1 1 (torMatrixOp M) := by
  rw [torMatrixOp_pack]
  exact MMaps.pack (maps_vmulOp_mem (tor_matlp hM))

lemma tor_scalar (hf : TorRep u f) {a : V n → ℂ} (hp : TPer a) (ha : Continuous a) :
    TorRep (torScalarOp a u) (fun x => a x • f x) := by
  classical
  rw [torScalarOp_eq]
  simpa only [Matrix.smul_mulVec, Matrix.one_mulVec] using
    tor_matrix hf (hp.map (· • (1 : Matrix I I ℂ))) (memLp_tvol (ha.smul continuous_const) _)

lemma tor_scalar_maps {a : V n → ℂ} (ha : Continuous a) :
    MMaps 1 1 (torScalarOp (I := I) a) := by
  classical
  rw [torScalarOp_eq]
  exact tor_matrix_maps (memLp_tvol (ha.smul continuous_const) _)

end Tor

lemma provideRep : LocalSobRep where
  fits := tor_fits
  exists_rep hu := by
    obtain ⟨f,hp,hf,he⟩ := hu.exists_vanalyze
    exact ⟨f,hp,hf,he⟩
  ae_eq := tor_ae_eq
  rep_vsynth hs hu := tor_vsynth (hu.summable_vsob (by linarith))
  vsynth_eq hf _ hs hu x hc := by
    have h := hu.summable_vsob (by linarith)
    apply tendsto_nhds_unique_of_frequently_eq (continuous_vsynth h |>.continuousAt) hc
    exact mem_closure_iff_frequently.mp
      (Measure.dense_of_ae (tor_ae_eq (tor_vsynth h) hf) x)
  rep_unit := tor_unit
  scalar := tor_scalar

lemma provideMatrix : LocalSobMatrix where
  torMatrixOp_rep := tor_matrix
  mmaps_torMatrixOp _ := tor_matrix_maps
  dag_torMatrixOp g := by
    apply MatOp.ext
    intro j i
    change conj (analyze (fun x => g x i.2 j.2) (i.1 - j.1)) =
      analyze (star (fun x => g x i.2 j.2)) (j.1 - i.1)
    rw [← flipConj_analyze, flipConj_apply, neg_sub]
  dag_torScalarOp g := by
    apply MatOp.ext
    intro j i
    change conj (analyze g _ * _) = analyze (star g) (j.1 - i.1) * _
    rw [map_mul, conj_unit, ← flipConj_analyze, flipConj_apply, neg_sub, unit_comm]
  dag_torDiffOp := dag_torDiffOp

/-! ## Integrating local densities -/

variable {d : Page} {E F G : Type} {s : d.Chart}
open Metric

def box (n : ℕ) : Set (V n) := {x | ‖x‖ ≤ 25/64}

lemma box_mble (n) : MeasurableSet (box n) :=
  measurableSet_le (measurable_norm) measurable_const

lemma box_lt {x : V n} (hx : x ∈ box n) : ‖x‖ < 1/2 :=
  lt_of_le_of_lt (show ‖x‖ ≤ 25/64 from hx) (by norm_num)

lemma box_subset_ball : box n ⊆ ball 0 (1/2) :=
  fun _ hx => mem_ball_zero_iff.mpr (box_lt hx)

def areaBox [Period] (s : d.Chart) : Set d.M :=
  {p | d.valid s p ∧ d.focus s p ∈ box d.dim}

lemma areaBox_mble [LocalGeoAPI] [Period] (s : d.Chart) : MeasurableSet (areaBox s) :=
  (d.isOpen_valid s).measurableSet.inter
    ((box_mble _).preimage (d.measurable_focus s))

lemma per_map₂ [Period] {f : d.M → E} {g : d.M → F} (hf : d.Per f) (hg : d.Per g)
    (k : E → F → G) : d.Per (fun x => k (f x) (g x)) := by
  cases d
  · trivial
  · intro x; dsimp only; rw [hf x, hg x]

lemma per_map [Period] {f : d.M → E} (hf : d.Per f) (k : E → F) :
    d.Per (fun x => k (f x)) :=
  per_map₂ hf hf fun a _ => k a

section Density
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Integral together with its integrability flag. This packages the two
-- change-of-variables formulas we need for general (even non-L²) inputs.

variable {X : Type} [MeasurableSpace X]

def bill (μ : Measure X) (f : X → E) : Prop × E :=
  (Integrable f μ, ∫ p, f p ∂μ)

lemma bill_congr {μ : Measure X} {f g : X → E} (h : f =ᵐ[μ] g) :
    bill μ f = bill μ g :=
  Prod.ext (propext (integrable_congr h)) (integral_congr_ae h)

lemma bill_on {μ : Measure X} {S : Set X} (hm : MeasurableSet S) {f : X → E}
    (h : ∀ᵐ x ∂μ, x ∉ S → f x = 0) :
    bill μ f = bill (μ.restrict S) f := by
  have e : f =ᵐ[μ] S.indicator f := by
    filter_upwards [h] with x hx
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h]
  exact (bill_congr e).trans (Prod.ext (propext (integrable_indicator_iff hm))
    (integral_indicator hm))

lemma bill_box {g : V n → E} (hp : TPer g)
    (h : ∀ x, ‖x‖ < 1/2 → x ∉ box n → g x = 0) :
    bill tvol g = bill (volume.restrict (box n)) g := by
  have ha : bill (volume.restrict (closedBall 0 (1/2))) g = bill tvol g :=
    Prod.ext (propext (hp.integrableOn_closedBall 0)) (hp.integral_closedBall 0)
  rw [← ha, ← Measure.restrict_congr_set (ball_ae_eq_closedBall _ (by norm_num)),
    bill_on (box_mble n), Measure.restrict_restrict (box_mble _),
    inter_eq_self_of_subset_left box_subset_ball]
  exact (ae_restrict_mem measurableSet_ball).mono fun x hx => h x (mem_ball_zero_iff.mp hx)

lemma memLp_iff_sq_smul {μ : Measure X} (f : X → E) :
    MemLp f 2 μ ↔ Integrable (fun x => ‖f x‖ • f x) μ := by
  constructor
  · exact fun hf => memLp_one_iff_integrable.mp (hf.norm.smul hf)
  intro h
  have e (x) : ‖‖f x‖ • f x‖ = ‖f x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), sq]
  have hm : AEStronglyMeasurable f μ := by
    refine (h.norm.1.aemeasurable.sqrt.inv.aestronglyMeasurable.smul h.1).congr ?_
    exact .of_forall fun x => by
      change (√‖‖f x‖ • f x‖)⁻¹ • ‖f x‖ • f x = f x
      rw [e, Real.sqrt_sq (norm_nonneg _)]
      by_cases hx : f x = 0
      · rw [hx, smul_zero, smul_zero]
      · exact inv_smul_smul₀ (norm_ne_zero_iff.mpr hx) _
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (h.norm.congr (.of_forall e))

variable [Period]

/-- `g` represents `f` as a local density of the indicated degree.
The cases 2 and 1 are full and half densities respectively. -/
structure IsDensity (s : d.Chart) (k : ℕ) (f : d.M → E) (g : d.Vec → E) : Prop where
  per : d.Per f
  tper : TPer g
  supp : ∀ p, p ∉ areaBox s → f p = 0
  tsupp : ∀ x, ‖x‖ < 1/2 → x ∉ box d.dim → g x = 0
  eq : ∀ x ∈ box d.dim, g x = (d.half s x ^ k) • f (d.pt s x)

variable [LocalGeoAPI] [BaseAPI] {f : d.M → E} {g : d.Vec → E}

lemma bill_eq (h : IsDensity s 2 f g) : bill d.waves.μ f = bill tvol g := by
  let g' : d.Vec → E := fun x => (d.half s x ^ 2) • f (d.waves.wrap (d.pt s x))
  have a : bill (d.waves.μ.restrict (areaBox s)) f = bill (volume.restrict (box d.dim)) g' :=
    Prod.ext (propext (d.integrableOn_pt s (box_mble _) (fun _ hx => hx) _))
      (d.integral_pt s (box_mble _) (fun _ hx => hx) _)
  rw [bill_box h.tper h.tsupp, bill_on (areaBox_mble s) (.of_forall h.supp), a]
  apply bill_congr
  filter_upwards [ae_restrict_mem (box_mble d.dim)] with x hx
  dsimp only [g']
  rw [h.per.wrap d, h.eq x hx]

lemma density_memLp (h : IsDensity s 1 f g) : MemLp f 2 d.waves.μ ↔ MemLp g 2 tvol := by
  let sqr : E → E := fun x => ‖x‖ • x
  have z : sqr 0 = 0 := smul_zero _
  have h' : IsDensity s 2 (fun p => sqr (f p)) (fun x => sqr (g x)) := {
    per := per_map h.per sqr
    tper := h.tper.map sqr
    supp p hp := by rw [h.supp p hp,z]
    tsupp x hx hx' := by rw [h.tsupp x hx hx',z]
    eq x hx := by
      dsimp only [sqr]
      rw [h.eq x hx, pow_one, norm_smul, Real.norm_of_nonneg (d.half_pos s x).le,
        smul_smul, smul_smul, mul_right_comm, sq]
  }
  rw [memLp_iff_sq_smul, memLp_iff_sq_smul]
  exact Iff.of_eq (congrArg Prod.fst (bill_eq h'))

end Density

/-! ## Physical transport -/

def pullFn [SMul ℝ E] (s : d.Chart) (a : d.Vec → ℝ) (f : d.M → E) (x : d.Vec) : E :=
  (a (intoCube x) * d.half s (intoCube x)) • f (d.pt s (intoCube x))

def pull [Period] (s : d.Chart) (a : d.Vec → ℝ) : MatOp (d.Idx × I) (Λ d.dim × I) :=
  ⟨fun j i => analyze (pullFn s a (d.waves.mode i.1)) j.1 * unit i.2 j.2⟩

open Classical in
def pushFn [Period] [Zero E] [SMul ℝ E] (s : d.Chart) (a : d.Vec → ℝ) (g : d.Vec → E)
    (p : d.M) : E :=
  if d.valid s p then (a (d.focus s p) / d.half s (d.focus s p)) • g (d.focus s p) else 0

def curtain (a : V n → ℝ) (x : V n) := a (intoCube x)

section

lemma off_box {a : V n → ℝ} (ha : InCube a) {x} (hx : x ∉ box n) : a x = 0 :=
  ha x (lt_of_not_ge hx)

lemma weight_zero [Period] (s : d.Chart) {a : d.Vec → ℝ} (ha : InCube a) {p}
    (hp : p ∉ areaBox s) : d.weight s a p = 0 := by
  rw [d.weight_def]; split
  · rename_i hv
    exact off_box ha fun h => hp ⟨hv,h⟩
  · rfl

lemma per_pushFn [LocalGeoAPI] [Period] [Zero E] [SMul ℝ E] (s : d.Chart) (a : d.Vec → ℝ)
    (g : d.Vec → E) : d.Per (pushFn s a g) := by
  classical
  -- `per_map₂` also accepts Prop as a type.
  exact per_map₂ (d.per_valid s) (d.per_focus s)
    (fun v x => if v then (a x / d.half s x) • g x else 0)

lemma pushFn_zero [Period] [Zero E] [SMulWithZero ℝ E] (s : d.Chart) {a : d.Vec → ℝ}
    (ha : InCube a) (g : d.Vec → E) {p} (hp : p ∉ areaBox s) :
    pushFn s a g p = 0 := by
  unfold pushFn; split
  · rename_i hv
    rw [off_box ha (fun h => hp ⟨hv,h⟩), zero_div, zero_smul]
  · rfl

variable [LocalGeoAPI]

lemma pushFn_pt [Period] [Zero E] [SMul ℝ E] (s : d.Chart) (a : d.Vec → ℝ)
    (g : d.Vec → E) {x} (hx : x ∈ box d.dim) :
    pushFn s a g (d.pt s x) = (a x / d.half s x) • g x := by
  rw [pushFn, ite_eq_left (d.valid_pt s x), d.focus_pt s hx]

lemma tper_pullFn [SMul ℝ E] (s : d.Chart) (a : d.Vec → ℝ) (f : d.M → E) :
    TPer (pullFn s a f) :=
  fun _ _ => by rw [pullFn, intoCube_add, pullFn]

lemma tper_curtain (a : V n → ℝ) : TPer (curtain a) :=
  fun _ _ => by rw [curtain, intoCube_add, curtain]

lemma tper_cube {g : V n → E} (hg : TPer g) (x) : g (intoCube x) = g x := by
  obtain ⟨k,h⟩ := intoCube_shift x
  rw [h, hg]

lemma continuous_curtain {a : V n → ℝ} (ha : CubeCut a) : Continuous (curtain a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : intoCube x ∈ box n
  · have h : Continuous (fun y => a (y - x + intoCube x)) :=
      ha.continuous.comp ((continuous_id.sub continuous_const).add continuous_const)
    apply h.continuousAt.congr
    filter_upwards [eventually_intoCube (box_lt hx)] with y hy
    rw [curtain,hy]
  · apply continuousAt_const (y := 0) |>.congr
    exact (continuous_norm_intoCube.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge hx))).mono fun y hy => (ha.supp _ hy).symm

lemma pullFn_zero [Zero E] [SMulWithZero ℝ E] (s : d.Chart) {a : d.Vec → ℝ}
    (ha : InCube a) (f : d.M → E) {x} (hx : ‖x‖ < 1/2) (ho : x ∉ box d.dim) :
    pullFn s a f x = 0 := by
  rw [pullFn, intoCube_eq hx, off_box ha ho, zero_mul, zero_smul]

end

lemma per_memLp [Period] [BaseAPI] [NormedAddCommGroup E] {f : d.M → E}
    (hf : Continuous f) {p} : MemLp f p d.waves.μ := by
  cases d
  · exact memLp_area3 hf
  · exact memLp_cylVol hf

section
variable [Period] [BaseAPI] [LocalGeoAPI] [NormedAddCommGroup E] [NormedSpace ℝ E]
 (s : d.Chart) {a : d.Vec → ℝ}

lemma memLp_pullFn (ha : CubeCut a) {f : d.M → E} (hp : d.Per f) (hf : MemLp f 2 d.waves.μ) :
    MemLp (pullFn s a f) 2 tvol := by
  have h : IsDensity s 1 (fun p => d.weight s a p • f p) (pullFn s a f) := {
    per := per_map₂ (d.per_weight s a) hp (· • ·)
    tper := tper_pullFn s a f
    supp p ho := by rw [weight_zero s ha.supp ho, zero_smul]
    tsupp _ hx := pullFn_zero s ha.supp f hx
    eq x hx := by
      rw [pullFn, intoCube_eq (box_lt hx), d.weight_def, ite_eq_left (d.valid_pt s x),
        d.focus_pt s hx, pow_one, smul_smul, mul_comm]
  }
  exact (density_memLp h).mp ((per_memLp (d.continuous_weight s ha.supp ha.continuous)).smul (p := ⊤)
    hf)

lemma memLp_pushFn (ha : CubeCut a) {g : d.Vec → E} (hp : TPer g) (hg : MemLp g 2 tvol) :
    MemLp (pushFn s a g) 2 d.waves.μ := by
  have h : IsDensity s 1 (pushFn s a g) (fun x => curtain a x • g x) := {
    per := per_pushFn s a g
    tper := (tper_curtain a).map₂ hp (· • ·)
    supp _ := pushFn_zero s ha.supp g
    tsupp x hx ho := by rw [curtain, intoCube_eq hx, off_box ha.supp ho, zero_smul]
    eq x hx := by
      rw [curtain, intoCube_eq (box_lt hx), pushFn_pt s a g hx, pow_one, smul_smul,
        mul_div_cancel₀ _ (d.half_pos s x).ne']
  }
  exact (density_memLp h).mpr ((memLp_tvol (continuous_curtain ha) ⊤).smul hg)

lemma change_of_variables [Fintype I] (ha : InCube a) {f : d.M → Arr I} (hf : d.Per f)
    {g : d.Vec → Arr I} (hg : TPer g) :
    ∫ p, star (f p) ⬝ᵥ pushFn s a g p ∂d.waves.μ =
      ∫ x, star (pullFn s a f x) ⬝ᵥ g x ∂tvol := by
  have h : IsDensity s 2 (fun p => star (f p) ⬝ᵥ pushFn s a g p)
      (fun x => star (pullFn s a f x) ⬝ᵥ g x) := {
    per := per_map₂ hf (per_pushFn s a g) (fun i j => star i ⬝ᵥ j)
    tper := (tper_pullFn s a f).map₂ hg (fun i j => star i ⬝ᵥ j)
    supp p hp := by rw [pushFn_zero s ha g hp, dotProduct_zero]
    tsupp x hx ho := by rw [pullFn_zero s ha f hx ho, star_zero, zero_dotProduct]
    eq x hx := by
      rw [pullFn, intoCube_eq (box_lt hx), star_smul, star_trivial, smul_dotProduct,
        pushFn_pt s a g hx, dotProduct_smul, smul_smul, sq, mul_assoc,
        mul_div_cancel₀ _ (d.half_pos s x).ne', mul_comm]
  }
  exact congrArg Prod.snd (bill_eq h)

end

/-! ## Comparing representatives -/

lemma tor_pair [Fintype I] {u v : FSeq n I} {f g : V n → Arr I}
    (hf : TorRep u f) (hg : TorRep v g) :
    pair u v = ∫ x, star (f x) ⬝ᵥ g x ∂tvol := by
  rw [← hf.vanalyze_eq, ← hg.vanalyze_eq, pair_vanalyze hf.memLp hg.memLp]

section

variable [Period]

def testGlobal (d : Page) (k : d.Idx × I) (p : d.M) : Arr I :=
  d.waves.mode k.1 p • unit k.2

variable [Fintype I] {u v : d.Field I} {f g : d.M → Arr I}

lemma rep_iff :
    d.Rep u f ↔ d.Per f ∧ MemLp f 2 d.waves.μ ∧ d.waves.cf f = u := by
  cases d
  · exact ⟨fun ⟨h,e⟩ => ⟨trivial,h,e⟩, fun ⟨_,h,e⟩ => ⟨h,e⟩⟩
  · exact ⟨fun ⟨p,h,e⟩ => ⟨p,h,e⟩, fun ⟨p,h,e⟩ => ⟨p,h,e⟩⟩

lemma rep_per (hf : d.Rep u f) : d.Per f := (rep_iff.mp hf).1

lemma rep_memLp (hf : d.Rep u f) : MemLp f 2 d.waves.μ := (rep_iff.mp hf).2.1

lemma rep_eq (hf : d.Rep u f) (hg : d.Rep v g) (e : ∀ p, f p = g p) : u = v := by
  rw [← (rep_iff.mp hf).2.2, ← (rep_iff.mp hg).2.2, funext e]

variable [BaseAPI]

lemma rep_unit (d : Page) (k : d.Idx × I) : d.Rep (unit k) (testGlobal d k) := by
  cases d
  · exact SRep.wave k
  · exact CRep.wave k

lemma rep_pair (hf : d.Rep u f) (hg : d.Rep v g) :
    pair u v = ∫ x, star (f x) ⬝ᵥ g x ∂d.waves.μ := by
  cases d
  · exact SRep.pair_eq hf hg
  · exact CRep.pair_eq hf hg

lemma rep_scalar (hf : d.Rep u f) {a : d.M → ℂ} (hp : d.Per a) (ha : Continuous a) :
    d.Rep (d.waves.sop a u) (fun p => a p • f p) := by
  cases d
  · exact SRep.scalar hf (memLp_area3 ha)
  · exact CRep.scalar hf hp (memLp_cylVol ha)

end

section
variable [Period] [Fintype I] [BaseAPI] [LocalGeoAPI] (s : d.Chart) {a : d.Vec → ℝ}
  {u : d.Field I} {v : FSeq d.dim I}
  {f : d.M → Arr I} {g : d.Vec → Arr I}

lemma tor_col (ha : CubeCut a) (k : d.Idx × I) :
    TorRep ((pull s a).col k) (pullFn s a (testGlobal d k)) where
  per := tper_pullFn s a _
  memLp := memLp_pullFn s ha (rep_per (rep_unit d k)) (rep_memLp (rep_unit d k))
  vanalyze_eq := by
    have e : pullFn s a (testGlobal d k) =
        fun x => pullFn s a (d.waves.mode k.1) x • unit k.2 :=
      funext fun _ => (smul_assoc ..).symm
    rw [e]
    exact funext fun _ => vanalyze_smul_const ..

lemma rep_push (ha : CubeCut a) (hg : TorRep v g) :
    d.Rep ((pull s a)† v) (pushFn s a g) := by
  let y := d.waves.cf (pushFn s a g)
  have h : d.Rep y (pushFn s a g) := rep_iff.mpr
    ⟨per_pushFn .., memLp_pushFn s ha hg.per hg.memLp,rfl⟩
  suffices (pull s a)† v = y by rwa [this]
  funext k
  rw [MatOp.dag_ap, tor_pair (tor_col s ha k) hg, ← pair_unit_left y,
    rep_pair (rep_unit d k) h, change_of_variables s ha.supp (rep_per (rep_unit d k)) hg.per]

lemma rep_pull (ha : CubeCut a) (hf : d.Rep u f) :
    TorRep (pull s a u) (pullFn s a f) := by
  let y := vanalyze (pullFn s a f)
  have h : TorRep y (pullFn s a f) :=
    ⟨tper_pullFn s a _, memLp_pullFn s ha (rep_per hf) (rep_memLp hf),rfl⟩
  suffices pull s a u = y by rwa [this]
  funext k
  rw [MatOp.ap_eq, ← MatOp.ap_unit, ← pair_unit_left y]
  rw [← conj_pair, rep_pair hf (rep_push s ha (tor_unit k)),
    change_of_variables s ha.supp (rep_per hf) (tor_unit k).per, ← tor_pair h (tor_unit k),
    conj_pair]

end

-- Reduce operator identities to testing on the unit columns. For these inputs
-- we don't have to discuss domains when applying the matrix product.

lemma ext_unit {P Q : MatOp I J} (h : ∀ k, P (unit k) = Q (unit k)) : P = Q :=
  MatOp.ext_col fun k => by rw [← MatOp.ap_unit, ← MatOp.ap_unit, h]

lemma mul_unit {K : Type} (P : MatOp J K) (Q : MatOp I J) (k) :
    (P ⊚ Q) (unit k) = P (Q (unit k)) := by
  rw [MatOp.ap_unit, MatOp.mul_col, MatOp.ap_unit]

/-! ## Cutoff algebra -/

lemma cont_cplx [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) :
    Continuous (fun x => (f x : ℂ)) :=
  Complex.continuous_ofReal.comp hf

lemma cplx_smul (x : ℝ) (y : Arr I) : (x : ℂ) • y = x • y :=
  algebraMap_smul ℂ x y

lemma cube_mul {a b : V n → ℝ} (ha : CubeCut a) (hb : Continuous b) :
    CubeCut (fun x => a x * b x) :=
  ⟨fun x hx => by rw [ha.supp x hx,zero_mul], ha.continuous.mul hb⟩

section

variable [Period] [Fintype I] [BaseAPI] [LocalGeoAPI] (s : d.Chart)
  {a b : d.Vec → ℝ}

lemma pull_scalar (ha : CubeCut a) {f : d.M → ℝ} (hp : d.Per f) (hf : Continuous f) :
    pull (I := I) s a ⊚ d.waves.sop (fun p => f p) =
      pull s (fun x => a x * f (d.pt s x)) := by
  have h := cube_mul ha (hf.comp (d.continuous_pt s))
  apply ext_unit
  intro k
  rw [mul_unit]
  refine tor_eq (rep_pull s ha (rep_scalar (rep_unit d k) (per_map hp _) (cont_cplx hf)))
    (rep_pull s h (rep_unit d k)) ?_
  intro x
  dsimp only [pullFn]
  rw [cplx_smul, smul_smul, mul_right_comm]

lemma scalar_pull (ha : CubeCut a) {f : d.Vec → ℝ} (hp : TPer f) (hf : Continuous f) :
    torScalarOp (fun x => f x) ⊚ pull (I := I) s a =
      pull s (fun x => a x * f x) := by
  apply ext_unit
  intro k
  rw [mul_unit]
  refine tor_eq (tor_scalar (rep_pull s ha (rep_unit d k)) (hp.map _) (cont_cplx hf))
    (rep_pull s (cube_mul ha hf) (rep_unit d k)) ?_
  intro x
  dsimp only [pullFn]
  rw [cplx_smul, smul_smul, tper_cube hp, ← mul_assoc, mul_comm (f x)]

lemma comm_scalar (ha : CubeCut a) {f : d.M → ℂ} (hp : d.Per f) (hf : Continuous f)
    {g : d.Vec → ℂ} (ht : TPer g) (hg : Continuous g) (he : ∀ x, a x ≠ 0 → f (d.pt s x) = g x) :
    pull (I := I) s a ⊚ d.waves.sop f = torScalarOp g ⊚ pull s a := by
  apply ext_unit
  intro k
  rw [mul_unit, mul_unit]
  refine tor_eq (rep_pull s ha (rep_scalar (rep_unit d k) hp hf))
    (tor_scalar (rep_pull s ha (rep_unit d k)) ht hg) ?_
  intro x
  dsimp only [pullFn]
  rw [smul_comm (g x)]
  by_cases h : a (intoCube x) = 0
  · rw [h, zero_mul, zero_smul, zero_smul]
  · rw [he _ h, tper_cube ht]

lemma pull_dag (ha : CubeCut a) (hb : CubeCut b) :
    pull (I := I) s a ⊚ (pull s b)† =
      torScalarOp (fun x => (curtain a x * curtain b x : ℝ)) := by
  apply ext_unit
  intro k
  rw [mul_unit]
  refine tor_eq (rep_pull s ha (rep_push s hb (tor_unit k)))
    (tor_scalar (tor_unit k) ((tper_curtain a).map₂ (tper_curtain b) (fun x y => ((x*y : ℝ) : ℂ)))
      (cont_cplx ((continuous_curtain ha).mul (continuous_curtain hb)))) ?_
  intro x
  rw [cplx_smul, pullFn, curtain, curtain]
  by_cases hx : intoCube x ∈ box d.dim
  · rw [pushFn_pt s _ _ hx, tper_cube (tor_unit k).per, smul_smul, mul_assoc,
      mul_div_cancel₀ _ (d.half_pos s _).ne']
  · rw [off_box ha.supp hx, zero_mul, zero_mul, zero_smul, zero_smul]

lemma dag_pull (ha : CubeCut a) (hb : CubeCut b) :
    (pull (I := I) s a)† ⊚ pull s b =
      d.waves.sop (fun p => (d.weight s a p * d.weight s b p : ℝ)) := by
  apply ext_unit
  intro k
  rw [mul_unit]
  refine rep_eq (rep_push s ha (rep_pull s hb (rep_unit d k)))
    (rep_scalar (rep_unit d k)
      (per_map₂ (d.per_weight s a) (d.per_weight s b) (fun x y => ((x*y : ℝ) : ℂ)))
      (cont_cplx ((d.continuous_weight s ha.supp ha.continuous).mul
        (d.continuous_weight s hb.supp hb.continuous)))) ?_
  intro p
  rw [cplx_smul]
  by_cases hp : p ∈ areaBox s
  · rw [d.weight_def, d.weight_def, pushFn, ite_eq_left hp.1, ite_eq_left hp.1, ite_eq_left hp.1,
      pullFn, intoCube_eq (box_lt hp.2),
      (rep_per (rep_unit d k)).eq_of_cdist d (d.pt_focus s hp.1), smul_smul,
      mul_comm (b _), ← mul_assoc, div_mul_cancel₀ _ (d.half_pos s _).ne']
  · rw [pushFn_zero s ha.supp _ hp, weight_zero s ha.supp hp, zero_mul, zero_smul]

omit [Fintype I] [LocalGeoAPI] in
lemma sop_one (d : Page) : d.waves.sop (I := I) 1 = 1 := by
  cases d
  · exact sscalarOp_one
  · exact scalarOp_one

omit [BaseAPI] in
lemma cube_mesh (d : Page) : CubeCut d.mesh :=
  ⟨fun _ hx => d.mesh_eq_zero (le_trans (by norm_num) hx.le), d.contDiff_mesh.continuous⟩

lemma square_partition (d : Page) :
    ∑ i, (pull (I := I) (d.meshChart i) d.mesh)† ⊚ pull (d.meshChart i) d.mesh = 1 := by
  simp_rw [dag_pull _ (cube_mesh d) (cube_mesh d)]
  rw [← map_sum, ← sop_one d]
  congr 1
  funext p
  simp only [Finset.sum_apply, ← Complex.ofReal_sum, ← sq, d.sum_mesh, Complex.ofReal_one,
    Pi.one_apply]

end

section
variable [BaseAPI] [LocalGeoAPI]

lemma providePhysSpace : LocalSobPhysSPatch :=
  letI : Period := ⟨1,le_rfl⟩
  { rep_pull := fun s _ ha _ _ _ _ hf => rep_pull (d := .space) s ha hf
    rep_push := fun s _ ha _ _ _ _ hf => rep_push (d := .space) s ha hf
    pull_dag := pull_dag (d := .space)
    dag_pull := dag_pull (d := .space)
    pull_scalar := fun s _ ha _ hf => pull_scalar (d := .space) s ha trivial hf
    scalar_pull := scalar_pull (d := .space)
    comm_scalar := fun s _ ha _ hf => comm_scalar (d := .space) s ha trivial hf
    square_partition := square_partition .space }

lemma providePhysCyl : LocalSobPhysPatch where
  rep_pull := fun s _ ha _ _ _ _ hf => rep_pull (d := .cyl) s ha hf
  rep_push := fun s _ ha _ _ _ _ hf => rep_push (d := .cyl) s ha hf
  pull_dag := pull_dag (d := .cyl)
  dag_pull := dag_pull (d := .cyl)
  pull_scalar := pull_scalar (d := .cyl)
  scalar_pull := scalar_pull (d := .cyl)
  comm_scalar := comm_scalar (d := .cyl)
  square_partition := square_partition .cyl

lemma comm_matrix [Period] [Fintype I] [Fintype J]
    (s : Patch) {a : V 4 → ℝ} (ha : CubeCut a)
    {f : ESU → Matrix J I ℂ} (hp : Per f) (hf : MemLp f ⊤ cylVol)
    {g : V 4 → Matrix J I ℂ} (ht : TPer g) (hg : MemLp g ⊤ tvol)
    (he : ∀ x, a x ≠ 0 → f (s.pt x) = g x) :
    s.pull a ⊚ matrixOp f = torMatrixOp g ⊚ s.pull a := by
  apply ext_unit
  intro k
  rw [mul_unit,mul_unit]
  let := providePhysCyl
  refine tor_eq (Patch.rep_pull s ha (CRep.mat (CRep.wave k) hp hf))
    (tor_matrix (Patch.rep_pull s ha (CRep.wave k)) ht hg) ?_
  intro x
  dsimp only [Patch.pullFn]
  rw [mulVec_smul]
  by_cases h : a (intoCube x) = 0
  · rw [h,zero_mul,zero_smul,zero_smul]
  · rw [he _ h, tper_cube ht]

end

/-! ## Differentiating through a patch -/

def frame [Period] : (d : Page) → Fin d.dim → d.Op I I
 | .space => sframeOp
 | .cyl => frameOp

lemma dag_frame [Period] [BaseAPI] (d : Page) (i) :
    (frame (I := I) d i)† = -frame d i := by
  cases d
  · exact dag_sframeOp i
  · exact dag_frameOp i

lemma one_inf : (1 : ℕ∞ω) ≤ ∞ := by decide

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def COne : (d : Page) → (d.M → E) → Prop
  | .space => Cm S3 1
  | .cyl => Cm ESU 1

def diff : (d : Page) → Fin d.dim → (d.M → E) → d.M → E
  | .space => Qderiv
  | .cyl => Ederiv

lemma continuous_pd {f : V n → E} (hf : ContDiff ℝ 1 f) (j) :
    Continuous (pd j f) :=
  (hf.pd (m := 0) j (by rw [zero_add])).continuous

lemma pd_box {f g : V n → E} {x} (hx : x ∈ box n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h : EqOn f g (box n)) (j) : pd j f x = pd j g x := by
  have hu : UniqueDiffOn ℝ (box n) := by
    rw [show box n = closedBall 0 (25/64) from Set.ext fun _ => mem_closedBall_zero_iff.symm]
    exact uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds _ (by norm_num))⟩
  rw [pd, pd, ← hf.fderivWithin (hu x hx), ← hg.fderivWithin (hu x hx),
    fderivWithin_congr h (h hx)]

variable [LocalGeoAPI] (s : d.Chart) {a : d.Vec → ℝ} {f : d.M → E}

lemma diff_pt (hf : COne d f) : Differentiable ℝ (f ∘ d.pt s) := by
  intro x
  suffices h : ContDiffAt ℝ 1 (f ∘ d.pt s) x from h.differentiableAt one_ne_zero
  cases d
  · exact (SPatch.cmAt_pt s one_inf).mp (hf _)
  · exact (Patch.cmAt_pt s one_inf).mp (hf _)

lemma deriv_pt (hf : COne d f) (i x) :
    diff d i f (d.pt s x) = ∑ j, d.freq s x i j • pd j (f ∘ d.pt s) x := by
  cases d
  · exact SPatch.deriv_pt s (hf _) i
  · exact Patch.deriv_pt s (hf _) i

lemma pd_pt (hf : COne d f) (j x) :
    pd j (f ∘ d.pt s) x = ∑ i, d.cot s x j i • diff d i f (d.pt s x) := by
  cases d
  · exact SPatch.fderiv_pt s (hf _) j
  · exact Patch.fderiv_pt s (hf _) j

lemma diff_zero (hf : COne d f) {p} (h : f =ᶠ[𝓝 p] 0) (i) :
    diff d i f p = 0 := by
  obtain ⟨t,x,_,rfl⟩ := d.cover p
  have h' : f ∘ d.pt t =ᶠ[𝓝 x] 0 := h.comp_tendsto (d.continuous_pt t).continuousAt
  rw [deriv_pt t hf]
  simp only [h'.pd_eq, pd_zero, smul_zero, Finset.sum_const_zero]

lemma cd_pullFn (hs : InCube a) (ha : ContDiff ℝ 1 a) (hf : COne d f) :
    ContDiff ℝ 1 (pullFn s a f) := by
  cases d
  · exact SPatch.contDiff_pullFn s hs one_inf ha fun _ _ => hf _
  · exact Patch.contDiff_pullFn s hs one_inf ha fun _ _ => hf _

lemma cd_pushFn [Period] (hs : InCube a) (ha : ContDiff ℝ 1 a)
    {g : d.Vec → E} (hg : ContDiff ℝ 1 g) :
    COne d (pushFn s a g) := by
  cases d
  · exact SPatch.cm_pushFn s hs one_inf ha fun _ _ => hg.contDiffAt
  · exact Patch.cm_pushFn s hs one_inf ha fun _ _ => hg.contDiffAt

end

lemma cOne_testGlobal [Period] [BaseAPI] [Fintype I] (d : Page) (k : d.Idx × I) :
    COne d (testGlobal d k) := by
  cases d
  · exact (cm_sWave k).of_le one_inf
  · exact (cm_cWave k).of_le one_inf

lemma cd_testTor [Fintype I] (k : Λ n × I) : ContDiff ℝ 1 (testTor k) :=
  (contDiff_osc _).smul contDiff_const

lemma rep_frame [Period] [BaseAPI] [Fintype I] {u : d.Field I} {f}
    (hf : d.Rep u f) (hc : COne d f) (i) : d.Rep (frame d i u) (diff d i f) := by
  cases d
  · exact SRep.frame hf hc i
  · exact CRep.frame hf hc i

lemma tor_diff [Fintype I] {u : FSeq n I} {f}
    (hf : TorRep u f) (hc : ContDiff ℝ 1 f) (j) :
    TorRep (torDiffOp j u) (pd j f) where
  per := hf.per.pd j
  memLp := memLp_tvol (continuous_pd hc j) 2
  vanalyze_eq := by
    rw [vanalyze_pd hf.per hc, hf.vanalyze_eq, torDiffOp_eq, MatOp.run_diag]
    rfl

def cut (s : d.Chart) (j : Fin d.dim) (a : d.Vec → ℝ) (x) :=
  pd j (a * d.half s) x / d.half s x

def cut' (s : d.Chart) (j : Fin d.dim) (a : d.Vec → ℝ) (x) :=
  2 * pd j a x - cut s j a x

def viaCot (s : d.Chart) (j i : Fin d.dim) (a : d.Vec → ℝ) (x) :=
  a x * d.cot s x j i

def viaFreq (s : d.Chart) (i j : Fin d.dim) (a : d.Vec → ℝ) (x) :=
  a x * d.freq s x i j

lemma cut_zero (s : d.Chart) {a : d.Vec → ℝ} {x} (h : a =ᶠ[𝓝 x] 0) (j) :
    cut s j a x = 0 := by
  have h' : a * d.half s =ᶠ[𝓝 x] 0 := by
    rw [← zero_mul (d.half s)]
    exact h.mul .rfl
  rw [cut, h'.pd_eq, pd_zero, zero_div]

lemma cut'_zero (s : d.Chart) {a : d.Vec → ℝ} {x} (h : a =ᶠ[𝓝 x] 0) (j) :
    cut' s j a x = 0 := by
  rw [cut', h.pd_eq, pd_zero, cut_zero s h, mul_zero, sub_self]

lemma off_eventually {a : V n → ℝ} {r} (ha : ∀ y, r < ‖y‖ → a y = 0) {x} (hx : r < ‖x‖) :
    a =ᶠ[𝓝 x] 0 :=
  (continuous_norm.continuousAt.eventually (lt_mem_nhds hx)).mono ha

section
variable (s : d.Chart) {a : d.Vec → ℝ}

lemma supp_cut (hs : InCube a) (j) : InCube (cut s j a) :=
  fun _ hx => cut_zero s (off_eventually hs hx) j

lemma supp_cut' (hs : InCube a) (j) : InCube (cut' s j a) :=
  fun _ hx => cut'_zero s (off_eventually hs hx) j

lemma supp_viaCot (hs : InCube a) (j i) : InCube (viaCot s j i a) :=
  fun x hx => by rw [viaCot, hs x hx, zero_mul]

lemma supp_viaFreq (hs : InCube a) (i j) : InCube (viaFreq s i j a) :=
  fun x hx => by rw [viaFreq, hs x hx, zero_mul]

variable [LocalGeoAPI]

lemma cd_half : ContDiff ℝ 1 (d.half s) := (d.contDiff_half s).of_le one_inf

lemma cube_cut (hs : InCube a) (ha : ContDiff ℝ 1 a) (j) : CubeCut (cut s j a) :=
  ⟨supp_cut s hs _, (continuous_pd (ha.mul (cd_half s)) j).div
    (cd_half s).continuous (fun _ => (d.half_pos s _).ne')⟩

lemma cube_cut' (hs : InCube a) (ha : ContDiff ℝ 1 a) (j) : CubeCut (cut' s j a) :=
  ⟨supp_cut' s hs _, (continuous_const.mul (continuous_pd ha j)).sub
    (cube_cut s hs ha j).continuous⟩

lemma cube_viaCot (ha : CubeCut a) (j i) : CubeCut (viaCot s j i a) :=
  cube_mul ha ((d.contDiff_cot s).continuous.matrix_elem j i)

lemma cube_viaFreq (ha : CubeCut a) (i j) : CubeCut (viaFreq s i j a) :=
  cube_mul ha ((d.contDiff_freq s).continuous.matrix_elem i j)

lemma pd_half_div (ha : ContDiff ℝ 1 a) (j x) :
    pd j (a / d.half s) x = cut' s j a x / d.half s x := by
  have ne (x) := (d.half_pos s x).ne'
  have e : a / d.half s * d.half s = a :=
    funext fun y => div_mul_cancel₀ _ (ne y)
  have h1 := ha.differentiable one_ne_zero x
  have h2 := (cd_half s).differentiable one_ne_zero x
  have e' := pd_mul (i := j) ((ha.div (cd_half s) ne).differentiable one_ne_zero x) h2
  rw [e, Pi.div_apply] at e'
  rw [cut', cut, pd_mul h1 h2, e']
  field_simp [ne]
  ring

end

section
variable [LocalGeoAPI] (s : d.Chart) {a : d.Vec → ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : d.M → E} {g : d.Vec → E}

lemma pd_pullFn (hs : InCube a) (ha : ContDiff ℝ 1 a) (hf : COne d f) (j) :
    pd j (pullFn s a f) =
      (∑ i, pullFn s (viaCot s j i a) (diff d i f)) + pullFn s (cut s j a) f := by
  funext x
  rw [Pi.add_apply, Finset.sum_apply]
  conv_rhs => simp only [pullFn]
  by_cases hx : intoCube x ∈ box d.dim
  · have he : pullFn s a f =ᶠ[𝓝 (intoCube x)] (a * d.half s) • (f ∘ d.pt s) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (box_lt hx))] with y hy
      rw [pullFn, intoCube_eq hy]; rfl
    rw [← tper_cube ((tper_pullFn s a f).pd j) x, he.pd_eq,
      pd_smul (c := a * d.half s) ((ha.mul (cd_half s)).differentiable one_ne_zero _) (diff_pt s hf _),
      pd_pt s hf, Finset.smul_sum, add_comm]
    obtain hy := (d.half_pos s (intoCube x)).ne'
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [smul_smul, viaCot, Pi.mul_apply, mul_right_comm]
    · rw [cut, div_mul_cancel₀ _ hy, Function.comp_apply]
  · have he : pullFn s a f =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_norm_intoCube.continuousAt.eventually
        (lt_mem_nhds (lt_of_not_ge hx))] with y hy
      rw [pullFn, hs _ hy, zero_mul, zero_smul]; rfl
    simp only [he.pd_eq, pd_zero, off_box (supp_cut s hs j) hx, viaCot, off_box hs hx,
      zero_mul, zero_smul, Finset.sum_const_zero, add_zero]

variable [Period]

lemma diff_pushFn_pt (hs : InCube a) (ha : ContDiff ℝ 1 a) (hg : ContDiff ℝ 1 g) (i)
    {x : d.Vec} (hx : x ∈ box d.dim) :
    diff d i (pushFn s a g) (d.pt s x) =
      ∑ j, (pushFn s (viaFreq s i j a) (pd j g) (d.pt s x) +
        pushFn s (viaFreq s i j (cut' s j a)) g (d.pt s x)) := by
  have hc := cd_pushFn s hs ha hg
  rw [deriv_pt s hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ha' := (ha.div (cd_half s) (fun _ => (d.half_pos s _).ne')).differentiable one_ne_zero x
  have hg' := hg.differentiable one_ne_zero x
  have he : EqOn (pushFn s a g ∘ d.pt s) ((a / d.half s) • g) (box d.dim) :=
    fun _ hy => pushFn_pt s a g hy
  rw [pd_box hx (diff_pt s hc _) (ha'.smul hg') he, pd_smul ha' hg', pd_half_div s ha,
    pushFn_pt s _ _ hx, pushFn_pt s _ _ hx, viaFreq, viaFreq, Pi.div_apply, smul_add,
    smul_smul, smul_smul, add_comm]
  have alg (r v k : ℝ) : r * (v / k) = v * r / k := by ring
  rw [alg, alg _ (cut' ..)]

lemma diff_pushFn [BaseAPI] (hs : InCube a) (ha : ContDiff ℝ 1 a)
    (hg : ContDiff ℝ 1 g) (i) (hp : d.Per (diff d i (pushFn s a g))) :
    diff d i (pushFn s a g) =
      ∑ j, (pushFn s (viaFreq s i j a) (pd j g) +
        pushFn s (viaFreq s i j (cut' s j a)) g) := by
  funext p
  simp only [Finset.sum_apply, Pi.add_apply]
  by_cases h : p ∈ areaBox s
  · have e := d.pt_focus s h.1
    rw [← hp.eq_of_cdist d e, diff_pushFn_pt s hs ha hg i h.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(per_pushFn s _ _).eq_of_cdist d e, (per_pushFn s _ _).eq_of_cdist d e]
  · have h' : pushFn s a g =ᶠ[𝓝 p] 0 :=
      (d.not_mem_cube s h).mono fun _ hq => pushFn_zero s hs _ hq
    rw [diff_zero (cd_pushFn s hs ha hg) h']
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [pushFn_zero s (supp_viaFreq s hs _ _) _ h,
      pushFn_zero s (supp_viaFreq s (supp_cut' s hs j) _ _) _ h, zero_add]

end

section
variable [BaseAPI] [LocalGeoAPI] [Period] [Fintype I] (s : d.Chart) {a : d.Vec → ℝ}

lemma diff_pull (hs : InCube a) (ha : ContDiff ℝ 1 a) (j) :
    torDiffOp j ⊚ pull (I := I) s a =
      (∑ i, pull s (viaCot s j i a) ⊚ frame d i) + pull s (cut s j a) := by
  apply ext_unit
  intro k
  have hb : CubeCut a := ⟨hs, ha.continuous⟩
  have h := rep_unit d k
  have hc := cOne_testGlobal d k
  rw [MatOp.add_ap, MatOp.sum_ap, mul_unit, ← (tor_diff (rep_pull s hb h)
    (cd_pullFn s hs ha hc) j).vanalyze_eq, pd_pullFn s hs ha hc, map_add, map_sum,
    (rep_pull s (cube_cut s hs ha j) h).vanalyze_eq]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [mul_unit]
  exact (rep_pull s (cube_viaCot s hb j i) (rep_frame h hc i)).vanalyze_eq

lemma frame_push (hs : InCube a) (ha : ContDiff ℝ 1 a) (i) :
    frame d i ⊚ (pull (I := I) s a)† =
      ∑ j, ((pull s (viaFreq s i j a))† ⊚ torDiffOp j +
        (pull s (viaFreq s i j (cut' s j a)))†) := by
  apply ext_unit
  intro k
  have hb : CubeCut a := ⟨hs, ha.continuous⟩
  have h := tor_unit k
  have hc := cd_testTor k
  have hr := rep_frame (rep_push s hb h) (cd_pushFn s hs ha hc) i
  rw [MatOp.sum_ap, mul_unit, ← (rep_iff.mp hr).2.2,
    diff_pushFn s hs ha hc i (rep_per hr), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, MatOp.add_ap, mul_unit,
    (rep_iff.mp (rep_push s (cube_viaFreq s hb i j) (tor_diff h hc j))).2.2,
    (rep_iff.mp (rep_push s (cube_viaFreq s (cube_cut' s hs ha j) i j) h)).2.2]

lemma pull_frame (hs : InCube a) (ha : ContDiff ℝ 1 a) (i) :
    pull (I := I) s a ⊚ frame d i =
      ∑ j, (torDiffOp j ⊚ pull s (viaFreq s i j a) -
        pull s (viaFreq s i j (cut' s j a))) := by
  have h := congrArg MatOp.dag (frame_push (I := I) s hs ha i)
  rw [MatOp.dag_mul,MatOp.dag_dag, dag_frame, MatOp.mul_neg, MatOp.dag_sum] at h
  rw [neg_eq_iff_eq_neg.mp h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MatOp.dag_add, MatOp.dag_mul, dag_torDiffOp, MatOp.dag_dag, MatOp.dag_dag,
    MatOp.neg_mul, neg_add, neg_neg, sub_eq_add_neg]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Localization
