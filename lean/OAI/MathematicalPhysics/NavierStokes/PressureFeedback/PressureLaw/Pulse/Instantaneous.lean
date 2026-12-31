module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Render
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Leakage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.HorizontalLocalOperators
import OAI.Analysis.AsymptoticField.Derivative
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.GateAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Rendering dynamics

How pulses on our train of slots extrapolate through instantaneous
operators and dynamics. The coupling comes from a pulse sensor
testing a displacement, each field rendering a particular lead
on the repetitions of a given gate binomial term (`Leaf`).

The key nonlocal step, transfer, preserves rendering by spatial
duality; we don't need to extrapolate its kernel against itself in time.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

namespace Pulse

variable [Params] [HarmonicTransfer.FarApart]
namespace Studio

/-! ### Spatial derivatives -/

variable {r : Studio} {l : r.Leaf} {P : Tests}

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Field renders on every column. -/
def Paints (r : Studio) (l : r.Leaf) (P : Tests)
    (f : FieldOn E) (L : 𝓡 → AsymptoticVector3 → E) : Prop :=
  ∀ x ∈ r.b.Ω, r.Render l P (fun t => f (t, x)) (fun s => L s x)

omit [Params] [HarmonicTransfer.FarApart] [Model E E₀] in
lemma dirDerivWithin_smul (f : AsymptoticVector3 → E) (a : 𝓡) (v x) :
    dirDerivWithin univ v (fun y => a • f y) x = a • dirDerivWithin univ v f x := by
  change dirDerivWithin univ v (a • f) x = _
  rw [dirDerivWithin_univ, dirDerivWithin_univ, fderiv_const_smul_field]; rfl

lemma take {f : FieldOn E} (hf : RegularOn f r.b.dom)
    {s} (hs : s ∈ unitTime) :
    Store r.b.Ω (fun i => slice f (r.whenOn l i s)) :=
  (Store.const hf).comp (((r.store l).varies hs).store.prod (.const .id))
    (fun i _ hx => ⟨(r.member l i hs), hx⟩)

variable [ModelVectorSpace E E₀]

/-- Spatial differentiation preserves rendering. Regularity of the
lead is not needed: for a fixed test we differentiate the scalar
multiple of the lead by the leading test weight. -/
lemma Paints.diff {f : FieldOn E} {L} (h : r.Paints l P f L)
      (hf : RegularOn f r.b.dom) (v) :
    r.Paints l P (fun p => dirDerivWithin univ v (slice f p.1) p.2)
      (fun s => dirDerivWithin univ v (L s)) := by
  intro x hx
  have o := r.board.openΩ.isOpen
  have m := o.mem_nhds hx
  constructor
  · refine .make ?_ (fun j => Loop.Beat.cds_slice hf
      o (fun y hy => (h y hy).wave.beat j) hx [v])
    intro t ht q
    have e : slice f t =ᶠ[𝓝 x] (fun _ => 0) :=
      eventually_of_mem m (fun y hy => (h y hy).wave.mute ht q)
    exact cds_zero_near e [v]
  · intro s hs
    have k := take (l := l) hf hs
    refine ⟨(k.cd o v).varies hx, ?_⟩
    intro a c w
    rw [← dirDerivWithin_smul]
    refine Eq.trans ?_ ((((P.varies w).store.smul k).dirDerivWithin_total o hx v).symm.trans
      (cds_congr_nhds (eventually_of_mem m (fun y hy => ((h y hy).shows hs).pair w)) [v]))
    exact congrArg total (funext fun _ => (dirDerivWithin_smul ..).symm)

end

/-! ### Hyperfinite total -/

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
variable {ι : Type} [Index ι] {f : ι → 𝓡 → E}

lemma wave_total (hf : Store r.b.U f) (h : ∀ i, r.Wave (f i)) :
    r.Wave (fun t => total (fun i => f i t)) := by
  refine .make (fun _ ht q => by simp_rw [fun i => (h i).mute ht q]; exact total_zero)
    (fun j => ⟨hf.reg_total r.board.openU.isOpen, ?_⟩)
  intro φ p
  trans total (fun i => intervalIntegral (r.loop j).a (r.loop j).b (fun t => φ t • f i t))
  · rw [← intervalIntegral_total (((Store.const p.reg).smul hf).mono (r.loop j).closed)]
    exact intervalIntegral_congr fun _ ht => (total_smul (hf.varies ((r.loop j).closed ht)) _).symm
  · exact (congrArg total (funext fun i => ((h i).beat j).blind p)).trans total_zero

/-- Hyperfinite family; lead concentrated on a single term. -/
lemma render_total (hf : Store r.b.U f) {i : ι} {L} (h : r.Render l P (f i) L)
    (off : ∀ k ≠ i, r.Render l P (f k) (fun _ => 0)) :
    r.Render l P (fun t => total (fun j => f j t)) L := by
  refine ⟨wave_total hf ?_, ?_⟩
  · intro k
    by_cases e : k = i
    · exact e ▸ h.wave
    · exact (off k e).wave
  intro s hs
  have v := (r.store l).varies hs
  refine ⟨v.comp (hf.reg_total r.board.openU.isOpen).ni (fun u => r.member l u hs), ?_⟩
  intro a x ha
  have w : Varies (fun y : Copy × ι => a y.1 • f y.2 (r.whenOn l y.1 s)) :=
    ((P.varies ha).pull Change.id.fst).smul
      ((hf.pull Change.id.snd).variesAt (v.pull Change.id.fst) (fun _ => r.member l _ hs))
  refine Eq.trans ?_ ((total_comm w).trans ((total_single i ?_).trans ((h.shows hs).pair ha)))
  · exact congrArg total (funext fun u => (total_smul (hf.varies (r.member l u hs)) _).symm)
  · intro j ne
    exact (((off j ne).shows hs).pair ha).trans (smul_zero _)

end

/-! ### Soft guides

All the needed guides (even for elliptic projection) come from rates
available across the decision strip. -/

variable (r)

lemma pace {t} (ht : t ∈ strip) :
    r.stripLoop.step ⊆ graphPace t :=
  fun _ dx => Or.inr (Or.inl ⟨ht.2, le_trans dx (show tempo ≤ _ by tfast)⟩)

lemma move : r.stripLoop.Move r.b r.g := by
  intro t ht x hx y hy
  exact (r.day.move _ (span_wide (strip_span ht)) x hx y hy).mono_set
    (union_subset_union (prod_mono Subset.rfl (empty_subset _))
      (prod_mono ((r.pace ht).trans graphPace_subset) Subset.rfl))

lemma slot_move (j) : (r.loop j).Move r.b r.g :=
  fun t ht => r.move t (r.slot_strip j ht)

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : FieldOn E} {M : ℝ}

lemma guide {x} (hx : x ∈ r.b.Ω) (h : Tab ((baseRate r.v).box r.b) f M) :
    r.Guide (fun t => f (t, x)) :=
  h.soft Subset.rfl (strip_span.trans span_wide) (fun _ => r.pace) hx

lemma cloudyGuide {x} (hx : x ∈ r.b.Ω) (h : Tab ((cloudy r.v).box r.b) f M) :
    r.Guide (fun t => f (t, x)) :=
  r.guide hx (h.restrict Rates.cloudy_base.box)
end

private lemma G {x} (hx : x ∈ r.b.Ω) : r.Guide (fun t => (r.g.L (t, x)).G) :=
  r.cloudyGuide hx r.day.rate.L.fst.fst.adjugate.transpose

private lemma V {x} (hx : x ∈ r.b.Ω) : r.Guide (fun t => (r.g.L (t, x)).V) :=
  r.cloudyGuide hx r.day.rate.L.fst.fst

private lemma B {x} (hx : x ∈ r.b.Ω) : r.Guide (fun t => r.g.B (t, x)) :=
  r.cloudyGuide hx (r.day.rate.A.transpose.sub r.day.rate.A)

private lemma density {x} (hx : x ∈ r.b.Ω) : r.Guide (fun t => r.g.density (t, x)) :=
  r.cloudyGuide hx r.day.rate.density

private lemma inv {x} (hx : x ∈ r.b.Ω) : r.Guide (fun t => (r.g.density (t, x))⁻¹) :=
  r.cloudyGuide hx r.day.rate.inverse

variable {r}

/-! ### Elliptic transfer -/

section
/-- Total of volume pairings over repetitions can always be moved
inside, for regular compact families. -/
private lemma collect {f : FieldOn 𝓡}
    {s} (hs : s ∈ unitTime) {a : Copy → 𝓡} (ha : Varies a) (hf : r.b.Payload f) :
    (r.g.shot (r.center l)).vol r.b.Ω (fun x => total (fun i => a i • f (r.whenOn l i s, x))) =
    total (fun i => a i • (r.g.shot (r.whenOn l i s)).vol r.b.Ω (slice f (r.whenOn l i s))) := by
  have h := ha.store.smul (take (l := l) hf.reg hs)
  obtain ⟨K, k, sub, p⟩ := hf.packed
  have c : r.center l ∈ r.b.U := r.decision _
  have mem i := (r.member l i hs)
  refine ((r.vie.shot c).vol_total r.board.openΩ k sub h ?_).trans ?_
  · exact fun i x hx ne => p _ (mem i) x hx (fun e => ne (by simp [slice, e]))
  · refine congrArg total (funext fun i => ?_)
    rw [r.vie.vol_eq r.board c (mem i)]
    exact (r.vie.shot (mem i)).vol_smul r.board.openΩ (hf.source (mem i)) _

variable [Projection] {f : FieldOn AsymptoticVector3}

/-- Transfer preserves rendering; lead transformed at the center.

To expose a lead we test a sum of outputs against a compact test field.
Exchange vol with repetition-total and use adjointness. The compact
test, after transfer, is a soft multiplier so now the exposure
property of the **input** applies. -/
theorem Paints.tr
    {L} (h : r.Paints l P f L) (hf : r.b.Payload f)
    (src : ∀ s ∈ unitTime, Source r.b.Ω (L s)) :
    r.Paints l P (r.g.tr r.b.Ω f)
      (fun s => (r.g.shot (r.center l)).tr r.b.Ω (L s)) := by
  intro x hx
  have m := r.vie.tr_vie r.board
  have frozen t ht := (r.vie.shot (t := t) ht).tr_shot r.board.openΩ
  constructor
  · refine .make ?_ (fun j => r.vie.beat_tr r.board rfl (r.slot_move j) hf
      (fun y hy => (h y hy).wave.beat j) hx)
    intro t ht q
    have e : EqOn (slice f t) 0 r.b.Ω := fun y hy => (h y hy).wave.mute ht q
    have p := frozen t (ht)
    exact (p.congr e hx).trans (p.zero hx)
  intro s hs
  have tk := take (l := l) (m.reg hf) hs
  refine ⟨tk.varies hx, ?_⟩
  intro a d test
  have va := P.varies test
  have c : r.center l ∈ r.b.U := r.decision _
  have S := r.vie.shot c
  have C := frozen _ c
  have k := src s hs
  have w := va.store.smul tk
  refine S.detect_eq r.board.openΩ (w.reg_total r.board.openΩ.isOpen)
    ((RegularOn.const d).smul (C.reg k)) ?_ hx
  intro v hv
  have e : r.b.Payload (fun p => v p.2) := hv.static _
  let D : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 →ₗ[𝓡] 𝓡 := dotProductBilin _ _
  simp_rw [smul_dotProduct]
  rw [S.vol_smul r.board.openΩ (hv.dot_left (C.reg k)), C.adjoint k hv,
    ← S.vol_smul r.board.openΩ (k.dot_right (C.reg hv))]
  calc
    _ = _ := Eq.trans ?_ (collect (l := l) hs va (e.dot_left (m.reg hf)))
    _ = _ := Eq.trans ?_ (collect (l := l) hs va (hf.dot_right (m.reg e))).symm
    _ = _ := ?_
  · refine Shot.vol_congr _ (fun y hy => ?_)
    simp_rw [← smul_dotProduct]
    exact (total_linear (w.varies hy) (D.flip (v y))).symm
  · refine congrArg total (funext fun i => congrArg (a i • ·) ?_)
    have ht := (r.member l i hs)
    have E := (frozen _ ht).adjoint (hf.source ht) hv
    exact E
  · refine Shot.vol_congr _ (fun y hy => ?_)
    have p := (h y hy).bilinear
      (m.soft r.board Subset.rfl r.move hv hy) D
    exact (p.shows hs).pair test
end

/-! ### The elementary terms of the iteration -/

section
def fluxColBilin (i : Fin 3) : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 →ₗ[𝓡] AsymptoticVector3 :=
  let C : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticVector3 :=
    ⟨⟨fun A => A.col i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  (LinearMap.mul 𝓡 AsymptoticMatrix3).compr₂ C

variable {x : AsymptoticVector3}

lemma fluxCol (r : Studio) {l : r.Leaf} {P : Tests}
    (hx : x ∈ r.b.Ω) {W : FieldOn AsymptoticMatrix3} {L}
    (h : r.Render l P (fun t => W (t, x)) L) (i) :
    r.Render l P (fun t => r.g.fluxCol i W (t, x))
      (fun s => (L s * (r.g.L ((r.center l), x)).G).col i) :=
  h.bilinear (r.G hx) (fluxColBilin i)

lemma Paints.divT {W : FieldOn AsymptoticMatrix3} {L} (h : r.Paints l P W L)
    (w : RegularOn W r.b.dom) :
    r.Paints l P (r.g.divT W) (fun s => (r.g.shot (r.center l)).divT (L s)) := by
  intro x hx
  have D : RegularOn r.g.density r.b.dom := r.vie.regF.det
  have flux i : r.Paints l P (fun p => r.g.density p • r.g.fluxCol i W p)
      (fun s y => r.g.density ((r.center l), y) • (L s y * (r.g.L ((r.center l), y)).G).col i) :=
    fun y hy => (r.fluxCol hy (h y hy) i).smul (r.density hy)
  have f i := (flux i).diff
    (D.smul ((Vie.duct_fluxCol r.board.isOpen r.vie.regL i).reg w)) (asymptoticUnitVec i) x hx
  exact ((f 0).add (f 1)).smul (r.inv hx)

lemma Render.mulVec {f L : 𝓡 → AsymptoticVector3} (h : r.Render l P f L)
    {A : 𝓡 → AsymptoticMatrix3} (a : r.Guide A) :
    r.Render l P (fun t => A t *ᵥ f t) (fun s => A (r.center l) *ᵥ L s) :=
  h.bilinear a (Matrix.mulVecBilin _ _).flip

variable {w : 𝓡 → 𝓡}

private lemma carrier {A B : 𝓡 → AsymptoticMatrix3} (a : r.Guide A) (b : r.Guide B)
    (prod : A (r.center l) * (B (r.center l))ᵀ = 1)
    {f : 𝓡 → AsymptoticVector3} {u} (n : NearlyInternalOn w unitTime)
    (h : r.Render l P.shift f (fun s => w s • u)) :
    r.Render l P (fun t => A t *ᵥ intervalIntegral start t (fun t' => (B t')ᵀ *ᵥ f t'))
      (fun s => intervalIntegral 0 s w • u) := by
  have a' : r.Guide (fun t => (B t)ᵀ) :=
    b.linear (Matrix.transposeLinearEquiv _ _ 𝓡 _).toLinearMap
  have p := h.mulVec a'
  simp only [Matrix.mulVec_smul] at p
  refine ((p.prim r.start_mem r.start_quiet (n.smul (.const _))).mulVec a).lead (fun s hs => ?_)
  have ci_eq (v : AsymptoticVector3) : intervalIntegral 0 s
    (fun t => w t • v) = intervalIntegral 0 s w • v :=
    intervalIntegral_clm (n.mono (uIcc_subset_uIcc_left hs))
      ((LinearMap.lsmul 𝓡 AsymptoticVector3).flip v).toContinuousLinearMap
  beta_reduce
  rw [ci_eq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, prod, Matrix.one_mulVec]

namespace Paints
variable {f : FieldOn AsymptoticVector3} {X : AsymptoticVector3 → AsymptoticVector3}

lemma passive (n : NearlyInternalOn w unitTime)
    (h : r.Paints l P.shift f (fun s x => w s • X x)) :
    r.Paints l P (r.g.L.passive start f) (fun s x => intervalIntegral 0 s w • X x) := by
  intro x hx
  have p := carrier (P := P) (r.G hx) (r.V hx)
    (r.vie.spot _ ⟨(r.decision l.1), hx⟩).lamp.GV n (h x hx)
  exact p

lemma bay (n : NearlyInternalOn w unitTime)
    (h : r.Paints l P.shift f (fun s x => w s • X x)) :
    r.Paints l P (r.g.L.bay start f) (fun s x => intervalIntegral 0 s w • X x) := by
  intro x hx
  have p := carrier (P := P) (r.V hx) (r.G hx)
    (r.vie.spot _ ⟨(r.decision l.1), hx⟩).lamp.VG n (h x hx)
  exact p

lemma tr_scaled [Projection]
    (h : r.Paints l P f (fun s x => w s • X x))
    (hf : r.b.Payload f) (src : Source r.b.Ω X) :
    r.Paints l P (r.g.tr r.b.Ω f) (fun s x => w s • (r.g.shot (r.center l)).tr r.b.Ω X x) := by
  intro x hx
  have a := h.tr hf
    (fun s _ => src.smul_left (.const (w s))) x hx
  refine a.lead (fun s _ => ?_)
  exact (((r.vie.shot (r.decision l.1)).tr_shot r.board.openΩ).smul src (w s) hx).symm

lemma force {W : FieldOn AsymptoticMatrix3} {R : AsymptoticVector3 → AsymptoticMatrix3} {L}
    (h : r.Paints l P.shift W (fun s x => w s • R x))
    (j : r.Paints l P f L)
    (reg : RegularOn W r.b.dom) (src : RegularOn R r.b.Ω) :
    r.Paints l P.shift (r.g.force f W)
      (fun s x => w s • (-(r.g.shot (r.center l)).divT R x)) := by
  intro x hx
  simp only [Vie.force, sub_eq_add_neg]
  refine ((((j x hx).mulVec (r.B hx)).drop).add (h.divT reg x hx).neg).lead ?_
  intro s _
  simp only [zero_add, smul_neg]
  exact congrArg Neg.neg
    (((r.vie.shot (r.decision l.1)).hose_divT r.board.openΩ).smul src (w s) hx).symm

end Paints
end

/-! ### Extracting transmissions

See also the later iteration for exactly what displacement leads
occur here: we render its displacement (bay) and sensor stress in
dual test systems. On each leaf, the extraction rule captures a
single transmission. -/

/-- Scalar product observable with slot depth weighting. -/
private def Returns (f : Copy → 𝓡) (x : 𝓡) :=
  Varies f ∧ total (fun i => depth i * f i) = x

omit [HarmonicTransfer.FarApart] in
private lemma Returns.add {f g x y} (h : Returns f x) (j : Returns g y) :
    Returns (fun i => f i + g i) (x + y) := by
  refine ⟨h.1.add j.1, ?_⟩
  simp only [mul_add]
  have w := depth_var
  rw [total_add (w.mul h.1) (w.mul j.1), h.2, j.2]

omit [HarmonicTransfer.FarApart] in
private lemma returns_dot {f g : Copy → AsymptoticVector3} {x y}
    (h : P.polar.shift.Fits f x) (j : P.Fits g y) :
    Returns (fun i => f i ⬝ᵥ g i) (x ⬝ᵥ y) := by
  have k (a : Fin 3) : Returns (fun i => f i a * g i a) (x a * y a) := by
    let L : AsymptoticVector3 →ₗ[𝓡] 𝓡 := LinearMap.proj a
    have h := h.linear L
    have j := j.linear L
    exact ⟨h.varies.mul j.varies, h.extract j⟩
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((k 0).add (k 1)).add (k 2)

variable {W : FieldOn AsymptoticMatrix3} {Y : FieldOn AsymptoticVector3} {x : AsymptoticVector3}

/-- Contribution from the repetition slots of a single leaf. -/
def report (r : Studio) (l : r.Leaf) (f : 𝓡 → 𝓡) :=
  total (fun i => intervalIntegral (r.slot (l, i)).dawn (r.slot (l, i)).dusk f)

private lemma slot_intervalIntegral {f : 𝓡 → 𝓡} (n : NearlyInternalOn f r.b.U) (j) :
    intervalIntegral (r.slot j).dawn (r.slot j).dusk f =
      (r.slot j).width • intervalIntegral 0 1 (fun t => f ((r.slot j).run t)) := by
  simpa using r.intervalIntegral_dawn (j := j) n right_mem_uIcc

private lemma extract {L M}
    (w : r.Paints l P.polar.shift W L)
    (y : r.Paints l P Y M)
    (hW : RegularOn W r.b.dom) (hY : RegularOn Y r.b.dom) (hx : x ∈ r.b.Ω) :
    r.report l (fun t => r.g.watch W Y (t, x)) =
      intervalIntegral 0 1 (fun s => (r.g.shot (r.center l)).watch (L s) (M s) x) := by
  have i := (r.vie.duct_watch r.board hW).reg hY
  have h := reg_column i hx
  simp only [report, slot_intervalIntegral h.ni]
  refine expose_intervalIntegral (l := l) h depth_var ?_ right_mem_uIcc
  intro s hs
  have t i := returns_dot (P := P)
    ((r.fluxCol hx (w x hx) i).shows hs)
    ((y.diff hY (asymptoticUnitVec i) x hx).shows hs)
  exact ((t 0).add (t 1)).2

omit [Params] [HarmonicTransfer.FarApart] in
private lemma watch_smul (s : Shot) (A : AsymptoticVector3 → AsymptoticMatrix3)
    (X : AsymptoticVector3 → AsymptoticVector3) (a c x) :
    s.watch (fun y => a • A y) (fun y => c • X y) x =
      (a * c) * s.watch A X x := by
  rw [s.watch_of_smul (W := A) rfl]
  simp only [Shot.watch, dirDerivWithin_smul, dotProduct_smul, smul_eq_mul]
  ring

/-- Exact action upon summing slots of a leaf. -/
theorem report_watch
    {A : AsymptoticVector3 → AsymptoticMatrix3} {X : AsymptoticVector3 → AsymptoticVector3}
    (w : r.Paints l hearLevel W (fun s y => r.shape.hear s • A y))
    (y : r.Paints l readLevel Y (fun s y => intervalIntegral 0 s
      (fun t => intervalIntegral 0 t r.shape.play) • X y))
    (hW : RegularOn W r.b.dom) (hY : RegularOn Y r.b.dom) (hx : x ∈ r.b.Ω) :
    r.report l (fun t => r.g.watch W Y (t, x)) = (r.g.shot (r.center l)).watch A X x := by
  rw [extract (P := readLevel) w y hW hY hx]
  simp_rw [watch_smul]
  have i := intervalIntegral_smul (r.shape.hear_shape.ni.mul
    ((r.shape.play_shape.ni.intervalIntegral_right ordConnected_uIcc
    left_mem_uIcc).intervalIntegral_right ordConnected_uIcc left_mem_uIcc))
    ((r.g.shot (r.center l)).watch A X x)
  simpa only [r.shape.couple, smul_eq_mul, one_mul, mul_comm (Shot.watch ..)] using i

omit [Params] [HarmonicTransfer.FarApart] in
lemma watch_zero (s : Shot) {R : AsymptoticVector3 → AsymptoticMatrix3} {x} (h : R x = 0) (X) :
    s.watch R X x = 0 :=
  (s.watch_of_smul (W := R) (c := 0) (h.trans (zero_smul ..).symm) X).trans (zero_mul _)

/-- Invisibility to ordinary sensors. -/
theorem Paints.listen_zero {M}
    (y : r.Paints l P Y M) (hY : RegularOn Y r.b.dom) (hx : x ∈ r.b.Ω)
    (w : ∀ j, (r.loop j).Soft (fun t => W (t, x))) :
    r.g.listen start finish W Y x = 0 := by
  let D : AsymptoticVector3 →ₗ[𝓡] AsymptoticVector3 →ₗ[𝓡] 𝓡 := dotProductBilin _ _
  have t i := (y.diff hY (asymptoticUnitVec i) x hx).wave.bilinear
    (fun j => (w j).bilinear (r.slot_soft (r.G hx) j) (fluxColBilin i)) D.flip
  exact ((t 0).add (t 1)).mean

/-- A pulse sensor integrates to zero against displacement
with soft horizontal derivatives on a slot. -/
theorem blind_slot {j}
    (hx : x ∈ r.b.Ω)
    (w : r.Wave (fun t => W (t, x)))
    (y : ∀ i : Fin 3, i ≠ 2 →
      (r.loop j).Soft (fun t => partialSpace (asymptoticUnitVec i) Y (t, x))) :
    r.g.listen (r.slot j).dawn (r.slot j).dusk W Y x = 0 := by
  have t i h := ((w.beat j).bilinear (r.slot_soft (r.G hx) j) (fluxColBilin i)).bilinear
    (y i h) (dotProductBilin 𝓡 𝓡)
  exact ((t 0 (by decide)).add (t 1 (by decide))).mean

/-- Full reading by a pulse sensor against any displacement.
Later used both to sum leaf reports and for the background bound. -/
theorem listen_slots
    (hW : RegularOn W r.b.dom) (hY : RegularOn Y r.b.dom)
    (w : ∀ x ∈ r.b.Ω, r.Wave (fun t => W (t, x))) :
    let read j := r.g.listen (r.slot j).dawn (r.slot j).dusk W Y
    Store r.b.Ω read ∧
      EqOn (r.g.listen start finish W Y) (fun x => total (fun j => read j x)) r.b.Ω := by
  have h := (r.vie.duct_watch r.board hW).reg hY
  constructor
  · exact ((Store.const h).integrateVar r.board r.dawn_var
      (fun j => (r.loop j).left)).atTime (r.dawn_var.add r.width_var)
        (fun j => (r.loop j).right)
  · intro y hy
    have a : r.Tucked (fun t => r.g.watch W Y (t, y)) := by
      refine ⟨(reg_column h hy).ni, ?_⟩
      intro t ht q
      exact watch_zero _ (R := slice W t) ((w y hy).mute ht q) _
    exact a.assemble

/-- When grouping by wire and then binomial term, only the slot
groups of that wire will contribute. -/
theorem listen_grouped
    (hW : RegularOn W r.b.dom) (hY : RegularOn Y r.b.dom)
    (w : ∀ x ∈ r.b.Ω, r.Wave (fun t => W (t, x))) (hx : x ∈ r.b.Ω)
    (i : r.ι)
    (off : ∀ l : r.Leaf, l.1 ≠ i → r.report l (fun t => r.g.watch W Y (t, x)) = 0) :
    r.g.listen start finish W Y x =
      total (fun j => r.report (i, j) (fun t => r.g.watch W Y (t, x))) := by
  have p := listen_slots hW hY w
  have h := p.1.varies hx
  rw [p.2 hx]
  beta_reduce
  rw [total_prod h, total_prod h.total]
  exact total_single i (fun k ne => total_eq_zero fun j => off (k, j) ne)

end Studio

end Pulse
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
