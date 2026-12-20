module

public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Pair.API
public import OAI.NumberTheory.BSD.C02.Extremal.API
import OAI.NumberTheory.BSD.C02.Assign.Core
import OAI.NumberTheory.BSD.C02.Compare.PathOps
import OAI.NumberTheory.BSD.C02.Compare.VoiceOps
import OAI.NumberTheory.BSD.C02.Compare.PairOps
import OAI.NumberTheory.BSD.C02.Compare.ArrowOps
import OAI.NumberTheory.HeckeWeil.AR.Displ
import OAI.NumberTheory.BSD.C02.Backup.Pairs
import OAI.NumberTheory.BSD.C02.Compare.RowLaw

/-!
# Closure of realization

* The `q` relations and alignment transport through the raw operations.
* Ray laws transport through the space operations.
  In particular, product uses convolution, a consequence of the distance
  cross-term identity via `OAI.NumberTheory.HeckeWeil.AR.productDisplAPI`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR MeasureTheory
open scoped RankCircuits

namespace Duo

variable {B : Bench} {A S : Row Time} {R : Run B}
  {x : Duo B A} {y : Duo B S} {μ ν : Measure ℝ}

section
variable {v : B.V} {l : Gear} {I : Type 1}

-- Field bundle to rewrite streams without proof transport.
private structure Playing (T : Trial R v l I) (μ : Measure ℝ) (L : ℝ)
    {A : Row Time} (x y : Stream (B.K v) 1 (A ∘ T.time)) : Prop where
  left : x.Near T.uf
  right : y.Near T.uf
  align {D} (c : Coda T.cv D) :
    c.B.Aligned (c.kit.L.emit 1 ⟨_, left⟩) (c.emit 1 ⟨_, right⟩)
  q {D} (c : Coda T.cv D) {J : ℝ} (hJ : 0 < J) :
    c.B.q (J * L) (c.kit.L.emit 1 ⟨_, left⟩)
      (c.kit.R.P.o 1 (A ∘ T.time)) = ↑(L * voice μ J)
  pos {D} (c : Coda T.cv D) {J : ℝ} (hJ : 0 < J) :
    0 < ∫ z, Real.exp (z / J) ∂μ

private def Playable (R : Run B) (x : Duo B A) (μ : Measure ℝ) : Prop :=
  ∀ {v l I} (T : Trial R v l I) {L : ℝ}, 0 < L → Playing T μ L (T.left x L) (T.right x L)

private theorem Playable.realized (h : Playable R x μ)
    (g : ∀ {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D),
      IsRay (T.path c x) ∧ displ (T.path c x 1) 0 = μ) : Realized R x :=
  ⟨μ, { left T _ hL := (h T hL).left
        right T _ hL := (h T hL).right
        align T _ c _ hL := (h T hL).align c
        ray T _ c := (g T c).1
        one T _ c := (g T c).2
        q T _ c _ hL := (h T hL).q c
        exp_pos T _ c := (h T one_pos).pos c }⟩

attribute [local instance] displAPI
private theorem Performs.finite (h : Performs R x μ)
    (T : Trial R v l I) {D} (c : Coda T.cv D) : IsFiniteMeasure μ := by
  rw [← h.one T c]
  infer_instance

private theorem left_dilate (T : Trial R v l I) (x : Duo B A) (r L : ℝ) :
    T.left (x.dilate r) L = T.left x (r*L) :=
  funext fun _ => getLeft_dilate ..

private theorem left_prod (T : Trial R v l I) (x : Duo B A) (y : Duo B S) (L : ℝ) :
    T.left (x.prod y) L = fun i => Spit.prod (T.left x L i) (T.left y L i) :=
  funext fun _ => getLeft_prod ..

end

namespace Performs

private theorem dilate (p : Performs R x μ) {r : ℝ} (hr : 0 < r) :
    Playable R (x.dilate r) (μ.map (r * ·)) := by
  intro v l I T L hL
  have h := mul_pos hr hL
  rw [Trial.right_dilate, left_dilate]
  refine ⟨p.left T h, p.right T h, fun c => p.align T c h, ?_, ?_⟩
  · intro D c J hJ
    rw [voice_dilate _ _ _ hr, ← mul_assoc L, mul_comm L r,
        ← p.q T c h (div_pos hJ hr), ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  · intro D c J hJ
    rw [exp_div_dilate]
    exact p.exp_pos T c (div_pos hJ hr)

variable [PairAPI]

private theorem reix (p : Performs R x μ) (e : Row.Iso A S) :
    Playable R (x.reix e) μ := by
  intro v l I T L h
  refine ⟨((p.lm T h).reindex (T.pullRow e)).near, ((p.rm T h).reindex (T.pullRow e)).near,
    fun c => PairOps.aligned_reindex c.kit (T.pullRow e) (p.align T c h), ?_, p.exp_pos T⟩
  intro D c J hJ
  exact (PairOps.q_reindex c.kit (T.pullRow e) (mul_pos hJ h) (p.lm T h)).trans (p.q T c h hJ)

private theorem prod (p : Performs R x μ) (q : Performs R y ν) :
    Playable R (x.prod y) (μ.conv ν) := by
  intro v l I T L h
  rw [Trial.right_prod, left_prod]
  refine ⟨(((p.lm T h).kron (q.lm T h)).remap (Equiv.punitProd _)).near,
    (((p.rm T h).kron (q.rm T h)).remap (Equiv.punitProd _)).near,
    fun c => PairOps.aligned_prod c.kit (p.align T c h) (q.align T c h), ?_, ?_⟩
  · intro D c J hJ
    let := p.finite T c
    let := q.finite T c
    rw [voice_conv _ _ _ (p.exp_pos T c hJ) (q.exp_pos T c hJ), mul_add]
    exact PairOps.q_prod c.kit (mul_pos hJ h) _ _ (p.q T c h hJ) (q.q T c h hJ)
  · intro D c J hJ
    let := p.finite T c
    let := q.finite T c
    rw [exp_div_conv]
    exact mul_pos (p.exp_pos T c hJ) (q.exp_pos T c hJ)

end Performs

private theorem ray_dilate {X : Type*} [MetricSpace X] {x : ℝ → X}
    (hx : IsRay x) {r : ℝ} (hr : 0 ≤ r) : IsRay (fun L => x (r * L)) := by
  intro s t hs ht
  dsimp only
  rw [hx (mul_nonneg hr hs) (mul_nonneg hr ht), ← mul_sub, abs_mul, mul_zero, mul_one,
    hx le_rfl hr, zero_sub, abs_neg, mul_assoc, mul_left_comm]

public theorem Realized.dilate (hx : Realized R x) {r : ℝ} (hr : 0 < r) :
    Realized R (x.dilate r) := by
  obtain ⟨μ,p⟩ := hx
  refine Playable.realized (p.dilate hr) ?_
  intro v l I T D c
  rw [funext (T.path_dilate c x hr)]
  dsimp only
  rw [mul_one]
  exact ⟨ray_dilate (p.ray ..) hr.le, p.law T c hr.le⟩

end Duo

namespace RowWeb

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
  {R S : Rack C} {A B : Row I}

variable {μ ν : Measure ℝ}

private theorem law_reindex (a : A.Iso B) (x : ℝ → W R A) (hx : IsRay x)
    (hx₁ : displ (x 1) 0 = μ) (z : ℝ → W R B) (he : ∀ L, z L = W.reindex a (x L)) :
    IsRay z ∧ displ (z 1) 0 = μ := by
  constructor
  · rw [funext he]
    exact W.isRay_move _ _ hx
  · rw [he, reindex, ← W.move_zero (.refl R) a, displ_move, hx₁]

variable [W.Orthogonal]

private theorem law_ltensor (x : ℝ → W 1 A) (y : ℝ → W S B)
    (hx : IsRay x) (hy : IsRay y)
    (hx₀ : ∀ {L}, L ≤ 0 → x L = 0) (hy₀ : ∀ {L}, L ≤ 0 → y L = 0)
    (hx₁ : displ (x 1) 0 = μ) (hy₁ : displ (y 1) 0 = ν)
    (z : ℝ → W S (A * B)) (he : ∀ L, z L = W.ltensor (x L) (y L)) :
    IsRay z ∧ displ (z 1) 0 = μ.conv ν := by
  constructor
  · rw [funext he]
    exact W.isRay_move _ _ (W.tenTits ⟨x,hx,@hx₀⟩ ⟨y,hy,@hy₀⟩).isRay
  · rw [he, ← ltensor_zero]
    unfold ltensor
    rw [displ_move, displ_ten, hx₁, hy₁]

end RowWeb

namespace Duo.Realized

variable {B : Bench} {A S : Row Time} {R : Run B}
  {x : Duo B A} {y : Duo B S}

public theorem reix [PairAPI] (hx : Realized R x) (e : Row.Iso A S) :
    Realized R (x.reix e) := by
  obtain ⟨μ,p⟩ := hx
  refine Playable.realized (p.reix e) ?_
  intro v l I T D c
  refine c.W.toRowWeb.law_reindex (T.pullRow e) _ (p.ray T c) (p.one T c) _ ?_
  intro L
  rw [c.W.toRowWeb_reindex]
  exact T.path_reix c ⟨_,p⟩ e L

public theorem prod [PairAPI] [MomentAPI] (hx : Realized R x) (hy : Realized R y) :
    Realized R (x.prod y) := by
  obtain ⟨μ,p⟩ := hx
  obtain ⟨ν,q⟩ := hy
  refine Playable.realized (p.prod q) ?_
  intro v l I T D c
  let : c.W.toRowWeb.Orthogonal := ⟨(c.B.moment c.recov).sq⟩
  refine c.W.toRowWeb.law_ltensor _ _ (p.ray T c) (q.ray T c)
    (T.path_nonpos c x) (T.path_nonpos c y) (p.one T c) (q.one T c) _ ?_
  intro L
  rw [c.W.toRowWeb_ltensor]
  exact T.path_prod c ⟨_,p⟩ ⟨_,q⟩ L

end Duo.Realized
end OAI.NumberTheory.BSD.C02
