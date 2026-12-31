module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Cut coordinates and generating functions (Hb1)

Two interfaces:

* `Bichar.Cut`: a local coordinate system (u,x) on a spatial slice.
  In ray directions it induces Darboux coordinates `Hb.Phase` on the
  chart with p_u positive. `Cut.flight` is the ray map in such coordinates.
* The leg description for a contact map on `Hb.Phase`: see
  `Hb.LegAt`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open scoped FastInstances

section
namespace Bichar

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

/-- Spatial coordinates on a cut, typically a time slice. -/
structure Cut where
  coord : V 3 → ℝ × V 2
  space : ℝ × V 2 → V 3

namespace Cut

abbrev Pos := ℝ × V 2

/-- C² chart at spatial point x. -/
structure Here (c : Cut) (x : V 3) : Prop where
  left : ∀ᶠ z in 𝓝 x, c.space (c.coord z) = z
  right : ∀ᶠ y in 𝓝 (c.coord x), c.coord (c.space y) = y
  coord : ContDiffAt ℝ 2 c.coord x
  space : ContDiffAt ℝ 2 c.space (c.coord x)

structure There (c : Cut) (y : Pos) : Prop where
  here : c.Here (c.space y)
  eq : c.coord (c.space y) = y

structure Global (c : Cut) : Prop where
  here : ∀ x, c.Here x
  there : ∀ y, c.There y

/-- Longitudinal frequency p_u. -/
def omega (c : Cut) (e : Phase) : ℝ :=
  e.2 ⬝ᵥ fderiv ℝ c.space (c.coord e.1) (1, 0)

def chart (c : Cut) (e : Phase) : Hb.Phase :=
  (c.coord e.1, fun i =>
    -(e.2 ⬝ᵥ fderiv ℝ c.space (c.coord e.1) (0, Pi.single i 1)) / c.omega e)

/-- The spatial covector has frequency one in the chart. -/
def ofChart (c : Cut) (d : Hb.Phase) : Phase :=
  (c.space d.1, fun i =>
    let v := fderiv ℝ c.coord (c.space d.1) (Pi.single i 1)
    v.1 - d.2 ⬝ᵥ v.2)

structure Valid (c : Cut) (e : Phase) : Prop where
  here : c.Here e.1
  pos : 0 < c.omega e

def flight (g : Met) (s t : ℝ) (a b : Cut) (d : Hb.Phase) : Hb.Phase :=
  b.chart (ray g s (a.ofChart d) t)

structure Flies (g : Met) (s t : ℝ) (a b : Cut) (d : Hb.Phase) : Prop where
  start : a.There d.1
  lives : Lives g s (a.ofChart d) t
  finish : b.Valid (ray g s (a.ofChart d) t)

variable {c : Cut} {x : V 3} {y : Pos} {e : Phase} {d : Hb.Phase} {n : ℕ∞ω}

lemma Here.eq (h : c.Here x) : c.space (c.coord x) = x := h.left.self_of_nhds

lemma Here.there (h : c.Here x) : c.There (c.coord x) :=
  ⟨by rw [h.eq]; exact h, by rw [h.eq]⟩

lemma There.space (h : c.There y) : ContDiffAt ℝ 2 c.space y :=
  h.eq ▸ h.here.space

lemma Here.eventually (h : c.Here x) : ∀ᶠ z in 𝓝 x, c.Here z := by
  have hc := h.coord.continuousAt
  filter_upwards [h.left.eventually_nhds,
    hc.eventually h.right.eventually_nhds, h.coord.eventually (by simp),
    hc.eventually (h.space.eventually (by simp))] with z h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

lemma There.eventually (h : c.There y) : ∀ᶠ z in 𝓝 y, c.There z := by
  have hr := h.here.right
  rw [h.eq] at hr
  filter_upwards [h.space.continuousAt.eventually h.here.eventually, hr] with z h₁ h₂
  exact ⟨h₁, h₂⟩

lemma Here.d_left (h : c.Here x) (v : V 3) :
    fderiv ℝ c.space (c.coord x) (fderiv ℝ c.coord x v) = v := by
  have hd := (h.space.differentiableAt (by decide)).hasFDerivAt.comp x
    (h.coord.differentiableAt (by decide)).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id x).congr_of_eventuallyEq h.left)) v

lemma There.d_right (h : c.There y) (v : Pos) :
    fderiv ℝ c.coord (c.space y) (fderiv ℝ c.space y v) = v := by
  have hd := (h.here.coord.differentiableAt (by decide)).hasFDerivAt.comp y
    (h.space.differentiableAt (by decide)).hasFDerivAt
  have hr := h.here.right
  rw [h.eq] at hr
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hr)) v

lemma Valid.ne (h : c.Valid e) : e.2 ≠ 0 := by
  intro he
  simpa [omega, he] using h.pos

lemma omega_rescale (c : Cut) (r : ℝ) (e : Phase) :
    c.omega (rescale r e) = r * c.omega e := by
  rw [omega, rescale, omega]
  exact smul_dotProduct ..

lemma valid_rescale {r : ℝ} (hr : 0 < r) : c.Valid (rescale r e) ↔ c.Valid e := by
  have hp : 0 < c.omega (rescale r e) ↔ 0 < c.omega e := by
    rw [omega_rescale, mul_pos_iff_of_pos_left hr]
  exact ⟨fun h => ⟨h.here, hp.mp h.pos⟩, fun h => ⟨h.here, hp.mpr h.pos⟩⟩

lemma chart_rescale (c : Cut) {r : ℝ} (hr : r ≠ 0) (e : Phase) :
    c.chart (rescale r e) = c.chart e := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [chart, omega_rescale]
  simp only [rescale, smul_dotProduct, smul_eq_mul]
  rw [← mul_neg, mul_div_mul_left _ _ hr]

lemma covector_dot {m : ℕ} (L : V m →L[ℝ] ℝ) (v : V m) :
    (fun i => L (Pi.single i 1)) ⬝ᵥ v = L v := by
  rw [dotProduct_comm]
  exact (clm_apply_eq_sum L v).symm

lemma ofChart_dot (c : Cut) (d : Hb.Phase) (v : V 3) :
    (c.ofChart d).2 ⬝ᵥ v =
    (fderiv ℝ c.coord (c.space d.1) v).1 -
    d.2 ⬝ᵥ (fderiv ℝ c.coord (c.space d.1) v).2 := by
  let F := fderiv ℝ c.coord (c.space d.1)
  let L : Pos →L[ℝ] ℝ := (ContinuousLinearMap.fst ..) -
    (dotProductB d.2).comp (ContinuousLinearMap.snd ..)
  exact covector_dot (L.comp F) v

lemma Valid.on_space (h : c.Valid e) (v : Pos) :
    e.2 ⬝ᵥ fderiv ℝ c.space (c.coord e.1) v =
    c.omega e * (v.1 - (c.chart e).2 ⬝ᵥ v.2) := by
  let L := (dotProductB e.2).comp (fderiv ℝ c.space (c.coord e.1))
  let M := L.comp (ContinuousLinearMap.inr ℝ ℝ (V 2))
  have hh : c.omega e • (c.chart e).2 = -(fun i => M (Pi.single i 1)) := by
    funext i
    change c.omega e * (-M (Pi.single i 1) / c.omega e) = -M (Pi.single i 1)
    rw [mul_div_cancel₀ _ h.pos.ne']
  rw [mul_sub, ← smul_eq_mul (c.omega e) (_ ⬝ᵥ _), ← smul_dotProduct,
    hh, neg_dotProduct, covector_dot, sub_neg_eq_add, mul_comm]
  change L v = v.1 • L (1,0) + L (0,v.2)
  rw [← map_smul, ← map_add]
  congr 1
  simp

lemma Valid.dot (h : c.Valid e) (v : V 3) :
    e.2 ⬝ᵥ v = c.omega e *
      ((fderiv ℝ c.coord e.1 v).1 - (c.chart e).2 ⬝ᵥ (fderiv ℝ c.coord e.1 v).2) := by
  rw [← h.on_space, h.here.d_left]

lemma There.ofChart_dot (h : c.There d.1) (v : Pos) :
    (c.ofChart d).2 ⬝ᵥ fderiv ℝ c.space d.1 v =
    v.1 - d.2 ⬝ᵥ v.2 := by rw [Cut.ofChart_dot, h.d_right]

lemma There.omega (h : c.There d.1) : c.omega (c.ofChart d) = 1 := by
  change _ ⬝ᵥ (fderiv ℝ c.space (c.coord (c.space d.1)) _) = 1
  rw [h.eq, h.ofChart_dot]
  simp

lemma There.valid (h : c.There d.1) : c.Valid (c.ofChart d) :=
  ⟨h.here, by rw [h.omega]; exact one_pos⟩

lemma There.chart (h : c.There d.1) : c.chart (c.ofChart d) = d := by
  have he : c.coord (c.ofChart d).1 = d.1 := h.eq
  refine Prod.ext he (funext fun i => ?_)
  simp only [Cut.chart, h.omega, he]
  simp [h.ofChart_dot]

lemma Valid.ofChart (h : c.Valid e) :
    c.ofChart (c.chart e) = rescale (c.omega e)⁻¹ e := by
  have hx : c.space (c.chart e).1 = e.1 := h.here.eq
  refine Prod.ext hx (funext fun i => ?_)
  have hv (v : V 3) : (c.ofChart (c.chart e)).2 ⬝ᵥ v =
      (rescale (c.omega e)⁻¹ e).2 ⬝ᵥ v := by
    rw [ofChart_dot, hx, rescale]
    dsimp only
    rw [smul_dotProduct, h.dot, smul_eq_mul, inv_mul_cancel_left₀ h.pos.ne']
  simpa using hv (Pi.single i 1)

section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cut coordinate data converge with parameters, at a spatial point.
If needed assume validity separately. -/
structure Tends (n : ℕ∞ω) (l : Filter ι) (Ci : ι → E → Cut)
    (C : E → Cut) (a : E) (x : V 3) : Prop where
  coord : TendsCAt n l (fun i z => (Ci i z.1).coord z.2)
    (fun z => (C z.1).coord z.2) (a, x)
  space : TendsCAt n l (fun i z => (Ci i z.1).space z.2)
    (fun z => (C z.1).space z.2) (a, (C a).coord x)

variable {l : Filter ι} {Ci : ι → E → Cut} {C : E → Cut} {a : E}

lemma tends_fixed (hc : ContDiffAt ℝ n c.coord x)
    (hs : ContDiffAt ℝ n c.space (c.coord x)) :
    Tends n l (fun _ _ => c) (fun _ => c) a x :=
  ⟨tendsCAt_id.snd.post hc, tendsCAt_id.snd.post hs⟩

lemma Here.tends (h : c.Here x) :
    Tends 2 l (fun _ _ => c) (fun _ => c) a x :=
  tends_fixed h.coord h.space

lemma Tends.of_le {m : ℕ∞ω} (h : Tends n l Ci C a x) (hm : m ≤ n) :
    Tends m l Ci C a x :=
  ⟨h.coord.of_le hm, h.space.of_le hm⟩

private lemma Tends.wave (h : Tends (n+1) l Ci C a e.1) (v : Pos) :
    let w := fun (k : Cut) (y : Phase) => y.2 ⬝ᵥ fderiv ℝ k.space (k.coord y.1) v
    TendsCAt n l (fun i z => w (Ci i z.1) z.2)
      (fun z => w (C z.1) z.2) (a, e) := by
  have hi := tendsCAt_id (l := l) (n := n) (x := (a, e))
  have hc := (hi.fst.prodMk hi.snd.fst).andThen (h.coord.of_le (by simp))
  have hd := ((hi.fst.prodMk hc).andThen (h.space.fderiv2 le_rfl)).clm_apply
    (tendsCAt_fixed (c := v))
  exact ((hi.snd.snd).clm dotProductB).clm_apply hd

lemma Tends.omega (h : Tends (n+1) l Ci C a e.1) :
    TendsCAt n l (fun i z => (Ci i z.1).omega z.2)
      (fun z => (C z.1).omega z.2) (a, e) :=
  h.wave (1, 0)

lemma Tends.chart (h : Tends (n+1) l Ci C a e.1) (hne : (C a).omega e ≠ 0) :
    TendsCAt n l (fun i z => (Ci i z.1).chart z.2)
      (fun z => (C z.1).chart z.2) (a, e) := by
  have hi := tendsCAt_id (l := l) (n := n) (x := (a, e))
  have hc := (hi.fst.prodMk hi.snd.fst).andThen (h.coord.of_le (by simp))
  refine hc.prodMk (TendsCAt.pi fun j => ?_)
  exact (h.wave (0, Pi.single j 1)).neg.div h.omega hne

lemma Tends.ofChart (h : Tends (n+1) l Ci C a ((C a).space d.1))
    (hd : (C a).There d.1) :
    TendsCAt n l (fun i z => (Ci i z.1).ofChart z.2)
      (fun z => (C z.1).ofChart z.2) (a, d) := by
  have hi := tendsCAt_id (l := l) (n := n) (x := (a, d))
  have hs := h.space
  rw [hd.eq] at hs
  have hs' := (hi.fst.prodMk hi.snd.fst).andThen (hs.of_le (by simp))
  have hc := (hi.fst.prodMk hs').andThen (h.coord.fderiv2 le_rfl)
  refine hs'.prodMk (TendsCAt.pi fun j => ?_)
  have hv := hc.clm_apply (tendsCAt_fixed (c := Pi.single j 1))
  exact hv.fst.sub ((hi.snd.snd.clm dotProductB).clm_apply hv.snd)

end

lemma Here.cd_omega (h : c.Here e.1) : ContDiffAt ℝ 1 c.omega e := by
  have ht := h.tends (l := pure ()) (a := (0 : ℝ))
  exact (Tends.omega ht (n := 1)).contDiffAt.comp e
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

lemma Valid.cd_chart (h : c.Valid e) : ContDiffAt ℝ 1 c.chart e := by
  have ht := h.here.tends (l := pure ()) (a := (0 : ℝ))
  exact (Tends.chart ht h.pos.ne' (n := 1)).contDiffAt.comp e
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

lemma There.cd_ofChart (h : c.There d.1) : ContDiffAt ℝ 1 c.ofChart d := by
  have ht := h.here.tends (l := pure ()) (a := (0 : ℝ))
  exact (Tends.ofChart ht h (n := 1)).contDiffAt.comp d
    ((contDiffAt_const (c := (0 : ℝ))).prodMk contDiffAt_id)

lemma Valid.eventually (h : c.Valid e) : ∀ᶠ y in 𝓝 e, c.Valid y := by
  filter_upwards [(continuous_fst.tendsto e).eventually h.here.eventually,
    h.here.cd_omega.continuousAt.eventually (lt_mem_nhds h.pos)] with y h₁ h₂
  exact ⟨h₁, h₂⟩

lemma Valid.contact (h : c.Valid e) (v : Phase) :
    c.omega e * Hb.pair (c.chart e) (fderiv ℝ c.chart e v) = taut e v := by
  have hf := (h.cd_chart.differentiableAt (by simp)).hasFDerivAt.fst
  have he := hf.unique ((h.here.coord.differentiableAt (by decide)).hasFDerivAt.comp e
    (hasFDerivAt_id e).fst)
  have he' : (fderiv ℝ c.chart e v).1 = fderiv ℝ c.coord e.1 v.1 :=
    DFunLike.congr_fun he v
  rw [Hb.pair, he', ← h.dot]
  rfl

lemma There.contact (h : c.There d.1) (v : Hb.Phase) :
    taut (c.ofChart d) (fderiv ℝ c.ofChart d v) = Hb.pair d v := by
  have hf := (h.cd_ofChart.differentiableAt (by simp)).hasFDerivAt.fst
  have he := hf.unique ((h.space.differentiableAt (by decide)).hasFDerivAt.comp d
    (hasFDerivAt_id d).fst)
  have he' : (fderiv ℝ c.ofChart d v).1 = fderiv ℝ c.space d.1 v.1 :=
    DFunLike.congr_fun he v
  rw [taut, he', h.ofChart_dot]
  rfl

/-! ## Affine cuts -/

/-- Coordinates A(x−b). -/
def affine (A : V 3 ≃L[ℝ] Pos) (b : V 3) : Cut where
  coord z := A (z - b)
  space w := A.symm w + b

variable (A : V 3 ≃L[ℝ] Pos) (b : V 3)

lemma affine_coord : ContDiff ℝ n (affine A b).coord :=
  A.contDiff.comp (contDiff_id.sub contDiff_const)

lemma affine_space : ContDiff ℝ n (affine A b).space :=
  A.symm.contDiff.add contDiff_const

lemma affine_global : (affine A b).Global := by
  have hh (z : V 3) : (affine A b).Here z :=
    ⟨by simp [affine], by simp [affine],
      (affine_coord A b).contDiffAt, (affine_space A b).contDiffAt⟩
  exact ⟨hh, fun _ => ⟨hh _, by simp [affine]⟩⟩

lemma d_affine_coord (z : V 3) : fderiv ℝ (affine A b).coord z = (A : V 3 →L[ℝ] Pos) :=
  (A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const b)).fderiv

lemma d_affine_space (z : Pos) : fderiv ℝ (affine A b).space z = (A.symm : Pos →L[ℝ] V 3) :=
  (A.symm.hasFDerivAt.add_const b).fderiv

lemma omega_affine (e : Phase) :
    (affine A b).omega e = e.2 ⬝ᵥ A.symm (1, 0) := by
  rw [omega, d_affine_space]
  rfl

/-- Exchange axis i to the front, then take either sign. -/
def front (i : Fin 3) (negate : Bool) : V 3 ≃L[ℝ] Pos :=
  let P := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (Equiv.swap 0 i)
  let F := P.trans (txCLE 2).symm
  if negate then F.trans (ContinuousLinearEquiv.neg ℝ) else F

lemma front_false (i : Fin 3) (y : Pos) (j : Fin 3) :
    (front i false).symm y j = tx y.1 y.2 (Equiv.swap 0 i j) := rfl

lemma front_true (i : Fin 3) (y : Pos) :
    (front i true).symm y = - (front i false).symm y :=
  map_neg (front i false).symm y

lemma front_axis (i : Fin 3) :
    (front i false).symm (1, 0) = Pi.single i 1 := by
  funext j
  rw [front_false, tx_single_zero, Pi.single_apply, Pi.single_apply]
  simp [← Equiv.eq_symm_apply]

lemma exists_valid_front (he : e.2 ≠ 0) :
    ∃ i neg, (affine (front i neg) b).Valid e := by
  obtain ⟨i, hi⟩ : ∃ i, e.2 i ≠ 0 := by
    by_contra! h
    exact he (funext h)
  rcases hi.lt_or_gt with h | h
  · refine ⟨i, true, (affine_global _ b).here _, ?_⟩
    simpa [omega_affine, front_true, front_axis]
  · refine ⟨i, false, (affine_global _ b).here _, ?_⟩
    simpa [omega_affine, front_axis]

end Cut
end Bichar
end

namespace Hb
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology

/-! ## Legs -/

/-- Leg variables: initial position (u,x), final transverse y. -/
abbrev Ends := (ℝ × V 2) × V 2

/-- Longitudinal basis vector. -/
def along : Ends := ((1, 0), 0)

def lu (L : Ends → ℝ) (q : Ends) : ℝ :=
  fderiv ℝ L q along

/-- Initial direction from leg data. -/
def launch (L : Ends → ℝ) (q : Ends) : Phase :=
  (q.1, fun i => -(fderiv ℝ L q ((0, Pi.single i 1), 0)) / lu L q)

/-- Final direction from leg data. -/
def land (L : Ends → ℝ) (q : Ends) : Phase :=
  ((L q, q.2), fun i => fderiv ℝ L q (0, Pi.single i 1))

def joint (f : Phase → Phase) (d : Phase) : Ends :=
  (d.1, (f d).1.2)

def transverse (f : Phase → Phase) (d : Phase) : V 2 →L[ℝ] V 2 :=
  (ContinuousLinearMap.snd ..).comp ((ContinuousLinearMap.fst ..).comp
    ((fderiv ℝ f d).comp (ContinuousLinearMap.inr ..)))

/-- Initial vertical maps transversely. -/
def Twist (f : Phase → Phase) (d : Phase) : Prop :=
  Function.Injective (transverse f d)

/-- Leg representation of the germ of `f` at `launch L q`.

The leg function L gives final longitudinal position, and generates
both directions by differentiation. In particular
`f (launch L q) = land L q`; moreover `launch L` is a local
diffeomorphism with inverse `joint f`.
-/
structure LegAt (f : Phase → Phase) (L : Ends → ℝ) (q : Ends) : Prop where
  cd : ContDiffAt ℝ 1 L q
  cd_launch : ContDiffAt ℝ 1 (launch L) q
  cd_map : ContDiffAt ℝ 1 f (launch L q)
  pos : 0 < lu L q
  germ : ∀ᶠ z in 𝓝 q, f (launch L z) = land L z

variable {f : Phase → Phase} {L : Ends → ℝ} {q : Ends} {d : Phase} {n : ℕ∞ω}

lemma transverse_apply (f : Phase → Phase) (d : Phase) (y : V 2) :
    transverse f d y = (fderiv ℝ f d (0, y)).1.2 := rfl

@[simp] lemma launch_fst (L : Ends → ℝ) (q : Ends) : (launch L q).1 = q.1 := rfl

@[simp] lemma land_fst (L : Ends → ℝ) (q : Ends) : (land L q).1 = (L q, q.2) := rfl

lemma cd_joint (h : ContDiffAt ℝ n f d) : ContDiffAt ℝ n (joint f) d :=
  contDiffAt_fst.prodMk h.fst.snd

lemma d_joint (h : DifferentiableAt ℝ f d) (v : Phase) :
    fderiv ℝ (joint f) d v = (v.1, (fderiv ℝ f d v).1.2) :=
  DFunLike.congr_fun ((hasFDerivAt_id d).fst.prodMk h.hasFDerivAt.fst.snd).fderiv v

private lemma invertible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) :
    A.IsInvertible ↔ Function.Injective A := by
  refine ⟨fun h => h.injective, fun h => ?_⟩
  have hs := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨h, hs⟩).toContinuousLinearEquiv, rfl⟩

lemma twist_iff (hf : DifferentiableAt ℝ f d) :
    Twist f d ↔ (fderiv ℝ (joint f) d).IsInvertible := by
  rw [Twist, invertible_iff, injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  constructor
  · rintro h ⟨v, y⟩ he
    rw [d_joint hf] at he
    have : v = 0 := congrArg Prod.fst he
    subst v
    exact Prod.ext rfl (h y (congrArg Prod.snd he))
  · intro h y he
    have hy := h (0, y) (by rw [d_joint hf]; exact Prod.ext rfl he)
    exact congrArg Prod.snd hy

namespace LegAt

variable (h : LegAt f L q)
include h

lemma eq : f (launch L q) = land L q := h.germ.self_of_nhds

lemma joint_eq : joint f (launch L q) = q := by rw [joint, h.eq]; rfl

lemma eventually : ∀ᶠ z in 𝓝 q, LegAt f L z := by
  have hc : ContinuousAt (lu L) q :=
    (h.cd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  filter_upwards [h.cd.eventually (by simp), h.cd_launch.eventually (by simp),
    h.cd_launch.continuousAt.eventually (h.cd_map.eventually (by simp)),
    hc.eventually (lt_mem_nhds h.pos), h.germ.eventually_nhds] with z h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

lemma cd_land : ContDiffAt ℝ 1 (land L) q :=
  (h.cd_map.comp q h.cd_launch).congr_of_eventuallyEq (h.germ.mono fun _ hz => hz.symm)

lemma right : ∀ᶠ z in 𝓝 q, joint f (launch L z) = z :=
  h.eventually.mono fun _ hz => hz.joint_eq

lemma d_right (v : Ends) :
    fderiv ℝ (joint f) (launch L q) (fderiv ℝ (launch L) q v) = v := by
  have hd := ((cd_joint h.cd_map).differentiableAt (by simp)).hasFDerivAt.comp q
    (h.cd_launch.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id q).congr_of_eventuallyEq h.right)) v

lemma invertible : (fderiv ℝ (joint f) (launch L q)).IsInvertible := by
  rw [invertible_iff]
  let A : Ends →ₗ[ℝ] Ends := fderiv ℝ (joint f) (launch L q)
  exact (LinearMap.injective_iff_surjective (f := A)).mpr fun v => ⟨_, h.d_right v⟩

lemma twist : Twist f (launch L q) :=
  (twist_iff (h.cd_map.differentiableAt (by simp))).mpr h.invertible

lemma left : ∀ᶠ d in 𝓝 (launch L q), launch L (joint f d) = d := by
  have hc := cd_joint h.cd_map
  obtain ⟨_, s, _, _, hs, _⟩ :=
    (hc.tendsCAt (l := pure ())).exists_inverse le_rfl h.invertible
  have ht := hc.continuousAt.tendsto
  rw [h.joint_eq] at ht
  filter_upwards [hs, ht.eventually h.right,
    ht.eventually (h.cd_launch.continuousAt.eventually hs)] with d hd hr hl
  rwa [hr, hd, eq_comm] at hl

lemma cd_launch_of (hn : 1 ≤ n) (hf : ContDiffAt ℝ n f (launch L q)) :
    ContDiffAt ℝ n (launch L) q := by
  nth_rw 1 [← h.joint_eq]
  exact (((cd_joint hf).tendsCAt (l := pure ())).inverse hn h.invertible
    (g := fun _ => launch L) (tendsto_snd.eventually h.left) h.left).contDiffAt

lemma cd_land_of (hn : 1 ≤ n) (hf : ContDiffAt ℝ n f (launch L q)) :
    ContDiffAt ℝ n (land L) q :=
  (hf.comp q (h.cd_launch_of hn hf)).congr_of_eventuallyEq (h.germ.mono fun _ hz => hz.symm)

lemma cd_of (hn : 1 ≤ n) (hf : ContDiffAt ℝ n f (launch L q)) :
    ContDiffAt ℝ n L q :=
  (h.cd_land_of hn hf).fst.fst

end LegAt

lemma d_launch_fst (h : DifferentiableAt ℝ (launch L) q) (v : Ends) :
    (fderiv ℝ (launch L) q v).1 = v.1 := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) q).fst
  exact DFunLike.congr_fun (h.hasFDerivAt.fst.unique h₁) v

lemma LegAt.d_land (h : LegAt f L q) (v : Ends) :
    fderiv ℝ f (launch L q) (fderiv ℝ (launch L) q v) =
      fderiv ℝ (land L) q v := by
  have hd := (h.cd_map.differentiableAt (by simp)).hasFDerivAt.comp q
    (h.cd_launch.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.congr_of_eventuallyEq (h.germ.mono fun _ hz => hz.symm)).fderiv.symm v

/-- Differential identity of a generating function. -/
lemma leg_formula (hne : lu L q ≠ 0) (v : Ends) :
    fderiv ℝ L q v - (land L q).2 ⬝ᵥ v.2 = lu L q * pair (launch L q) v := by
  let A := fderiv ℝ L q
  let i := ContinuousLinearMap.inl ℝ (ℝ × V 2) (V 2)
  let j := ContinuousLinearMap.inr ℝ (ℝ × V 2) (V 2)
  let k := i.comp (ContinuousLinearMap.inr ℝ ℝ (V 2))
  have h₁ : (land L q).2 ⬝ᵥ v.2 = A (j v.2) :=
    Bichar.Cut.covector_dot (A.comp j) v.2
  have hx : lu L q • (launch L q).2 = -(fun s => A (k (Pi.single s 1))) := by
    funext s
    exact mul_div_cancel₀ _ hne
  have h₂ : lu L q * ((launch L q).2 ⬝ᵥ v.1.2) = -A (k v.1.2) := by
    rw [← smul_eq_mul, ← smul_dotProduct, hx, neg_dotProduct]
    exact congrArg Neg.neg (Bichar.Cut.covector_dot (A.comp k) v.1.2)
  rw [h₁, pair, mul_sub, h₂, sub_neg_eq_add, mul_comm]
  change A v - A (j v.2) = v.1.1 • A along + A (k v.1.2)
  rw [← map_sub, ← map_smul, ← map_add]
  apply congrArg A
  change v - (0, v.2) = v.1.1 • ((1, 0), 0) + ((0, v.1.2), 0)
  ext <;> simp

lemma LegAt.pair (h : LegAt f L q) (w : Phase) :
    pair (f (launch L q)) (fderiv ℝ f (launch L q) w) =
      lu L q * pair (launch L q) w := by
  let v := fderiv ℝ (joint f) (launch L q) w
  have hw : w = fderiv ℝ (launch L) q v :=
    h.invertible.injective (h.d_right v).symm
  have hd := (h.cd_land.differentiableAt (by simp)).hasFDerivAt.fst
  have h₂ := (hasFDerivAt_id (𝕜 := ℝ) q).snd
  have he : (fderiv ℝ (land L) q v).1 = (fderiv ℝ L q v, v.2) :=
    DFunLike.congr_fun (hd.unique ((h.cd.differentiableAt (by simp)).hasFDerivAt.prodMk
      h₂)) v
  rw [hw, h.d_land, h.eq, Hb.pair, Hb.pair, he,
    d_launch_fst (h.cd_launch.differentiableAt (by simp))]
  exact leg_formula h.pos.ne' v

lemma LegAt.contactAt (h : LegAt f L q) : ContactAt f (launch L q) :=
  ⟨h.cd_map.differentiableAt (by simp), _, h.pos, h.pair⟩

section construction

variable {s : Ends → Phase}

private lemma launch_aux
    (hs : DifferentiableAt ℝ s q) (hc : ContactAt f (s q))
    (h₁ : ∀ᶠ z in 𝓝 q, (s z).1 = z.1)
    (h₂ : ∀ᶠ z in 𝓝 q, (f (s z)).1 = (L z, z.2)) :
    launch L q = s q ∧ land L q = f (s q) ∧ 0 < lu L q := by
  obtain ⟨hf, m, hm, h⟩ := hc
  have ht := (hasFDerivAt_id (𝕜 := ℝ) q)
  have ha := hs.hasFDerivAt.fst.unique (ht.fst.congr_of_eventuallyEq h₁)
  have hd := (hf.hasFDerivAt.comp q hs.hasFDerivAt).fst
  have hL : (fun z => (f (s z)).1.1) =ᶠ[𝓝 q] L :=
    h₂.mono fun _ hz => congrArg Prod.fst hz
  have hL' := (hd.fst.congr_of_eventuallyEq hL.symm).differentiableAt.hasFDerivAt
  have hb := hd.unique ((hL'.prodMk ht.snd).congr_of_eventuallyEq h₂)

  have he (v : Ends) : fderiv ℝ L q v - (f (s q)).2 ⬝ᵥ v.2 = m * pair (s q) v := by
    have h₃ := h (fderiv ℝ s q v)
    have ha' : (fderiv ℝ s q v).1 = v.1 := DFunLike.congr_fun ha v
    have hb' : (fderiv ℝ f (s q) (fderiv ℝ s q v)).1 = (fderiv ℝ L q v, v.2) :=
      DFunLike.congr_fun hb v
    rw [pair, pair, ha', hb'] at h₃
    exact h₃
  have hu : lu L q = m := by
    simpa [lu, along, pair] using he along
  rw [hu]
  refine ⟨Prod.ext h₁.self_of_nhds.symm (funext fun i => ?_),
    Prod.ext h₂.self_of_nhds.symm (funext fun i => ?_), hm⟩
  · have hw := he ((0, Pi.single i 1), 0)
    simp [pair] at hw
    simp [launch, hw, hu, hm.ne']
  · have hw := he (0, Pi.single i 1)
    simpa [land, pair, sub_eq_zero] using hw

/-- Construct a leg from a C¹ right inverse to `joint`, with
the value of L given as longitudinal output. -/
lemma legAt_of_section
    (hs : ContDiffAt ℝ 1 s q) (hf : ContDiffAt ℝ 1 f (s q))
    (hc : ∀ᶠ z in 𝓝 q, ContactAt f (s z))
    (h₁ : ∀ᶠ z in 𝓝 q, (s z).1 = z.1)
    (h₂ : ∀ᶠ z in 𝓝 q, (f (s z)).1 = (L z, z.2)) :
    LegAt f L q ∧ launch L =ᶠ[𝓝 q] s := by
  have he : ∀ᶠ z in 𝓝 q, launch L z = s z ∧ land L z = f (s z) ∧ 0 < lu L z := by
    filter_upwards [hs.eventually (by simp), hc, h₁.eventually_nhds, h₂.eventually_nhds]
      with z hz h₀ ha hb
    exact launch_aux (hz.differentiableAt (by simp)) h₀ ha hb
  have hl : launch L =ᶠ[𝓝 q] s := he.mono fun _ hz => hz.1
  refine ⟨⟨?_, hs.congr_of_eventuallyEq hl, hl.self_of_nhds.symm ▸ hf,
    he.self_of_nhds.2.2, ?_⟩, hl⟩
  · exact (hf.comp q hs).fst.fst.congr_of_eventuallyEq (h₂.mono fun _ hz => congrArg Prod.fst hz.symm)
  · exact he.mono fun z hz => by rw [hz.1, hz.2.1]

lemma Twist.exists_leg (h : Twist f d)
    (hf : ContDiffAt ℝ 1 f d)
    (hc : ∀ᶠ z in 𝓝 d, ContactAt f z) :
    ∃ L, LegAt f L (joint f d) ∧ launch L (joint f d) = d := by
  obtain ⟨_, s, hs, _, hl, _, hr⟩ :=
    ((cd_joint hf).tendsCAt (l := pure ())).exists_inverse le_rfl
      ((twist_iff (hf.differentiableAt (by simp))).mp h)
  have ht := hs.contDiffAt.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  let L := fun z => (f (s z)).1.1
  have H := legAt_of_section (L := L) hs.contDiffAt (by rw [hl.self_of_nhds]; exact hf)
    (ht.eventually hc) (hr.mono fun _ hz => Prod.ext_iff.mp hz |>.1)
    (hr.mono fun _ hz => Prod.ext rfl (Prod.ext_iff.mp hz |>.2))
  exact ⟨L, H.1, H.2.self_of_nhds.trans hl.self_of_nhds⟩

end construction

end Hb

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
