module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
public import Mathlib.MeasureTheory.Group.Convolution

/-!
## Tensor convolution in tight lattices

A local lemma: if T is a monotone tensor product compatible with shifts
and a metric factorization, displacement in a product is convolution.
This concerns one product of two spaces, not a whole system of them.

To prove `IsTensorFactor.convolution`, take independent random variables f
and g with laws `disp a x` and `disp b y`. The proof bounds
`area (T x b) (T a y)` by the second moment of (f − g)⁺. Swapping the
factors bounds the reverse area by the second moment of (g − f)⁺. These
two bounds sum to the squared distance, as do the two areas, so equality
holds in both. Applying this identity at every shift determines the
displacement law by `disp_eq_of_area`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w : X} {r s t : ℝ}


lemma area_rectT (hx : x ≤ z) (hy : y ≤ w) :
    area x y + area z w ≤ area x w + area z y := by
  unfold area
  rw [← mul_add, ← mul_add, ← integral_add (integrableOn_gap ..) (integrableOn_gap ..),
    ← integral_add (integrableOn_gap ..) (integrableOn_gap ..)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrableOn_gap ..).add (integrableOn_gap ..))
    ((integrableOn_gap ..).add (integrableOn_gap ..))
    fun t => gap_rect hx (monotone_shift t hy)) (by norm_num)

lemma area_mono (hx : x ≤ z) (hy : w ≤ y) : area x y ≤ area z w :=
  mul_le_mul_of_nonneg_left
    (integral_mono (integrableOn_gap ..) (integrableOn_gap ..)
      fun t => gap_mono hx (monotone_shift t hy)) (by norm_num)

private lemma pos_sq_lower (a b : ℝ) : 2*(b-a)*a⁺ ≤ b⁺ ^ 2 - a⁺ ^ 2 := by
  rcases le_total a 0 with h|h
  · simp [posPart_eq_zero.mpr h]
  rw [posPart_of_nonneg h]
  nlinarith [show b ≤ b⁺ from le_max_left ..,sq_nonneg (b⁺ - a)]

lemma disp_eq_of_area (hn : Near x y) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : MemLp f 2 μ)
    (h : ∀ t, area y (shift t x) = ∫ a, (f a-t)⁺ ^ 2 ∂μ) :
    disp x y = μ.map f := by
  refine disp_eq_map (hf.integrable (by norm_num)) (fun s => ?_)
  let c := ∫ a, (f a-s)⁺ ∂μ
  have hi (t : ℝ) : MemLp (fun a => (f a-t)⁺) 2 μ := (hf.sub (memLp_const t)).pos_part
  have hs (t : ℝ) : 2*(s-t)*c ≤ area y (shift t x) - area y (shift s x) := by
    unfold c
    rw [h,h, ← integral_const_mul, ← integral_sub (hi _).integrable_sq (hi _).integrable_sq]
    refine integral_mono (((hi _).integrable (by norm_num)).const_mul _)
      ((hi _).integrable_sq.sub (hi _).integrable_sq) fun a => ?_
    dsimp only [Pi.sub_apply]
    rw [show s-t = (f a-t)-(f a-s) by ring]
    exact pos_sq_lower ..
  have hd : HasDerivAt (fun t => area y (shift t x)) (-2*gap y (shift s x)) s := by
    simp only [(hn.symm.shift_right _).symm.area_sup]
    exact deriv_dist_sq_sup ..
  have hm : IsLocalMin (fun t => area y (shift t x) + t*(2*c)) s :=
    Eventually.of_forall fun t => by
      change area y (shift s x) + s*(2*c) ≤ _
      linarith only [hs t]
  change c = _
  linarith only [hm.hasDerivAt_eq_zero (hd.add ((hasDerivAt_id' s).mul_const (2*c)))]

lemma area_of_ge [Tight X] (h : y ≤ x) : area x y = dist x y ^ 2 := by
  rw [(near x y).area_inf, inf_eq_right.mpr h]

lemma tendsto_area_left [Tight X] (x y : X) :
    Tendsto (fun t => area (shift t x) y) atBot (𝓝 0) := by
  simp only [(near y _).area_sup]
  simpa [Function.comp_def] using (tendsto_const_nhds (x := y) |>.dist
    ((near x y).tendsto_sup.comp tendsto_neg_atBot_atTop)).pow 2

private def cut (a x : X) (t : ℝ) := x ⊓ shift t a

private lemma mean_cut (a x : X) (t : ℝ) :
    (∫ v, min v t ∂disp a x) = vol (cut a x t) - vol a := by
  rw [← disp_mean, cut, disp_inf_shift, integral_map (by fun_prop) (by fun_prop)]

variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
variable {Z : Type*} [Lattice Z] [Shifted Z] [MetricSpace Z] [Loose Z]

/-- Hypotheses on a tensor product for displacement convolution. -/
structure IsTensorFactor (T : X → Y → Z) : Prop where
  massX : mass X = 1
  massY : mass Y = 1
  mono {x x' y y'} : x ≤ x' → y ≤ y' → T x y ≤ T x' y'
  shiftL t x y : T (shift t x) y = shift t (T x y)
  shiftR t x y : T x (shift t y) = shift t (T x y)
  dist_sq x y x' y' : dist (T x y) (T x' y') ^ 2 =
    dist x x' ^ 2 + dist y y' ^ 2 + 2*(vol x - vol x')*(vol y - vol y')

namespace IsTensorFactor

variable {T : X → Y → Z}

section
omit [Loose X] [Loose Y] [Loose Z]

lemma swap (h : IsTensorFactor T) : IsTensorFactor (fun y x => T x y) :=
  ⟨h.massY,h.massX,fun k l => h.mono l k, fun _ _ _ => h.shiftR .., fun _ _ _ => h.shiftL ..,
    fun _ _ _ _ => by rw [h.dist_sq]; ring⟩

lemma isometryL (h : IsTensorFactor T) (b : Y) : Isometry (fun x => T x b) :=
  Isometry.of_dist_eq fun _ _ => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [h.dist_sq])

end

omit [Loose Y] in
private lemma incr [Tight Z] (h : IsTensorFactor T)
    (a x : X) (b y : Y) (hst : s ≤ t) :
    area (T (cut a x t) b) (T a y) - area (T (cut a x s) b) (T a y) ≤
    2*(vol (cut a x t)-vol (cut a x s)) * gap (shift s b) y +
      (t-s)*(vol (cut a x t)-vol (cut a x s)) := by
  have mc : cut a x s ≤ cut a x t :=
    inf_le_inf le_rfl (monotone_shift_left a hst)
  have d : dist (cut a x t) (cut a x s) ^ 2 ≤
      (t-s)*(vol (cut a x t)-vol (cut a x s)) := by
    rw [dist_comm]
    refine dist_sq_le_vol mc ?_
    simp only [cut,shift_inf,shift_shift,sub_add_cancel]
    exact inf_le_inf (le_shift_self (sub_nonneg.mpr hst) x) le_rfl
  let u := b ⊓ shift (-s) y
  have v : vol b - vol u = gap (shift s b) y := by rw [gap_shift_left,gap_inf]
  have l : T (cut a x s) u ≤ T a y := calc
    _ ≤ T (shift s a) (shift (-s) y) := h.mono inf_le_right inf_le_right
    _ = _ := by simp [h.shiftL,h.shiftR]
  have k : T (cut a x s) u ≤ T (cut a x s) b := h.mono le_rfl inf_le_left
  have m := h.mono mc (le_refl b)
  have e := area_rectT m l
  rw [area_of_ge k, area_of_ge (k.trans m), h.dist_sq,h.dist_sq,v,dist_self] at e
  linarith only [e,d]

private abbrev P (a x : X) (b y : Y) := (disp a x).prod (disp b y)
private def M (a x : X) (b y : Y) (t : ℝ) :=
  ∫ z, (min z.1 t - z.2)⁺ ^ 2 ∂P a x b y
private def N (a x : X) (b y : Y) :=
  ∫ z, (z.1 - z.2)⁺ ^ 2 ∂P a x b y

private lemma minLp (a x : X) (t : ℝ) : MemLp (fun v => min v t) 2 (disp a x) :=
  (disp_memLp ..).inf (memLp_const t)

private lemma intM (a x : X) (b y : Y) (t : ℝ) :
    Integrable (fun z => (min z.1 t - z.2)⁺ ^ 2) (P a x b y) :=
  (((minLp a x t).comp_fst _).sub ((disp_memLp ..).comp_snd _)).pos_part.integrable_sq

private lemma diffLp (a x : X) (b y : Y) :
    MemLp (fun z => z.1-z.2) 2 (P a x b y) :=
  ((disp_memLp ..).comp_fst _).sub ((disp_memLp ..).comp_snd _)

private lemma leN (a x : X) (b y : Y) (t : ℝ) : M a x b y t ≤ N a x b y :=
  integral_mono (intM ..) (diffLp ..).pos_part.integrable_sq fun _ =>
    pow_le_pow_left₀ (posPart_nonneg _) (max_le_max (sub_le_sub_right (min_le_left ..) _) le_rfl) _

private lemma incrM (a x : X) (b y : Y) (hst : s ≤ t) :
    2*(vol (cut a x t)-vol (cut a x s)) * gap (shift s b) y ≤
    M a x b y t - M a x b y s := by
  have k : (∫ v, min v t-min v s ∂disp a x) = vol (cut a x t)-vol (cut a x s) := by
    rw [integral_sub ((minLp ..).integrable (by norm_num))
      ((minLp ..).integrable (by norm_num)), mean_cut, mean_cut]; ring
  have hi : Integrable (fun z => (min z.1 t-min z.1 s)*(s-z.2)⁺) (P a x b y) :=
    (((minLp ..).sub (minLp ..)).comp_fst _).integrable_mul
      (((memLp_const s).sub (disp_memLp ..)).pos_part.comp_snd _)
  rw [← k, ← disp_put, mul_assoc, ← integral_prod_mul, ← integral_const_mul,
    M, M, ← integral_sub (intM ..) (intM ..)]
  refine integral_mono (hi.const_mul _) ((intM ..).sub (intM ..)) fun z => ?_
  dsimp
  rcases le_total z.1 s with h|h
  · simp [h,h.trans hst]
  rw [min_eq_right h]
  convert! pos_sq_lower (s-z.2) (min z.1 t-z.2) using 1
  ring

variable [Tight Z]

private lemma area_le [Tight X] (h : IsTensorFactor T)
    (a x : X) (b y : Y) : area (T x b) (T a y) ≤ N a x b y := by
  let D (s : ℝ) := area (T (cut a x s) b) (T a y)
  have hl : Tendsto D atTop (𝓝 (area (T x b) (T a y))) := by
    simp only [D, (near _ _).area_inf]
    have k := ((h.isometryL b).continuous.tendsto x).comp (near a x).tendsto_inf
    exact (k.dist (k.inf_nhds tendsto_const_nhds)).pow 2
  refine le_of_tendsto' hl fun t => ?_
  rw [← sub_nonpos]
  refine ge_of_tendsto (tendsto_area_left (T a b) (T a y)) ?_
  filter_upwards [eventually_le_atBot t] with s hst
  have hd : D t - D s ≤ M a x b y t - M a x b y s :=
    P2.incr_le_incr D (M a x b y) (fun s => vol (cut a x s)) hst fun _ _ _ l _ =>
      (h.incr a x b y l.le).trans (add_le_add (incrM _ _ _ _ l.le) le_rfl)
  rw [← h.shiftL]
  refine le_trans (b := D s) ?_ (area_mono (h.mono inf_le_right le_rfl) le_rfl)
  have ms : 0 ≤ M a x b y s := integral_nonneg fun _ => sq_nonneg _
  linarith only [hd,ms,leN a x b y t]

variable [Tight X] [Tight Y]

private lemma area_eq (h : IsTensorFactor T)
    (a x : X) (b y : Y) : area (T x b) (T a y) = N a x b y := by
  suffices he : N b y a x + N a x b y = dist (T x b) (T a y) ^ 2 by
    have l := h.swap.area_le b y a x
    have e := (near (T x b) (T a y)).area_sum
    exact le_antisymm (h.area_le ..) (by linarith only [he,l,e])
  have fst : MemLp Prod.fst 2 (P a x b y) := (disp_memLp ..).comp_fst _
  have snd : MemLp Prod.snd 2 (P a x b y) := (disp_memLp ..).comp_snd _
  have e : N b y a x = ∫ z, (z.2-z.1)⁺ ^ 2 ∂P a x b y := by
    unfold N P
    rw [← Measure.prod_swap,integral_map (by fun_prop) (by fun_prop)]
    rfl
  rw [e, N, ← integral_add (μ := P a x b y)
    (f := fun z => (z.2-z.1)⁺ ^ 2) (snd.sub fst).pos_part.integrable_sq
    (g := fun z => (z.1-z.2)⁺ ^ 2) (fst.sub snd).pos_part.integrable_sq]
  calc
    _ = ∫ z, z.1^2+z.2^2-2*(z.1*z.2) ∂P a x b y := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simpa only [negPart_def,neg_sub,posPart_def] using (sq_split (z.1-z.2)).symm.trans
        (show (z.1-z.2)^2 = z.1^2+z.2^2-2*(z.1*z.2) from by ring)
    _ = _ := by
      rw [integral_sub (μ := P a x b y) (f := fun z => z.1^2+z.2^2)
          (g := fun z => 2*(z.1*z.2)) (fst.integrable_sq.add snd.integrable_sq)
          ((fst.integrable_mul snd).const_mul _),
        integral_add fst.integrable_sq snd.integrable_sq,integral_const_mul]
      unfold P
      rw [integral_fun_fst (fun t => t^2), integral_fun_snd (fun t => t^2),
        integral_prod_mul (fun t => t) (fun t => t), disp_mean,disp_mean,
        (near a x).disp_sq,(near b y).disp_sq,disp_real_univ,disp_real_univ,
        h.massX,h.massY,one_smul,one_smul,h.dist_sq,dist_comm a]
      ring

private lemma prod_map (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Measurable f) :
    μ.prod (ν.map f) = (μ.prod ν).map (Prod.map id f) := by
  simpa using Measure.map_prod_map μ ν measurable_id hf

/-- Tensor law is convolution. -/
theorem convolution (h : IsTensorFactor T) (x : X) (y : Y) (a : X) (b : Y) :
    disp (T x y) (T a b) = Measure.conv (disp x a) (disp y b) := by
  rw [disp_swap b y, Measure.conv, prod_map _ _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    show _ ∘ Prod.map id (fun u : ℝ => -u) = (fun z : ℝ × ℝ => z.1-z.2) from by
      ext; simp [sub_eq_add_neg]]
  refine disp_eq_of_area (near _ _) (diffLp ..) fun t => ?_
  rw [← h.shiftR, h.area_eq]
  unfold N P
  rw [disp_shift_right, prod_map _ _ (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  simp [sub_add_eq_sub_sub]

end IsTensorFactor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
