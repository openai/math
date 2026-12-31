module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Einstein density on analytic discs

Using the arc calculus, local derivatives of analytic fields have a
price cost, one width per derivative. Thus the Einstein density and
its linearization cost two widths (on fields with det of exact price
zero, entries bounded). The same calculation controls differences.

The main API is `EE.MatchDisc`, bundles a pair of disc-holomorphic
fields with estimates, and includes the single-field estimates as a
special case.

Also results on preservation of arc dependence, differentiation with
respect to the arc parameter, and preservation of holomorphy on wide
sets. Real zoom field throughout.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

open ZoomCalc Cal

/-- Price estimates on a pair and their difference (which gains `w`). -/
structure MatchPrice {A : Type} [Prices A] [Sub A] (w p : ℝ) (a b : A) : Prop where
  left : Price p a
  right : Price p b
  diff : Price (p+w) (a-b)

variable {w p q v k : ℝ} {ι A : Type} [Prices A]

namespace MatchPrice

section
variable [AddCommGroup A] {a a' b b' : A}

theorem mono (h : MatchPrice w p a a') (hqp : q ≤ p) : MatchPrice w q a a' :=
  ⟨h.left.mono hqp, h.right.mono hqp, h.diff.mono (by gcongr)⟩

variable [PriceGroup A]

theorem refl (h : Price p a) : MatchPrice w p a a :=
  ⟨h, h, by rw [sub_self]; exact .zero⟩

theorem add (ha : MatchPrice w p a a') (hb : MatchPrice w p b b') :
    MatchPrice w p (a+b) (a'+b') :=
  ⟨ha.left.add hb.left, ha.right.add hb.right,
    by rw [add_sub_add_comm]; exact ha.diff.add hb.diff⟩

theorem neg (ha : MatchPrice w p a a') : MatchPrice w p (-a) (-a') :=
  ⟨ha.left.neg, ha.right.neg, by rw [neg_sub_neg]; exact ha.diff.sub_symm⟩

variable [Zoom] [Module K A] [PriceSMul K A]

theorem smul {x x' : K} (hx : MatchPrice w p x x') (ha : MatchPrice w q a a') :
    MatchPrice w (p+q) (x • a) (x' • a') := by
  refine ⟨hx.left.smul ha.left, hx.right.smul ha.right, Price.sub_trans (b := x • a') ?_ ?_⟩
  · rw [← smul_sub, add_assoc]
    exact hx.left.smul ha.diff
  · rw [← sub_smul, add_right_comm]
    exact hx.diff.smul ha.right

theorem of_smul {x : K} (h : MatchPrice w p (x • a) (x • a')) (hl : Low q x) :
    MatchPrice w (-q+p) a a' := by
  simpa only [inv_smul_smul₀ hl.ne_zero] using
    smul (refl hl.inv) h

end

section
variable [Sub A]

theorem pi {a a' : ι → A} (h : ∀ i, MatchPrice w p (a i) (a' i)) : MatchPrice w p a a' :=
  ⟨fun i => (h i).left, fun i => (h i).right, fun i => (h i).diff⟩

theorem apply {a a' : ι → A} (h : MatchPrice w p a a') (i : ι) :
    MatchPrice w p (a i) (a' i) :=
  ⟨h.left i, h.right i, h.diff i⟩

variable {a a' : Matrix ι ι A}

theorem mat (h : ∀ i j, MatchPrice w p (a i j) (a' i j)) : MatchPrice w p a a' :=
  ⟨fun i j => (h i j).left, fun i j => (h i j).right, fun i j => (h i j).diff⟩

theorem entry (h : MatchPrice w p a a') (i j : ι) : MatchPrice w p (a i j) (a' i j) :=
  ⟨h.left i j, h.right i j, h.diff i j⟩

end

variable [Zoom] {x y x' y' : K}

theorem mul (hx : MatchPrice w p x x') (hy : MatchPrice w q y y') :
    MatchPrice w (p+q) (x*y) (x'*y') :=
  hx.smul hy

theorem inv (h : MatchPrice w p x x') (l : Low p x) (l' : Low p x') :
    MatchPrice w (-p) x⁻¹ x'⁻¹ := by
  refine ⟨l.inv, l'.inv, ?_⟩
  rw [inv_sub_inv l.ne_zero l'.ne_zero]
  exact (h.diff.sub_symm.div (l.mul l')).mono (by linarith)

theorem sqrt_abs (h : MatchPrice w p x x') (l : Low p x) :
    MatchPrice w (p/2) (K.sqrt |x|) (K.sqrt |x'|) := by
  refine ⟨h.left.abs.sqrt, h.right.abs.sqrt, ?_⟩
  have hL : Low (p/2) (K.sqrt |x| + K.sqrt |x'|) :=
    ((show ExactPrice p x from ⟨h.left,l⟩).abs.sqrt (abs_nonneg _)).low.of_abs_le (by
      rw [abs_of_nonneg (K.sqrt_nonneg _)]
      exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))
  have e : K.sqrt |x| - K.sqrt |x'| = (|x| - |x'|) / (K.sqrt |x| + K.sqrt |x'|) := by
    rw [eq_div_iff hL.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt (abs_nonneg _),
      K.sq_sqrt (abs_nonneg _)]
  rw [e]
  exact ((h.diff.of_abs_le (abs_abs_sub_abs_le_abs_sub x x')).div hL).mono (by linarith)

theorem price_half : Price 0 (half : K) := by
  apply Price.of_mon
  rw [mon_zero, half, map_inv₀, map_ofNat]
  norm_num

/-- Comparing integrally bounded quantities. -/
def rel (w : ℝ) : Rel K K where
  r _ := MatchPrice w 0
  mono h _ := h
  add := add
  neg := neg
  mul h g := (h.mul g).mono (by simp)
  one := refl .one
  zero := refl .zero
  half := refl price_half

variable [Fintype ι] [DecidableEq ι] {g g' : Matrix ι ι K}

theorem det (h : MatchPrice w 0 g g') : MatchPrice w 0 g.det g'.det :=
  (rel w).det (p := 0) h.entry

theorem invM (h : MatchPrice w 0 g g') (l : Low 0 g.det) (l' : Low 0 g'.det) :
    MatchPrice w 0 g⁻¹ g'⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact ((h.det.inv l l').smul (.mat ((rel w).adjugate (p := 0) h.entry))).mono (by simp)

theorem vol (h : MatchPrice w 0 g g') (l : Low 0 g.det) :
    MatchPrice w 0 (rt g.det) (rt g'.det) := by
  simpa only [zero_div] using! h.det.sqrt_abs l

omit [DecidableEq ι]

variable {Λ μ Λ' μ' : K} {u h u' h' : Matrix ι ι K}
variable {dg dh dg' dh' : ι → Matrix ι ι K}
variable {ddg ddh ddg' ddh' : ι → ι → Matrix ι ι K}

variable (hΛ : MatchPrice w (-2*k) Λ Λ') (hμ : MatchPrice w 0 μ μ')
variable (hg : MatchPrice w 0 g g') (hu : MatchPrice w 0 u u')
variable (hdg : MatchPrice w (-k) dg dg') (hddg : MatchPrice w (-2*k) ddg ddg')

private theorem mon_sq (k : ℝ) : ExactPrice (2*k) (mon k ^ 2) := by
  simpa using (ExactPrice.mon k).pow 2

include hΛ hμ hg hu hdg hddg

/-- Rescale derivatives by a monomial of price `k`. -/
theorem density :
    MatchPrice w (-2*k) (EE.density Λ μ g u dg ddg) (EE.density Λ' μ' g' u' dg' ddg') := by
  refine (of_smul (p := 0) ?_ (mon_sq k).low).mono (by linarith)
  have e := density_rescale (one_mul (1 : K)) (mon k) 1 (ι := ι)
  simp only [one_mul, one_smul, one_pow] at e
  rw [← e, ← e]
  have d := ((refl (Price.mon k)).smul hdg).mono (q := 0) (by linarith)
  have dd := ((refl (mon_sq k).price).smul hddg).mono (q := 0) (by linarith)
  refine mat ((rel w).density (p := 0) ?_ hμ hg.entry hu.entry (fun i => (d.apply i).entry)
    (fun i j => ((dd.apply i).apply j).entry))
  exact ((refl (mon_sq k).price).mul hΛ).mono (by linarith)

variable (hh : MatchPrice w v h h') (hdh : MatchPrice w (v-k) dh dh')
variable (hddh : MatchPrice w (v-2*k) ddh ddh')

include hh hdh hddh in
theorem linDensity :
    MatchPrice w (v-2*k) (EE.linDensity Λ μ g u dg ddg h dh ddh)
      (EE.linDensity Λ' μ' g' u' dg' ddg' h' dh' ddh') := by
  refine (of_smul (of_smul (p := 0) ?_ (mon_sq k).low)
    (ExactPrice.mon (-v)).low).mono (by linarith)
  rw [← (linDensity_linear ..).smul, ← (linDensity_linear Λ' ..).smul]
  have e := linDensity_rescale (one_mul (1 : K)) (mon k) 1 (ι := ι)
  simp only [one_mul, one_smul, one_pow] at e
  rw [← e, ← e]
  have c := refl (w := w) (Price.mon k)
  have b := refl (w := w) (Price.mon (-v))
  have sq := refl (w := w) (mon_sq k).price
  have d := (c.smul hdg).mono (q := 0) (by linarith)
  have dd := (sq.smul hddg).mono (q := 0) (by linarith)
  have h0 := (b.smul hh).mono (q := 0) (by linarith)
  have h1 := (c.smul (b.smul hdh)).mono (q := 0) (by linarith)
  have h2 := (sq.smul (b.smul hddh)).mono (q := 0) (by linarith)
  refine mat ((rel w).linDensity (p := 0) ?_ hμ hg.entry hu.entry (fun i => (d.apply i).entry)
    (fun i j => ((dd.apply i).apply j).entry)
    h0.entry (fun i => (h1.apply i).entry) (fun i j => ((h2.apply i).apply j).entry))
  exact (sq.mul hΛ).mono (by linarith)

omit hΛ hμ hg hu hdg hddg

theorem sum {a a' : ι → K} (h : ∀ i, MatchPrice w p (a i) (a' i)) :
    MatchPrice w p (∑ i, a i) (∑ i, a' i) :=
  ⟨.sum fun i _ => (h i).left, .sum fun i _ => (h i).right,
    by rw [← Finset.sum_sub_distrib]; exact .sum fun i _ => (h i).diff⟩

include hu hdg in
theorem christ : MatchPrice w (-k) (EE.christ u dg) (EE.christ u' dg') := by
  refine pi fun i => pi fun j => pi fun s =>
    ((refl price_half).mul (sum (p := -k) fun a => ?_)).mono (by simp)
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ((hu.entry i a).mul (((hdg.apply j).entry s a |>.add ((hdg.apply s).entry j a)).add
    ((hdg.apply a).entry j s).neg)).mono (by simp)

include hh hdh in
theorem divDen {Γ Γ' : ι → ι → ι → K} (hΓ : MatchPrice w (-k) Γ Γ') :
    MatchPrice w (v-k) (EE.divDen Γ h dh) (EE.divDen Γ' h' dh') :=
  pi fun i => add (sum fun a => (hdh.apply a).entry a i)
    (sum fun a => sum fun b =>
      ((((hΓ.apply i).apply a).apply b).mul (hh.entry a b)).mono (by linarith))

end MatchPrice

/-! ## Fields on a disc -/

variable [Zoom]

/-- Pair of holomorphic fields on `disc k x` matching with gain `w`. -/
structure MatchDisc [Arcs A] [Sub A] (k : ℝ) (x : ι → K) (w p : ℝ)
    (f f' : (ι → K) → A) : Prop where
  left : Hol f (disc k x)
  right : Hol f' (disc k x)
  bound : ∀ y ∈ disc k x, MatchPrice w p (f y) (f' y)

namespace MatchDisc

variable {x : ι → K} {f f' : (ι → K) → A}

theorem refl [Arcs A] [AddCommGroup A] [PriceGroup A] (hf : Hol f (disc k x))
    (hp : ∀ y ∈ disc k x, Price p (f y)) : MatchDisc k x w p f f :=
  ⟨hf, hf, fun _ hy => .refl (hp _ hy)⟩

theorem mono [Arcs A] [AddCommGroup A] (h : MatchDisc k x w p f f') (le : q ≤ p) :
    MatchDisc k x w q f f' :=
  ⟨h.left, h.right, fun _ hy => (h.bound _ hy).mono le⟩

theorem here [Arcs A] [Sub A] (h : MatchDisc k x w p f f') :
    MatchPrice w p (f x) (f' x) :=
  h.bound x mem_disc_self

variable {g g' h h' : (ι → K) → Matrix ι ι K}

theorem entry (hg : MatchDisc k x w p g g') (i j : ι) :
    MatchDisc k x w p (fun y => g y i j) (fun y => g' y i j) :=
  ⟨fun _ ha ha' => hg.left ha ha' i j, fun _ ha ha' => hg.right ha ha' i j,
    fun _ hy => (hg.bound _ hy).entry i j⟩

theorem pi {σ : Type} [Arcs A] [Sub A] {f f' : (ι → K) → σ → A}
    (hf : ∀ i, MatchDisc k x w p (fun y => f y i) (fun y => f' y i)) :
    MatchDisc k x w p f f' :=
  ⟨fun _ ha ha' i => (hf i).left ha ha', fun _ ha ha' i => (hf i).right ha ha',
    fun _ hy => .pi fun i => (hf i).bound _ hy⟩

theorem mat (hg : ∀ i j, MatchDisc k x w p (fun y => g y i j) (fun y => g' y i j)) :
    MatchDisc k x w p g g' :=
  ⟨fun _ ha ha' i j => (hg i j).left ha ha', fun _ ha ha' i j => (hg i j).right ha ha',
    fun _ hy => .mat fun i j => (hg i j).bound _ hy⟩

variable [Fintype ι] [DecidableEq ι] [ArcTheory]

/-- Pay one width. -/
theorem D [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    (hf : MatchDisc k x w p f f') (i : ι) :
    MatchDisc k x w (p-k) (Cal.D i f) (Cal.D i f') := by
  let e : ι → K := Pi.single i 1
  have pe : Price 0 e := by
    intro j
    simp only [e, Pi.single_apply]
    split
    · exact .one
    · exact .zero
  refine ⟨hf.left.hol_difZ_const (.disc ..) e, hf.right.hol_difZ_const (.disc ..) e,
    fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact (hf.left.price_difZ_disc (fun _ h => (hf.bound _ h).left) hy pe).mono (by simp)
  · exact (hf.right.price_difZ_disc (fun _ h => (hf.bound _ h).right) hy pe).mono (by simp)
  · change Price _ (difZ f y e - difZ f' y e)
    rw [← (hf.left.at_disc hy).difZ_sub (hf.right.at_disc hy)]
    exact ((hf.left.sub hf.right).price_difZ_disc (fun _ h => (hf.bound _ h).diff) hy pe).mono
      (by linarith)

theorem dm (hg : MatchDisc k x w p g g') :
    MatchDisc k x w (p-k) (Spot.dm g) (Spot.dm g') :=
  pi fun i => mat fun j l => (hg.entry j l).D i

theorem ddm (hg : MatchDisc k x w p g g') :
    MatchDisc k x w (p-2*k) (Spot.ddm g) (Spot.ddm g') :=
  pi fun i => pi fun j => mat fun a b => ((hg.entry a b).D j |>.D i).mono (by linarith)

variable (hg : MatchDisc k x w 0 g g') {y : ι → K} (hy : y ∈ disc k x)
variable (l : Low 0 (g y).det) (l' : Low 0 (g' y).det)
variable {Λ Λ' : K} (hΛ : MatchPrice w (-2*k) Λ Λ')

include hg hy l l'

theorem christ_at :
    MatchPrice w (-k) (Spot.christ g y) (Spot.christ g' y) :=
  MatchPrice.christ ((hg.bound _ hy).invM l l') ((hg.dm.bound _ hy).mono (by simp))

include hΛ in
theorem density_at :
    MatchPrice w (-2*k) (Spot.density Λ (Spot.vol g) g y)
      (Spot.density Λ' (Spot.vol g') g' y) :=
  let H := hg.bound y hy
  MatchPrice.density hΛ (H.vol l) H (H.invM l l') ((hg.dm.bound _ hy).mono (by simp))
    ((hg.ddm.bound _ hy).mono (by linarith))

include hΛ in
theorem linDensity_at (hh : MatchDisc k x w v h h') :
    MatchPrice w (v-2*k) (Spot.linDensity Λ (Spot.vol g) g h y)
      (Spot.linDensity Λ' (Spot.vol g') g' h' y) :=
  let H := hg.bound y hy
  MatchPrice.linDensity hΛ (H.vol l) H (H.invM l l') ((hg.dm.bound _ hy).mono (by simp))
    ((hg.ddm.bound _ hy).mono (by linarith)) (hh.bound _ hy) (hh.dm.bound _ hy)
    (hh.ddm.bound _ hy)

theorem divDen_at (hh : MatchDisc k x w v h h') :
    MatchPrice w (v-k) (Spot.divDen g h y) (Spot.divDen g' h' y) :=
  MatchPrice.divDen (hh.bound _ hy) (hh.dm.bound _ hy) (hg.christ_at hy l l')

end MatchDisc

/-! ## Arc parameter dependence -/

namespace Spot

def arcRel : Rel K (K → K) where
  r _ _ := Arc
  mono h _ := h
  zero := .const _
  one := .const _
  neg := Arc.neg
  add := Arc.add
  mul := Arc.mul
  half := Arc.const _

section

variable [Fintype ι] [DecidableEq ι] {m : K → Matrix ι ι K}

theorem arc_det (h : Arc m) : Arc (fun t => (m t).det) :=
  arcRel.det_pi (p := 0) (g := 0) (g' := m) h

theorem arc_adjugate (h : Arc m) : Arc (fun t => (m t).adjugate) :=
  arcRel.adjugate_pi (p := 0) (g := 0) (g' := m) h

theorem arc_inv [ArcTheory] (h : Arc m) (l : ∀ t ∈ delta, ExactPrice p (m t).det) :
    Arc (fun t => (m t)⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((arc_det h).inv (fun _ ht => (l _ ht).price) (l _ zero_mem_delta).low).smul
    (arc_adjugate h)

variable [ElemTheory]

theorem arc_rt {f : K → K} (h : Arc f) (l : ∀ t ∈ delta, ExactPrice p (f t)) :
    Arc (fun t => rt (f t)) := by
  have aux (x : K) : rt x = x.sqrt + (-x).sqrt := by
    change K.sqrt |x| = _
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, K.sqrt_nonpos (neg_nonpos.mpr hx), add_zero]
    · rw [abs_of_nonpos hx, K.sqrt_nonpos hx, zero_add]
  simp only [aux]
  have l0 := l _ zero_mem_delta
  exact .add (h.sqrt l0.low fun _ ht => (l _ ht).price.sub l0.price)
    (h.neg.sqrt l0.neg.low fun _ ht => (l _ ht).neg.price.sub l0.neg.price)

end

variable [Fintype ι] [DecidableEq ι]

/-- The metric's two-jets along a family of test points are arcs. -/
structure ArcJet (g : K → (ι → K) → Matrix ι ι K) (x : K → ι → K) : Prop where
  val : Arc (fun t => g t (x t))
  dm : Arc (fun t => dm (g t) (x t))
  ddm : Arc (fun t => ddm (g t) (x t))

section

variable {g h : K → (ι → K) → Matrix ι ι K} {x : K → ι → K} {Λ : K → K}
variable (hg : ArcJet g x) (l : ∀ t ∈ delta, ExactPrice p (g t (x t)).det)
include hg l

theorem ArcJet.vol [ElemTheory] : Arc (fun t => Spot.vol (g t) (x t)) :=
  arc_rt (arc_det hg.val) l

variable [ArcTheory]

theorem ArcJet.christ : Arc (fun t => Spot.christ (g t) (x t)) :=
  arcRel.christ_pi (p := 0) (u := 0) (dg := 0) (u' := fun t => (g t (x t))⁻¹)
    (dg' := fun t => Spot.dm (g t) (x t)) (arc_inv hg.val l) hg.dm

theorem ArcJet.divDen (hh : ArcJet h x) :
    Arc (fun t => Spot.divDen (g t) (h t) (x t)) :=
  arcRel.divDen_pi (p := 0) (Γ := 0) (h := 0) (dh := 0)
    (Γ' := fun t => Spot.christ (g t) (x t)) (h' := fun t => h t (x t))
    (dh' := fun t => Spot.dm (h t) (x t)) (hg.christ l) hh.val hh.dm

variable [ElemTheory]

theorem ArcJet.density (hΛ : Arc Λ) :
    Arc (fun t => Spot.density (Λ t) (Spot.vol (g t)) (g t) (x t)) :=
  arcRel.density_pi (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (Λ' := Λ) (μ' := fun t => Spot.vol (g t) (x t))
    (g' := fun t => g t (x t)) (u' := fun t => (g t (x t))⁻¹)
    (dg' := fun t => Spot.dm (g t) (x t)) (ddg' := fun t => Spot.ddm (g t) (x t))
    hΛ (hg.vol l) hg.val (arc_inv hg.val l) hg.dm hg.ddm

theorem ArcJet.linDensity (hΛ : Arc Λ) (hh : ArcJet h x) :
    Arc (fun t => Spot.linDensity (Λ t) (Spot.vol (g t)) (g t) (h t) (x t)) :=
  arcRel.linDensity_pi (p := 0) (Λ := 0) (μ := 0) (g := 0) (u := 0) (dg := 0) (ddg := 0)
    (Λ' := Λ) (μ' := fun t => Spot.vol (g t) (x t))
    (g' := fun t => g t (x t)) (u' := fun t => (g t (x t))⁻¹)
    (dg' := fun t => Spot.dm (g t) (x t)) (ddg' := fun t => Spot.ddm (g t) (x t))
    (h := 0) (dh := 0) (ddh := 0) (h' := fun t => h t (x t))
    (dh' := fun t => Spot.dm (h t) (x t)) (ddh' := fun t => Spot.ddm (h t) (x t))
    hΛ (hg.vol l) hg.val (arc_inv hg.val l) hg.dm hg.ddm hh.val hh.dm hh.ddm

end

/-- An arc family of holomorphic functions. -/
structure ArcFamily {B : Type} [Arcs B] (g : K → (ι → K) → B) (U : Set (ι → K)) : Prop where
  space : ∀ t ∈ delta, Hol (g t) U
  parameter : ∀ x ∈ U, Arc (fun t => g t x)

variable {U : Set (ι → K)} {g h : K → (ι → K) → Matrix ι ι K}

namespace ArcFamily

section
omit [Fintype ι] [DecidableEq ι]

variable {B : Type} [Arcs B]

theorem pi {σ : Type} {f : K → (ι → K) → σ → B}
    (hf : ∀ i, ArcFamily (fun t x => f t x i) U) : ArcFamily f U :=
  ⟨fun t ht _ ha h => fun i => (hf i).space t ht ha h,
    fun x hx i => (hf i).parameter x hx⟩

theorem mat (hg : ∀ i j, ArcFamily (fun t x => g t x i j) U) : ArcFamily g U :=
  ⟨fun t ht _ ha h => fun i j => (hg i j).space t ht ha h,
    fun x hx i j => (hg i j).parameter x hx⟩

theorem entry (hg : ArcFamily g U) (i j : ι) :
    ArcFamily (fun t x => g t x i j) U :=
  ⟨fun t ht _ ha h => hg.space t ht ha h i j, fun x hx => hg.parameter x hx i j⟩

theorem mono {f : K → (ι → K) → B} {V : Set (ι → K)} (hf : ArcFamily f U)
    (h : V ⊆ U) : ArcFamily f V :=
  ⟨fun t ht => (hf.space t ht).mono h, fun x hx => hf.parameter x (h hx)⟩

theorem const {f : (ι → K) → B} (hf : Hol f U) : ArcFamily (fun _ => f) U :=
  ⟨fun _ _ => hf, fun _ _ => .const _⟩

end

open Filter

variable [ArcTheory] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
  {f : K → (ι → K) → A}

omit [Fintype ι] [DecidableEq ι] in
theorem joint (hf : ArcFamily f U) : Hol (Function.uncurry f) (delta ×ˢ U) :=
  hol_prod hf.space fun x hx => (hf.parameter x hx).hol

omit [Fintype ι] [DecidableEq ι] in
theorem along (hf : ArcFamily f U) {x : K → ι → K} (hx : Arc x)
    (h : Set.MapsTo x delta U) : Arc (fun t => f t (x t)) :=
  hf.joint (.pair .id hx) (fun _ ht => ⟨ht,h ht⟩)

theorem D (hf : ArcFamily f U) (hw : WideZ U) (i : ι) :
    ArcFamily (fun t => Cal.D i (f t)) U := by
  let e : ι → K := Pi.single i 1
  refine ⟨fun t ht => (hf.space t ht).hol_difZ_const hw e, fun x hx => ?_⟩
  refine arc_of_hasDifZ (fun t ht => ((hf.space t ht).atZ (hw.near hx)).hasDifZ e) ?_
  have hx' : ∀ᶠ y in nhdsZ x, y ∈ U := mem_nhdsZ.mpr (hw.near hx)
  filter_upwards [(limZ_line x e).tendsto.eventually hx'] with _ hs
  exact hf.parameter _ hs

theorem dm (hg : ArcFamily g U) (hw : WideZ U) : ArcFamily (fun t => Spot.dm (g t)) U :=
  pi fun i => mat fun a b => (hg.entry a b).D hw i

theorem ddm (hg : ArcFamily g U) (hw : WideZ U) : ArcFamily (fun t => Spot.ddm (g t)) U :=
  pi fun i => pi fun j => mat fun a b => ((hg.entry a b).D hw j).D hw i

theorem jet (hg : ArcFamily g U) (hw : WideZ U) {x : K → ι → K}
    (hx : Arc x) (h : Set.MapsTo x delta U) : ArcJet g x :=
  ⟨hg.along hx h, (hg.dm hw).along hx h, (hg.ddm hw).along hx h⟩

theorem at_point (hg : ArcFamily g U) {x : ι → K} (hx : NearZ x U) :
    ArcJet g (fun _ => x) :=
  let ⟨_,hw⟩ := hx
  (hg.mono hw).jet (.disc ..) (.const _) (fun _ _ => mem_disc_self)

end ArcFamily

/-! ## Holomorphy -/

section

variable [ArcTheory] {g h : (ι → K) → Matrix ι ι K}
variable (hg : Hol g U) (hw : WideZ U) (l : ∀ x ∈ U, ExactPrice p (g x).det)
include hg hw

theorem hol_dm : Hol (dm g) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).dm

theorem hol_ddm : Hol (ddm g) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).ddm

include l

theorem hol_christ : Hol (christ g) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).christ (fun _ ht => l _ (h ht))

theorem hol_divDen (hh : Hol h U) : Hol (divDen g h) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).divDen (fun _ ht => l _ (h ht))
    ((ArcFamily.const hh).jet hw hx h)

variable [ElemTheory]

omit hw [ArcTheory] in
theorem hol_vol : Hol (vol g) U :=
  fun _ hx h => arc_rt (arc_det (hg hx h)) (fun _ ht => l _ (h ht))

theorem hol_density (Λ : K) : Hol (density Λ (vol g) g) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).density (fun _ ht => l _ (h ht)) (.const _)

theorem hol_linDensity (Λ : K) (hh : Hol h U) : Hol (linDensity Λ (vol g) g h) U :=
  fun _ hx h => ((ArcFamily.const hg).jet hw hx h).linDensity (fun _ ht => l _ (h ht))
    (.const _) ((ArcFamily.const hh).jet hw hx h)

end

/-! ## Differentiating in the parameter -/

variable {t : K} {x : ι → K}

theorem ArcFamily.niceJoint [ArcTheory] (hg : ArcFamily g U)
    (ht : t ∈ delta) (hx : NearZ x U) :
    niceJointM g t x :=
  niceJointM_zoom.mpr (hg.joint.atZ ((WideZ.delta.near ht).prod hx))

variable [ZoomTheory]

theorem difZ_density' {Λ : K → K} (hΛ : HolAt Λ t) (hg : niceJointM g t x)
    (hm : IsMetric (g t x)) :
    difZ (fun s => density (Λ s) (vol (g s)) (g s) x) t 1 =
      linDensity (Λ t) (vol (g t)) (g t) (fun y => difZ (fun s => g s y) t 1) x
        + (2 * vol (g t) x * difZ Λ t 1) • (g t x)⁻¹ := by
  have hn := hm.isUnit_det.ne_zero
  have hv := niceJoint_vol hg hn
  have hΛ := niceAt_zoom.mpr hΛ
  rw [← dotM_zoom (niceJoint_density hΛ hg hn hv).time,
    dot_density' hΛ hg hn hv.time (dot_vol hg hm), dot_zoom]
  refine congrArg (· + _) ((linDensity_linear ..).congr hg.diffTime.space ?_)
  filter_upwards [hoodJoint_space.eventually hg.eventually] with y hy
  exact dotM_zoom hy.time

theorem difZ_density (hg : niceJointM g t x) (hm : IsMetric (g t x)) (Λ : K) :
    difZ (fun s => density Λ (vol (g s)) (g s) x) t 1 =
      linDensity Λ (vol (g t)) (g t) (fun y => difZ (fun s => g s y) t 1) x := by
  rw [difZ_density' (.const Λ) hg hm, difZ_const, mul_zero, zero_smul, add_zero]

end Spot

/-! ## Matching on the whole disc

If the determinant is a price-unit at the centre, then by the Schwarz
estimate it is a price-unit throughout.
-/

namespace MatchDisc

variable [Fintype ι] [DecidableEq ι] [ArcTheory]
variable {x : ι → K} {g g' h h' : (ι → K) → Matrix ι ι K}

private theorem exact_on_disc (hg : Hol g (disc k x))
    (hp : ∀ y ∈ disc k x, Price 0 (g y)) (l : Low 0 (g x).det) :
    ∀ y ∈ disc k x, ExactPrice 0 (g y).det := by
  have ha : Hol (fun y => (g y).det) (disc k x) := fun _ h hx => Spot.arc_det (hg h hx)
  have hb : ∀ y ∈ disc k x, Price 0 (g y).det :=
    fun y hy => (MatchPrice.det (w := 0) (.refl (hp y hy))).left
  intro y hy
  refine ⟨hb y hy, ?_⟩
  simpa only [add_sub_cancel] using l.add (mem_disc.mp (ha.mapsTo_disc hb hy))

variable (hg : MatchDisc k x w 0 g g')
variable (l : Low 0 (g x).det) (l' : Low 0 (g' x).det)

include hg

include l in
theorem det_left : ∀ y ∈ disc k x, ExactPrice 0 (g y).det :=
  exact_on_disc hg.left (fun _ hy => (hg.bound _ hy).left) l

include l' in
theorem det_right : ∀ y ∈ disc k x, ExactPrice 0 (g' y).det :=
  exact_on_disc hg.right (fun _ hy => (hg.bound _ hy).right) l'

include l l'

theorem christ : MatchDisc k x w (-k) (Spot.christ g) (Spot.christ g') :=
  let L := hg.det_left l
  let R := hg.det_right l'
  ⟨Spot.hol_christ hg.left (.disc ..) L, Spot.hol_christ hg.right (.disc ..) R,
    fun y hy => hg.christ_at hy (L y hy).low (R y hy).low⟩

theorem divDen (hh : MatchDisc k x w v h h') :
    MatchDisc k x w (v-k) (Spot.divDen g h) (Spot.divDen g' h') :=
  let L := hg.det_left l
  let R := hg.det_right l'
  ⟨Spot.hol_divDen hg.left (.disc ..) L hh.left,
    Spot.hol_divDen hg.right (.disc ..) R hh.right,
    fun y hy => hg.divDen_at hy (L y hy).low (R y hy).low hh⟩

variable [ElemTheory]

theorem vol : MatchDisc k x w 0 (Spot.vol g) (Spot.vol g') :=
  ⟨Spot.hol_vol hg.left (hg.det_left l), Spot.hol_vol hg.right (hg.det_right l'),
    fun y hy => (hg.bound y hy).vol (hg.det_left l y hy).low⟩

variable {Λ Λ' : K} (hΛ : MatchPrice w (-2*k) Λ Λ')
include hΛ

theorem density :
    MatchDisc k x w (-2*k) (Spot.density Λ (Spot.vol g) g)
      (Spot.density Λ' (Spot.vol g') g') :=
  let L := hg.det_left l
  let R := hg.det_right l'
  ⟨Spot.hol_density hg.left (.disc ..) L Λ,
    Spot.hol_density hg.right (.disc ..) R Λ',
    fun y hy => hg.density_at hy (L y hy).low (R y hy).low hΛ⟩

theorem linDensity (hh : MatchDisc k x w v h h') :
    MatchDisc k x w (v-2*k) (Spot.linDensity Λ (Spot.vol g) g h)
      (Spot.linDensity Λ' (Spot.vol g') g' h') :=
  let L := hg.det_left l
  let R := hg.det_right l'
  ⟨Spot.hol_linDensity hg.left (.disc ..) L Λ hh.left,
    Spot.hol_linDensity hg.right (.disc ..) R Λ' hh.right,
    fun y hy => hg.linDensity_at hy (L y hy).low (R y hy).low hΛ hh⟩

end MatchDisc

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
