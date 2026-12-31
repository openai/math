module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Reel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Paths on the meridian through axis discs

For an equatorially odd simultaneous reversal we want odd primitives of a
closed form. Choose paths within the right half meridian (and through
the required analytic margins). In particular a primitive to an off-axis
point away from the poles can always be estimated on a path away from the
poles, without paying a polar derivative width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Cal Orbit Filter
open scoped ZoomCalc.Fast ZoomCalc.Fast.Table Matrix
open scoped Reel

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
variable [Zoom]
abbrev Plane := Two K
abbrev Mat := BlockMat K
abbrev Space := Pt K

section Basic
variable {A B C R S T : Type} {w : ℝ} {u s : Set A}

def Pad [Sub A] [Prices A] (w : ℝ) (u : Set A) : Prop :=
  ∀ ⦃x⦄, x ∈ u → disc w x ⊆ u

variable [Sub A] [Prices A] [Arcs A] [Reps A R] [Arcs B] [Reps B S]

structure Sail (w : ℝ) (u : Set A) (f : A → B) : Prop where
  lifts : LiftsOn f u
  hol : ∀ ⦃x⦄, x ∈ u → Hol f (disc w x)

namespace Sail

variable {f g : A → B}

lemma here (hf : Sail w u f) {x} (hx : x ∈ u) : HolAt f x := ⟨w, hf.hol hx⟩

lemma mono (hf : Sail w u f) (e : s ⊆ u) : Sail w s f :=
  ⟨hf.lifts.mono e, fun _ hx => hf.hol (e hx)⟩

lemma congr (hf : Sail w u f) (hu : Pad w u) (e : Set.EqOn f g u) : Sail w u g :=
  ⟨hf.lifts.congr e, fun _ hx => (hf.hol hx).congr (e.mono (hu hx))⟩

lemma comp [Arcs C] [Reps C T] [Sub B] [Prices B] {v : Set B} {k : B → C}
    (hk : Sail w v k) (hf : Sail w u f) (hm : Set.MapsTo f u v)
    (hd : ∀ ⦃x⦄, x ∈ u → Set.MapsTo f (disc w x) (disc w (f x))) :
    Sail w u (fun x => k (f x)) :=
  ⟨hk.lifts.comp hf.lifts hm, fun _ hx => (hk.hol (hm hx)).comp (hf.hol hx) (hd hx)⟩

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma add (hf : Sail w u f) (hg : Sail w u g) : Sail w u (fun x => f x + g x) :=
  ⟨hf.lifts.add hg.lifts, fun _ hx => (hf.hol hx).add (hg.hol hx)⟩

lemma sub (hf : Sail w u f) (hg : Sail w u g) : Sail w u (fun x => f x - g x) :=
  ⟨hf.lifts.sub hg.lifts, fun _ hx => (hf.hol hx).sub (hg.hol hx)⟩

end Sail

end Basic

abbrev span01 := Set.uIcc (0:K) 1

variable {w p : ℝ}

section Paths

variable {A B R S : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] {u : Set A}

lemma fair_disc [ArcTheory] {x : A} {f : A → B} (hf : FairZ 0 x f) (hw : 0 ≤ w) :
    Set.MapsTo f (disc w x) (disc w (f x)) := fun _ hy => by
  simpa only [neg_zero, zero_add, sub_zero, mem_disc] using
    hf.hol.high_sub_disc hf.bound (disc_anti hw hy) mem_disc_self (mem_disc.mp hy)

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma Sail.dif [ArcTheory] [TransferTheory] [FilterTheory] {f : A → B}
    (hf : Sail w u f) (hu : Pad w u) (v : A) :
    Sail w u (fun x => difZ f x v) where
  lifts := LiftsOn.difZ_family (hf.lifts.comp LiftsOn.id.snd (fun _ hx => hu hx.1 hx.2))
    (fun _ hx => hf.hol hx) .id (.const v)
  hol _ hx := (hf.hol hx).hol_difZ_const (.disc ..) _

variable {f : A × K → B} {x : A}

section
omit [Module K A] [Cart A] [AddCommGroup B] [Module K B] [Prices B] [Cart B]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R] [AddCommGroup S] [Module ℝ S] [RepsCart B S]

lemma Sail.row (hf : Sail w (u ×ˢ span01) f) (hx : x ∈ u) :
    LiftsOn (fun t => f (x, t)) span01 :=
  hf.lifts.comp (.pair (.const x) .id) fun _ ht => ⟨hx, ht⟩

lemma Sail.set (hf : Sail w (u ×ˢ span01) f) (hx : x ∈ u) :
    LiftsOn (fun t => f (x, t)) (boxZ 0 1).set := by
  rw [boxZ_set_k]; exact hf.row hx

private lemma Sail.hrow (hf : Sail w (u ×ˢ span01) f) (hx : x ∈ u) :
    ∀ t ∈ (boxZ 0 1).set, Hol (fun y => f (y, t)) (disc w x) := by
  rw [boxZ_set_k]
  exact fun _ ht => (hf.hol (x := (x, _)) ⟨hx, ht⟩).comp (.pair .id (.const _))
    fun _ hy => by rw [disc_prod]; exact ⟨hy, mem_disc_self⟩

end

variable [IntegrationTheory]

omit [AddCommGroup R] [Module ℝ R] [RepsCart A R]

omit [Module K A] [Cart A] in
lemma Sail.ave [GenericTheory] (hf : Sail w (u ×ˢ span01) f) (hu : Pad w u) :
    Sail w u (fun x => ∫ᶻ t in 0..1, f (x, t)) where
  lifts := by
    apply LiftsOn.integralZ_finite
    rw [boxZ_set_k]
    exact hf.lifts
  hol _ hx _ ha hm := arc_integralZ_finite (fun t ht => hf.hrow hx t ht ha hm)
    (fun _ hy => hf.set (hu hx (hm hy)))

lemma price_ave [GenericTheory] {g : K → B} (hg : LiftsOn g span01)
    (hp : ∀ x ∈ span01, Price p (g x)) : Price p (∫ᶻ t in 0..1, g t) := by
  rw [← zero_add p]
  apply price_integralZ_finite
  · rw [boxZ_mass_k, sub_zero]; exact .one
  · rwa [boxZ_set_k]
  · rwa [boxZ_set_k]

private lemma Sail.ave_swap [ArcTheory] {v : A} {g : A × K → B}
    (hf : Sail w (u ×ˢ span01) f) (hg : Sail w (u ×ˢ span01) g)
    (hu : Pad w u) (hx : x ∈ u)
    (h : ∀ t ∈ span01, difZ f (x, t) (v, 0) = difZ g (x, t) (0, 1)) :
    HasDifZ (fun x => ∫ᶻ t in 0..1, f (x, t)) x v (g (x, 1) - g (x, 0)) := by
  have hl := fun y (hy : y ∈ disc w x) => hf.set (hu hx hy)
  refine (hasDifZ_integralZ_finite_hol (hf.hrow hx) hl (.disc ..) v).congr_value ?_
  refine integralZ_eq_sub (hg.row hx) ?_ ?_
  · have := integrableZ_difZ_hol (hf.hrow hx) (fun y hy => (hl y hy).integrableZ) (.disc ..) v
    simpa only [boxZ_set_k] using this.lifts
  · intro t ht'
    have ht := Set.uIoo_subset_uIcc_self ht'
    exact (((hg.here (x := (x, t)) ⟨hx, ht⟩).hasDifZ _).congr_line
      (.of_forall (by simp))).congr_value ((h t ht).symm.trans (difZ_congr_line (.of_forall (by simp))))

end Paths

/-! ### Integration of forms -/

abbrev Leg := Plane × K → Plane

structure Strong (u : Set Plane) (f : Leg) : Prop where
  maps : Set.MapsTo f (u ×ˢ span01) u
  fair : ∀ ⦃z⦄, z ∈ u ×ˢ span01 → FairZ 0 z f
  tube : ∃ V, LiftsOn f V ∧ ∀ z ∈ u ×ˢ span01, disc 0 z ⊆ V

abbrev Form := Plane → Mat

def Shut (a : Form) (x : Plane) : Prop :=
  ∀ v w, difZ a x v *ᵥ w = difZ a x w *ᵥ v

def along (a : Form) (f : Leg) (v z : Plane × K) : Plane :=
  a (f z) *ᵥ difZ f z v

def lineSum (a : Form) (f : Leg) (x : Plane) : Plane :=
  ∫ᶻ t in 0..1, along a f (0, 1) (x, t)

variable {a b : Form} {u : Set Plane} {x : Plane}

namespace Strong
variable {f : Leg}

lemma lifts (h : Strong u f) : LiftsOn f (u ×ˢ span01) :=
  let ⟨_, hl, hv⟩ := h.tube
  hl.mono fun _ hz => hv _ hz mem_disc_self

lemma sail (h : Strong u f) (hw : 0 ≤ w) : Sail w (u ×ˢ span01) f :=
  ⟨h.lifts, fun _ hz => ((h.fair hz).mono hw).hol⟩

variable [ArcTheory]

lemma transport [IntegrationTheory] (h : Strong u f) {b : Plane → Plane}
    (hb : Sail w u b) (hd : ∀ x ∈ u, ∀ v, difZ b x v = 0)
    (hx : x ∈ u) : b (f (x, 1)) = b (f (x, 0)) := by
  have m (t) (ht : t ∈ span01) := h.maps (show (x, t) ∈ _ from ⟨hx, ht⟩)
  refine eq_of_hasDifZ_zero (f := fun t => b (f (x, t)))
    ((hb.lifts.comp h.lifts h.maps).comp (.pair (.const x) .id) (fun _ ht => ⟨hx, ht⟩)) ?_
  intro t ht'
  have ht := Set.uIoo_subset_uIcc_self ht'
  have hf := h.fair (show (x, t) ∈ _ from ⟨hx, ht⟩)
  exact ((((hf.holAt.hasDifZ (0, 1)).comp (hb.here (m _ ht))).congr_value
    (hd _ (m _ ht) _))).congr_line (.of_forall (by simp))

variable [TransferTheory] [FilterTheory]

lemma sail_dif (h : Strong u f) (hw : 0 ≤ w) (v) :
    Sail w (u ×ˢ span01) (fun z => difZ f z v) where
  hol _ hz := ((h.sail hw).hol hz).hol_difZ_const (.disc ..) _
  lifts := by
    obtain ⟨V, hl, hv⟩ := h.tube
    exact LiftsOn.difZ_family (hl.comp LiftsOn.id.snd (fun _ hx => hv _ hx.1 hx.2))
      (fun _ hz => (h.fair hz).hol) .id (.const v)

variable (h : Strong u f) (ha : Sail w u a) (hw : 0 ≤ w)
include h ha hw

lemma sail_along (v) : Sail w (u ×ˢ span01) (along a f v) := by
  have hg := ha.comp (h.sail hw) h.maps (fun _ hz => fair_disc (h.fair hz) hw)
  have hk := h.sail_dif hw v
  exact ⟨hg.lifts.mulVec hk.lifts, fun _ hz => (hg.hol hz).mulVecZ (hk.hol hz)⟩

variable [IntegrationTheory]

lemma d_lineSum (hu : Pad w u) (hd : ∀ x ∈ u, Shut a x)
    (hx : x ∈ u) (v : Plane) :
    HasDifZ (lineSum a f) x v (along a f (v, 0) (x, 1) - along a f (v, 0) (x, 0)) := by
  refine (h.sail_along ha hw _).ave_swap (h.sail_along ha hw _) hu hx ?_
  intro t ht
  generalize hz : (x, t) = z
  have hm : z ∈ u ×ˢ span01 := hz ▸ show (x, t) ∈ _ from ⟨hx, ht⟩
  have hf := (h.fair hm).holAt
  have eq (v w) : difZ (along a f v) z w =
      difZ a (f z) (difZ f z w) *ᵥ difZ f z v +
      a (f z) *ᵥ difZ (fun y => difZ f y v) z w :=
    (((hf.hasDifZ w).comp (ha.here (h.maps hm))).mulVecZ
      ((hf.holAt_difZ_const v).hasDifZ w)).difZ
  rw [eq, eq, hf.difZ_comm, hd _ (h.maps hm)]

variable [GenericTheory]

lemma sail_lineSum (hu : Pad w u) : Sail w u (lineSum a f) :=
  (h.sail_along ha hw _).ave hu

lemma price_lineSum (hx : x ∈ u) (hp : ∀ t ∈ span01, Price p (a (f (x, t)))) :
    Price p (lineSum a f x) := by
  apply price_ave ((h.sail_along ha hw _).row hx)
  intro t ht
  have hf := h.fair (show (x, t) ∈ _ from ⟨hx, ht⟩)
  simpa only [along, mul_zero, neg_zero, add_zero] using
    (hp t ht).mulVec ((hf.dif (v := (0, 1)) ⟨.zero, .one⟩).bound _ mem_disc_self)

end Strong

lemma lineSum_const {f : Leg} {c : Plane} (h : ∀ t, f (x, t) = c) : lineSum a f x = 0 := by
  have q (t) : difZ f (x, t) (0, 1) = 0 :=
    (difZ_congr_line (.of_forall (by simp [h]))).trans (difZ_const c t 1)
  simp only [lineSum, along, q, Matrix.mulVec_zero, integralZ_zero]

lemma lineSum_sub (f : Leg) :
    lineSum (a - b) f x = lineSum a f x - lineSum b f x := by
  simp only [lineSum, along, Pi.sub_apply, Matrix.sub_mulVec, integralZ_sub]

lemma along_face (a : Form) (f : Leg) (t : K) (x v : Plane) :
    along a f (v, 0) (x, t) = a (f (x, t)) *ᵥ difZ (fun y => f (y, t)) x v :=
  congrArg _ (difZ_congr_line (.of_forall (by simp)))

/-! ### The right half meridian -/

def East (w : ℝ) (x : Plane) : Prop := 0 ≤ x 0 ∨ High w (x 0)

def Sharp (x : Plane) : Prop := Low 0 (x 0)

def r (x : Plane) : K := K.sqrt (x ⬝ᵥ x)
def scale (x : Plane) : K := 4.2 / r x
def mark (x : Plane) : Plane := scale x • x
def toe : Plane := ![4.2, 0]

def mix (t : K) (x y : Plane) : Plane := (1-t) • x + t • y
def arc : Leg := fun z => mark (mix z.2 toe z.1)
def spike : Leg := fun z => mix z.2 (mark z.1) z.1

def arch (a : Form) (x : Plane) := lineSum a arc x + lineSum a spike x

variable {t : K} {y : Plane}

lemma east_pad : Pad w {x | East w x} := by
  intro x hx y hy
  change East w x at hx
  change East w y
  have hd : High w (y 0 - x 0) := (mem_disc.mp hy).apply _
  unfold East at *
  zprice +sign [hx, hd]

lemma span (h : t ∈ span01) : 0 ≤ t ∧ t ≤ 1 := by
  simpa only [span01, Set.uIcc_of_le zero_le_one, Set.mem_Icc] using h

lemma span_price (h : t ∈ span01) : Price 0 t := Price.one.of_le (span h).1 (span h).2

lemma East.mix (hx : East w x) (hy : East w y) (ht : t ∈ span01) : East w (mix t x y) := by
  unfold East at hx hy
  change 0 ≤ (1-t) * x 0 + t * y 0 ∨ High w ((1-t) * x 0 + t * y 0)
  zprice +sign [hx, hy, span ht, span_price ht]

lemma Sharp.mix (hx : East w x) (hy : East w y) (lx : Sharp x) (ly : Sharp y)
    (hw : 0 ≤ w) (ht : t ∈ span01) : Sharp (mix t x y) := by
  unfold East Sharp at *
  change Low 0 ((1-t) * x 0 + t * y 0)
  zprice +sign [hx, hy, lx, ly, hw, span ht]

lemma r_nonneg (x : Plane) : 0 ≤ r x := K.sqrt_nonneg _

lemma r_sq (x : Plane) : (r x)^2 = x ⬝ᵥ x := K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma r_scale (ht : 0 ≤ t) (x : Plane) : r (t • x) = t * r x := by
  rw [← sq_eq_sq₀ (r_nonneg _) (mul_nonneg ht (r_nonneg _)), r_sq, mul_pow, r_sq,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

lemma r_toe : r toe = 4.2 := by
  rw [← sq_eq_sq₀ (r_nonneg _) (by norm_num), r_sq]
  norm_num [toe, dotProduct, Fin.sum_univ_two]

lemma toe_east : East w toe := Or.inl (show (0:K) ≤ 4.2 by norm_num)
lemma toe_sharp : Sharp toe := by change Low 0 (4.2 : K); zprice []

lemma scale_nonneg (x : Plane) : 0 ≤ scale x := div_nonneg (by norm_num) (r_nonneg _)

lemma r_mark (hx : r x ≠ 0) : r (mark x) = 4.2 :=
  (r_scale (scale_nonneg _) x).trans (div_mul_cancel₀ _ hx)

lemma scale_price (hx : ExactPrice 0 (r x)) : ExactPrice 0 (scale x) := by
  unfold scale; zprice [hx]

lemma East.mark (hx : East w x) (he : ExactPrice 0 (r x)) : East w (mark x) := by
  change 0 ≤ scale x * x 0 ∨ High w (scale x * x 0)
  unfold East at hx
  zprice +sign [hx, scale_nonneg x, scale_price he]

lemma Sharp.mark (hx : Sharp x) (he : ExactPrice 0 (r x)) : Sharp (mark x) := by
  change Low 0 (scale x * x 0)
  unfold Sharp at hx
  zprice [hx, scale_price he]

lemma price_r_iff : Price p (r x) ↔ Price p x := by
  have e := r_sq x
  rw [dotProduct, Fin.sum_univ_two] at e
  rw [price_pi_iff, Fin.forall_fin_two]
  zprice +sign [e]

lemma low_r_iff : Low p (r x) ↔ Low p x := by
  simp only [Low, High, price_r_iff]

lemma exact_mix (hx : East w x) (he : ExactPrice 0 (r x)) (hw : 0 ≤ w)
    (ht : t ∈ span01) : ExactPrice 0 (r (mix t toe x)) := by
  have hxp := price_r_iff.mp he.price
  have htp : Price 0 toe := price_r_iff.mp (by rw [r_toe]; zprice [])
  constructor
  · rw [price_r_iff, mix]
    zprice [htp, hxp, span_price ht]
  · rw [low_r_iff]
    intro hl
    have h0 : High 0 ((1-t) * 4.2 + t * x 0) := hl.apply 0
    unfold East at hx
    have hs : High 0 (1-t) := by zprice +sign [h0, hx, hw, span ht]
    unfold mix at hl
    zprice [hs, hl, htp, low_r_iff.mp he.low]

/-! ### Arc and radial legs -/

private lemma mix_left (x y : Plane) : mix 0 x y = x := by simp [mix]
private lemma mix_right (x y : Plane) : mix 1 x y = y := by simp [mix]
private lemma mix_self (x : Plane) (t) : mix t x x = x := by simp [mix, ← add_smul]

lemma mark_toe : mark toe = toe := by norm_num [mark, scale, r_toe]

lemma arc_left (x : Plane) : arc (x, 0) = toe := by rw [arc, mix_left, mark_toe]
lemma arc_right (x : Plane) : arc (x, 1) = mark x := by rw [arc, mix_right]
lemma spike_left (x : Plane) : spike (x, 0) = mark x := mix_left _ _
lemma spike_right (x : Plane) : spike (x, 1) = x := mix_right _ _

lemma arch_toe (a) : arch a toe = 0 := by
  refine add_eq_zero_iff_eq_neg.mpr ?_
  rw [lineSum_const (c := toe), lineSum_const (c := toe), neg_zero] <;>
    simp [spike, arc, mark_toe, mix_self]

lemma arch_sub (a b : Form) (x : Plane) : arch (a-b) x = arch a x - arch b x := by
  rw [arch, arch, arch, lineSum_sub, lineSum_sub, add_sub_add_comm]

lemma price_toe : Price 0 toe := price_r_iff.mp (by rw [r_toe]; zprice [])

@[scoped zmove]
lemma lifts_r : Lifts r := by unfold r; zmove

@[scoped zmove]
lemma lifts_mark : LiftsOn mark {x | r x ≠ 0} := by
  unfold mark scale
  zmove <;> zside

@[scoped zmove]
lemma lifts_mix : Lifts (fun z : K × Plane × Plane => mix z.1 z.2.1 z.2.2) := by
  unfold mix; zmove

section

variable {f g : Leg} {z : Plane × K}

private lemma fair_mix (hf : FairZ 0 z f) (hg : FairZ 0 z g)
    (ht : FairZ 0 z Prod.snd) : FairZ 0 z (fun z => mix z.2 (f z) (g z)) :=
  (((FairZ.one.sub ht).smul hf).add (ht.smul hg)).mono (by norm_num)

variable [ArcTheory] [ElemTheory]

private lemma fair_r (hf : FairZ 0 z f) (hr : Low 0 (r (f z))) :
    FairZ 0 z (fun z => r (f z)) :=
  ((hf.dot hf).sqrt (q := 0) (by rw [← r_sq]; zprice [hr])).mono (by norm_num)

private lemma fair_mark (hf : FairZ 0 z f) (hr : Low 0 (r (f z))) :
    FairZ 0 z (fun z => mark (f z)) :=
  (((FairZ.const₀ (show Price 0 (4.2 : K) by zprice [])).div (fair_r hf hr) hr).smul hf).mono
    (by norm_num)

private lemma tube_mark (hf : FairZ 0 z f) (hr : Low 0 (r (f z))) :
    disc 0 z ⊆ {y | r (f y) ≠ 0} :=
  fun _ hy => (Reel.low_disc hr (fair_disc (fair_r hf hr) le_rfl hy)).ne_zero

end

def east (w : ℝ) (u : Set Plane) := {x ∈ u | East w x}

structure Rim (w : ℝ) (u : Set Plane) : Prop where
  nonneg : 0 ≤ w
  pad : Pad w u
  exact : ∀ ⦃x⦄, x ∈ u → ExactPrice 0 (r x)
  circle : ∀ ⦃x⦄, r x = 4.2 → x ∈ u
  radial : Set.MapsTo spike (u ×ˢ span01) u

namespace Rim

variable (h : Rim w u)
include h

lemma e_pad : Pad w (east w u) := fun _ hx _ hy =>
  ⟨h.pad hx.1 hy, east_pad hx.2 hy⟩

lemma e_toe : toe ∈ east w u := ⟨h.circle r_toe, toe_east⟩

variable {z : Plane × K}

private lemma exact_arc (hz : z ∈ east w u ×ˢ span01) :
    ExactPrice 0 (r (mix z.2 toe z.1)) :=
  exact_mix hz.1.2 (h.exact hz.1.1) h.nonneg hz.2

private lemma fair_pair (hz : z ∈ east w u ×ˢ span01) : FairZ 0 z id :=
  FairZ.id le_rfl (by rw [neg_zero]; exact
    ⟨price_r_iff.mp (h.exact hz.1.1).price, span_price hz.2⟩)

private lemma fair_arc (hz : z ∈ east w u ×ˢ span01) :
    FairZ 0 z (fun z => mix z.2 toe z.1) :=
  fair_mix (.const₀ price_toe) (h.fair_pair hz).fst (h.fair_pair hz).snd

lemma sharp_arc (hz : z ∈ east w u ×ˢ span01) (hs : Sharp z.1) : Sharp (arc z) :=
  (Sharp.mix toe_east hz.1.2 toe_sharp hs h.nonneg hz.2).mark (h.exact_arc hz)

lemma sharp_spike (hz : z ∈ east w u ×ˢ span01) (hs : Sharp z.1) : Sharp (spike z) :=
  let he := h.exact hz.1.1
  Sharp.mix (hz.1.2.mark he) hz.1.2 (hs.mark he) hs h.nonneg hz.2

variable [ArcTheory] [ElemTheory]

lemma strong_arc : Strong (east w u) arc where
  maps _ hz := ⟨h.circle (r_mark (h.exact_arc hz).low.ne_zero),
    (toe_east.mix hz.1.2 hz.2).mark (h.exact_arc hz)⟩
  fair _ hz := fair_mark (h.fair_arc hz) (h.exact_arc hz).low
  tube := by
    refine ⟨_, ?_, fun _ hz => tube_mark (h.fair_arc hz) (h.exact_arc hz).low⟩
    unfold arc
    zmove <;> zside

lemma strong_spike : Strong (east w u) spike where
  maps z hz := ⟨h.radial (show z ∈ _ from ⟨hz.1.1, hz.2⟩),
    (hz.1.2.mark (h.exact hz.1.1)).mix hz.1.2 hz.2⟩
  fair _ hz := fair_mix (fair_mark (h.fair_pair hz).fst (h.exact hz.1.1).low)
    (h.fair_pair hz).fst (h.fair_pair hz).snd
  tube := by
    refine ⟨{z | r z.1 ≠ 0}, ?_, fun _ hz => tube_mark (h.fair_pair hz).fst (h.exact hz.1.1).low⟩
    unfold spike
    zmove <;> zside

variable [IntegrationTheory]

lemma transport {f : Plane → Plane} (hf : Sail w (east w u) f)
    (hd : ∀ x ∈ east w u, ∀ v, difZ f x v = 0) (hx : x ∈ east w u) :
    f x = f toe := by
  have e := h.strong_arc.transport hf hd hx
  have q := h.strong_spike.transport hf hd hx
  rw [arc_right, arc_left] at e
  rwa [spike_right, spike_left, e] at q

variable [TransferTheory] [FilterTheory] (ha : Sail w (east w u) a)
include ha

lemma d_arch (hd : ∀ x ∈ east w u, Shut a x) (hx : x ∈ east w u) (v) :
    HasDifZ (arch a) x v (a x *ᵥ v) := by
  refine ((h.strong_arc.d_lineSum ha h.nonneg h.e_pad hd hx v).add
    (h.strong_spike.d_lineSum ha h.nonneg h.e_pad hd hx v)).congr_value ?_
  simp only [along_face, arc_left, arc_right, spike_left, spike_right, difZ_const, difZ_id,
    Matrix.mulVec_zero, sub_zero, add_sub_cancel]

variable [GenericTheory]

lemma sail_arch : Sail w (east w u) (arch a) :=
  (h.strong_arc.sail_lineSum ha h.nonneg h.e_pad).add
    (h.strong_spike.sail_lineSum ha h.nonneg h.e_pad)

lemma price_arch (hx : x ∈ east w u) (hp : ∀ y ∈ east w u, Price p (a y)) :
    Price p (arch a x) :=
  (h.strong_arc.price_lineSum ha h.nonneg hx (fun _ ht => hp _ (h.strong_arc.maps ⟨hx, ht⟩))).add
    (h.strong_spike.price_lineSum ha h.nonneg hx (fun _ ht => hp _ (h.strong_spike.maps ⟨hx, ht⟩)))

lemma price_arch_sharp (hx : x ∈ east w u) (hs : Sharp x)
    (hp : ∀ y ∈ east w u, Sharp y → Price p (a y)) : Price p (arch a x) := by
  refine .add (h.strong_arc.price_lineSum ha h.nonneg hx ?_)
    (h.strong_spike.price_lineSum ha h.nonneg hx ?_)

  · exact fun _ ht => hp _ (h.strong_arc.maps ⟨hx, ht⟩) (h.sharp_arc ⟨hx, ht⟩ hs)
  · exact fun _ ht => hp _ (h.strong_spike.maps ⟨hx, ht⟩) (h.sharp_spike ⟨hx, ht⟩ hs)

end Rim

/-! ### Parities -/

open Drum

structure Riser (w : ℝ) (u : Set Plane) (a : Form) : Prop extends Rim w u where
  sail : Sail w (east w u) a
  shut : ∀ x ∈ east w u, Shut a x
  south : Set.MapsTo Flip.south.run (east w u) (east w u)
  odd (f : Flip K) : ∀ x ∈ east w u, f.run x ∈ east w u →
    a (f.run x) * f.plate = f.z • a x

namespace Riser

lemma run_disc (f : Flip K) :
    Set.MapsTo f.run (disc w x) (disc w (f.run x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff] at *
  intro i; fin_cases i
  · change High w (f.p * y 0 - f.p * x 0)
    rw [← mul_sub]; zprice [show High w (y 0 - x 0) from hy 0, f.p2]
  · change High w (f.z * y 1 - f.z * x 1)
    rw [← mul_sub]; zprice [show High w (y 1 - x 1) from hy 1, f.z2]

lemma sail_run (f : Flip K) : Sail w u f.run where
  hol _ _ := by unfold Flip.run; zmove
  lifts := by unfold Flip.run; zmove

lemma d_run (f : Flip K) (x v) : HasDifZ f.run x v (f.plate *ᵥ v) := by
  rw [show f.run = _ from (funext f.plate_vec).symm]
  exact ((HasDifZ.const f.plate).mulVecZ HasDifZ.id).congr_value (by simp)

def bump (a : Form) (f : Flip K) (x : Plane) :=
  arch a (f.run x) - f.z • arch a x

private lemma segment [ArcTheory] [IntegrationTheory] {g : Plane → Plane}
    (hg : Sail w (disc w x) g) (hd : ∀ z ∈ disc w x, ∀ v, difZ g z v = 0)
    (hy : y ∈ disc w x) : g y = g x := by
  let f : K → Plane := fun t => x + t • (y-x)
  have hm : Set.MapsTo f span01 (disc w x) := by
    intro t ht
    rw [mem_disc, show f t = _ from rfl, add_sub_cancel_left]
    zprice [span_price ht, hy]
  have e := eq_of_hasDifZ_zero (hg.lifts.comp (by unfold f; zmove) hm)
    (fun t ht => by
      have hz := hm (Set.uIoo_subset_uIcc_self ht)
      exact ((((HasDifZ.const _).add (HasDifZ.id.smul (.const _))).comp
        (hg.here hz)).congr_value (hd _ hz _)))
  simpa [f] using e

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] (h : Riser w u a) {f : Flip K}
include h

lemma sail_arch : Sail w (east w u) (arch a) := h.toRim.sail_arch h.sail

omit [GenericTheory] in
lemma d_arch (hx : x ∈ east w u) (v) : difZ (arch a) x v = a x *ᵥ v :=
  (h.toRim.d_arch h.sail h.shut hx v).difZ

private lemma bump_zero (hx : x ∈ east w u) (hy : f.run x ∈ east w u)
    (v) : difZ (bump a f) x v = 0 := by
  refine ((((d_run f x v).comp (h.sail_arch.here hy)).sub
    ((HasDifZ.const _).smul ((h.sail_arch.here hx).hasDifZ v))).difZ).trans ?_
  rw [h.d_arch hx, h.d_arch hy, Matrix.mulVec_mulVec, h.odd f x hx hy]
  simp [Matrix.smul_mulVec]

private lemma sail_bump {v} (i : v ⊆ east w u)
    (j : Set.MapsTo f.run v (east w u)) : Sail w v (bump a f) :=
  (h.sail_arch.comp (sail_run f) j (fun _ _ => run_disc f)).sub
    ⟨LiftsOn.smul (.const _) (h.sail_arch.lifts.mono i),
     fun _ hz => Hol.smul (.const _) (h.sail_arch.hol (i hz))⟩

lemma arch_south (hx : x ∈ east w u) :
    arch a (Flip.south.run x) = -arch a x := by
  have e := h.toRim.transport (h.sail_bump (fun _ hz => hz) h.south)
    (fun _ hy => h.bump_zero hy (h.south hy)) hx
  have t : Flip.south.run toe = toe := by simp [Flip.south, Flip.run, toe]
  unfold bump at e
  rw [t, arch_toe, smul_zero, sub_zero, sub_eq_zero] at e
  simpa [Flip.south] using e

lemma arch_west (hx : x ∈ east w u) (h0 : High w (x 0)) :
    arch a (Flip.west.run x) = arch a x := by
  have i := h.toRim.e_pad hx
  have hy : Flip.west.run x ∈ disc w x := by
    rw [mem_disc, high_pi_iff, Fin.forall_fin_two]
    simp [Flip.west]
    zprice [h0]
  have j : Set.MapsTo Flip.west.run (disc w x) (east w u) :=
    (run_disc _).mono_right (disc_eq hy ▸ i)
  have e := segment (h.sail_bump i j) (fun _ hz => h.bump_zero (i hz) (j hz)) hy
  unfold bump at e; rw [Flip.run_sq] at e
  rw [show (Flip.west : Flip K).z = 1 from rfl, one_smul, one_smul] at e
  ext k
  have := congrFun e k
  simp only [Pi.sub_apply] at this
  linarith

end Riser

/-! ### Cartesian ascent -/

private lemma arc_even [ArcTheory] {f : K → Plane} {g : K → K} (hf : Arc f)
    (he : ∀ t ∈ delta, f (-t) = f t) (hg : Arc (fun t => (g t)^2))
    (hm : Set.MapsTo g delta delta) : Arc (fun t => f (g t)) := by
  have ha (i : ℕ) : Arc (fun t => g t ^ i + (-g t) ^ i) := by
    rcases Nat.even_or_odd i with ⟨k, rfl⟩|ho
    · simp only [← two_mul, pow_mul, neg_sq]
      exact (Arc.const _).mul (hg.pow _)
    · simp only [ho.neg_pow, add_neg_cancel]
      exact .const _
  have h2 : Arc (fun t => f (g t) + f (g t)) := by
    apply arc_of_convs (g := fun n t =>
      ∑ i ∈ Finset.range n, (g t ^ i + (-g t) ^ i) • coeffZ f i)
    · exact fun _ => Arc.sum fun i _ => (ha i).smul (.const _)
    · intro t ht p
      have hp := hf.convs_sum_range (t := -g t) (mem_delta.mpr (mem_delta.mp (hm ht)).neg)
      rw [he _ (hm ht)] at hp
      filter_upwards [hf.convs_sum_range (hm ht) p, hp p] with i hi hj
      simp only [add_smul, Finset.sum_add_distrib, add_sub_add_comm]
      exact hi.add hj
  exact ((Arc.const (2:K)⁻¹).smul h2).congr fun _ _ => by
    beta_reduce
    rw [← two_smul K, inv_smul_smul₀ (by norm_num)]

def spoke (x : Space) : Plane := ![AxK.cylrad x, x 3]

@[scoped zmove]
lemma lifts_spoke : Lifts spoke := by unfold spoke AxK.cylrad; zmove

section Ascent
variable [AxK.Theory]

lemma east_spoke (x : Space) : East w (spoke x) :=
  Or.inl (AxK.cylrad_nonneg x)

lemma spoke_shiftT (t : K) (x : Space) : spoke (AxK.shiftT t x) = spoke x := by
  rw [spoke, AxK.cylrad_shiftT]; rfl

lemma spoke_rot (t : K) (x : Space) : spoke (AxK.rot t x) = spoke x := by
  rw [spoke, AxK.cylrad_rot]; rfl

omit [AxK.Theory] in
lemma spoke_parity (x : Space) : spoke (AxK.parity x) = Flip.south.run (spoke x) := by
  have e : AxK.cylrad (AxK.parity x) = AxK.cylrad x := by
    change K.sqrt ((-x 1)^2 + (-x 2)^2) = _
    rw [neg_sq, neg_sq]; rfl
  simp [spoke, e, Flip.run, Flip.south]; rfl

lemma cylrad_edge (x : Plane) : AxK.cylrad (edge x) = |x 0| := by
  rw [← sq_eq_sq₀ (AxK.cylrad_nonneg _) (abs_nonneg _), AxK.cylrad_sq]
  simp [edge]

lemma spoke_edge (x : Plane) : spoke (edge x) = ![|x 0|, x 1] := by rw [spoke, cylrad_edge]; rfl

lemma spoke_disc {x : Space} : Set.MapsTo spoke (disc w x) (disc w (spoke x)) := by
  intro y hy
  rw [mem_disc, high_pi_iff, Fin.forall_fin_two]
  refine ⟨?_, (mem_disc.mp hy).apply 3⟩
  obtain ⟨p, hp, hy⟩ := mem_disc.mp hy
  exact ⟨p, hp, AxK.price_cylrad_sub hy⟩

namespace Riser
variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [GenericTheory] (h : Riser w u a)
include h

lemma hol_wing {z : Space} (hz : spoke z ∈ u) :
    Hol (arch a ∘ spoke) (disc w z) := by
  have hz' := show spoke z ∈ east w u from ⟨hz, east_spoke z⟩
  have ha := h.sail_arch.hol hz'
  by_cases h0 : High w (AxK.cylrad z)
  swap
  · refine ha.comp ?_ spoke_disc
    unfold spoke
    zmove [AxK.hol_cylrad h0]
    zside
  intro g hg gm
  have high (t) (ht : t ∈ delta) : High w (AxK.cylrad (g t)) := by
    have hd := (mem_disc.mp (spoke_disc (gm ht))).apply 0
    change High w (AxK.cylrad (g t) - AxK.cylrad z) at hd
    zprice [hd, h0]
  have fit {t : K} (ht : t ∈ delta) {p} (hp : High w p) :
      ![p, g t 3] ∈ disc w (spoke z) := by
    rw [mem_disc, high_pi_iff, Fin.forall_fin_two]
    exact ⟨hp.sub h0, (mem_disc.mp (gm ht)).apply 3⟩
  refine arc_diag (fun t s => arch a ![AxK.cylrad (g t), g s 3]) ?_ ?_
  · intro t ht
    exact ha (by zmove [hg]) (fun _ hs => fit hs (high t ht))
  · intro s hs
    let v (p : K) := ![mon w * p, g s 3]
    let d (t : K) := AxK.cylrad (g t) / mon w
    have hmv : Set.MapsTo v delta (disc w (spoke z)) := fun _ ht => fit hs (by zprice [ht])
    have hd : Arc (fun t => (d t)^2) := by
      simp only [d, div_pow, AxK.cylrad_sq]
      zmove [hg]
    have hmd : Set.MapsTo d delta delta := by intro t ht; unfold d; zprice [high t ht]
    refine (arc_even (ha (by unfold v; zmove) hmv) ?_ hd hmd).congr ?_
    · intro p hp
      have hw : v (-p) = Flip.west.run (v p) := by simp [v, Flip.west, Flip.run]
      change arch a (v (-p)) = _
      rw [hw]; exact h.arch_west (h.toRim.e_pad hz' (hmv hp))
        (show High w (mon w * p) by zprice [hp])
    · intro t _
      change arch a (v (d t)) = _
      unfold v d
      rw [mul_div_cancel₀ _ (mon_pos _).ne']

lemma edge_wing (hx : x ∈ east w u) :
    arch a (spoke (edge x)) = arch a x := by
  rw [spoke_edge]
  rcases le_or_gt 0 (x 0) with h0|h0
  · congr; rw [abs_of_nonneg h0]; ext i; fin_cases i <;> rfl
  · simpa [abs_of_neg h0, Flip.west, Flip.run] using
      h.arch_west hx (hx.2.resolve_left h0.not_ge)

end Riser

end Ascent

/-! ### Dividing by p through the axis -/

namespace Slot

def sink : Leg := fun z => ![z.2 * z.1 0, z.1 1]

def test : Plane := ![1, 0]

def cure (f : Plane → K) (x : Plane) :=
  ∫ᶻ t in 0..1, difZ f (sink (x, t)) test

def divide (f : Plane → K) (x : Plane) :=
  if x 0 = 0 then cure f x else f x / x 0

lemma divide_mul {f : Plane → K} (hz : x 0 = 0 → f x = 0) :
    divide f x * x 0 = f x := by
  by_cases h : x 0 = 0
  · rw [hz h, h, mul_zero]
  · rw [divide, ite_eq_right h, div_mul_cancel₀ _ h]

private def pool (w : ℝ) (u : Set Plane) := {x ∈ u | High w (x 0)}

private lemma p_pool (hu : Pad w u) : Pad w (pool w u) := by
  intro x hx y hy
  refine ⟨hu hx.1 hy, ?_⟩
  simpa using hx.2.add (show High w (y 0 - x 0) from (mem_disc.mp hy).apply 0)

private lemma sink_disc (hx : x ∈ pool w u) (ht : Price 0 t) :
    sink (x, t) ∈ disc w x := by
  rw [mem_disc, high_pi_iff, Fin.forall_fin_two]
  change High w (t * x 0 - x 0) ∧ High w (x 1 - x 1)
  zprice [hx.2, ht]

variable {f : Plane → K}

private lemma pulldown (hf : Sail w u f) (hu : Pad w u) (hw : 0 ≤ w) :
    Sail w (pool w u ×ˢ span01) (f ∘ sink) := by
  have hs : Sail w (pool w u ×ˢ span01) sink := by unfold sink; constructor <;> zmove
  refine hf.comp hs (fun _ hz => hu hz.1.1 (sink_disc hz.1 (span_price hz.2))) ?_
  rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, s⟩ hy
  rw [disc_prod] at hy
  rw [disc_eq (sink_disc hx (span_price ht)), ← disc_eq hy.1]
  apply sink_disc (p_pool hu hx hy.1)
  have ht' : Price 0 t := span_price ht
  change Price 0 s
  zprice [ht', show s ∈ disc w t from hy.2, hw]

private lemma d_sink (x : Plane) (t : K) :
    HasDifZ (fun t => sink (x, t)) t 1 (x 0 • test) := by
  apply hasDifZ_pi_iff.mpr
  intro i
  fin_cases i
  · exact ((HasDifZ.id (x := t) (v := 1)).mul (.const (x 0))).congr_value
      (show _ = x 0 * 1 by ring)
  · exact (HasDifZ.const (x := t) (v := 1) (x 1)).congr_value (show _ = x 0 * 0 from (mul_zero _).symm)

variable [ArcTheory]

private lemma hol_divide_out (hf : Hol f (disc w x)) (hx : Low w (x 0)) :
    Hol (divide f) (disc w x) := by
  have hl {y} (hy : y ∈ disc w x) : Low w (y 0) :=
    Reel.low_disc hx (mem_disc.mpr ((mem_disc.mp hy).apply 0))
  have hi : Hol (fun y => (y 0)⁻¹) (disc w x) := by
    intro g hg hm
    exact (hg.apply 0).inv_of_price_sub (fun _ ht => by
      have := hm ht
      rw [← disc_eq (hm zero_mem_delta)] at this
      exact ((mem_disc.mp this).apply 0).price)
      (hl (hm zero_mem_delta))
  exact (hf.mul hi).congr fun _ hy => by rw [divide, ite_eq_right (hl hy).ne_zero, div_eq_mul_inv]

variable [TransferTheory] [FilterTheory] [IntegrationTheory]
  (hf : Sail w u f) (hu : Pad w u) (hw : 0 ≤ w)
  (hz : ∀ x ∈ u, x 0 = 0 → f x = 0)
include hf hu hw hz

private lemma cure_pool (hx : x ∈ pool w u) : cure f x = divide f x := by
  have e : x 0 * cure f x = f (sink (x, 1)) - f (sink (x, 0)) := by
    rw [cure, ← integralZ_const_mul]
    refine integralZ_eq_sub ((pulldown hf hu hw).row hx)
      ((LiftsOn.const _).mul ((pulldown (hf.dif hu test) hu hw).row hx)) ?_
    intro t ht
    have ha := hf.here (hu hx.1 (sink_disc hx (span_price (Set.uIoo_subset_uIcc_self ht))))
    exact ((d_sink x t).comp ha).congr_value (ha.difZ_dir_smul _ _)

  -- one endpoint on axis
  have q : sink (x, 1) = x := by ext i; fin_cases i <;> simp [sink]
  rw [q, hz _ (hu hx.1 (sink_disc hx .zero)) (by simp [sink]), sub_zero] at e
  rw [divide]
  split
  · rfl
  · exact (eq_div_iff (by assumption)).mpr ((mul_comm _ _).trans e)

variable [GenericTheory]

lemma sail_divide : Sail w u (divide f) := by
  have hk := p_pool hu
  have hc : Sail w (pool w u) (divide f) :=
    ((pulldown (hf.dif hu test) hu hw).ave hk).congr hk (fun _ hx => cure_pool hf hu hw hz hx)
  constructor
  · have hl : LiftsOn (fun x => x 0) u := LiftsOn.id.apply _
    apply LiftsOn.glue₂ (.high hl w) (.ne hl (.const 0)) _ hc.lifts
    · have i : {x ∈ u | x 0 ≠ 0} ⊆ u := fun _ hx => hx.1
      exact ((hf.lifts.mono i).div (hl.mono i) (fun _ hx => hx.2)).congr
        fun _ hx => by rw [divide, ite_eq_right hx.2]
    · intro x hx
      by_cases h : x 0 = 0
      · left; rw [h]; exact .zero
      · right; exact h
  · intro x hx
    by_cases h : High w (x 0)
    · exact hc.hol ⟨hx, h⟩
    · exact hol_divide_out (hf.hol hx) h

lemma price_divide (hp : ∀ y ∈ u, Price p (f y)) (hx : x ∈ u) :
    Price (p-w) (divide f x) := by
  by_cases h : High w (x 0)
  · rw [← cure_pool hf hu hw hz ⟨hx, h⟩]
    refine price_ave ((pulldown (hf.dif hu test) hu hw).row ⟨hx, h⟩) ?_
    intro t ht
    have h0 : Price 0 test := by unfold test; zprice []
    simpa only [add_zero, Function.comp_apply] using
      (hf.hol hx).price_difZ_disc (fun _ hy => hp _ (hu hx hy))
        (sink_disc ⟨hx, h⟩ (span_price ht)) h0
  · change Low w (x 0) at h
    rw [divide, ite_eq_right h.ne_zero]; zprice [hp x hx, h]

end Slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Vane
