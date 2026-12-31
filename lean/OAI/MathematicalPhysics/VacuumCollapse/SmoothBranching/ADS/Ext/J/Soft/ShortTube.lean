module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldCharacter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Tubes

Width bookkeeping along pitch graphs. A `Tube` gives joint holomorphy
on shifted boxes in the four variables; a `Cone` is its restriction
to a slice. Neither entails Reg or liftability on its own.

* `Grid`: pitch chart hypotheses; `slope σ X` is the local pitch
  itself (not a derivative).
* `Tube`: algebra, derivative closure and prices including the
  fixed-pitch derivative in the angular direction.
* `Cone`: same widths restricted to the slice, as in `Fine` and
  `Shell`. See `Cone.tube` and `Tube.cone` for the correspondence.
* Transitions (including between pitch and straight charts).
* `stitch`: pitch-to-point primitive on normal lines.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom] {A : Type}

/-- Scaling to a pitch chart. -/
structure Grid (σ : K → K) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  uniform : UniformZ w σ
  pos (u : K) : 0 < σ u
  exact (u : K) : ExactPrice 0 (σ u)
  lip {u u' : K} {p : ℝ} : Price p (u-u') → Price p (σ u - σ u')
  deriv (u : K) : Price 0 (difZ σ u 1)
  even : Function.Even σ
  periodic (u i : K) : IntK i → σ (u + 2 * K.pi * i) = σ u

def slope (σ : K → K) (X : K4) : K :=
  X 2 / σ (X 3)

def onSkew (σ : K → K) (f : K4 → A) (p : K × K) : A :=
  onSlice f (p.1 * σ p.2, p.2)

def shadowBox (σ : K → K) (m w : ℝ) (t : K) (z : ℝ) (X : K4) : Set K4 :=
  {Y | Y 0 ∈ disc m (X 0) ∧ Y 1 ∈ disc m (X 1) ∧
        slope σ Y ∈ disc z t ∧ Y 3 ∈ disc w (X 3)}

/-- Holomorphic around pitch `t`: toric rate `m`, angular rate `w`, radial rate `z`. -/
def Tube [Arcs A] (σ : K → K) (m w : ℝ) (t : K) (z : ℝ) (f : K4 → A) : Prop :=
  ∀ X, Hol f (shadowBox σ m w t z X)

/-- Slice version of `Tube`. -/
def Cone [Arcs A] (σ : K → K) (w : ℝ) (t : K) (z : ℝ) (f : K4 → A) : Prop :=
  ∀ u, Hol (onSkew σ f) (disc z t ×ˢ disc w u)

variable {σ : K → K} {m w : ℝ} {t : K} {z : ℝ}

/-! ## Grids -/

namespace Grid

theorem ne (h : Grid σ w) (u : K) : σ u ≠ 0 := (h.pos u).ne'

theorem price (h : Grid σ w) (u : K) : Price 0 (σ u) := (h.exact u).price

theorem mono (h : Grid σ w) {w'} (hw : w ≤ w') : Grid σ w' :=
  { h with nonneg := h.nonneg.trans hw, uniform := h.uniform.mono' hw }

theorem one (h : 0 ≤ w) : Grid 1 w where
  nonneg := h
  uniform := .const 1
  pos _ := zero_lt_one
  exact _ := .one
  lip _ := by simp only [Pi.one_apply, sub_self]; exact .zero
  deriv u := by rw [show (1 : K → K) = fun _ => 1 from rfl, difZ_const]; exact .zero
  even _ := rfl
  periodic _ _ _ := rfl

private theorem preserves [ArcTheory] [IntegrationTheory]
    (h : UniformZ w σ) (d : ∀ u, Price 0 (difZ σ u 1)) {p : ℝ} {x y : K}
    (e : Price p (x-y)) : Price p (σ x - σ y) := by
  have go {x y : K} (e : Price p (x-y)) (r : y < x) : Price p (σ x - σ y) := by
    obtain ⟨u, -, h⟩ := mean_valueZ r (h.lifts.mono (Set.subset_univ _))
      (f' := fun u => difZ σ u 1) (fun u _ => (h.holAt u).hasDifZ 1)
    rw [h]
    simpa only [zero_add] using (d u).mul e
  rcases lt_trichotomy y x with r | rfl | r
  · exact go e r
  · rw [sub_self]
    exact .zero
  · exact (go e.sub_symm r).sub_symm

theorem ξ [ArcTheory] [IntegrationTheory] [PlaneTheory]
    {p : Plane} (hp : p.Valid w) : Grid p.ξ w :=
  let hf : UniformZ w p.ξ := ⟨hp.ξ_reg.lifts, hp.ξ_reg.hol⟩
  let d (u : K) := (hp.bounds.ξ.dif u).price
  { nonneg := hp.nonneg
    uniform := hf
    pos := hp.ξ_pos
    exact := fun u => (hp.bounds.ξ_unit u).exactPrice
    lip := preserves hf d
    deriv := d
    even := hp.ξ_reg.even
    periodic := fun u i hi => by rw [mul_comm _ i, hp.ξ_reg.periodic u i hi] }

theorem high {p : ℝ} (h : Grid σ w) {u v : K} (e : High p (u-v)) : High p (σ u - σ v) :=
  let ⟨_, l, e⟩ := e
  (h.lip e).high l

end Grid

theorem slope_one (X : K4) : slope 1 X = X 2 := div_one _

theorem onSkew_one (f : K4 → A) : onSkew 1 f = onSlice f := by
  funext p
  rw [onSkew, Pi.one_apply, mul_one]

theorem Grid.slope_mul (h : Grid σ w) (X : K4) : slope σ X * σ (X 3) = X 2 :=
  div_mul_cancel₀ _ (h.ne _)

theorem Grid.slope_section4 (h : Grid σ w) (t u : K) :
    slope σ (section4 (t * σ u) u) = t :=
  mul_div_cancel_right₀ _ (h.ne _)

namespace Grid
variable {X Y : K4} {p : ℝ}

theorem price_slope_iff (h : Grid σ w) : Price p (slope σ X) ↔ Price p (X 2) := by
  constructor
  · intro b
    simpa only [add_zero, h.slope_mul] using b.mul (h.price (X 3))
  · intro b
    simpa only [slope, sub_zero] using b.div (h.exact (X 3)).low

theorem slope_mem_disc (h : Grid σ w) :
    slope σ X ∈ disc z t ↔ High z (X 2 - t * σ (X 3)) := by
  rw [mem_disc]
  constructor
  · intro b
    simpa only [add_zero, sub_mul, h.slope_mul] using b.mul_price (h.price (X 3))
  · intro b
    simpa only [slope, sub_zero, sub_div, mul_div_cancel_right₀ _ (h.ne _)] using
      b.div (h.exact (X 3)).low

/-- Straightening at center `u` if the drift is no larger than the
pitch-disc width. -/
theorem slope_to_disc (h : Grid σ w) {u : K} (hu : X 3 ∈ disc p u)
    (ht : Price (z-p) t) :
    slope σ X ∈ disc z t ↔ X 2 ∈ disc z (t * σ u) := by
  have e := ht.mul_high (h.high (mem_disc.mp hu))
  rw [sub_add_cancel, mul_sub] at e
  rw [h.slope_mem_disc, mem_disc]
  exact ⟨fun g => g.sub_trans e, fun g => g.sub_trans e.sub_symm⟩

theorem slope_of_same (h : Grid σ w) (e : X 3 = Y 3) :
    slope σ X ∈ disc z (slope σ Y) ↔ X 2 ∈ disc z (Y 2) := by
  rw [h.slope_mem_disc, e, h.slope_mul, mem_disc]

theorem disc_subset_box (h : Grid σ w)
    (mp : m ≤ p) (wp : w ≤ p) (zp : z ≤ p) (ht : Price (z-p) t) {X H : K4}
    (hx : X ∈ shadowBox σ m w t z H) :
    disc p X ⊆ shadowBox σ m w t z H := by
  intro Y hy
  have e (i : Fin 4) : Y i ∈ disc p (X i) := (mem_disc.mp hy).apply i
  refine ⟨disc_subset hx.1 (disc_anti mp (e 0)),
    disc_subset hx.2.1 (disc_anti mp (e 1)), ?_, disc_subset hx.2.2.2 (disc_anti wp (e 3))⟩
  exact (h.slope_to_disc (e 3) ht).mpr
    (disc_subset (mem_disc.mpr (h.slope_mem_disc.mp hx.2.2.1)) (disc_anti zp (e 2)))

theorem wide (h : Grid σ w) (X : K4) : WideZ (shadowBox σ m w t z X) := by
  obtain ⟨q, ht⟩ := exists_price t
  let p := max (max m w) (max z (z-q))
  have mp : m ≤ p := le_max_of_le_left (le_max_left ..)
  have wp : w ≤ p := le_max_of_le_left (le_max_right ..)
  have zp : z ≤ p := le_max_of_le_right (le_max_left ..)
  have eq : z-p ≤ q := sub_le_comm.mpr (le_max_of_le_right (le_max_right ..))
  exact ⟨p, fun _ => h.disc_subset_box mp wp zp (ht.mono eq)⟩

end Grid

/-! ## Tube algebra -/

variable [Arcs A] {f g : K4 → A}

namespace Tube

theorem mono (hf : Tube σ m w t z f) {m' w' z'} (hm : m ≤ m') (hw : w ≤ w') (hz : z ≤ z') :
    Tube σ m' w' t z' f :=
  fun X => (hf X).mono fun _ h =>
    ⟨disc_anti hm h.1, disc_anti hm h.2.1, disc_anti hz h.2.2.1, disc_anti hw h.2.2.2⟩

theorem center (hf : Tube σ m w t z f) {t' : K} (ht : t' ∈ disc z t) :
    Tube σ m w t' z f :=
  fun X => (hf X).mono fun _ h =>
    ⟨h.1, h.2.1, disc_subset ht h.2.2.1, h.2.2.2⟩

theorem congr (hf : Tube σ m w t z f)
    (e : ∀ X, slope σ X ∈ disc z t → f X = g X) :
    Tube σ m w t z g :=
  fun X => (hf X).congr fun Y h => e Y h.2.2.1

theorem const (a : A) : Tube σ m w t z (fun _ => a) :=
  fun _ => .const _

theorem zero [Zero A] : Tube σ m w t z (0 : K4 → A) := .const _

theorem coord (i : Fin 4) : Tube σ m w t z (fun X => X i) :=
  fun _ => Hol.id.apply i

theorem angle {c : K → A} (h : ∀ u, Hol c (disc w u)) :
    Tube σ m w t z (fun X => c (X 3)) :=
  fun X => (h (X 3)).comp (Hol.id.apply _) (fun _ h => h.2.2.2)

variable {B : Type} [Arcs B]

theorem post (hf : Tube σ m w t z f) {g : A → B} (hg : Hol g Set.univ) :
    Tube σ m w t z (fun X => g (f X)) :=
  fun X => hg.comp_univ (hf X)

theorem pair (hf : Tube σ m w t z f) {g : K4 → B} (hg : Tube σ m w t z g) :
    Tube σ m w t z (fun X => (f X, g X)) :=
  fun X => (hf X).pair (hg X)

theorem fst {f : K4 → A × B} (hf : Tube σ m w t z f) :
    Tube σ m w t z (fun X => (f X).1) :=
  fun X => (hf X).fst

theorem snd {f : K4 → A × B} (hf : Tube σ m w t z f) :
    Tube σ m w t z (fun X => (f X).2) :=
  fun X => (hf X).snd

section
variable {ι κ : Type} {E : ι → Type} [∀ i, Arcs (E i)]

theorem apply {f : K4 → ∀ i, E i} (hf : Tube σ m w t z f) (i : ι) :
    Tube σ m w t z (fun X => f X i) :=
  fun X => (hf X).apply i

theorem pi {f : K4 → ∀ i, E i} (hf : ∀ i, Tube σ m w t z (fun X => f X i)) :
    Tube σ m w t z f :=
  fun X => hol_pi_iff.mpr fun i => hf i X

theorem entry {f : K4 → Matrix ι κ A} (hf : Tube σ m w t z f) (i j) :
    Tube σ m w t z (fun X => f X i j) :=
  apply (apply hf i) j

theorem matrix {f : K4 → Matrix ι κ A} (hf : ∀ i j, Tube σ m w t z (fun X => f X i j)) :
    Tube σ m w t z f :=
  pi (fun i => pi (hf i))

end

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem neg (hf : Tube σ m w t z f) : Tube σ m w t z (-f) :=
  fun X => (hf X).neg

theorem add (hf : Tube σ m w t z f) (hg : Tube σ m w t z g) : Tube σ m w t z (f + g) :=
  fun X => (hf X).add (hg X)

theorem sub (hf : Tube σ m w t z f) (hg : Tube σ m w t z g) : Tube σ m w t z (f - g) :=
  fun X => (hf X).sub (hg X)

theorem linear (hf : Tube σ m w t z f) (L : A →ₗ[K] B) :
    Tube σ m w t z (fun X => L (f X)) :=
  fun X => (hf X).linear L

theorem sum {ι : Type*} {f : K4 → ι → A} {S : Finset ι}
    (hf : ∀ i ∈ S, Tube σ m w t z (fun X => f X i)) :
    Tube σ m w t z (fun X => ∑ i ∈ S, f X i) :=
  fun X => Hol.sum fun i hi => hf i hi X

/-- Pointwise limits. -/
theorem limit [ArcTheory] {f : ℕ → K4 → A} (hf : ∀ n, Tube σ m w t z (f n))
    (hg : ∀ X, slope σ X ∈ disc z t → Convs (fun n => f n X) (g X)) :
    Tube σ m w t z g :=
  fun X _ a d => arc_of_convs (fun n => hf n X a d)
    (fun _ ht => hg _ (d ht).2.2.1)

end

section
variable [Ring A] [Module K A] [Prices A] [Cart A]

theorem smul [Module A B] [IsScalarTower K A B] [SMulCommClass K A B]
    (hf : Tube σ m w t z f) {g : K4 → B} (hg : Tube σ m w t z g) :
    Tube σ m w t z (fun X => f X • g X) :=
  fun X => (hf X).smul' (hg X)

variable [IsScalarTower K A A] [SMulCommClass K A A]

theorem mul (hf : Tube σ m w t z f) (hg : Tube σ m w t z g) :
    Tube σ m w t z (fun X => f X * g X) :=
  hf.smul hg

theorem pow (hf : Tube σ m w t z f) (n : ℕ) :
    Tube σ m w t z (fun X => f X ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

end

theorem div [ArcTheory] [Field A] [Module K A] [Prices A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A] [PriceOne A] [PriceMul A] [PriceInv A]
    {p : ℝ} (hf : Tube σ m w t z f) (hg : Tube σ m w t z g)
    (hp : ∀ X, slope σ X ∈ disc z t → ExactPrice p (g X)) :
    Tube σ m w t z (fun X => f X / g X) :=
  fun X => (hf X).div (hg X) fun Y h => hp Y h.2.2.1

theorem ofK {f : K4 → K} (hf : Tube σ m w t z f) :
    Tube σ m w t z (fun X => (f X : KC)) :=
  hf.linear (Algebra.linearMap K KC)

theorem conjKC {f : K4 → KC} (hf : Tube σ m w t z f) :
    Tube σ m w t z (fun X => conj (f X)) :=
  hf.linear (starLinearEquiv K (A := KC)).toLinearMap

end Tube

theorem Grid.tube_slope [ArcTheory] (h : Grid σ w) : Tube σ m w t z (slope σ) :=
  (Tube.coord 2).div (.angle h.uniform.hol) (fun _ _ => h.exact _)

theorem Tube.pitch [ArcTheory] (h : Grid σ w) {f : K → A} (hf : Hol f (disc z t)) :
    Tube σ m w t z (fun X => f (slope σ X)) :=
  fun X => hf.comp (h.tube_slope X) (fun _ g => g.2.2.1)

/-! ## Cone: restriction and extension -/

theorem cone_one : Cone 1 w t z f ↔ ∀ u, Hol (onSlice f) (disc z t ×ˢ disc w u) := by
  rw [Cone, onSkew_one]

theorem shell_iff : Shell w z f ↔ ∀ t, Cone 1 w t z f :=
  forall_congr' fun _ => cone_one.symm

theorem fine_iff [Request] [Design] [Forecast] {s : Stage} :
    Fine s f t z ↔ Cone s.ξ s.bandN t z f :=
  Iff.rfl

theorem Tube.cone (hf : Tube σ m w t z f) (h : Grid σ w) : Cone σ w t z f := by
  intro u
  refine Hol.comp (f := fun p : K × K => section4 (p.1 * σ p.2) p.2) (hf (section4 t u)) ?_ ?_
  · have k : Hol (fun p => σ p.2) (disc z t ×ˢ disc w u) :=
      (h.uniform.hol u).comp Hol.id.snd (fun _ hx => hx.2)
    refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.id.fst.mul k
    · exact Hol.id.snd
  · exact fun _ hp => ⟨mem_disc_self, mem_disc_self, h.slope_section4 _ _ ▸ hp.1, hp.2⟩

/-- Tube width for a stationary field from its cone width. -/
theorem Cone.tube_still [ArcTheory] (hf : Cone σ w t z f) (h : Grid σ w)
    (hf₀ : Still f) : Tube σ m w t z f :=
  fun X => ((hf (X 3)).comp ((h.tube_slope X).pair (Hol.id.apply _))
    (fun _ g => g.2.2)).congr fun Y _ => by
      change onSkew σ f (slope σ Y, Y 3) = f Y
      rw [onSkew, h.slope_mul, onSlice, hf₀.section_eq]

theorem tube_ph [ElemTheory] {l : Label} (hb : Price (-m) l.b) (hq : Price (-m) l.q) (k : K) :
    Tube σ m w t z (fun X => ph l (X 0) (X 1) k) := by
  let a (X : K4) := l.b * X 0 + l.q * X 1 + 2 * K.pi * (l.ell * k)
  have ha : Tube σ m w t z a :=
    .add (.add (.mul (.const _) (.coord 0)) (.mul (.const _) (.coord 1))) (.const _)
  intro X
  apply (hol_phase (a X)).comp (ha X)
  intro Y hy
  rw [mem_disc]
  unfold a
  rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mul_sub, ← mul_sub]
  simpa only [neg_add_cancel] using
    (hb.mul_high (mem_disc.mp hy.1)).add (hq.mul_high (mem_disc.mp hy.2.1))

section
variable [ArcTheory] [ElemTheory]
  [AddCommGroup A] [Module K A] [Prices A] [Cart A]
  [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]

theorem Cone.tube (hf : Cone σ w t z f) (h : Grid σ w)
    {l : Label} (hf₀ : Flo l f) (hb : Price (-m) l.b) (hq : Price (-m) l.q) :
    Tube σ m w t z f := by
  have hv : Tube σ m w t z (fun X => onSkew σ f (slope σ X, X 3)) :=
    fun X => (hf (X 3)).comp ((h.tube_slope X).pair (Hol.id.apply _)) (fun _ g => g.2.2)
  refine ((tube_ph hb hq 0).smul hv).congr fun Y _ => ?_
  rw [onSkew, h.slope_mul]
  exact (hf₀.from_section Y).symm

end

/-! ## Derivatives

The estimate at fixed pitch only needs prices at that same pitch. Thus
one may use it uniformly on a pitch set without knowing that the
normal discs stay in the set.
-/

theorem mem_shadowBox {X : K4} (hx : slope σ X ∈ disc z t) :
    X ∈ shadowBox σ m w t z X :=
  ⟨mem_disc_self, mem_disc_self, hx, mem_disc_self⟩

theorem Tube.holAt (hf : Tube σ m w t z f) (h : Grid σ w)
    {X : K4} (hx : slope σ X ∈ disc z t) :
    HolAt f X :=
  (hf X).atZ ((h.wide X).near (mem_shadowBox hx))

section
variable [ArcTheory] [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem Tube.diff (hf : Tube σ m w t z f) (h : Grid σ w) (v : K4) :
    Tube σ m w t z (fun X => difZ f X v) :=
  fun X => (hf X).hol_difZ_const (h.wide X) v

theorem Tube.D (hf : Tube σ m w t z f) (h : Grid σ w) (i : Fin 4) :
    Tube σ m w t z (Cal.D i f) :=
  hf.diff h (Pi.single i 1)

theorem Cone.D [ElemTheory] [Module KC A] [IsScalarTower K KC A] [SMulCommClass K KC A]
    (hf : Cone σ w t z f) (h : Grid σ w) {l : Label} (hf₀ : Flo l f) (i : Fin 4) :
    Cone σ w t z (Cal.D i f) := by
  obtain ⟨p, hb⟩ := exists_price l.b
  obtain ⟨q, hq⟩ := exists_price l.q
  refine ((hf.tube (m := -min p q) h hf₀ ?_ ?_).D h i).cone h
  · simpa only [neg_neg] using hb.mono (min_le_left p q)
  · simpa only [neg_neg] using hq.mono (min_le_right p q)

namespace Tube

variable {p : ℝ} {X : K4}

private theorem price_D_of_maps (hf : Tube σ m w t z f) {i : Fin 4} {b : ℝ}
    (hm : ∀ Y : K4, Y i ∈ disc b (X i) → (∀ j, j ≠ i → Y j = X j) →
      Y ∈ shadowBox σ m w t z X ∧ Price p (f Y)) :
    Price (p-b) (Cal.D i f X) := by
  let v : K4 := Pi.single i 1
  have good (a : K) (ha : a ∈ delta) :=
    hm (X + a • mon b • v) (by
      change X i + a * (mon b * v i) ∈ _
      rw [show v i = 1 from Pi.single_eq_same .., mul_one]
      exact add_mem_disc (by
        simpa only [zero_add] using (mem_delta.mp ha).mul_price (Price.mon b))) (by
        intro j hj
        change X j + a * (mon b * v j) = _
        rw [show v j = 0 from Pi.single_eq_of_ne hj _, mul_zero, mul_zero, add_zero])
  rw [Cal.D_zoom, sub_eq_add_neg]
  apply price_difZ_of_arc_scaled
  · rw [neg_neg]
    exact hf X (.line _ _) fun _ ha => (good _ ha).1
  · rw [neg_neg]
    exact fun a ha => (good a ha).2

theorem price_radial (hf : Tube σ m w t z f) (h : Grid σ w)
    (hx : slope σ X ∈ disc z t) (hp : ∀ Y, slope σ Y ∈ disc z t → Price p (f Y)) :
    Price (p-z) (Cal.D 2 f X) := by
  refine hf.price_D_of_maps fun Y hy e => ?_
  have ey := disc_subset hx ((h.slope_of_same (e 3 (by decide))).mpr hy)
  refine ⟨⟨?_, ?_, ey, ?_⟩, hp Y ey⟩ <;> rw [e _ (by decide)] <;> exact mem_disc_self

theorem price_toric (hf : Tube σ m w t z f)
    (hx : slope σ X ∈ disc z t) (hp : ∀ Y, slope σ Y = slope σ X → Price p (f Y))
    {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    Price (p-m) (Cal.D i f X) := by
  refine hf.price_D_of_maps fun Y hy e => ?_
  have eq : slope σ Y = slope σ X := by
    unfold slope
    rw [e 2 (by rcases hi with rfl | rfl <;> decide), e 3 (by rcases hi with rfl | rfl <;> decide)]
  refine ⟨?_, hp Y eq⟩
  rcases hi with rfl | rfl
  · refine ⟨hy, ?_, eq.symm ▸ hx, ?_⟩ <;> rw [e _ (by decide)] <;> exact mem_disc_self
  · refine ⟨?_, hy, eq.symm ▸ hx, ?_⟩ <;> rw [e _ (by decide)] <;> exact mem_disc_self

theorem price_angle (hf : Tube σ m w t z f) (h : Grid σ w)
    (hx : slope σ X ∈ disc z t) (hp : ∀ Y, slope σ Y = slope σ X → Price p (f Y)) :
    Price (p-w) (Cal.D 3 f X + (slope σ X * difZ σ (X 3) 1) • Cal.D 2 f X) := by
  let P (u : K) : K4 := ![X 0, X 1, slope σ X * σ u, u]
  have base : P (X 3) = X := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h.slope_mul _
    · rfl
  have slope_p (u : K) : slope σ (P u) = slope σ X :=
    mul_div_cancel_right₀ _ (h.ne u)
  have hol : Hol P (disc w (X 3)) := by
    refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact Hol.const (X 0)
    · exact Hol.const (X 1)
    · exact (Hol.const (slope σ X)).mul (h.uniform.hol (X 3))
    · exact Hol.id
  have maps : Set.MapsTo P (disc w (X 3)) (shadowBox σ m w t z X) :=
    fun u hu => ⟨mem_disc_self, mem_disc_self, (slope_p u).symm ▸ hx, hu⟩
  have dp : difZ P (X 3) 1 =
      Pi.single 3 1 + (slope σ X * difZ σ (X 3) 1) • (Pi.single 2 1 : K4) := by
    ext i
    rw [← (hol.at_disc mem_disc_self).difZ_apply]
    fin_cases i
    · change difZ (fun _ => X 0) _ _ = _
      simp
    · change difZ (fun _ => X 1) _ _ = _
      simp
    · change difZ (fun u => slope σ X • σ u) _ _ = _
      rw [(h.uniform.holAt _).difZ_const_smul]
      simp
    · change difZ (fun u => u) _ _ = _
      simp
  have fx := hf.holAt h hx
  have fp : HolAt f (P (X 3)) := base.symm ▸ fx
  have g := ((hf X).comp hol maps).price_difZ_disc
    (fun u _ => hp _ (slope_p u)) mem_disc_self (Price.one (A := K))
  rw [add_zero, fp.difZ_comp (hol.at_disc mem_disc_self), base, dp, fx.difZ_dir_add,
    fx.difZ_dir_smul] at g
  exact g

end Tube

end

/-! ## Straight and sloping widths -/

section
variable {x : K} {p : ℝ}

theorem tube_one_iff : Tube 1 m w x z f ↔
    ∀ X : K4, Hol f (box ![m,m,z,w] ![X 0, X 1, x, X 3]) := by
  have e (X : K4) : shadowBox 1 m w x z X = box ![m,m,z,w] ![X 0, X 1, x, X 3] := by
    ext Y
    unfold shadowBox
    rw [Set.mem_ofPred, slope_one]
    constructor
    · rintro ⟨a,b,c,d⟩ i
      fin_cases i
      · exact a
      · exact b
      · exact c
      · exact d
    · exact fun g => ⟨g 0, g 1, g 2, g 3⟩
  simp only [Tube, e]

theorem Tube.hol_disc (hf : Tube σ m w t z f) (h : Grid σ w)
    (mp : m ≤ p) (wp : w ≤ p) (zp : z ≤ p) (ht : Price (z-p) t)
    {X} (hx : slope σ X ∈ disc z t) : Hol f (disc p X) :=
  (hf X).mono (h.disc_subset_box mp wp zp ht (mem_shadowBox hx))

theorem Tube.hol_disc_one (hf : Tube 1 m w x z f)
    (mp : m ≤ p) (wp : w ≤ p) (zp : z ≤ p)
    {X : K4} (hx : X 2 ∈ disc z x) : Hol f (disc p X) :=
  (hf X).mono fun Y hy =>
    let e (i : Fin 4) : Y i ∈ disc p (X i) := (mem_disc.mp hy).apply i
    ⟨disc_anti mp (e _), disc_anti mp (e _), (slope_one Y).symm ▸ disc_subset hx (disc_anti zp (e _)),
     disc_anti wp (e _)⟩

theorem tube_one_of_disc (hf : ∀ X : K4, X 2 = x → Hol f (disc p X))
    (mp : p ≤ m) (wp : p ≤ w) (zp : p ≤ z) :
    Tube 1 m w x z f := by
  refine tube_one_iff.mpr fun X => (hf ![X 0, X 1, x, X 3] rfl).mono fun Y hy => ?_
  rw [mem_disc, high_pi_iff]
  refine fun i => (hy i).mono ?_
  fin_cases i <;> assumption

theorem tube_from_straight (h : Grid σ w)
    (hf : ∀ u, Tube 1 m w (t * σ u) p f) (ht : Price (p-w) t) (zp : p ≤ z) :
    Tube σ m w t z f := by
  intro X
  refine (hf (X 3) X).mono fun Y hy => ⟨hy.1, hy.2.1, ?_, hy.2.2.2⟩
  rw [slope_one]
  exact (h.slope_to_disc hy.2.2.2 ht).mp (disc_anti zp hy.2.2.1)

theorem tube_to_straight (h : Grid σ w)
    (hf : ∀ u, Tube σ m w (x / σ u) p f) (hx : Price (p-w) x) (zp : p ≤ z) :
    Tube 1 m w x z f := by
  intro X
  refine (hf (X 3) X).mono fun Y hy => ⟨hy.1, hy.2.1, ?_, hy.2.2.2⟩
  have ht : Price (p-w) (x / σ (X 3)) := by
    simpa only [sub_zero] using hx.div (h.exact (X 3)).low
  rw [h.slope_to_disc hy.2.2.2 ht, div_mul_cancel₀ _ (h.ne _), ← slope_one Y]
  exact disc_anti zp hy.2.2.1

theorem tube_of_uniform {R : Type} [Reps A R] (h : Grid σ w)
    (hf : UniformZ p f) (mp : p ≤ m) (wp : p ≤ w) (zp : p ≤ z)
    (ht : Price (p-w) t) :
    Tube σ m w t z f :=
  tube_from_straight h
    (fun _ => tube_one_of_disc (fun _ _ => hf.hol _) mp wp le_rfl)
    ht zp

theorem uniform_of_tubes {R : Type} [Zero A] [Reps A R] (h : Grid σ w)
    (hl : Lifts f) (mp : m ≤ p) (wp : w ≤ p) (zp : z ≤ p)
    (hf : ∀ X, f X ≠ 0 → Price (z-p) (X 2) ∧ Tube σ m w (slope σ X) z f) :
    UniformZ p f := by
  refine ⟨hl, fun X => ?_⟩
  by_cases hX : ∀ Y ∈ disc p X, f Y = 0
  · exact (Hol.const 0).congr fun Y hy => (hX Y hy).symm
  push Not at hX
  obtain ⟨Y, hY, hy⟩ := hX
  obtain ⟨ht, g⟩ := hf Y hy
  exact (g.hol_disc h mp wp zp (h.price_slope_iff.mpr ht) (X := Y) mem_disc_self).center
    (mem_disc.mp hY).sub_symm

theorem reg_of_tubes {R : Type} [Zero A] [Reps A R] (h : Grid σ w)
    (hl : Lifts f) (hs : Short f) (hf : ∀ t, Tube σ m w t z f) : Reg f := by
  obtain ⟨q, hs⟩ := hs
  let p := max (max m w) (max z (z-q))
  have mp : m ≤ p := le_max_of_le_left (le_max_left ..)
  have wp : w ≤ p := le_max_of_le_left (le_max_right ..)
  have zp : z ≤ p := le_max_of_le_right (le_max_left ..)
  have eq : z-p ≤ q := sub_le_comm.mpr (le_max_of_le_right (le_max_right ..))
  exact ⟨p, uniform_of_tubes h hl mp wp zp fun X hx => ⟨(hs X hx).mono eq, hf _⟩⟩

end

/-! ## Reversal and dilations -/

theorem Grid.slope_rev (h : Grid σ w) (X : K4) :
    slope σ (rev X) = slope σ X := by
  change X 2 / σ (-X 3) = X 2 / σ (X 3)
  rw [h.even _]

private theorem neg_mem {x y : K} (hy : y ∈ disc w x) : -y ∈ disc w (-x) := by
  rw [mem_disc, neg_sub_neg]
  exact (mem_disc.mp hy).sub_symm

theorem Tube.rev_comp (hf : Tube σ m w t z f) (h : Grid σ w) :
    Tube σ m w t z (fun X => f (rev X)) := by
  intro X
  refine (hf (rev X)).comp ?_ fun Y hy => ⟨neg_mem hy.1, neg_mem hy.2.1, ?_, neg_mem hy.2.2.2⟩
  · refine hol_pi_iff.mpr fun i => ?_
    fin_cases i
    · exact (Hol.id.apply 0).neg
    · exact (Hol.id.apply 1).neg
    · exact Hol.id.apply 2
    · exact (Hol.id.apply 3).neg
  · rw [h.slope_rev]; exact hy.2.2.1

theorem Tube.bar {f : MF} (hf : Tube σ m w t z f) : Tube σ m w t z (bar f) :=
  .matrix fun i j => (hf.entry i j).conjKC

theorem Tube.revF [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    {f : K4 → Matrix (Fin 4) (Fin 4) A}
    (hf : Tube σ m w t z f) (h : Grid σ w) :
    Tube σ m w t z (revF f) :=
  .matrix fun i j => (Tube.const (revWeight i * revWeight j)).smul ((hf.rev_comp h).entry i j)

theorem slope_dil (a : K) (X : K4) :
    slope σ (dil a X) = a * slope σ X := by
  change a * X 2 / σ (1 * X 3) = a * (X 2 / σ (X 3))
  rw [one_mul, mul_div_assoc]

private theorem mul_mem {x y a : K} {q : ℝ}
    (ha : Price q a) (hw : w ≤ q + z) (hy : y ∈ disc z x) : a*y ∈ disc w (a*x) := by
  rw [mem_disc, ← mul_sub]
  exact (ha.mul_high (mem_disc.mp hy)).mono hw

section
variable {a : K} {q m' z' : ℝ}

theorem Tube.dilate (hf : Tube σ m w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') (hm : m ≤ q+m')
    (hu : m ≤ 2*q+m' ∨ ∀ X, f (Function.update X 1 0) = f X) :
    Tube σ m' w t z' (fun X => f (dil a X)) := by
  have d : Hol (dil a) Set.univ := hol_pi_iff.mpr fun i => (Hol.const _).mul (Hol.id.apply i)
  rcases hu with hu|hu
  · intro X
    refine (hf (dil a X)).comp (d.mono (Set.subset_univ _)) fun Y hy =>
      ⟨mul_mem ha hm hy.1, mul_mem (ha.pow 2) (by simpa using hu) hy.2.1, ?_, ?_⟩
    · rw [slope_dil]
      exact mul_mem ha hz hy.2.2.1
    · change 1 * Y 3 ∈ disc w (1 * X 3)
      simpa only [one_mul] using hy.2.2.2
  · let e (X : K4) := Function.update (dil a X) 1 0
    have he : Hol e Set.univ := by
      refine hol_pi_iff.mpr fun i => ?_
      by_cases hi : i = 1
      · simp only [e, hi, Function.update_self]
        exact .const _
      · simp only [e, Function.update_of_ne hi]
        exact d.apply i
    intro X
    refine ((hf (e X)).comp (he.mono (Set.subset_univ _)) ?_).congr fun Y _ => hu (dil a Y)
    intro Y hy
    have es : slope σ (e Y) = slope σ (dil a Y) := rfl
    refine ⟨mul_mem ha hm hy.1, mem_disc_self, ?_, ?_⟩
    · rw [es, slope_dil]
      exact mul_mem ha hz hy.2.2.1
    · change 1 * Y 3 ∈ disc w (1 * X 3)
      simpa only [one_mul] using hy.2.2.2

theorem Cone.dilate (hf : Cone σ w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') :
    Cone σ w t z' (fun X => f (dil a X)) := by
  intro u
  have e : onSkew σ (fun X => f (dil a X)) =
      fun p => onSkew σ f (a*p.1, p.2) := by
    funext p
    change f (dil a (section4 (p.1 * σ p.2) p.2)) =
      f (section4 (a * p.1 * σ p.2) p.2)
    apply congrArg
    ext i
    fin_cases i
    · exact mul_zero _
    · exact mul_zero _
    · exact (mul_assoc _ _ _).symm
    · exact one_mul _
  rw [e]
  exact (hf u).comp (((Hol.const a).mul Hol.id.fst).pair Hol.id.snd)
    (fun _ h => ⟨mul_mem ha hz h.1,h.2⟩)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
variable {f : K4 → Matrix (Fin 4) (Fin 4) A}

theorem Tube.penF (hf : Tube σ m w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') (hm : m ≤ q+m')
    (hu : m ≤ 2*q+m' ∨ ∀ X, f (Function.update X 1 0) = f X) :
    Tube σ m' w t z' (penF a f) :=
  .matrix fun i j => (Tube.const (dilWeight a i * dilWeight a j / a ^ 2)).smul
    ((hf.dilate ha hz hm hu).entry i j)

theorem Cone.penF (hf : Cone σ w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') :
    Cone σ w t z' (penF a f) := by
  intro u
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  exact (Hol.const (dilWeight a i * dilWeight a j / a ^ 2)).smul
    (((hf.dilate ha hz u).apply i).apply j)

theorem Tube.penDen (hf : Tube σ m w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') (hm : m ≤ q+m')
    (hu : m ≤ 2*q+m' ∨ ∀ X, f (Function.update X 1 0) = f X) :
    Tube σ m' w t z' (penDen a f) :=
  .matrix fun i j => (Tube.const (a ^ 4 / (dilWeight a i * dilWeight a j))).smul
    ((hf.dilate ha hz hm hu).entry i j)

theorem Cone.penDen (hf : Cone σ w (a*t) z f)
    (ha : Price q a) (hz : z ≤ q+z') :
    Cone σ w t z' (penDen a f) := by
  intro u
  refine hol_pi_iff.mpr fun i => hol_pi_iff.mpr fun j => ?_
  exact (Hol.const (a ^ 4 / (dilWeight a i * dilWeight a j))).smul
    (((hf.dilate ha hz u).apply i).apply j)

end

/-! ## Normal lines -/

open Function (update)

theorem liftsOn_update {D R : Type} [Reps D R] {U : Set D} {X : D → K4} {a : D → K}
    (hX : LiftsOn X U) (i : Fin 4) (ha : LiftsOn a U) :
    LiftsOn (fun d => update (X d) i (a d)) U := by
  refine .pi fun j => ?_
  by_cases h : j = i
  · simpa only [h, Function.update_self]
  · simpa only [Function.update_of_ne h] using hX.apply j

theorem arc_update {X : K → K4} {a : K → K}
    (hX : Arc X) (i : Fin 4) (ha : Arc a) :
    Arc (fun d => update (X d) i (a d)) := by
  intro j
  by_cases h : j = i
  · simpa only [h, Function.update_self]
  · simpa only [Function.update_of_ne h] using hX.apply j

theorem shift_normal (X : K4) (x t : K) :
    update X 2 x + t • (Pi.single 2 1 : K4) = update X 2 (x+t) := by
  ext i
  by_cases h : i = 2 <;> simp [h]

theorem slope_update (σ : K → K) (X : K4) (x : K) :
    slope σ (update X 2 x) = x / σ (X 3) :=
  rfl

omit [Arcs A] in
theorem lifts_normal {R : Type} [Reps A R] (hf : Lifts f) (X : K4) :
    Lifts (fun x => f (update X 2 x)) :=
  (liftsOn_update (.const _) 2 .id).post hf

variable [AddCommGroup A] [Module K A] [Prices A]

variable [Cart A]

omit [Arcs A] [Cart A] in
theorem normal_hasDifZ_iff {X : K4} {x : K} {a : A} :
    HasDifZ (fun x => f (update X 2 x)) x 1 a ↔
    HasDifZ f (update X 2 x) (Pi.single 2 1) a := by
  simp only [HasDifZ, shift_normal, smul_eq_mul, mul_one]

theorem normal_hasDifZ [ArcTheory] {X : K4} {x : K}
    (h : HolAt f (update X 2 x)) :
    HasDifZ (fun x => f (update X 2 x)) x 1 (Cal.D 2 f (update X 2 x)) :=
  normal_hasDifZ_iff.mpr (h.hasDifZ _)

/-- Normal primitive from pitch `r`. -/
def stitch (σ : K → K) (r : K) (f : K4 → A) (X : K4) : A :=
  ∫ᶻ x, f (update X 2 x) ∂(boxZ (r * σ (X 3)) (X 2))

variable {r : K}

theorem stitch_update (X : K4) (x : K) :
    stitch σ r f (update X 2 x) =
      ∫ᶻ y, f (update X 2 y) ∂(boxZ (r * σ (X 3)) x) := by
  simp [stitch]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem stitch_linear (σ : K → K) (r : K) (f : K4 → A) (L : A →ₗ[K] B) (X : K4) :
    stitch σ r (fun X => L (f X)) X = L (stitch σ r f X) := by
  rw [stitch, stitch, map_integralZ]

theorem stitch_add (σ : K → K) (r : K) (f g : K4 → A) :
    stitch σ r (f+g) = stitch σ r f + stitch σ r g :=
  funext fun X => integralZ_add _ (fun x => f (update X 2 x)) _

theorem stitch_sub (σ : K → K) (r : K) (f g : K4 → A) :
    stitch σ r (f-g) = stitch σ r f - stitch σ r g :=
  funext fun X => integralZ_sub _ (fun x => f (update X 2 x)) _

theorem stitch_smul {C : Type} [Ring C] [Module C A] [SMulCommClass K C A]
    (σ : K → K) (r : K) (c : C) (f : K4 → A) :
    stitch σ r (c • f) = c • stitch σ r f :=
  funext fun X => stitch_linear σ r f (c • (LinearMap.id : A →ₗ[K] A)) X

theorem stitch_eq_zero {X : K4} (hx : X 2 = r * σ (X 3)) :
    stitch σ r f X = 0 := by
  rw [stitch, ← hx]
  refine (integralZ_congr (g := fun _ => f X) ?_).trans ?_
  · intro x hx
    rw [boxZ_set_k, Set.uIcc_self, Set.mem_singleton_iff] at hx
    simp only [hx, Function.update_eq_self]
  · rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]

theorem stitch_flo [Module KC A] [SMulCommClass K KC A]
    (h : Grid σ w) (r : K) {l : Label} (hf : Flo l f) :
    Flo l (stitch σ r f) := by
  intro X y u k hk
  let c := ph l y u k
  rw [show c • stitch σ r f X = stitch σ r (c • f) X by rw [stitch_smul, Pi.smul_apply]]
  unfold stitch
  rw [show σ ((X + shift4 y u k) 3) = σ (X 3) from h.periodic _ _ hk,
      show (X + shift4 y u k) 2 = X 2 from add_zero _]
  refine integralZ_congr fun x _ => ?_
  have e : update (X + shift4 y u k) 2 x = update X 2 x + shift4 y u k := by
    ext i
    by_cases hi : i = 2
    · subst i; exact (add_zero x).symm
    · rw [Pi.add_apply, Function.update_of_ne hi, Function.update_of_ne hi]; rfl
  rw [e]
  exact hf _ _ _ _ hk

variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [IntegrationTheory]

theorem D_stitch (σ : K → K) (r : K) (hf : Lifts f) : Cal.D 2 (stitch σ r f) = f := by
  funext X
  have h : HasDifZ (fun x => stitch σ r f (update X 2 x)) (X 2) 1 (f (update X 2 (X 2))) := by
    simp only [stitch_update]
    exact hasDifZ_primitive (lifts_normal hf X) (Set.subset_univ _) .univ
  rw [normal_hasDifZ_iff, Function.update_eq_self] at h
  rw [Cal.D_zoom]; exact h.difZ

theorem stitch_split (σ : K → K) (r t : K) (hf : Lifts f) (X : K4) :
    stitch σ r f (update X 2 (t * σ (X 3))) + stitch σ t f X = stitch σ r f X := by
  rw [stitch_update]
  exact boxZ_add_k ((lifts_normal hf X).mono (Set.subset_univ _))

theorem liftsOn_stitch_eval {D T : Type} [Reps D T] {U : Set D}
    {f : D → K4 → A} (hf : Rows f U)
    (h : Lifts σ) {r : D → K} (hr : LiftsOn r U)
    {X : D → K4} (hX : LiftsOn X U) :
    LiftsOn (fun d => stitch σ (r d) (f d) (X d)) U := by
  refine liftsOn_boxZ (f := fun d x => f d (update (X d) 2 x))
    (hr.mul ((hX.apply 3).post h)) (hX.apply 2) ?_
  exact hf.comp (LiftsOn.id.fst.pair
    (liftsOn_update (hX.comp LiftsOn.id.fst (fun _ h => h.1)) 2 LiftsOn.id.snd))
    (fun _ h => ⟨h.1, trivial⟩)

theorem rows_stitch {D T : Type} [Reps D T] {U : Set D} {r : D → K}
    (h : Lifts σ) (hr : LiftsOn r U)
    {f : D → K4 → A} (hf : Rows f U) :
    Rows (fun d => stitch σ (r d) (f d)) U :=
  liftsOn_stitch_eval (f := fun p : D × K4 => f p.1)
    (hf.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) fun _ h => ⟨h.1.1,trivial⟩)
    h (hr.comp LiftsOn.id.fst (fun _ h => h.1)) LiftsOn.id.snd

theorem lifts_stitch (h : Lifts σ) (r : K) (hf : Lifts f) :
    Lifts (stitch σ r f) :=
  liftsOn_stitch_eval (f := fun _ => f) (LiftsOn.post (p := f) LiftsOn.id.snd hf) h (.const r) .id

/-- On a test arc, interpolate from the lower endpoint. -/
private theorem arc_stitch (hl : Lifts f)
    {X : K → K4} (hX : Arc X)
    {a : K → K} (ha : Arc a)
    (hf : ∀ x : K, Price 0 x →
      Arc (fun u => f (update (X u) 2 (a u + (X u 2 - a u)*x)))) :
    Arc (fun u => ∫ᶻ x, f (update (X u) 2 x) ∂(boxZ (a u) (X u 2))) := by
  refine arc_boxZ ha (hX.apply 2)
    (fun _ _ => (lifts_normal hl _).mono (Set.subset_univ _)) (fun x hx => ?_)
  rw [unitZ_set_k] at hx
  refine hf x (Price.one.of_abs_le ?_)
  simpa only [abs_of_nonneg hx.1, abs_one] using hx.2

/-- Width for the primitive from a point in this pitch disc. -/
theorem Tube.stitch_here (hf : Tube σ m w t z f) (h : Grid σ w)
    (hl : Lifts f) :
    Tube σ m w t z (stitch σ t f) := by
  intro X Y hY dY
  let a (u : K) := t * σ (Y u 3)
  have ha : Arc a := (Arc.const _).mul (h.uniform.hol (X 3) (hY.apply 3)
    (fun _ hu => (dY hu).2.2.2))
  refine arc_stitch hl hY ha fun x hx =>
    hf X (arc_update hY 2 (ha.add (((hY.apply 2).sub ha).mul (.const x)))) ?_
  intro u hu
  obtain ⟨h₀, h₁, hx', h₃⟩ := dY hu
  refine ⟨h₀, h₁, h.slope_mem_disc.mpr ?_, h₃⟩
  change High z (a u + (Y u 2-a u)*x - a u)
  rw [add_sub_cancel_left]
  simpa only [add_zero] using (h.slope_mem_disc.mp hx').mul_price hx

/-- Width for the primitive from any pitch if the original field
additionally has *some* through-going tube widths, with the same
tangential rates. -/
theorem Tube.stitch_any (hf : Tube σ m w t z f) (h : Grid σ w)
    (hl : Lifts f) {q : ℝ} (hq : ∀ u, Tube σ m w u q f) (r : K) :
    Tube σ m w t z (stitch σ r f) := by
  let s (X : K4) := update X 2 (t * σ (X 3))
  suffices g : Tube σ m w t z (fun X => stitch σ r f (s X)) from
    (g.add (hf.stitch_here h hl)).congr fun X _ => stitch_split σ r t hl X
  intro X Y hY dY
  have hc (j : K) : Arc (fun u => j * σ (Y u 3)) := (Arc.const _).mul
    (h.uniform.hol (X 3) (hY.apply 3) (fun _ hu => (dY hu).2.2.2))
  have hs : Arc (fun u => s (Y u)) := arc_update hY 2 (hc t)
  refine arc_stitch hl hs (hc r) fun x _ =>
    hq (r + (t-r)*x) X (arc_update hs 2 ((hc r).add (((hs.apply 2).sub (hc r)).mul (.const x)))) ?_
  intro u hu
  obtain ⟨h₀, h₁, -, h₃⟩ := dY hu
  refine ⟨h₀, h₁, h.slope_mem_disc.mpr ?_, h₃⟩
  let v := σ (Y u 3)
  change High q (r*v + (t*v-r*v)*x - (r+(t-r)*x)*v)
  rw [← sub_mul, add_mul, mul_right_comm _ v, sub_self]
  exact .zero

/-- Width for the primitive on straight discs. -/
theorem uniform_stitch {p q : ℝ} (hf : UniformZ q f) (h : Grid σ w)
    (hr : Price (q-p) r) (qp : q ≤ p) (wp : w ≤ p) :
    UniformZ p (stitch σ r f) := by
  refine ⟨lifts_stitch h.uniform.lifts r hf.lifts, fun X Y hY dY => ?_⟩
  let a (Y : K4) := r * σ (Y 3)
  have ha : Arc (fun u => a (Y u)) := (Arc.const _).mul
    (h.uniform.hol (X 3) (hY.apply 3) fun _ hu =>
      disc_anti wp ((mem_disc.mp (dY hu)).apply 3))
  refine arc_stitch hf.lifts hY ha fun x hx => ?_
  let s (X : K4) := update X 2 (a X + (X 2 - a X)*x)
  refine hf.hol (s X) (arc_update hY 2 (ha.add (((hY.apply 2).sub ha).mul (.const x)))) ?_
  intro u hu
  change s (Y u) ∈ disc q (s X)
  rw [mem_disc, high_pi_iff]
  intro i
  rw [Pi.sub_apply]
  have e (i : Fin 4) : High p (Y u i - X i) := (mem_disc.mp (dY hu)).apply i
  by_cases hi : i = 2
  · subst i
    simp only [s, Function.update_self]
    rw [add_sub_add_comm, ← sub_mul, sub_sub_sub_comm (Y u 2)]
    have ea : High q (a (Y u) - a X) := by
      simpa only [a, sub_add_cancel, ← mul_sub] using hr.mul_high (h.high (e 3))
    exact ea.add (by simpa only [add_zero] using (((e 2).mono qp).sub ea).mul_price hx)
  · simpa only [s, Function.update_of_ne hi] using (e i).mono qp

theorem reg_stitch (hf : Reg f) (h : Grid σ w) (r : K) :
    Reg (stitch σ r f) := by
  obtain ⟨q, hf⟩ := hf
  obtain ⟨b, hr⟩ := exists_price r
  exact ⟨max (max w q) (q-b), uniform_stitch hf h
    (hr.mono (sub_le_comm.mpr (le_max_right ..)))
    (le_max_of_le_left (le_max_right ..)) (le_max_of_le_left (le_max_left ..))⟩

theorem stitch_D [ArcTheory] [TransferTheory] [FilterTheory]
    (σ : K → K) (r : K) (hf : Reg f) (X : K4) :
    stitch σ r (Cal.D 2 f) X = f X - f (update X 2 (r * σ (X 3))) := by
  simpa only [stitch, Function.update_eq_self] using integralZ_eq_sub (a := r * σ (X 3)) (b := X 2)
    ((lifts_normal hf.lifts X).mono (Set.subset_univ _))
    ((lifts_normal (hf.D 2).lifts X).mono (Set.subset_univ _))
    (fun _ _ => normal_hasDifZ (hf.holAt _))

theorem price_stitch [GenericTheory]
    (hl : Lifts f) {X : K4} {p q : ℝ} (hX : Price p (X 2 - r * σ (X 3)))
    (hf : ∀ x ∈ Set.uIcc (r * σ (X 3)) (X 2), Price q (f (update X 2 x))) :
    Price (p+q) (stitch σ r f X) := by
  unfold stitch
  refine price_integralZ_finite ?_ ((lifts_normal hl X).mono (Set.subset_univ _)) ?_
  · rwa [boxZ_mass_k]
  · rwa [boxZ_set_k]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
