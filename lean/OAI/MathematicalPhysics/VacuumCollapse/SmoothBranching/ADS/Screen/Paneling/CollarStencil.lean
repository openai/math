module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRibbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Pure

/-!
# The stenciled gradient

First compute the state differential (Gaussian side) for
directions with vanishing lapse and shift. We can represent this
functional by a density in the **bulk**, even though it involves
measurements made in frames on the screen. The essential ingredients
are

* transpose of powers of the sift operator;
* using angular tests which are wide;
* radial averaging (beads).

No transpose of calibration, reparametrization or Gaussian map
derivatives is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

/-! ## Sensitivity to bulk changes: decode level -/

/-- Final linear observation at time T. -/
def watt (M : Marks) (d : Dials) (x : KV 2) (k : Signal) (T : K) :
    Spectrum →ₗ[K] K where
  toFun A := Spectrum.dot
    (Spectrum.observe (turntable (-angle d T - M.step x 1)) A)
    (k (clock d T + M.step x 0))
  map_add' := by intros; rw [Spectrum.observe_add, Spectrum.add_dot]
  map_smul' := by intros; rw [Spectrum.observe_smul, Spectrum.smul_dot]; rfl

def wattage (N : Panel) (M : Marks) (d : Dials) (x : KV 2) (k : Signal)
    (T φ : K) (y : N.reader.Sample) :=
  ftn * (rev⁻¹ *
    watt M d x k T (Spectrum.observe (turntable (-φ)) (N.reader.decode y)))

theorem perform (N M c x k) :
    ribbon N M c x k =
      tour c.2 (fun T φ => wattage N M c.2 x k T φ (samples N c.2 c.1 T φ)) := by
  change ftn * (∫ᶻ T in 0..cycle, tempo c.2 T * watt M c.2 x k T (imageField N c T)) = _
  simp only [imageField, decoded, map_smul, map_integralZ, smul_eq_mul,
    tour_def, wattage, integralZ_const_mul, mul_left_comm _ ftn]

/-- On directions of zero lapse and shift; the knob's angular field
is irrelevant too. -/
def Flat (h : Pair) : Prop :=
  ∀ T, (h.2 T).2 = 0

theorem perform_flat (N M c x k) {h} (hf : Flat h) (s : K) :
    ribbon N M (c+s • h) x k =
      tour c.2 (fun T φ => wattage N M c.2 x k T φ (samples N c.2 (c.1+s • h.1) T φ)) := by
  rw [perform]
  have through (a : Dials) (g) :
      tour a (fun T φ => wattage N M a x k T φ (samples N a g T φ)) =
        let b := stripe (fun t => (a t).2)
        tour b (fun T φ => wattage N M b x k T φ (samples N b g T φ)) := rfl
  rw [through, through c.2]
  have e : (fun t => ((c+s • h).2 t).2) = (fun t => (c.2 t).2) := by
    funext t
    change (c.2 t).2 + s • (h.2 t).2 = _
    rw [hf, smul_zero, add_zero]
  rw [e]
  rfl

/-- The un-transposed differential integrand. -/
def increment (N : Panel) (M : Marks) (c : Pair) (x : KV 2) (k : Signal)
    (T φ : K) (y : N.reader.Sample) :=
  difZ (wattage N M c.2 x k T φ) (samples N c.2 c.1 T φ) y

variable {N : Panel} {M : Marks} {W : Profile N.q}
variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {x : X → KV 2} {k : X → Signal} {i : X}

variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory]

namespace Permit

variable (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x) (hk : Music M W S v k)
include L B hx hk

theorem power :
    ((mirror W S).prod (decodeTile N)).Cell (v - 8*life)
      (fun z => wattage N M (c z.1.1.1).2 (x z.1.1.1) (k z.1.1.1) z.1.1.2 z.1.2 z.2) := by
  have m : ((mirror W S).prod (decodeTile N)).Map (W.desk S)
      (fun z => z.1.1) := .comp .fst .fst
  have img := ((L.declination B hx).comp m).observe
    (((platen.comp minus_spin).comp (.comp .snd .fst)).observe
      ((decoder_cell L.reader).comp (.snd (S := mirror W S))))
  have e := (Cell.const (Price.mon life)).mul ((Cell.const rev_price.low.inv).mul
    (img.contract ((L.hear B hx hk).comp m)))
  exact e.mono (by price [])

variable [ElemTheory] [KmanTheory] [KBridgeTheory]

theorem power_at (hi : i ∈ S.dom) (T φ) :
    HolAt (wattage N M (c i).2 (x i) (k i) T φ)
      (samples N (c i).2 (c i).1 T φ) :=
  have h : ((i, T), φ) ∈ (mirror W S).dom := ⟨⟨hi, trivial⟩, trivial⟩
  have e := ((L.power B hx hk).at_i h).hol.at_disc ((B.dial_in L.reader).mem h)
  e

theorem levels {y} (hy : Price 0 y) :
    Echoes W S (v-8*life)
      (fun i T φ => increment N M (c i) (x i) (k i) T φ y) := by
  have s := (B.sample_cell L.reader).comp (Map.fst (T := slot))
  have e := s.add (((Cell.slot_id.comp .snd).smul (.const hy)).mono
    (by price [W.width]))
  have p := ((L.power B hx hk).comp (.pair .fst (e.toVal.map (D := (decodeTile N).dom)
    (fun _ h => mem_disc.mpr (by rw [sub_zero]; exact (e.price h).high (by price [W.thin])))))).slot_diff
  simp only [difZ_line] at p
  exact p

end Permit

omit [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory] in
theorem tap_probe (w d g h τ j) (s : K) :
    senseTap w d (g+s • h) τ j =
      senseTap w d g τ j + s • senseTap w d h τ j := by
  funext T φ
  simp only [senseTap, sense, readout, lining, cut, Pi.add_apply, Pi.smul_apply,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_comm (bead ..) s, integralZ_add, integralZ_smul,
    EE.pair_add, EE.pair_smul, integralZ_const_mul, smul_eq_mul]

omit [IntegrationTheory] [GenericTheory] in
theorem sift_probe (B : Bright W S c) {f g} (hf : Echoes W S u f)
    (hg : Echoes W S v g) (hi : i ∈ S.dom) (s : K) (n) :
    let H := (sift (c i).2)^[n]
    H (f i+s • g i) = H (f i)+s • H (g i) := by
  have single {f g} (a : Echoes W S u f) (b : Echoes W S v g) :
      sift (c i).2 (f i+s • g i) = sift (c i).2 (f i) + s • sift (c i).2 (g i) := by
    funext T φ
    have w := ((a.hφ hi T φ).add ((b.hφ hi T φ).const_smul s)).difZ
    change difZ (f i T+s • g i T) φ 1 = _ at w
    simp only [sift, Pi.add_apply, Pi.smul_apply,
      ((a.ht hi T φ).add ((b.ht hi T φ).const_smul s)).difZ, w]
    unfold tSpeed phiSpeed
    simp only [smul_eq_mul]
    ring
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    have e := single (hf.sift_iter B n) (hg.sift_iter B n)
    exact e

variable [ElemTheory] [KmanTheory] [KBridgeTheory]

theorem Bright.sample_probe_eq (B : Bright W S c) (r : N.reader.Ok)
    {g} (h : Field W S u g) (hi : i ∈ S.dom) (T φ) (s : K) :
    samples N (c i).2 ((c i).1+s • g i) T φ =
      samples N (c i).2 (c i).1 T φ + s • samples N (c i).2 (g i) T φ := by
  funext j b l
  have e := sift_probe B (B.tap_cell B.bulk (r.test l) b)
    (B.tap_cell h (r.test l) b) hi s j.val
  unfold samples
  dsimp only at e
  rw [tap_probe, e]
  rfl

namespace Permit

variable (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x) (hk : Music M W S v k)
include L B hx hk

theorem bulk_diff {h : X → Pair} (g : Field W S u (fun i => (h i).1))
    (hi : i ∈ S.dom) (hf : Flat (h i)) :
    stateRead N M (c i) (x i) (k i) (h i) =
      tour (c i).2 (fun T φ =>
        increment N M (c i) (x i) (k i) T φ
          (samples N (c i).2 (h i).1 T φ)) := by
  let s := mon (-u)
  let e z T φ :=
    wattage N M (c i).2 (x i) (k i) T φ
      (samples N (c i).2 (c i).1 T φ +
        (s*z) • samples N (c i).2 (h i).1 T φ)
  let d T φ := increment N M (c i) (x i) (k i) T φ
    (samples N (c i).2 (h i).1 T φ)
  have ee : Echoes W slot (v-8*life) e := by
    have m : (mirror W slot).Map (mirror W S) (fun z => ((i, z.1.2), z.2)) :=
      .pair (.pair (.const hi) (.comp .snd .fst)) .snd
    have a := ((Cell.const (Price.mon (-u))).mul Cell.slot_id).comp
      (show (mirror W slot).Map slot (fun z => z.1.1) from .comp .fst .fst)
    have y := ((B.sample_cell L.reader).comp m).add
      ((a.smul ((B.sample_probe L.reader g).comp m)).mono (by price []))
    have e' := (L.power B hx hk).comp (.pair m (y.toVal.map
      (D := disc (-lumen) 0) (fun _ hz => mem_disc.mpr (by
        rw [sub_zero]; exact (y.price hz).high (by price [W.thin])))))
    exact e'
  have shot T φ : Shoots (fun z => e z T φ) (s • d T φ) := by
    refine ⟨((ee.at_t φ).at_t T).arc ⟨.id, fun _ hz => hz⟩, ?_⟩
    have p := ((L.power_at B hx hk hi T φ).hasDifZ
      (samples N (c i).2 (h i).1 T φ)).dir_smul s
    have q := hasDifZ_line_iff.mpr p
    simp only [smul_smul, mul_comm _ s] at q
    exact q
  have et : Shoots (fun z => tour (c i).2 (e z)) (tour (c i).2 (s • d)) := by
    simp only [tour_def]
    apply Shoots.integral
    · intro T _
      have sh := (Shoots.const (tempo (c i).2 T)).mul (Shoots.integral
        (μ := boxZ 0 rev) (fun φ _ => shot T φ)
        (fun _ hz => (ee.phi hz T).lifts.mono (subset_univ _)))
      rw [zero_mul, zero_add] at sh
      exact sh
    · intro z hz
      have y := (ee.both hz).interval (u := 0) (a := 0) (b := rev)
        (by rw [sub_zero]; exact rev_price.price)
      exact ((B.pace.at_i hi).mul y).lifts.mono (subset_univ _)
  have rd : (fun z => ribbon N M (c i + (s*z) • h i) (x i) (k i)) =
      (fun z => tour (c i).2 (e z)) := by
    simp only [perform_flat _ _ _ _ _ hf, B.sample_probe_eq L.reader g hi, e]
  rw [← rd, map_smul] at et
  have n : s ≠ 0 := (mon_pos _).ne'
  have z := unscale (a := fun t => ribbon N M (c i + t • h i) (x i) (k i))
    n et.dif
  rw [inv_smul_smul₀ n] at z
  exact z.difZ

end Permit

end

/-! ## Sift transpose -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]
variable {N : Panel} {M : Marks} {W : Profile N.q}

/-- Sample indices. -/
abbrev Pin (N : Panel) := Fin 3 × Fin 2 × Fin N.reader.n

def pin (p : Pin N) : N.reader.Sample :=
  fun j b l => if p = (j, b, l) then 1 else 0

theorem pin_price (p : Pin N) : Price 0 (pin p) := by
  intro j b l
  unfold pin
  split
  · exact Price.one
  · exact Price.zero

theorem pin_sum (y : N.reader.Sample) :
    (∑ p : Pin N, y p.1 p.2.1 p.2.2 • pin p) = y := by
  funext j b l
  simp [pin]

def note (M : Marks) (c : Pair) (x : KV 2) (k : Signal) (p : Pin N) :=
  (backSift c.2)^[p.1.val]
    (fun T φ => increment N M c x k T φ (pin p))

def spot (d : Dials) (g : Inn) (p : Pin N) :=
  senseTap N.q.width d g (N.reader.test p.2.2) p.2.1

variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {x : X → KV 2} {k : X → Signal} {i : X}

variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [GenericTheory]
variable [ElemTheory] [KmanTheory] [KBridgeTheory]

namespace Permit

variable (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x) (hk : Music M W S v k)
include L B hx hk

theorem notes (p : Pin N) :
    Echoes W S (v-8*life) (fun i => note M (c i) (x i) (k i) p) :=
  (L.levels B hx hk (pin_price p)).back_iter B p.1.val

theorem transcribe {h : X → Pair} (g : Field W S u (fun i => (h i).1))
    (hi : i ∈ S.dom) (hf : Flat (h i)) :
    stateRead N M (c i) (x i) (k i) (h i) =
      ∑ p : Pin N, tour (c i).2
        (note M (c i) (x i) (k i) p * spot (c i).2 (h i).1 p) := by
  let d := (c i).2
  let inc := increment N M (c i) (x i) (k i)
  have piece p := (L.levels B hx hk (pin_price p)).transpose
    (B.tap_cell g (L.reader.test p.2.2) p.2.1) B hi p.1.val
  rw [L.bulk_diff B hx hk g hi hf]
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun p _ => piece p))
  rw [← map_sum]
  apply congrArg
  funext T φ
  simp only [Finset.sum_apply, Pi.mul_apply]
  let y := samples N d (h i).1 T φ
  change inc T φ y = ∑ p : Pin N, inc T φ (pin p) * y p.1 p.2.1 p.2.2
  conv => lhs; rw [← pin_sum y]
  have po := L.power_at B hx hk hi T φ
  unfold inc increment
  rw [po.difZ_dir_sum]
  exact Finset.sum_congr rfl (fun p _ => by rw [po.difZ_dir_smul, smul_eq_mul, mul_comm])

end Permit

end

/-! ## Polar integration for densities -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

abbrev rayTile := frozen (boxZ (3 : K) 4).set

theorem ray_floor {r} (hr : r ∈ (boxZ (3 : K) 4).set) : r ∈ Icc 3 4 := by
  rwa [boxZ_set_k, uIcc_of_le (by norm_num)] at hr

theorem ray_pos {r} (hr : r ∈ (boxZ (3 : K) 4).set) : 0 < r :=
  lt_of_lt_of_le (by norm_num) (ray_floor hr).1

theorem ray_cell : rayTile.Cell 0 (fun r => r) := by
  refine (Val.frozen .id).cell fun r hr => ?_
  have h := ray_floor hr
  zprice +sign [h.1, h.2]

theorem ann_eq (T f) :
    ann T f = ∫ᶻ r in 3..4, ∫ᶻ n, r^2 * f (spoke T r n) ∂kArea2 := by
  simp only [integralZ_const_mul]; rfl

variable {p : Pilot} {W : Profile p}
variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}

variable [AxK.Theory]

theorem Profile.spokes :
    (((W.desk S).prod rayTile).prod sky).Map (W.room S)
      (fun z => (z.1.1.1, spoke z.1.1.2 z.1.2 z.2)) := by
  have h : sky.Val (fun n => n.val) := Val.frozen (LiftsOn.id.ksph_val)
  apply (W.hall S).in_tx (.comp .fst .fst)
    ((ray_cell.toVal.comp (.comp .snd .fst)).smul (h.comp .snd))
  intro a ha
  obtain ⟨r, hr, e⟩ := ha.1.2
  obtain ⟨n, _, e'⟩ := ha.2
  simp only [show ∀ z, (a z).1.2 = r from congrFun e,
    show ∀ z, (a z).2 = n from congrFun e']
  exact .const (by rw [krad_ray (ray_pos hr).le]; exact subset_kThick (ray_floor hr))

variable {f : X → KV 4 → K}

theorem Field.polar (h : Field W S v f) :
    (((W.desk S).prod rayTile).prod sky).Cell v
      (fun z => z.1.2^2 * f z.1.1.1 (spoke z.1.1.2 z.1.2 z.2)) := by
  simp only [sq]
  exact (((ray_cell.mul ray_cell).comp (.comp .snd .fst)).mul
    (h.comp Profile.spokes)).mono (by simp)

variable [GenericTheory] [IntegrationTheory] [KAreaRender]

theorem Field.around (h : Field W S v f) :
    (W.desk S).Cell v (fun z => ann z.2 (f z.1)) := by
  simp only [ann_eq]
  have e : Price 0 (boxZ (3 : K) 4).mass := by rw [boxZ_mass_k]; zprice []
  exact (h.polar.integral₀ (exactPrice_mass_kArea 2).price).integral₀ e

theorem Field.deposit (h : Field W S v f) :
    S.Cell (-life+v) (fun i => slab cycle (f i)) :=
  h.around.interval (by rw [sub_zero]; exact cycle_price.price)

theorem Field.flip (h : Field W S v f) {i} (hi : i ∈ S.dom) (T) :
    ann T (f i) = ∫ᶻ n, ∫ᶻ r in 3..4, r^2 * f i (spoke T r n) ∂kArea2 := by
  rw [ann_eq]
  apply integralZ_swap_finite
  have m : (rayTile.prod sky).Map (((W.desk S).prod rayTile).prod sky)
      (fun z => (((i, T), z.1), z.2)) :=
    .pair (.pair (.const ⟨hi, trivial⟩) .fst) .snd
  exact (h.polar.comp m).lifts

theorem Field.around_take {μ : MeasureZ X} [μ.Finite]
    (h : Field W (Tile.frozen μ.set) v f) (T) :
    (∫ᶻ i, ann T (f i) ∂μ) = ann T (fun y => ∫ᶻ i, f i y ∂μ) := by
  have m : (((Tile.frozen μ.set).prod rayTile).prod sky).Map
      (((W.desk (Tile.frozen μ.set)).prod rayTile).prod sky)
      (fun z => (((z.1.1, T), z.1.2), z.2)) :=
    .pair (.pair (.pair (.comp .fst .fst) (.const trivial)) (.comp .snd .fst)) .snd
  have g := h.polar.comp m
  simp only [ann_eq]
  rw [integralZ_swap_finite]
  · refine integralZ_congr fun r hr => ?_
    rw [integralZ_swap_finite]
    · simp only [integralZ_const_mul]
    · exact (g.comp (.pair (.pair .fst (.const hr)) .snd)).lifts
  · exact (g.integral₀ (exactPrice_mass_kArea 2).price).lifts

end

/-! ## Kernels for individual taps -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

def both (A B : KMat 4 4) :=
  A * B * Aᵀ

theorem both_comp (A B C) :
    both A (both B C) = both (A*B) C := by
  simp only [both, Matrix.transpose_mul, Matrix.mul_assoc]

theorem both_symm (A) {B} (h : Matrix.IsSymm B) :
    (both A B).IsSymm := by
  unfold both Matrix.IsSymm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, h.eq, Matrix.transpose_transpose,
    Matrix.mul_assoc]

variable {N : Panel} {M : Marks} {W : Profile N.q}

/-- Polar (density) dual of the corresponding tap. -/
def windowInk (p : Pin N) (a : Pair) (φ : K) (y : KV 4) :=
  let T := y 0
  let r := srad y
  let n := pointer y
  (r⁻¹ * r⁻¹ * bead N.q.width p.2.1 r) •
    both (spanM r) (both (tang n)
      (decal (dialL a.2 T)⁻¹ (slipRate a.2 T) φ (N.reader.test p.2.2) n))

theorem ink_sym (r : N.reader.Ok) (p : Pin N) (a φ y) :
    (windowInk p a φ y).IsSymm :=
  (both_symm _ (both_symm _ (both_symm _ ((r.test _).symm _)))).smul _

theorem bead_stop_early {w r} (hr : 3+0.4*mon w ≤ r) (i) :
    bead w i r = 0 := by
  apply bead_zero (c := 1)
  intro s hs
  apply K.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ (mon_pos _)]
  have g : 10*(r-s) ≤ mon w := by zprice +sign [(mem_disc.mp hs).sub_symm]
  linarith [mon_pos w]

theorem ink_dry (p : Pin N) (a φ) {y}
    (h : srad y = 3 ∨ 3+0.4*mon N.q.width ≤ srad y) :
    windowInk p a φ y = 0 := by
  simp only [windowInk]
  rcases h with h|h
  · rw [h, bead_start, mul_zero, zero_smul]
  · rw [bead_stop_early h, mul_zero, zero_smul]

theorem ink_spoke (T : K) {r} (hr : 0 < r) (n) :
    srad (spoke T r n) = r ∧ pointer (spoke T r n) = n :=
  ⟨spoke_rad T hr.le n, (tx_pointer ..).trans (toSph_ray hr _)⟩

variable {X : Type}

def charge (A : KMat 4 4) : KMat 4 4 →ₗ[K] K where
  toFun := EE.pair A
  map_add' _ _ := EE.pair_add ..
  map_smul' _ _ := EE.pair_smul ..

theorem charge_integral (A : KMat 4 4) (μ : MeasureZ X) (f) :
    EE.pair A (integralZ μ f) = ∫ᶻ x, EE.pair A (f x) ∂μ :=
  map_integralZ μ f (charge A)

theorem charge_integral' (A : KMat 4 4) (μ : MeasureZ X) (f) :
    EE.pair (integralZ μ f) A = ∫ᶻ x, EE.pair (f x) A ∂μ := by
  rw [EE.pair_comm, charge_integral]
  exact integralZ_congr fun _ _ => EE.pair_comm ..

variable {X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {x : X → KV 2} {k : X → Signal} {i : X}

theorem both_cell {a b} (h : S.Cell 0 a) (g : S.Cell v b) :
    S.Cell v (fun i => both (a i) (b i)) :=
  ((h.matMul g).matMul h.transpose).mono (by simp)

variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [ElemTheory] [KmanTheory]

theorem Bright.ink (B : Bright W S c) (r : N.reader.Ok) {φ} (h : S.Map spinner φ)
    (p : Pin N) :
    Field W S (-2*N.q.width) (fun i => windowInk p (c i) (φ i)) := by
  let H := W.hall S
  have o := cell_decal (r.test p.2.2) H.pointer_val (B.Li.comp H.clock) (B.ratio.comp H.clock)
    (wheel.comp (h.comp W.stage))
  have g := both_cell (cell_span H.radius) (both_cell (cell_tang H.direction) o)
  have t := H.radius.inv (fun _ hy => (floor_exact H.hw (H.floor_mem hy)).low)
  have e := ((t.mul t).mul (rim_bead H.hw p.2.1).cell).smul g
  exact e.mono (by simp; exact le_refl _)

variable [GenericTheory] [KBridgeTheory] [SS.ToolsTheory] [KShellTheory]
variable {g : X → Inn}

theorem Bright.spot_ann (B : Bright W S c) (r : N.reader.Ok)
    (h : Field W S u g) (hi : i ∈ S.dom) (p : Pin N) (T φ) :
    spot (c i).2 (g i) p T φ =
      ann T (fun y => EE.pair (windowInk p (c i) φ y) (g i y)) := by
  have z : Field W S (-2*N.q.width+u)
      (fun i y => EE.pair (windowInk p (c i) φ y) (g i y)) :=
    (B.ink r (.const (mem_univ φ)) p).eePair h
  rw [z.flip hi]
  unfold spot senseTap sense readout
  refine integralZ_congr fun n _ => ?_
  rw [charge_integral]
  refine integralZ_congr fun t ht => ?_
  have ty := ink_spoke T (ray_pos ht) n
  rw [EE.pair_smul, lining_drag, pair_drag, pair_drag]
  simp only [windowInk, ty.1, ty.2, both, EE.smul_pair, show spoke T t n 0 = T from rfl]
  have e : t^2 * (t⁻¹ * t⁻¹) = 1 := by
    rw [← sq, ← mul_pow, mul_inv_cancel₀ (ray_pos ht).ne', one_pow]
  rw [← mul_assoc (t^2), ← mul_assoc (t^2), e, one_mul]
  rfl

end

/-! ## The density -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]

variable {N : Panel} {M : Marks} {W : Profile N.q}

def foil (M : Marks) (a : Pair) (x : KV 2) (k : Signal) (p : Pin N)
    (φ : K) (y : KV 4) : KMat 4 4 :=
  (tempo a.2 (y 0) * note M a x k p (y 0) φ) • windowInk p a φ y

def page (M : Marks) (a : Pair) (x : KV 2) (k : Signal) (p : Pin N)
    (y : KV 4) :=
  ∫ᶻ φ in 0..rev, foil M a x k p φ y

def stamp (N : Panel) (M : Marks) (a : Pair) (x : KV 2) (k : Signal) : Inn :=
  fun y => ∑ p : Pin N, page M a x k p y

theorem stamp_dry (a x k) {y} (h : srad y = 3 ∨ 3+0.4*mon N.q.width ≤ srad y) :
    stamp N M a x k y = 0 := by
  simp only [stamp, page, foil, ink_dry _ _ _ h, smul_zero, integralZ_zero, Finset.sum_const_zero]

theorem stamp_sym (r : N.reader.Ok) (a x k y) :
    (stamp N M a x k y).IsSymm := by
  unfold stamp Matrix.IsSymm page
  rw [Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun p _ => Matrix.ext fun i j => ?_
  rw [Matrix.transpose_apply, integralZ_entry, integralZ_entry]
  exact integralZ_congr fun φ _ =>
    Matrix.IsSymm.apply (A := foil M a x k p φ y) ((ink_sym r p a φ y).smul _) i j

def imprint (H : Inn) : Inn →ₗ[K] K where
  toFun g := slab cycle fun y => EE.pair (g y) (H y)
  map_add' := by intros; simp only [Pi.add_apply, EE.add_pair, slab_add]
  map_smul' := by intros; simp only [Pi.smul_apply, EE.smul_pair, slab_mul]; rfl

variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {c : X → Pair} {x : X → KV 2} {k : X → Signal} {i : X}

variable [ArcTheory] [AxK.Theory] [IntegrationTheory] [ElemTheory] [GenericTheory]
variable [KmanTheory] [KBridgeTheory]

namespace Permit

variable (L : Permit N M) (B : Bright W S c) (hx : S.Cell 0 x) (hk : Music M W S v k)
include L B hx hk

theorem foil_field (p : Pin N) :
    Field W (S.prod spinner) (v-9*life)
      (fun z => foil M (c z.1) (x z.1) (k z.1) p z.2) := by
  have m : (W.room (S.prod spinner)).Map (mirror W S)
      (fun z => ((z.1.1, z.2 0), z.1.2)) :=
    .pair ((W.hall S).clock.comp (W.cast .fst)) (.comp .snd W.stage)
  have s := ((B.pace.comp .fst).mul (L.notes B hx hk p)).comp m
  have e := s.smul ((B.reindex .fst).ink L.reader .snd p)
  exact e.mono (by price [W.thin])

theorem page_field (p : Pin N) :
    Field W S (v-9*life)
      (fun i => page M (c i) (x i) (k i) p) := by
  have m : ((W.room S).prod spinner).Map (W.room (S.prod spinner))
      (fun z => ((z.1.1, z.2), z.1.2)) := {
    lifts := (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
    mem := fun _ g => ⟨⟨⟨g.1.1.1, g.2⟩, trivial⟩, g.1.2⟩
    path := fun g => ⟨⟨⟨g.1.1.1, g.2⟩, g.1.1.2⟩, g.1.2⟩
    sync := fun g => ⟨⟨⟨g.1.1.1, g.2⟩, g.1.1.2⟩, g.1.2⟩ }
  have e := ((L.foil_field B hx hk p).comp m).interval
    (u := 0) (a := 0) (b := rev) (by rw [sub_zero]; exact rev_price.price)
  exact e.mono (by simp)

theorem stamp_field :
    Field W S (v-9*life) (fun i => stamp N M (c i) (x i) (k i)) :=
  Cell.sum_all fun p => L.page_field B hx hk p

variable [SS.ToolsTheory] [KShellTheory]

theorem pay_page {g : X → Inn} (h : Field W S u g) (hi : i ∈ S.dom) (p : Pin N) :
    imprint (g i) (page M (c i) (x i) (k i) p) =
      tour (c i).2 (note M (c i) (x i) (k i) p * spot (c i).2 (g i) p) := by
  let μ := boxZ 0 rev
  let a := foil M (c i) (x i) (k i) p
  have m : (frozen μ.set).Map (S.prod spinner) (fun φ => (i, φ)) :=
    .pair (.const hi) (.discrete (subset_univ _))
  have f : Field W (frozen μ.set) (v-9*life+u)
      (fun φ y => EE.pair (a φ y) (g i y)) :=
    ((L.foil_field B hx hk p).reindex m).eePair (h.reindex (.const hi))
  unfold page
  rw [tour_def]
  change slab cycle (fun y => EE.pair (integralZ μ (fun φ => a φ y)) (g i y)) = _
  simp only [slab, charge_integral']
  refine integralZ_congr fun T _ => ?_
  rw [← f.around_take, ← integralZ_const_mul]
  refine integralZ_congr fun φ _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, B.spot_ann L.reader h hi, ← mul_assoc, ← ann_mul]
  refine ann_congr _ fun y _ hy => ?_
  simp only [a, foil, EE.smul_pair, hy]

theorem refund {h : X → Pair} (g : Field W S u (fun i => (h i).1))
    (hi : i ∈ S.dom) (hf : Flat (h i)) :
    slab cycle (fun y => EE.pair (stamp N M (c i) (x i) (k i) y) ((h i).1 y)) =
      stateRead N M (c i) (x i) (k i) (h i) := by
  change imprint (h i).1 (stamp N M (c i) (x i) (k i)) = _
  have e : stamp N M (c i) (x i) (k i) = ∑ p : Pin N, page M (c i) (x i) (k i) p := by
    funext y; rw [Finset.sum_apply]; rfl
  rw [e, map_sum, L.transcribe B hx hk g hi hf]
  exact Finset.sum_congr rfl fun p _ => L.pay_page B hx hk g hi p

end Permit

end

/-!
# Half-turn through the origin (spatial inversion)

Some tools to track parity. We need it only on actual data
symmetric under inversion — not as part of the definition of
lit directions or admissible families.
-/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open Kin.Rock Matrix

variable [Request] [Design] [Block]

def Opp (v w : KV 4) := w = parity v
def Rev (a b : KMat 4 4) := b = parityM * a * parityM

variable {v v' w w' : KV 4} {a a' b b' : KMat 4 4}

theorem Rev.add (h : Rev a a') (g : Rev b b') : Rev (a+b) (a'+b') := by
  rw [h, g, Rev, Matrix.mul_add, Matrix.add_mul]

theorem Rev.sub (h : Rev a a') (g : Rev b b') : Rev (a-b) (a'-b') := by
  rw [h, g, Rev, Matrix.mul_sub, Matrix.sub_mul]

theorem Rev.smul (h : Rev a a') (c : K) : Rev (c • a) (c • a') := by
  rw [h, Rev, Matrix.mul_smul, Matrix.smul_mul]

theorem Rev.sum {ι : Type} [Fintype ι] {f g : ι → KMat 4 4} (h : ∀ j, Rev (f j) (g j)) :
    Rev (∑ j, f j) (∑ j, g j) := by
  rw [Rev, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => h j)

theorem Rev.zero : Rev 0 0 := by rw [Rev, mul_zero, zero_mul]

variable [AxK.Theory]

theorem opp_iff : Opp v v' ↔ v' = parityM *ᵥ v := by rw [parityM_mulVec]; rfl

theorem Opp.add (h : Opp v v') (g : Opp w w') : Opp (v+w) (v'+w') := by
  rw [opp_iff, opp_iff.mp h, opp_iff.mp g, mulVec_add]

theorem Opp.smul (h : Opp v v') (c : K) : Opp (c • v) (c • v') := by
  rw [opp_iff, opp_iff.mp h, mulVec_smul]

theorem Opp.dot (h : Opp v v') (g : Opp w w') : v' ⬝ᵥ w' = v ⬝ᵥ w := by
  rw [opp_iff.mp h, opp_iff.mp g, dotProduct_mulVec, ← mulVec_transpose,
    transpose_parityM, mulVec_mulVec, parityM_mul_self, one_mulVec]

theorem Opp.outer (h : Opp v v') (g : Opp w w') :
    Rev (vecMulVec v w) (vecMulVec v' w') := by
  rw [opp_iff.mp h, opp_iff.mp g, Rev, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, transpose_parityM]

theorem rev_iff : Rev a a' ↔ parityM * a = a' * parityM := by
  constructor
  · intro h
    rw [h, Matrix.mul_assoc _ parityM, parityM_mul_self, Matrix.mul_one]
  · intro h
    rw [Rev, h, Matrix.mul_assoc, parityM_mul_self, Matrix.mul_one]

theorem Rev.one : Rev 1 1 := by rw [Rev, Matrix.mul_one, parityM_mul_self]

theorem Rev.transpose (h : Rev a a') : Rev aᵀ a'ᵀ := by
  rw [Rev, h, transpose_mul, transpose_mul, transpose_parityM, Matrix.mul_assoc]

theorem Rev.det (h : Rev a a') : a'.det = a.det := by
  rw [h, det_mul, det_mul, det_parityM]; ring

theorem Rev.inv (h : Rev a a') : Rev a⁻¹ a'⁻¹ := by
  have e : parityM⁻¹ = parityM := inv_eq_left_inv parityM_mul_self
  rw [Rev, h, Matrix.mul_inv_rev, Matrix.mul_inv_rev, e, Matrix.mul_assoc]

theorem Rev.mv (h : Rev a a') (g : Opp v v') : Opp (a *ᵥ v) (a' *ᵥ v') := by
  rw [opp_iff, opp_iff.mp g, mulVec_mulVec, mulVec_mulVec, rev_iff.mp h]

theorem Rev.mul (h : Rev a a') (g : Rev b b') : Rev (a*b) (a'*b') := by
  rw [rev_iff, ← Matrix.mul_assoc, rev_iff.mp h, Matrix.mul_assoc, rev_iff.mp g, Matrix.mul_assoc]

theorem Rev.both (h : Rev a a') (g : Rev b b') :
    Rev (both a b) (both a' b') :=
  (h.mul g).mul h.transpose

/-! ## The bulk gradient is even -/

theorem tang_rev (n) : Rev (tang n) (tang (-n)) := by
  rw [rev_iff]
  simpa only [moveM_parity, move_parity] using moveM_tang true 0 n

theorem frame_rev (z n) : Rev (frame z n) (frame z (-n)) := by
  rw [frame_eq_kick _ _ 0, frame_eq_kick _ _ 0]
  refine Rev.mul ?_ (tang_rev n)
  rw [rev_iff, ← moveM_parity, moveM_kick, moveM_face, move_parity]

theorem decal_rev (l v φ n) {τ} (h : GoodTest τ) :
    Rev (decal l v φ τ n) (decal l v φ τ (-n)) := by
  have a : Rev (loomM l v φ n) (loomM l v φ (-n)) :=
    (frame_rev _ n).mul (rev_iff.mpr (rotM_parityM _).symm)
  have t : turn (-φ) (-n) = -(turn (-φ) n) := by
    change move false _ _ = -(move false _ _)
    rw [← move_parity, ← move_parity, ← move_comp, ← move_comp, add_zero, zero_add]
    rfl
  have b : Rev (τ (turn (-φ) n)) (τ (turn (-φ) (-n))) := by rw [t, Rev, h.parity]
  exact a.both b

theorem parity_spoke (t r n) :
    parity (spoke t r n) = spoke t r (-n) := by
  rw [← parityM_mulVec, ← moveM_parity, spoke, moveM_ray, move_parity]
  rfl

theorem parity_point {y} (hy : y ∈ cabin) :
    pointer (parity y) = -(pointer y) := by
  have pos := lt_of_lt_of_le (by norm_num : (0 : K) < 3) hy.1
  calc
    _ = pointer (parity (spoke (y 0) (srad y) (pointer y))) := by rw [recover]
    _ = _ := by rw [parity_spoke]; exact (ink_spoke _ pos _).2

variable [ArcTheory] [KmanTheory] [SS.ToolsTheory] [GenericTheory] [IntegrationTheory]
  [KShellTheory] [ElemTheory]

theorem Rev.take {X : Type} (μ : MeasureZ X) {f g : X → KMat 4 4}
    (h : ∀ i ∈ μ.set, Rev (f i) (g i)) : Rev (integralZ μ f) (integralZ μ g) := by
  have e A : parityM * A * parityM = drag parityM A := by rw [drag, transpose_parityM]
  rw [Rev, e, drag_integral]
  exact integralZ_congr fun _ hi => (h _ hi).trans (e _)

theorem span_rev (r) : Rev (spanM r) (spanM r) := by
  rw [rev_iff, ← moveM_parity, span_move]

variable {N : Panel} {M : Marks}

theorem ink_even (r : N.reader.Ok) (p : Pin N) (a φ) :
    EvenF (windowInk p a φ) := by
  intro y hy
  change Rev (windowInk p a φ y) (windowInk p a φ (parity y))
  simp only [windowInk, srad_parity, parity_point hy, show parity y 0 = y 0 from rfl]
  exact ((span_rev _).both ((tang_rev _).both (decal_rev _ _ _ _ (r.test _)))).smul _

theorem stamp_even (r : N.reader.Ok) (a x k) :
    EvenF (stamp N M a x k) := by
  intro y hy
  exact Rev.sum (f := fun p : Pin N => page M a x k p y)
    (g := fun p => page M a x k p (parity y)) (fun p =>
      Rev.take _ (fun φ _ => Rev.smul (ink_even r p a φ y hy) _))

end

/-! ## Parity, Lie and divergence calculus -/

section

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open Kin.Rock Matrix

variable [Request] [Design] [Block]
variable {g f : Inn} {X Y : KV 4 → KV 4} {x : KV 4}

theorem div_trace : divAll X x = (Cal.Jac X x).trace := rfl

variable [ArcTheory]

theorem lie (hg : HolAt g x) :
    EE.Spot.lieCov X g x =
      difZ g x (X x) + (Cal.Jac X x)ᵀ * g x + g x * Cal.Jac X x := by
  ext i j
  rw [hg.difZ_eq_sum_DR, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.mul_apply, Matrix.sum_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [EE.Spot.lieCov, EE.lieCov, Matrix.of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, mul_comm (g x i l), transpose_apply]
  congr 2
  exact congrArg (X x l * ·) (((hg.hasDifZ (Pi.single l 1)).entryZ i j).difZ)

theorem jac_const (x v : KV 4) :
    Cal.Jac (fun _ => v) x = 0 :=
  (HolAt.const v).Jac_eqR fun _ => by rw [zero_mulVec]; exact HasDifZ.const _

theorem lie_const (hg : HolAt g x) (v) :
    EE.Spot.lieCov (fun _ => v) g x = difZ g x v := by
  rw [lie hg, jac_const, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]

variable [AxK.Theory]

omit [ArcTheory] in
theorem reflected (hx : x ∈ cabin) : parity x ∈ cabin := by
  change srad (parity x) ∈ Icc 3 4
  rwa [srad_parity]

omit [ArcTheory] in
theorem hol_reflect (x) : HolAt parity x :=
  ⟨0, hol_parity.mono (subset_univ _)⟩

theorem hd_reflect (x v) : HasDifZ parity x v (parityM *ᵥ v) := by
  rw [← jac_parity x]
  exact (hol_reflect x).hasDifZ_JacR _

omit [ArcTheory] in
theorem Rev.trace {a b} (h : Rev a b) : b.trace = a.trace := by
  rw [h, trace_mul_comm, ← Matrix.mul_assoc, parityM_mul_self, Matrix.one_mul]

omit [ArcTheory] in
theorem Rev.pair {a b a' b'} (h : Rev a a') (g : Rev b b') :
    EE.pair a' b' = EE.pair a b := by
  rw [EE.pair_eq_trace, EE.pair_eq_trace, (h.transpose.mul g).trace]

variable [KShellTheory]

theorem reflected_jac (hx : x ∈ cabin)
    (hX : HolAt X x) (hY : HolAt Y (parity x))
    (e : ∀ y ∈ cabin, Opp (X y) (Y (parity y))) :
    Rev (Cal.Jac X x) (Cal.Jac Y (parity x)) := by
  have g := cabin_spread hx (hY.comp (hol_reflect x)) ((hol_reflect _).comp hX)
    (fun _ hy => e _ hy)
  apply rev_iff.mpr
  apply Matrix.ext_of_mulVec_single
  intro i
  have d₁ := (hd_reflect x (Pi.single i 1)).comp hY
  have d₂ := (hX.hasDifZ_JacR (Pi.single i 1)).comp (hol_reflect _)
  rw [hY.difZ_eq_JacR] at d₁
  rw [(hol_reflect _).difZ_eq_JacR, jac_parity] at d₂
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact d₂.difZ.symm.trans (d₁.congr g).difZ

theorem reflected_div (hx : x ∈ cabin)
    (hX : HolAt X x) (hY : HolAt Y (parity x))
    (e : ∀ y ∈ cabin, Opp (X y) (Y (parity y))) :
    divAll Y (parity x) = divAll X x :=
  (reflected_jac hx hX hY e).trace

theorem reflected_dif (hx : x ∈ cabin)
    (h : HolAt g x) (h' : HolAt g (parity x)) (e : EvenF g)
    {v v'} (hv : Opp v v') :
    Rev (difZ g x v) (difZ g (parity x) v') := by
  have p := cabin_spread hx (h'.comp (hol_reflect x))
    (((HolAt.const parityM).matMulZ h).matMulZ (.const parityM)) (fun _ hy => e _ hy)
  have d₁ := (hd_reflect x v).comp h'
  have d₂ := ((HasDifZ.const parityM).matMulZ (h.hasDifZ v)).matMulZ (.const parityM)
  rw [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero] at d₂
  rw [opp_iff.mp hv]
  exact (d₁.congr p).difZ.symm.trans d₂.difZ

variable [Cal.ZoomTheory] [EE.Theory]

omit [AxK.Theory] in
/-- Lowered divergence via the local pairing identity. -/
theorem lower_test {P} (b : Weak.Bulk P g f) (hx : x ∈ cabin) (v) :
    Weak.lowerDiv g f x ⬝ᵥ v =
      2 * divAll (fun y => f y *ᵥ g y *ᵥ v) x - EE.pair (f x) (difZ g x v) := by
  rw [← lie_const (b.neat_g.holAt hx), ← Weak.local_ibp b (.const v) hx, add_sub_cancel_left]

theorem reflected_lower {P} (b : Weak.Bulk P g f) (eg : EvenF g) (ef : EvenF f) :
    EvenV (Weak.lowerDiv g f) := by
  intro x hx
  have hp := reflected hx
  have m {y} (hy : y ∈ cabin) v :=
    (b.neat_f.holAt hy).mulVecZ ((b.neat_g.holAt hy).mulVecZ (.const v))
  funext i
  let w : KV 4 := Pi.single i 1
  let v := parity w
  have hv : Opp v w := (parity_parity w).symm
  have d := reflected_div hx (m hx v) (m hp w)
    (fun _ hy => Rev.mv (ef _ hy) (Rev.mv (eg _ hy) hv))
  have t := reflected_dif hx (b.neat_g.holAt hx) (b.neat_g.holAt hp) eg hv
  have e : Weak.lowerDiv g f (parity x) ⬝ᵥ w =
      parity (Weak.lowerDiv g f x) ⬝ᵥ w := by
    rw [Opp.dot (v := Weak.lowerDiv g f x) rfl hv, lower_test b hp, lower_test b hx,
      d, Rev.pair (ef _ hx) t]
  rwa [show w = Pi.single i 1 from rfl, dotProduct_single, dotProduct_single, mul_one, mul_one] at e

end

/-! ## Prices and support, including the lowered-divergence operation -/

open ZoomCalc Kin AxK Kiosk Tile Set Ext Kin.Slab StageFloor
open Tram hiding tempo
open scoped Matrix

variable [Request] [Design] [Block]
variable {X X' : Type} [Reps X X'] {S : Tile X} {u v : ℝ}
variable {p : Pilot} {W : Profile p}

/-- A formula for the twice-lowered-charge expression
`2 g divDen`, by testing with constants.
We can use this extension off the cabin; unlike divDen itself,
it requires no inverse metric. -/
def loosen (g f : Inn) (x : KV 4) : KV 4 :=
  fun j => 2 * divAll (fun y => f y *ᵥ g y *ᵥ Pi.single j 1) x -
    EE.pair (f x) (difZ g x (Pi.single j 1))

theorem loosen_eq [ArcTheory] [KShellTheory] [Cal.ZoomTheory] [EE.Theory]
    {g f P} (b : Weak.Bulk P g f) :
    EqOn (loosen g f) (Weak.lowerDiv g f) cabin := by
  intro x hx; funext j
  rw [loosen, ← lower_test b hx, dotProduct_single, mul_one]

section
variable [ArcTheory] [AxK.Theory] [KmanTheory]

theorem Field.div {a : X → KV 4 → KV 4} (h : Field W S v a) :
    Field W S (v-p.width) (fun i => divAll (a i)) :=
  Cell.sum_all fun j => (W.hall S).deriv (h.apply j) j

theorem loose_field {g f : X → Inn} (hg : Field W S 0 g) (hf : Field W S v f) :
    Field W S (v-p.width) (fun i => loosen (g i) (f i)) := by
  refine Cell.pi fun j => ?_
  have a : Field W S v (fun i y => f i y *ᵥ g i y *ᵥ Pi.single j 1) :=
    (hf.mulVec (hg.mulVec (.const (basis_price j)))).mono (by simp)
  have d := a.div
  have t : Field W S (0-p.width) (fun i x => difZ (g i) x (Pi.single j 1)) :=
    (W.hall S).deriv hg j
  exact (((Cell.const (by zprice [] : Price 0 (2 : K))).mul d).mono (by price [])).sub
    ((hf.eePair t).mono (by price []))

end

variable [KShellTheory]

theorem shell_spread {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {a b : K} (ha : 0 < a) (hab : a < b)
    {x} (hx : srad x ∈ Icc a b)
    {f g : KV 4 → A} (h : HolAt f x) (k : HolAt g x)
    (e : ∀ y, srad y ∈ Icc a b → f y = g y) :
    f =ᶠ[nhdsZ x] g := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, k⟩ := k
  obtain ⟨t, m⟩ := exists_exact ha.ne'
  obtain ⟨d, n⟩ := exists_exact (sub_pos.mpr hab).ne'
  let v := max (max t d) (max r s)
  have rule : Seeley.ThroughSet (Seeley.inwardShell a b) v {y | srad y ∈ Icc a b} := by
    simp only [srad_eq]
    exact throughSet_shell ha.le hab.le
      (n.low.mono (le_max_of_le_left (le_max_right ..)))
      (.inr (m.low.mono (le_max_of_le_left (le_max_left ..))))
  exact Filter.eventuallyEq_of_mem (disc_mem_nhdsZ v)
    ((rule.through x hx).unique
      (h.mono (disc_anti (le_max_of_le_right (le_max_left ..))))
      (k.mono (disc_anti (le_max_of_le_right (le_max_right ..))))
      (fun y hy => e y hy.2))

variable [ArcTheory]

theorem short_div {r} (hr : r ∈ Ico (3:K) 4)
    {Y : KV 4 → KV 4} (h : ∀ x ∈ cabin, HolAt Y x)
    (t : ShortF r Y) : ShortF r (divAll Y) := by
  intro x hx he
  have e := shell_spread (lt_of_lt_of_le (by norm_num) hr.1) hr.2
    ⟨he, hx.2⟩ (h x hx) (.const 0)
    (fun y hy => t y ⟨hr.1.trans hy.1, hy.2⟩ hy.1)
  rw [div_trace, germ_jac e, jac_const, Matrix.trace_zero]

theorem short_loosen {r} (hr : r ∈ Ico (3:K) 4) {g f : Inn}
    (hg : ∀ x ∈ cabin, HolAt g x) (hf : ∀ x ∈ cabin, HolAt f x) (t : ShortF r f) :
    ShortF r (loosen g f) := by
  have d (v : KV 4) : ShortF r (divAll (fun y => f y *ᵥ g y *ᵥ v)) :=
    short_div hr (fun y hy => (hf y hy).mulVecZ ((hg y hy).mulVecZ (.const v)))
      (fun y hy he => by rw [t y hy he, Matrix.zero_mulVec])
  intro x hx he
  funext j
  rw [loosen, d _ x hx he, t x hx he, mul_zero, EE.zero_pair, sub_zero]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Paneling
