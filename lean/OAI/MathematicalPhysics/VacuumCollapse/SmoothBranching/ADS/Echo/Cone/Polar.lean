module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone.Range
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Light cone in polar echo boxes

Completes the geometric part of the echo cone lemma. For polar pairs
we construct a quadric normal form (see `Range`).

* Axial directions come from wrapped null separations. Scale using the
  larger width of contributing coordinates; this keeps the map both
  well-behaved and onto on tiles.
* For the transverse directions use Lambert area projection; angles
  are brought together by a sign first.
* Use the exact sphere geometry and absorb smooth factors.
* Finally we verify the branch condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith KArith.Vector

open ZoomCalc Box
open Rays
local notation "s" => Rays.s

set_option genSizeOf false
set_option genInjectivity false

variable [Zoom]

/-! ### Unit factors -/

omit [Zoom] in
theorem real_pi_large : (3 : ℝ) < Real.pi := by
  have h := Real.sin_lt (show 0 < Real.pi/6 by positivity)
  rw [Real.sin_pi_div_six] at h
  linarith

theorem kpi_large : 3 < K.pi := by
  simpa only [map_ofNat, K.pi] using K.real_strictMono real_pi_large

private theorem sinc_pos {x : K} (hx : |x| ≤ K.pi - 1/4) (hn : 0 ≤ x) :
    ExactPrice 0 (K.sinc x) ∧ 0 < K.sinc x := by
  rw [abs_of_nonneg hn] at hx
  by_cases hz : x = 0
  · rw [hz, K.sinc_zero]
    exact ⟨.one, zero_lt_one⟩
  have h : |x| ≤ 32 * |K.sin x| := by
    by_cases hs : |x| ≤ K.pi / 2
    · karith [K.abs_le_two_abs_sin hs, abs_nonneg x]
    rw [abs_of_nonneg hn] at hs ⊢
    have e := K.abs_le_two_abs_sin (x := K.pi - x) (abs_le.mpr
      ⟨by karith [hx, hn], by karith [not_le.mp hs]⟩)
    rw [K.sin_pi_sub] at e
    have u : K.pi ≤ 4 := by
      simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_le_four
    karith [u, hx, (le_abs_self _).trans e]
  rw [← abs_of_pos (show (0:K)<32 by norm_num), ← abs_mul] at h
  obtain ⟨p, hp⟩ := exists_exact hz
  have l := hp.low.of_abs_le h
  refine ⟨?_, K.sinc_pos hn (by karith [hx])⟩
  rw [K.sinc, ite_eq_right hz, hp.div_exact_zero_iff]
  exact ⟨hp.price.sin_of, by zprice [l]⟩

theorem unit_sinc {x : K} (hx : |x| ≤ K.pi - 1/4) :
    ExactPrice 0 (K.sinc x) ∧ 0 < K.sinc x := by
  rcases le_total 0 x with hn | hn
  · exact sinc_pos hx hn
  · have e : K.sinc (-x) = K.sinc x := by simp only [K.sinc, neg_eq_zero, K.sin_neg,
      neg_div_neg_eq]
    rw [← e]
    exact sinc_pos (by rwa [abs_neg]) (neg_nonneg.mpr hn)

theorem arc_sinc [ArcTheory] [ElemTheory] {f : K → K} (hf : Arc f)
    (hp : ∀ t ∈ delta, Price 0 (f t)) :
    Arc (fun t => K.sinc (f t)) := by
  by_cases hz : High 0 (f 0)
  · have d : Arc K.sin := Arc.id.sin fun _ ht => by
      rw [sub_zero]
      exact (mem_delta.mp ht).price
    refine (d.shift.comp hf (fun _ ht => hz.also (hf.high_sub hp ht zero_mem_delta))).congr ?_
    intro t _
    dsimp only
    generalize f t = x
    by_cases h : x = 0
    · rw [h, shiftZ, slopeZ_zero, (hasDifZ_sin 0 1).difZ, K.cos_zero, K.sinc_zero, mul_one]
    apply mul_left_cancel₀ h
    rw [mul_comm _ (K.sinc x), K.sinc_mul_self, ← smul_eq_mul,
      smul_shiftZ, K.sin_zero, sub_zero]
  have e : ExactPrice 0 (f 0) := ⟨hp 0 zero_mem_delta, hz⟩
  refine ((hf.sin fun _ ht => (hp _ ht).sub e.price).mul (hf.inv hp hz)).congr ?_
  intro t ht
  dsimp only
  rw [K.sinc, ite_eq_right (e.also (hf.high_sub hp ht zero_mem_delta)).ne_zero, div_eq_mul_inv]

theorem Tame.sinc [ArcTheory] [ElemTheory] {A R : Type} [Arcs A] [Reps A R]
    {U : Set A} {f : A → K} (hf : Tame U f) (hp : ∀ x ∈ U, Price 0 (f x)) :
    Tame U (fun x => K.sinc (f x)) :=
  have l : Lifts K.sinc := ⟨Real.sinc, fun _ _ _ hx => hx.sinc⟩
  ⟨hf.lifts.post l, fun _ ha m => arc_sinc (hf.hol ha m) fun _ ht => hp _ (m ht)⟩

/-! ### Tangent frames and Lambert coordinates -/

def zenith : Vec := Pi.single 2 1

def strip : Vec →ₗ[K] Transverse where
  toFun x i := x i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zenith_dot (v : Vec) : zenith ⬝ᵥ v = v 2 := by simp [zenith]

theorem strip_dot (x y : Vec) : x ⬝ᵥ y = strip x ⬝ᵥ strip y + x 2 * y 2 := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  rfl

theorem strip_ext {x y : Vec} (h : strip x = strip y) (e : x 2 = y 2) :
    x = y :=
  funext (Fin.lastCases e (fun i => congrFun h i))

def stack (x : Transverse) (z : K) : Vec := Fin.snoc x z

theorem strip_stack (x : Transverse) (z : K) : strip (stack x z) = x :=
  funext fun i => by change stack x z i.castSucc = _; rw [stack, Fin.snoc_castSucc]

theorem last_stack (x : Transverse) (z : K) : stack x z 2 = z := Fin.snoc_last ..

def flipBase (ε : Dir) (u : Vec) : K := 1 + u ⬝ᵥ (ε.val • zenith)

/-- Signed reflection sending a unit direction to zenith. -/
def flip (ε : Dir) (u : Vec) : Vec →ₗ[K] Vec :=
  let d := u + ε.val • zenith
  (-ε.val) • (LinearMap.id -
    (((flipBase ε u)⁻¹ • (dotProductBilin K K d)).smulRight d))

section
variable {ε : Dir} {u : Vec}

theorem flip_eq (ε : Dir) (u v : Vec) :
    flip ε u v =
      let d := u + ε.val • zenith
      (-ε.val) • (v - ((flipBase ε u)⁻¹ * (d ⬝ᵥ v)) • d) := rfl

variable (hu : u ⬝ᵥ u = 1) (h : flipBase ε u ≠ 0)
include hu h

theorem flip_u : flip ε u u = zenith := by
  have e : (u + ε.val • zenith) ⬝ᵥ u = flipBase ε u := by
    rw [add_dotProduct, hu, dotProduct_comm]
    rfl
  simp only [flip_eq, e, inv_mul_cancel₀ h, one_smul, sub_add_cancel_left, neg_smul,
    smul_neg, neg_neg, smul_smul, ε.val_mul, neg_mul]

omit h in
private theorem sq_flip :
    (u + ε.val • zenith) ⬝ᵥ (u + ε.val • zenith) = 2 * flipBase ε u := by
  have e : zenith ⬝ᵥ zenith = 1 := by rw [zenith_dot]; simp [zenith]
  simp only [add_dotProduct, dotProduct_add, hu, smul_dotProduct, dotProduct_smul,
    dotProduct_comm zenith u, e, smul_eq_mul, flipBase]
  karith [ε.val_mul]

theorem flip_dot (v w : Vec) : flip ε u v ⬝ᵥ flip ε u w = v ⬝ᵥ w := by
  simp only [flip_eq]
  rw [dotProduct_smul, smul_dotProduct, smul_smul, neg_mul_neg, ε.val_mul, one_smul]
  simp only [dotProduct_smul, smul_dotProduct, sub_dotProduct, dotProduct_sub,
    sq_flip hu, smul_eq_mul]
  rw [dotProduct_comm v (u + _)]
  let d := u + ε.val • zenith
  karith [inv_mul_cancel₀ h * ((flipBase ε u)⁻¹ * (d ⬝ᵥ v) * (d ⬝ᵥ w))]

theorem flip_last (v : Vec) : flip ε u v 2 = u ⬝ᵥ v := by
  rw [← zenith_dot (flip ε u v), ← flip_u hu h, flip_dot hu h]

omit hu h in
private theorem flip_self_adj (ε : Dir) (u v w : Vec) :
    flip ε u v ⬝ᵥ w = v ⬝ᵥ flip ε u w := by
  simp only [flip_eq, dotProduct_smul, smul_dotProduct, sub_dotProduct, dotProduct_sub,
    smul_eq_mul, dotProduct_comm v (u + _)]
  karith

theorem flip_flip (v : Vec) : flip ε u (flip ε u v) = v := by
  funext i
  have e (w : Vec) : w i = w ⬝ᵥ Pi.single i 1 := by simp
  rw [e (flip ε u (flip ε u v)), e v, flip_self_adj, flip_dot hu h]

theorem price_flip {q} {v : Vec} (hv : Price q v) : Price q (flip ε u v) := by
  rw [← price_krad_iff, krad_def, flip_dot hu h, ← krad_def]
  exact price_krad_iff.mpr hv

end

/-- Positive, with exact price zero. -/
structure Solid (x : K) : Prop where
  exact : ExactPrice 0 x
  pos : 0 < x

theorem Solid.sqrt {x} (h : Solid x) : Solid (K.sqrt x) :=
  ⟨by simpa only [zero_div] using h.exact.sqrt h.pos.le, K.sqrt_pos.mpr h.pos⟩

theorem Solid.also {x y} (h : Solid x) (e : High 0 (y-x)) : Solid y := by
  have d := e.abs_lt h.exact.low
  rw [abs_of_pos h.pos] at d
  exact ⟨h.exact.also e, by karith [(abs_lt.mp d).1]⟩

theorem Solid.price_sqrt {x y q} (h : Solid x) (g : Solid y) (d : Price q (x-y)) :
    Price q (K.sqrt x - K.sqrt y) := by
  have l : Low 0 (K.sqrt x + K.sqrt y) :=
    h.sqrt.exact.low.of_abs_le (by
      rw [abs_of_pos h.sqrt.pos]
      exact (le_add_of_nonneg_right g.sqrt.pos.le).trans (le_abs_self _))
  rw [← show (K.sqrt x + K.sqrt y) * (K.sqrt x - K.sqrt y) = x-y by
    karith [K.sq_sqrt h.pos.le, K.sq_sqrt g.pos.le]] at d
  zprice [d, l]

/-- Lambert coordinates relative to zenith, normalized to squared length
one minus height. -/
def lam (v : Vec) : Transverse := (K.sqrt (1 + v 2))⁻¹ • strip v

private theorem price_unit {d : ℕ} {v : Fin d → K} (h : v ⬝ᵥ v = 1) :
    Price 0 v := by
  rw [← price_krad_iff, krad_eq_one.mpr h]
  exact .one

section
variable {v : Vec} (hv : v ⬝ᵥ v = 1) (h : Solid (1 + v 2))
include h

theorem strip_lam : strip v = K.sqrt (1 + v 2) • lam v :=
  (smul_inv_smul₀ h.sqrt.pos.ne' _).symm

include hv

theorem lam_sq : lam v ⬝ᵥ lam v = 1 - v 2 := by
  rw [strip_dot, strip_lam h, dotProduct_smul, smul_dotProduct, smul_smul, ← sq,
    K.sq_sqrt h.pos.le, smul_eq_mul] at hv
  apply mul_left_cancel₀ h.pos.ne'
  karith [hv]

theorem price_lam : Price 0 (lam v) := by
  have p : Price 0 (strip v) := fun i => price_unit hv i.castSucc
  unfold lam
  zprice [p, h.sqrt.exact]

theorem lam_shift {p : ℝ} (hp : 0 < p) {x : Transverse} (d : Price p (x - lam v)) :
    ∃ w, w ⬝ᵥ w = 1 ∧ Price p (w - v) ∧ lam w = x := by
  let z := 1 - x ⬝ᵥ x
  have pl := price_lam hv h
  have px := pl.also (d.mono hp.le)
  have dz : Price p (z - v 2) := by
    rw [show z - v 2 = -(x ⬝ᵥ (x - lam v) + (x - lam v) ⬝ᵥ lam v) by
      rw [sub_dotProduct, dotProduct_sub, lam_sq hv h]
      unfold z
      karith]
    zprice [px, d, pl]
  have dz' : Price p (1 + z - (1 + v 2)) := by rwa [add_sub_add_left_eq_sub]
  have hz := h.also (dz'.high hp)
  let w := stack (K.sqrt (1 + z) • x) z
  refine ⟨w, ?_, ?_, ?_⟩
  · unfold w
    rw [strip_dot, strip_stack, last_stack, dotProduct_smul, smul_dotProduct, smul_smul,
      ← sq, K.sq_sqrt hz.pos.le, smul_eq_mul]
    unfold z
    karith
  · have g : Price p (strip w - strip v) := by
      rw [strip_lam h]
      unfold w
      rw [strip_stack, show K.sqrt (1 + z) • x - K.sqrt (1 + v 2) • lam v =
        K.sqrt (1 + z) • (x - lam v) + (K.sqrt (1 + z) - K.sqrt (1 + v 2)) • lam v by
        kmodule K]
      zprice [hz.sqrt.exact, d, hz.price_sqrt h dz', pl]
    intro i
    refine Fin.lastCases ?_ (fun j => g j) i
    change Price p (stack _ _ 2 - _)
    rwa [last_stack]
  · unfold w
    rw [lam, last_stack, strip_stack, inv_smul_smul₀ hz.sqrt.pos.ne']

end

/-! ### Polar moves -/

theorem Tame.flip [ArcTheory] {A R : Type} [Arcs A] [Reps A R]
    {U : Set A} {f g : A → Vec} {ε : Dir}
    (hf : Tame U f) (hg : Tame U g)
    (e : ∀ x ∈ U, ExactPrice 0 (flipBase ε (f x))) :
    Tame U (fun x => flip ε (f x) (g x)) :=
  let b := ((Tame.const 1).add (hf.dot (.const _))).inv e
  let d := hf.add (.const (ε.val • zenith))
  (Tame.const _).smul (hg.sub ((b.mul (d.dot hg)).smul d))

theorem Tame.lam [ArcTheory] [ElemTheory] {A R : Type} [Arcs A] [Reps A R]
    {U : Set A} {f : A → Vec}
    (hf : Tame U f) (e : ∀ x ∈ U, Solid (1 + f x 2)) :
    Tame U (fun x => lam (f x)) :=
  let b := (Tame.const 1).add (hf.linear (LinearMap.proj 2))
  ((b.sqrt fun x h => (e x h).exact).inv fun x h => (e x h).sqrt.exact).smul
    (hf.linear strip)

section
variable [ChartTheory]
variable {L : K → K} {p : ℝ} {x : KESU}
variable (hL : Width L) (hp : 0 < p) (hx : ¬ Core L x)
include hL hp hx

local notation "U" => (disc (-p) (0 : Patch))
local notation "X" => chart L p x

theorem co_linear (σ : Dir) :
    ∃ l : Patch →ₗ[K] K, ∀ u ∈ U, co (X u) σ = co x σ + l u := by
  let A := LinearMap.fst K K Vec
  let B := (dotProductBilin K K (n x)).comp (LinearMap.snd K K Vec)
  by_cases hr : Rim L p x
  · rw [chart_rim hL hp hr]
    let b := spanAt L p (mid x)
    refine ⟨b • (B - σ.val • A), ?_⟩
    intro u hu
    rw [co, co, χ_rimMap hL hp hr hu]
    change x.1 + b * (n x ⬝ᵥ u.2) - _ = _ + b * (n x ⬝ᵥ u.2 - σ.val * u.1)
    karith
  rw [chart_polar hx hr]
  cases σ with
  | plus =>
    exact ⟨spanAt L p (co x .plus) • A, fun _ hu => co_plus_polarMap hL hp hx hu⟩
  | minus =>
    exact ⟨spanAt L p (co x .minus) • B, fun _ hu => co_minus_polarMap hL hp hx hu⟩

theorem tame_co (σ : Dir) : Tame U (fun u => co (X u) σ) :=
  let ⟨l, e⟩ := co_linear hL hp hx σ
  ((Tame.const _).add (Tame.id.linear l)).congr (fun _ h => (e _ h).symm)

theorem tame_χ : Tame U (fun u => χ (X u)) :=
  let t : Tame U X := ⟨(chart_lens hL hp x).lifts, (chart_lens hL hp x).hol⟩
  (t.fst.sub (tame_co hL hp hx .plus)).congr fun _ _ => by simp [co_plus]

theorem tame_n : Tame U (fun u => n (X u)) := by
  let a : KS2 := ⟨_, dot_n (s_ne hx)⟩
  have t : Tame _ _ := ⟨lifts_moveN.mono (Set.subset_univ _), hol_moveN⟩
  have e : Tame U (fun u => moveN (n x) (mon p • u.2)) := by
    refine t.comp ((Tame.const a).pair ((Tame.const _).smul Tame.id.snd)) ?_
    intro u hu
    refine ⟨Set.mem_univ _, mem_tile.mpr ?_⟩
    rw [mem_disc, sub_zero] at hu
    change Price 0 (mon p • u.2)
    zprice [hu.price.2]
  refine e.val.congr ?_
  intro u hu
  dsimp only
  by_cases hr : Rim L p x
  · rw [chart_rim hL hp hr, n_rimMap hL hp hr hu]
  · rw [chart_polar hx hr, n_polarMap hL hp hx hu]

/-- Adjust both null coordinates on their box scales. -/
theorem move_co (a : Dir → K) (ha : ∀ σ, Price 0 (a σ / spanAt L p (co x σ))) :
    ∃ u, Price 0 u ∧ ∀ σ, co (X u) σ - co x σ = a σ := by
  let b σ := a σ / spanAt L p (co x σ)
  let v : Patch := (b .plus, b .minus • n x)
  have hv : Price 0 v := ⟨ha _, ((ha _).smul (price_n x)).mono (zero_add _).ge⟩
  have l := chart_lens hL hp x
  have g := (polar_lens hL hp hx).maps_tile hv
  refine ⟨_, l.maps_patch g, ?_⟩
  rw [l.right_patch g]
  have e : n x ⬝ᵥ v.2 = b .minus := by
    simp only [v, dotProduct_smul, dot_n (s_ne hx), smul_eq_mul, mul_one]
  intro σ
  have s0 : spanAt L p (co x σ) ≠ 0 := mul_ne_zero (mon_pos p).ne' (hL.ne _)
  have hd := tile_large hp (mem_tile.mpr hv)
  cases σ with
  | plus =>
    rw [co_plus_polarMap hL hp hx hd, add_sub_cancel_left]
    exact mul_div_cancel₀ _ s0
  | minus =>
    rw [co_minus_polarMap hL hp hx hd, add_sub_cancel_left, e]
    exact mul_div_cancel₀ _ s0

/-- Adjust the angle while leaving radius and time unchanged. -/
theorem move_angle {u : Patch} (hu : Price 0 u)
    {v : Vec} (hv : v ⬝ᵥ v = 1) (d : Price p (v - n (X u))) :
    ∃ u', Price 0 u' ∧ (Rim L p x → u'.1 = u.1) ∧
      (X u').1 = (X u).1 ∧ χ (X u') = χ (X u) ∧ n (X u') = v := by
  let y : KESU := ((X u).1, KS3.polar (χ (X u)) ⟨v, hv⟩)
  have ey : y.1 = (X u).1 := rfl
  have er : χ y = χ (X u) := KS3.chi_polar _ (χ_nonneg _) (χ_le_pi _)
  have a := adj_chart (x := x) hL hp hu
  have g := a.polar_right hL hp hx
  have e : K.sin (χ (X u)) ≠ 0 := s_ne g
  have en : n y = v :=
    n_polar _ _ _
      ((χ_nonneg _).lt_of_ne' fun h => e (by rw [h, K.sin_zero]))
      ((χ_le_pi _).lt_of_ne fun h => e (by rw [h, K.sin_pi]))
  have b : Adj L p x y := by
    refine a.trans hL hp (.of_polar g ?_ (by rwa [en]))
    intro σ
    rw [co, co, er, ey, sub_self, zero_div]
    exact .zero
  have l := chart_lens hL hp x
  refine ⟨_, l.maps_patch b, ?_, ?_⟩
  · intro hr
    conv => rhs; rw [← l.left_tile hu]
    simp only [inChart_rim hL hp hr, rimIn, er]
  · rw [l.right_patch b]
    exact ⟨ey, er, en⟩

end

namespace Cell

def swap : Dir → Dir → Dir
  | .plus => id
  | .minus => (-·)

omit [Zoom] in
theorem swap_swap (δ σ : Dir) : swap δ (swap δ σ) = σ := by
  cases δ <;> cases σ <;> rfl

theorem val_swap (δ σ : Dir) : (swap δ σ).val = σ.val * δ.val := by
  cases δ <;> simp [swap]

/-- Data for a polar cone pair. -/
structure Stage (c : Cell) where
  anchor : Duo
  mark : c.Anchor anchor
  hx : ¬ Core c.L c.x
  hy : ¬ Core c.L c.y
  rx : ℝ
  ry : ℝ
  sx : ExactPrice rx (s c.x)
  sy : ExactPrice ry (s c.y)
  /-- Align angles -/
  δ : Dir
  align : 0 ≤ δ.val * (n c.x ⬝ᵥ n c.y)
  /-- Sign for transverse frame -/
  ε : Dir
  face : 0 ≤ ε.val * (n c.x ⬝ᵥ zenith)
  wrap : K
  no_wrap : δ = .plus → wrap = 0
  wrap_cos (a) : K.cos (a - wrap) = K.cos a
  short : |χ c.x - δ.val * χ c.y - wrap| ≤ K.pi
  /-- Larger width's price -/
  q : Dir → ℝ
  left σ : Price (q σ) (c.L (co c.x σ))
  right σ : Price (q σ) (c.L (co c.y (swap δ σ)))
  exact σ : ExactPrice (q σ) (c.L (co c.x σ)) ∨ ExactPrice (q σ) (c.L (co c.y (swap δ σ)))

theorem orient (a : K) : ∃ δ : Dir, 0 ≤ δ.val * a :=
  (le_total 0 a).elim (fun h => ⟨.plus, by simpa⟩) (fun h => ⟨.minus, by simpa⟩)

theorem stage {c : Cell} {v} (h : c.Anchor v) (hx : ¬ Core c.L c.x) (hy : ¬ Core c.L c.y) :
    Nonempty (Stage c) := by
  obtain ⟨_, sx⟩ := exists_exact (s_ne hx)
  obtain ⟨_, sy⟩ := exists_exact (s_ne hy)
  obtain ⟨δ, ha⟩ := orient (n c.x ⬝ᵥ n c.y)
  obtain ⟨_, he⟩ := orient (n c.x ⬝ᵥ zenith)
  obtain ⟨wrap, hw, hc, hs⟩ :
      ∃ w, (δ = .plus → w = 0) ∧ (∀ a, K.cos (a - w) = K.cos a) ∧
        |χ c.x - δ.val * χ c.y - w| ≤ K.pi := by
    by_cases hd : δ = .plus
    · refine ⟨0, fun _ => rfl, by simp, ?_⟩
      rw [hd, Dir.val_plus, one_mul, sub_zero]
      exact abs_le.mpr ⟨by karith [χ_nonneg c.x, χ_le_pi c.y],
        by karith [χ_le_pi c.x, χ_nonneg c.y]⟩
    obtain ⟨z, hz, e⟩ := K.exists_reduce_two_pi (χ c.x - δ.val * χ c.y)
    exact ⟨_, fun g => (hd g).elim, fun a => by
      rw [← K.cos_add_int_mul_two_pi (_ - _) hz, sub_add_cancel], e⟩
  choose b hb using c.width.exactAt
  let q (σ : Dir) := min (b (co c.x σ)) (b (co c.y (swap δ σ)))
  refine ⟨⟨_, h, hx, hy, _, _, sx, sy, _, ha, _, he, wrap, hw, hc, hs, q,
    fun _ => (hb _).price.mono (min_le_left ..),
    fun _ => (hb _).price.mono (min_le_right ..), ?_⟩⟩
  intro σ
  unfold q
  rcases min_choice (b (co c.x σ)) (b (co c.y (swap δ σ))) with e | e
  · rw [e]; exact .inl (hb _)
  · rw [e]; exact .inr (hb _)

namespace Stage

variable {c : Cell} (g : Stage c)

def D (u : Duo) : K := χ (c.X u) - g.δ.val * χ (c.Y u) - g.wrap

def d (σ : Dir) (u : Duo) : K := c.τ u - σ.val * g.D u

def U (σ : Dir) (u : Duo) : K := g.d σ u / mon (c.p + g.q σ)

def B (u : Duo) : K := K.sinc (g.d .plus u / 2) * K.sinc (g.d .minus u / 2) / 2

def H (u : Duo) : K :=
  K.sqrt (s (c.X u) * s (c.Y u) * (g.B u)⁻¹ / mon (g.rx + g.ry))

/-- Aligned and reflected angle. -/
def angle (u : Duo) : Vec := flip g.ε (n (c.X u)) (g.δ.val • n (c.Y u))

def Z (u : Duo) : Transverse := (g.H u / mon c.p) • lam (g.angle u)

def T (u : Duo) : Axial := ((g.U .plus u, g.U .minus u), g.Z u)

def scale : K := mon (c.p + g.q .plus) * mon (c.p + g.q .minus)

def coeff : K := g.δ.val * mon (g.rx + g.ry) * mon c.p ^ 2 / g.scale

theorem scale_pos : 0 < g.scale := mul_pos (mon_pos _) (mon_pos _)

theorem d_co (σ : Dir) (u : Duo) :
    g.d σ u = co (c.X u) σ - co (c.Y u) (swap g.δ σ) + σ.val * g.wrap := by
  unfold d τ D co
  rw [val_swap]
  karith

theorem d_sum (σ : Dir) (u : Duo) : g.d σ u + g.d (-σ) u = 2 * c.τ u := by
  unfold d
  rw [Dir.val_neg]
  karith

theorem d_U (σ : Dir) (u : Duo) : g.d σ u = mon (c.p + g.q σ) * g.U σ u :=
  (mul_div_cancel₀ _ (mon_pos _).ne').symm

theorem clock : ∃ f : Axial → K, Lifts f ∧ ∀ u, c.τ u = f (g.T u) := by
  let a σ := mon (c.p + g.q σ)
  refine ⟨fun z => (2:K)⁻¹ * (a .plus * z.1.1 + a .minus * z.1.2),
    (LiftsOn.const _).mul (((LiftsOn.const _).mul LiftsOn.id.fst.fst).add
      ((LiftsOn.const _).mul LiftsOn.id.fst.snd)), ?_⟩
  intro u
  dsimp only [T, a]
  rw [← g.d_U, ← g.d_U, ← Dir.neg_plus, g.d_sum]
  karith

theorem B_phase (u : Duo) :
    -g.B u * (g.d .plus u * g.d .minus u) = K.cos (c.τ u) - K.cos (g.D u) := by
  simp only [B, d, Dir.val_plus, Dir.val_minus, one_mul, neg_mul, sub_neg_eq_add]
  rw [cos_difference, ← K.sinc_mul_self, ← K.sinc_mul_self ((c.τ u + _)/2)]
  karith

theorem cone_phase (u : Duo) :
    c.F u = -g.B u * (g.d .plus u * g.d .minus u) +
      g.δ.val * s (c.X u) * s (c.Y u) * (1 - g.δ.val * (n (c.X u) ⬝ᵥ n (c.Y u))) := by
  rw [F, cone_polar, g.B_phase, D, g.wrap_cos, K.cos_sub (x := χ (c.X u)),
    Dir.sin_val_mul, Dir.cos_val_mul]
  unfold τ Rays.s
  karith [g.δ.val_mul * (K.sin (χ (c.X u)) * K.sin (χ (c.Y u)) *
    (n (c.X u) ⬝ᵥ n (c.Y u)))]

private theorem solid_one_add {δ : Dir} {v w x y : Vec}
    (a : 0 ≤ δ.val * (v ⬝ᵥ w))
    (hv : Price 0 v) (hw : Price 0 w) (hx : High 0 (x-v)) (hy : High 0 (y-w)) :
    Solid (1 + δ.val * (x ⬝ᵥ y)) := by
  have e := δ.price_val
  have b : Solid (1 + δ.val * (v ⬝ᵥ w)) :=
    ⟨⟨by zprice [e, hv, hw],
        ExactPrice.one.low.of_abs_le (by
          rw [abs_one]
          exact (le_add_of_nonneg_right a).trans (le_abs_self _))⟩,
      add_pos_of_pos_of_nonneg zero_lt_one a⟩
  apply b.also
  rw [add_sub_add_left_eq_sub, ← mul_sub,
    show x ⬝ᵥ y - v ⬝ᵥ w = (x-v) ⬝ᵥ y + v ⬝ᵥ (y-w) by
      rw [dotProduct_sub, sub_dotProduct]; karith]
  zprice [e, hx, hy, hv, hw.also hy.price]

theorem q_bound (σ : Dir) : min g.rx g.ry ≤ g.q σ :=
  (g.exact σ).elim
    (fun h => min_le_of_left_le ((polar_co g.hx c.width g.sx _).le h.low))
    (fun h => min_le_of_right_le ((polar_co g.hy c.width g.sy _).le h.low))

private theorem zenith_paid : Price 0 zenith :=
  price_unit (by rw [zenith_dot]; simp [zenith])

variable [ChartTheory] {u : Duo}

private theorem X0 : c.X 0 = c.x := c.lens_x.zero
private theorem Y0 : c.Y 0 = c.y := c.lens_y.zero

theorem d_sub (σ : Dir) (u : Duo) :
    g.d σ u - g.d σ 0 = (co (c.X u) σ - co c.x σ) -
      (co (c.Y u) (swap g.δ σ) - co c.y (swap g.δ σ)) := by
  rw [g.d_co, g.d_co, X0, Y0]
  karith

theorem high_d (hu : u ∈ c.range) (σ : Dir) : High (g.q σ) (g.d σ u - g.d σ 0) := by
  obtain ⟨_, hp, a⟩ := c.nearX hu
  obtain ⟨_, hp', b⟩ := c.nearY hu
  rw [g.d_sub]
  exact ((a.price_co c.width (g.left σ)).high (lt_add_of_pos_left _ hp)).sub
    ((b.price_co c.width (g.right σ)).high (lt_add_of_pos_left _ hp'))

theorem high_U (hu : u ∈ c.range) (σ : Dir) : High (-c.p) (g.U σ u - g.U σ 0) := by
  rw [U, U, ← sub_div]
  zprice [g.high_d hu σ]

theorem price_U (hu : Price 0 u) (σ : Dir) : Price 0 (g.U σ u - g.U σ 0) := by
  rw [U, U, ← sub_div, (ExactPrice.mon _).div_price_zero_iff, g.d_sub]
  exact ((c.adjX hu).price_co c.width (g.left σ)).sub
    ((c.adjY hu).price_co c.width (g.right σ))

theorem bound_d (hu : u ∈ c.range) (σ : Dir) :
    |g.d σ u / 2| ≤ K.pi - 1/4 := by
  have l : 0 ≤ g.q σ :=
    (le_min ((price_s _).le g.sx.low) ((price_s _).le g.sy.low)).trans (g.q_bound σ)
  have e := ((g.high_d hu σ).mono l).add
    (c.highτ (c.large g.mark.tile) (c.large (mem_tile.mpr .zero)))
  rw [show g.d σ 0 = c.τ 0 - σ.val * g.D 0 from rfl] at e
  have h := e.abs_lt (show Low 0 (1/2:K) by zprice [])
  rw [abs_of_pos (show (0:K)<1/2 by norm_num)] at h
  have b : |σ.val * g.D 0| ≤ K.pi := by
    rw [abs_mul, σ.abs_val, one_mul, D, X0, Y0]
    exact g.short
  obtain ⟨b₁, b₂⟩ := abs_le.mp b
  obtain ⟨a₁, a₂⟩ := abs_le.mp g.mark.short
  exact abs_le.mpr ⟨by karith [a₁, b₂, (abs_lt.mp h).1, kpi_large],
    by karith [a₂, b₁, (abs_lt.mp h).2, kpi_large]⟩

theorem solidB (hu : u ∈ c.range) : Solid (g.B u) := by
  obtain ⟨a, p⟩ := unit_sinc (g.bound_d hu .plus)
  obtain ⟨b, r⟩ := unit_sinc (g.bound_d hu .minus)
  unfold B
  exact ⟨by zprice [a, b], div_pos (mul_pos p r) zero_lt_two⟩

theorem sX (hu : u ∈ c.range) : ExactPrice g.rx (s (c.X u)) :=
  let ⟨_, hp, a⟩ := c.nearX hu
  a.exact_s c.width hp g.hx g.sx

theorem sY (hu : u ∈ c.range) : ExactPrice g.ry (s (c.Y u)) :=
  let ⟨_, hp, a⟩ := c.nearY hu
  a.exact_s c.width hp g.hy g.sy

include g in
theorem dotX (hu : u ∈ c.range) : n (c.X u) ⬝ᵥ n (c.X u) = 1 :=
  dot_n (g.sX hu).ne_zero

include g in
theorem highX (hu : u ∈ c.range) : High 0 (n (c.X u) - n c.x) :=
  let ⟨_, hp, a⟩ := c.nearX hu
  ⟨_, hp, a.price_n g.hx⟩

theorem base (hu : u ∈ c.range) : ExactPrice 0 (flipBase g.ε (n (c.X u))) := by
  rw [flipBase, dotProduct_smul, smul_eq_mul]
  exact (solid_one_add g.face (price_n _) zenith_paid (g.highX hu)
    (by rw [sub_self]; exact .zero)).exact

theorem last (hu : u ∈ c.range) :
    g.angle u 2 = g.δ.val * (n (c.X u) ⬝ᵥ n (c.Y u)) := by
  rw [angle, flip_last (g.dotX hu) (g.base hu).ne_zero, dotProduct_smul, smul_eq_mul]

theorem front (hu : u ∈ c.range) : Solid (1 + g.angle u 2) := by
  rw [g.last hu]
  obtain ⟨_, hp, a⟩ := c.nearY hu
  exact solid_one_add g.align (price_n _) (price_n _) (g.highX hu)
    ⟨_, hp, a.price_n g.hy⟩

theorem angle_dot (hu : u ∈ c.range) : g.angle u ⬝ᵥ g.angle u = 1 := by
  rw [angle, flip_dot (g.dotX hu) (g.base hu).ne_zero, dotProduct_smul, smul_dotProduct,
    smul_smul, g.δ.val_mul, one_smul, dot_n (g.sY hu).ne_zero]

private theorem inside (hu : u ∈ c.range) :
    Solid (s (c.X u) * s (c.Y u) * (g.B u)⁻¹ / mon (g.rx + g.ry)) :=
  ⟨by zprice [g.sX hu, g.sY hu, (g.solidB hu).exact],
    div_pos (mul_pos (mul_pos
      ((s_nonneg _).lt_of_ne' (g.sX hu).ne_zero)
      ((s_nonneg _).lt_of_ne' (g.sY hu).ne_zero))
      (inv_pos.mpr (g.solidB hu).pos)) (mon_pos _)⟩

theorem solidH (hu : u ∈ c.range) : Solid (g.H u) := (g.inside hu).sqrt

theorem priceZ (hu : u ∈ c.range) : Price (-c.p) (g.Z u) := by
  unfold Z
  zprice [(g.solidH hu).exact, price_lam (g.angle_dot hu) (g.front hu)]

private theorem coeff_eq (hu : u ∈ c.range) :
    g.B u * (g.scale * g.coeff) * (g.H u / mon c.p)^2 =
      g.δ.val * s (c.X u) * s (c.Y u) := by
  rw [coeff, mul_div_cancel₀ _ g.scale_pos.ne', ← mul_assoc _ _ (mon c.p ^ 2), mul_assoc,
    ← mul_pow, mul_div_cancel₀ _ (mon_pos _).ne', H, K.sq_sqrt (g.inside hu).pos.le,
    ← mul_assoc, mul_assoc, mul_div_cancel₀ _ (mon_pos _).ne']
  karith [mul_inv_cancel₀ (g.solidB hu).pos.ne' * (g.δ.val * s (c.X u) * s (c.Y u))]

theorem factor (hu : u ∈ c.range) :
    c.F u = g.B u * -g.scale * quad g.coeff (g.T u) := by
  have de : g.d .plus u * g.d .minus u = g.scale * (g.U .plus u * g.U .minus u) := by
    rw [g.d_U, g.d_U, scale]
    karith
  rw [g.cone_phase, ← g.coeff_eq hu, ← g.last hu, de]
  dsimp only [T, quad]
  rw [Z, smul_dotProduct, dotProduct_smul, lam_sq (g.angle_dot hu) (g.front hu),
    smul_eq_mul, smul_eq_mul]
  karith

/-! ### Regularity on the large disc -/

theorem linear_U (σ : Dir) :
    ∃ l : Duo →ₗ[K] K, ∀ u ∈ c.range, g.U σ u = g.U σ 0 + l u := by
  obtain ⟨a, ha⟩ := co_linear c.width c.pos g.hx σ
  obtain ⟨b, hb⟩ := co_linear c.width c.pos g.hy (swap g.δ σ)
  let l := a.comp (LinearMap.fst K Patch Patch) - b.comp (LinearMap.snd K Patch Patch)
  refine ⟨(mon (c.p+g.q σ))⁻¹ • l, ?_⟩
  intro u hu
  rw [← sub_eq_iff_eq_add', U, U, ← sub_div, g.d_sub, X, Y, ha _ (c.sub_range hu).1,
    hb _ (c.sub_range hu).2, add_sub_cancel_left, add_sub_cancel_left, div_eq_inv_mul]
  rfl

theorem tameU (σ : Dir) : Tame c.range (g.U σ) :=
  let ⟨l, e⟩ := g.linear_U σ
  ((Tame.const _).add (Tame.id.linear l)).congr fun _ h => (e _ h).symm

theorem affine (σ : Dir) {v : Duo} {t : K} (hu : Price 0 u) (hv : Price 0 v) (ht : Price 0 t) :
    g.U σ (u+t • v) = g.U σ u + t • (g.U σ v - g.U σ 0) := by
  obtain ⟨_, e⟩ := g.linear_U σ
  rw [e _ (c.large (hu.add ((ht.smul hv).mono (zero_add _).ge))), e u (c.large hu),
    e v (c.large hv), map_add, map_smul, add_sub_cancel_left, add_assoc]

section
variable [ArcTheory] [ElemTheory]

private theorem tame_sinc (σ : Dir) : Tame c.range (fun u => K.sinc (g.d σ u / 2)) := by
  have t : Tame c.range (g.d σ) :=
    ((Tame.const _).mul (g.tameU σ)).congr fun u _ => (g.d_U σ u).symm
  have p : Price 0 K.pi := .real Real.pi
  exact (t.div_const _).sinc fun _ h => p.of_abs_le ((g.bound_d h σ).trans
    ((sub_le_self _ (by norm_num)).trans (le_abs_self _)))

theorem tameB : Tame c.range g.B :=
  ((g.tame_sinc _).mul (g.tame_sinc _)).div_const _

theorem tameZ : Tame c.range g.Z := by
  have p (x : KESU) : Price 0 (χ x) :=
    (Price.real Real.pi).of_abs_le (by
      rw [abs_of_nonneg (χ_nonneg x)]
      exact (χ_le_pi x).trans (le_abs_self _))
  have tx : Tame c.range (fun u => χ (c.X u)) :=
    (tame_χ c.width c.pos g.hx).comp Tame.id.fst fun _ h => (c.sub_range h).1
  have ty : Tame c.range (fun u => χ (c.Y u)) :=
    (tame_χ c.width c.pos g.hy).comp Tame.id.snd fun _ h => (c.sub_range h).2
  have sxy := (tx.sin fun _ _ => p _).mul (ty.sin fun _ _ => p _)
  have h : Tame c.range g.H :=
    ((sxy.mul (g.tameB.inv fun _ h => (g.solidB h).exact)).div_const _).sqrt
      fun _ h => (g.inside h).exact
  have a : Tame c.range g.angle :=
    ((tame_n c.width c.pos g.hx).comp Tame.id.fst fun _ h => (c.sub_range h).1).flip
      ((Tame.const _).smul ((tame_n c.width c.pos g.hy).comp Tame.id.snd
        fun _ h => (c.sub_range h).2)) fun _ h => g.base h
  exact (h.div_const _).smul (a.lam fun _ h => g.front h)

theorem high_Z (hu : u ∈ c.range) : High (-c.p) (g.Z u - g.Z 0) := by
  simpa only [add_sub_cancel_right] using
    g.tameZ.hol.high_sub_disc (fun _ h => g.priceZ h)
      hu (c.large (mem_tile.mpr .zero)) (mem_disc.mp hu)

theorem price_Z (hu : Price 0 u) : Price 0 (g.Z u - g.Z 0) := by
  simpa only [add_zero, sub_self] using
    g.tameZ.hol.price_sub_disc (fun _ h => g.priceZ h)
      (c.large hu) (c.large (mem_tile.mpr .zero)) (hu.sub .zero)

end

/-! ### The map covers the tile -/

omit [ChartTheory] in
private theorem split_co (σ : Dir) {a : K} (ha : Price 0 a) :
    ∃ v w, Price 0 (v / spanAt c.L c.p (co c.x σ)) ∧
      Price 0 (w / spanAt c.L c.p (co c.y (swap g.δ σ))) ∧
      (v-w) / mon (c.p+g.q σ) = a := by
  let m := mon (c.p+g.q σ)
  have hm : ExactPrice (c.p+g.q σ) m := .mon _
  unfold spanAt
  rcases g.exact σ with e | e
  · exact ⟨a*m, 0, by zprice [ha, hm, e], by rw [zero_div]; exact .zero,
      by rw [sub_zero]; exact mul_div_cancel_right₀ _ hm.ne_zero⟩
  · exact ⟨0, -(a*m), by rw [zero_div]; exact .zero, by zprice [ha, hm, e],
      by rw [zero_sub, neg_neg]; exact mul_div_cancel_right₀ _ hm.ne_zero⟩

theorem along (a : Dir → K) (ha : ∀ σ, Price 0 (a σ)) :
    ∃ u, Price 0 u ∧ ∀ σ, g.U σ u - g.U σ 0 = a σ := by
  choose v w hv hw e using fun σ => g.split_co σ (ha σ)
  obtain ⟨i, hi, fi⟩ := move_co c.width c.pos g.hx v hv
  obtain ⟨j, hj, fj⟩ := move_co c.width c.pos g.hy (fun σ => w (swap g.δ σ))
    (fun σ => by simpa only [swap_swap] using hw (swap g.δ σ))
  refine ⟨(i,j), ⟨hi, hj⟩, ?_⟩
  intro σ
  rw [U, U, ← sub_div, g.d_sub, X, Y, fi, fj, swap_swap, e]

private theorem angle_move (hu : Price 0 u) {w : Vec} (hw : w ⬝ᵥ w = 1)
    (d : Price c.p (w - g.angle u)) :
    ∃ v : Patch, Price 0 v ∧ (Rim c.L c.p c.y → v.1 = u.2.1) ∧
      (∀ σ, g.U σ (u.1,v) = g.U σ u) ∧
      g.H (u.1,v) = g.H u ∧ g.angle (u.1,v) = w := by
  let l := flip g.ε (n (c.X u))
  have h := g.dotX (c.large hu)
  have b := (g.base (c.large hu)).ne_zero
  let r := g.δ.val • l w
  have hr : r ⬝ᵥ r = 1 := by
    unfold r l
    rw [dotProduct_smul, smul_dotProduct, smul_smul, g.δ.val_mul, one_smul,
      flip_dot h b, hw]
  have dr : Price c.p (r - n (c.Y u)) := by
    have f := g.δ.price_val.smul (price_flip h b d)
    rw [zero_add, angle, map_sub, flip_flip h b, smul_sub, smul_smul, g.δ.val_mul,
      one_smul] at f
    exact f
  obtain ⟨v, hv, he, et, er, en⟩ := move_angle c.width c.pos g.hy hu.2 hr dr
  change (c.Y (u.1,v)).1 = (c.Y u).1 at et
  change χ (c.Y (u.1,v)) = χ (c.Y u) at er
  change n (c.Y (u.1,v)) = r at en
  have ex : c.X (u.1,v) = c.X u := rfl
  have ed (σ : Dir) : g.d σ (u.1,v) = g.d σ u := by
    unfold Stage.d τ D
    rw [ex, et, er]
  refine ⟨_, hv, he, fun σ => by rw [U, U, ed], ?_, ?_⟩
  · simp only [H, B, Rays.s, ex, er, ed]
  · rw [angle, ex, en]
    unfold r l
    rw [smul_smul, g.δ.val_mul, one_smul, flip_flip h b]

theorem across (hu : Price 0 u) {z : Transverse} (hz : Price 0 z) :
    ∃ v : Patch, Price 0 v ∧ (Rim c.L c.p c.y → v.1 = u.2.1) ∧
      g.T (u.1,v) - g.T u = (0,z) := by
  have h := c.large hu
  let r := g.H u / mon c.p
  have hr : ExactPrice (-c.p) r := by
    unfold r
    zprice [(g.solidH h).exact]
  let x := lam (g.angle u) + r⁻¹ • z
  have e : x - lam (g.angle u) = r⁻¹ • z := add_sub_cancel_left ..
  have d : Price c.p (x - lam (g.angle u)) := by
    rw [e]
    zprice [hr, hz]
  obtain ⟨w, hw, dw, ew⟩ := lam_shift (g.angle_dot h) (g.front h) c.pos d
  obtain ⟨v, hv, he, el, eh, ea⟩ := g.angle_move hu hw dw
  refine ⟨_, hv, he, Prod.ext ?_ ?_⟩
  · simp only [T, Prod.fst_sub, el, sub_self]
  · change g.Z (u.1,v) - g.Z u = z
    rw [Z, Z, eh, ea, ew, ← smul_sub, e]
    exact smul_inv_smul₀ hr.ne_zero _

theorem onto [ArcTheory] [ElemTheory] {z : Axial} (hz : Price 0 z) :
    ∃ u, Price 0 u ∧ g.T u - g.T 0 = z := by
  let a : Dir → K | .plus => z.1.1 | .minus => z.1.2
  obtain ⟨u, hu, eu⟩ := g.along a (by rintro (_|_); exact hz.1.1; exact hz.1.2)
  obtain ⟨v, hv, -, e⟩ := g.across hu (hz.2.sub (g.price_Z hu))
  refine ⟨(u.1,v), ⟨hu.1, hv⟩, ?_⟩
  rw [← sub_add_sub_cancel _ (g.T u), e]
  apply Prod.ext
  · rw [Prod.fst_add]
    dsimp only
    rw [zero_add]
    exact Prod.ext (eu .plus) (eu .minus)
  · exact sub_add_cancel ..

/-! ### Branch

First, if the anchor's time separation is small compared with the
larger radius sine (smaller by `mon p`), the angles are very close and
our alignment sign must be plus.
-/

omit [ChartTheory] in
private theorem chord {x y : KESU} {p} (h : cone x y = 0) (ht : Price p (x.1 - y.1)) :
    Price p (x.2.1 - y.2.1) := by
  have e : krad (x.2.1 - y.2.1)^2 = 4 * K.sin ((x.1-y.1)/2)^2 := by
    have f := K.cos_two_mul' ((x.1-y.1)/2)
    rw [mul_div_cancel₀ _ two_ne_zero, sub_eq_zero.mp h] at f
    rw [krad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, x.2.2, y.2.2,
      dotProduct_comm y.2.1]
    karith [f]
  have g : Price (2*p) (krad (x.2.1 - y.2.1)^2) := by
    rw [e]
    zprice [(show Price p ((x.1-y.1)/2) by zprice [ht]).sin_of]
  rw [← price_krad_iff]
  zprice [g]

omit [ChartTheory] in
private theorem angle_close {x y : KESU} {p q} (e : Price (p+q) (x.2.1 - y.2.1))
    (h : ExactPrice q (s x)) : Price p (n x - n y) := by
  have v : Price (p+q) (s x • n x - s y • n y) := by
    rw [s_smul_n, s_smul_n]
    exact e.imQ
  have t : Price (p+q) (s x - s y) := price_s_sub e.chi_sub
  have u : Price (p+q) (s x • (n x - n y)) := by
    rw [show s x • (n x - n y) = (s x • n x - s y • n y) - (s x - s y) • n y by
      kmodule K]
    zprice [v, t, price_n y]
  zprice [u, h]

def small : Prop := Price (c.p + min g.rx g.ry) (c.τ g.anchor)

theorem angles (h : g.small) : Price c.p (n c.y - n c.x) := by
  have e := chord g.mark.cone h
  refine ((c.adjY g.mark.tile).price_n g.hy).sub_symm.sub_trans
    (Price.sub_trans ?_ ((c.adjX g.mark.tile).price_n g.hx))
  have a := c.large g.mark.tile
  rcases min_choice g.rx g.ry with l|l <;> rw [l] at e
  · exact (angle_close e (g.sX a)).sub_symm
  · exact angle_close e.sub_symm (g.sY a)

omit [ChartTheory] in
theorem plus_of (d : High 0 (n c.y - n c.x)) : g.δ = .plus := by
  have e : Solid (n c.x ⬝ᵥ n c.y) := by
    apply (show Solid 1 from ⟨.one, zero_lt_one⟩).also
    rw [← dot_n g.sx.ne_zero, ← dotProduct_sub]
    zprice [price_n c.x, d]
  have a := g.align
  cases h : g.δ
  · rfl
  · rw [h, Dir.val_minus, neg_one_mul] at a
    exact (e.pos.not_ge (neg_nonneg.mp a)).elim

theorem plus (h : g.small) : g.δ = .plus := g.plus_of ((g.angles h).high c.pos)

/-- Unless the centers agree, one longitudinal coordinate must be large.
Indeed if both are small then time gap is small; the angles are close;
we are aligned positively; and then null coordinates are within adjacency. -/
theorem large (ne : c.x ≠ c.y) : ¬ Price 0 (g.T g.anchor).1 := by
  intro h
  have p : ∀ σ, Price 0 (g.U σ g.anchor)
    | .plus => h.1
    | .minus => h.2
  have e (σ) : Price (c.p + min g.rx g.ry) (g.d σ g.anchor) := by
    rw [g.d_U]
    zprice [g.q_bound σ, p σ]
  have a := (e .plus).add (e (-.plus))
  rw [g.d_sum] at a
  have s' : g.small := by
    unfold small
    zprice [a]
  have b := g.plus s'
  refine ne (g.mark.agree (Adj.of_polar g.hx ?_ (g.angles s')))
  intro σ
  have h₀ := (p σ).also (g.price_U g.mark.tile σ).sub_symm
  have f : Price (c.p + g.q σ) (g.d σ 0) := by
    rw [g.d_U]
    zprice [h₀]
  have i : swap g.δ σ = σ := by rw [b]; rfl
  rw [g.d_co, X0, Y0, i, g.no_wrap b, mul_zero, add_zero] at f
  have l : ExactPrice (g.q σ) (c.L (co c.x σ)) := by
    rcases g.exact σ with v|v
    · exact v
    · rw [i] at v
      exact c.width.exact_of_sub v (f.high (lt_add_of_pos_left _ c.pos))
  exact l.div_price_iff.mpr f.sub_symm

omit [ChartTheory] in
private theorem locked {a b d : K} {p} (h : ¬ Price p a)
    (hb : Price p (b - a)) (hd : Price p (d - a)) : 0 < b * d := by
  obtain ⟨_, he⟩ := exists_exact (show a ≠ 0 from fun e => h (by rw [e]; exact .zero))
  have l := not_le.mp (mt he.price_iff.mpr h)
  have ne := mul_ne_zero (he.also (hb.high l)).ne_zero (he.also (hd.high l)).ne_zero
  exact (same_nonneg he.low (hb.high l) (hd.high l)).lt_of_ne' ne

theorem priceτ (hu : Price 0 u) : Price (c.p + min g.rx g.ry) (c.τ u - c.τ g.anchor) := by
  have e (v) (hv : Price 0 v) : Price (c.p + min g.rx g.ry) (c.τ v - c.τ 0) := by
    rw [τ, τ, X0, Y0, sub_sub_sub_comm]
    exact ((c.adjX hv).price_time c.width (fun σ =>
      (polar_co g.hx c.width g.sx σ).mono (min_le_left ..))).sub
      ((c.adjY hv).price_time c.width (fun σ =>
        (polar_co g.hy c.width g.sy σ).mono (min_le_right ..)))
  exact (e u hu).sub_trans (e _ g.mark.tile).sub_symm

theorem aligned (hd : g.δ = .plus) (hu : u ∈ c.range) (e : c.F u = 0) (σ : Dir) :
    0 ≤ g.U σ u * c.τ u := by
  rw [g.factor hu, mul_eq_zero] at e
  have f := e.resolve_left (mul_ne_zero (g.solidB hu).pos.ne'
    (neg_ne_zero.mpr g.scale_pos.ne'))
  have h : 0 ≤ g.U .plus u * g.U .minus u := by
    dsimp only [quad, T] at f
    rw [sub_eq_zero.mp f, ← krad_sq, coeff, hd, Dir.val_plus, one_mul]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (mon_pos _).le (sq_nonneg _)) g.scale_pos.le) (sq_nonneg _)
  have h' : 0 ≤ g.U σ u * g.U (-σ) u := by
    cases σ
    · exact h
    · rw [mul_comm]; exact h
  have a := g.d_sum σ u
  rw [g.d_U, g.d_U] at a
  karith [a * g.U σ u, sq_nonneg (g.U σ u) * mon_pos (c.p + g.q σ),
    h' * mon_pos (c.p + g.q (-σ))]

include g in
theorem oneSide (ne : c.x ≠ c.y) : c.OneSide := by
  intro u hu eu v hv ev
  by_cases h : g.small
  · obtain ⟨σ, hσ⟩ : ∃ σ, ¬ Price 0 (g.U σ g.anchor) := by
      by_contra! h
      exact g.large ne ⟨h .plus, h .minus⟩
    have d (w) (hw : Price 0 w) :=
      (g.price_U hw σ).sub_trans (g.price_U g.mark.tile σ).sub_symm
    apply nonneg_of_mul_nonneg_right _ (locked hσ (d u hu) (d v hv))
    karith [g.aligned (g.plus h) (c.large hu) eu σ *
      g.aligned (g.plus h) (c.large hv) ev σ]
  · exact (locked h (g.priceτ hu) (g.priceτ hv)).le

theorem diagonal (h : c.x = c.y) (i : Patch) (hi : Price 0 i) :
    g.T (i,i) = 0 := by
  let u := (i,i)
  have r : u ∈ c.range := c.large ⟨hi, hi⟩
  have e : c.Y u = c.X u := by rw [X, Y, h]
  have p := g.plus_of (by rw [h, sub_self]; exact .zero)
  have a (σ) : g.U σ u = 0 := by
    have t : swap g.δ σ = σ := by rw [p]; rfl
    rw [U, g.d_co, e, t, sub_self, g.no_wrap p, mul_zero, zero_add, zero_div]
  have b : lam (g.angle u) = 0 := by
    rw [← dotProduct_self_eq_zero, lam_sq (g.angle_dot r) (g.front r), g.last r, e,
      g.dotX r, p, Dir.val_plus, one_mul, sub_self]
  exact Prod.ext (Prod.ext (a .plus) (a .minus))
    (show g.Z u = 0 by rw [Z, b, smul_zero])

/-! ### Completion -/

def prism [ArcTheory] [ElemTheory] : c.Prism g.anchor where
  a := g.coeff
  T := g.T
  B := g.B
  k := -g.scale
  nonzero := neg_ne_zero.mpr g.scale_pos.ne'
  tameT := ((g.tameU _).pair (g.tameU _)).pair g.tameZ
  tameB := g.tameB
  unit h := (g.solidB h).exact
  diameter h := ((g.high_U h _).pair (g.high_U h _)).pair (g.high_Z h)
  affine hu hv ht := Prod.ext (g.affine _ hu hv ht) (g.affine _ hu hv ht)
  clock :=
    let ⟨_, hf, e⟩ := g.clock
    ⟨_, hf, fun u _ => e u⟩
  factor := g.factor
  onto := g.onto
  transverse := g.across .zero
  diagonal h i hi := (g.diagonal h i hi).trans (g.diagonal h 0 .zero).symm
  branch ne := ⟨g.oneSide ne, g.large ne⟩

end Stage

variable [ChartTheory] [LocalTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
    [GenericTheory]

/-- Frequencies linked by light-cone kernel lie in the cone relation, if
the input frequency obeys the cost bound (which ignores rim normals). -/
theorem Link.route {c : Cell} {ξ η} (h : c.Link ξ η)
    (hc : Cost c.L c.p c.y (-c.p) η) : c.Route ξ η := by
  by_cases hx : Core c.L c.x <;> by_cases hy : Core c.L c.y
  · exact h.core hx hy
  · exact h.core_mixed hc (iff_of_true hx hy)
  · exact h.core_mixed hc (iff_of_false hx (not_not.mpr hy))
  obtain ⟨_, hw⟩ := h.1
  obtain ⟨g⟩ := stage hw hx hy
  exact g.prism.route g.mark h (hc.polar hy)

end Cell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Cone
