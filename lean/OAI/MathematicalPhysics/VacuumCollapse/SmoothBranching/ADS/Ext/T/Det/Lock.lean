module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.BeltFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Flat.Flute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Meridian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det.Join
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Passing the tests on main

We carry matched Weyl coordinates to pairs of test charts, obtaining
the corresponding metric jet equalities with axial spacing ratio
precisely r/L (notation in `Flute`).

We sweep twice, updating the pitch after each crossing. Then we
swing the two markings (common pitch), also taking reflections,
still retaining all the tests.

The remaining input is consistency of probe tweaks. Starting
with the fuel `Gem` from the disk / hidden side of the bridge, and
keeping the metric adjustable on main, one can achieve the probes
specified by `Flute`. We take this as hypothesis `Locker` here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Page

open Flat ZoomCalc Cal Ell Ell.Orbit Matrix

variable [Request] [Design] [Block]

/-! ## A shared frame on aligned Weyl metrics -/

structure Form (j : Fin 2) where
  fiber : KMat 2 2
  step : K
  triangle : fiber 0 1 = 0
  diag (i) : 0 < fiber i i
  orientation : 0 < sign j * step
  small : Price 0 (diag2 fiber (step • 1))

variable {j : Fin 2}

def mat (c : Form j) : KMat 4 4 := diag2 c.fiber (c.step • 1)

private def basis (g : KMat 2 2) (s t : K) :=
  Matrix.of (vec2 (vec2 (s / t) 0) (vec2 (-g 1 0 / (s * t)) (s⁻¹)))

private lemma unit {g : KMat 2 2} {s t : K}
    (hs : s ^ 2 = g 1 1) (ht : t ^ 2 = -g.det)
    (ns : s ≠ 0) (nt : t ≠ 0) (sym : g.IsSymm) :
    (basis g s t)ᵀ * g * basis g s t = keta 2 := by
  have d : (keta 2 : KMat 2 2) = Matrix.of (vec2 (vec2 (-1) 0) (vec2 0 1)) := by
    ext i k; fin_cases i <;> fin_cases k <;> rfl
  rw [det_fin_two, sym.apply 1 0, ← hs] at ht
  rw [d]
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [basis, mul_apply, Fin.sum_univ_two, sym.apply 1 0, ← hs] <;> field_simp
  · linear_combination ht
  · simp
  · simp

private lemma sign_sq (j : Fin 2) : (sign j : K) ^ 2 = 1 := by
  fin_cases j
  · exact one_pow _
  · change (-1 : K) ^ 2 = _; norm_num

private lemma mk {G : Ten K} {u : K} (hg : G.IsSymm)
    (hp : Price 0 (gram G))
    (a : 0 < gram G 1 1) (l : Low 0 (gram G 1 1))
    (b : 0 < -(gram G).det) (m : Low 0 (gram G).det)
    (c : 0 < u) (p : Price 0 u) (j : Fin 2) :
    ∃ f : Form j, (mat f)ᵀ * diag2 (gram G) (u⁻¹ • 1) * mat f = η := by
  let s := K.sqrt (gram G 1 1)
  let t := K.sqrt (-(gram G).det)
  let k : K := sign j * K.sqrt u
  have ps : 0 < s := K.sqrt_pos.mpr a
  have pt : 0 < t := K.sqrt_pos.mpr b
  have v : Price 0 (basis (gram G) s t) := by
    have es : ExactPrice 0 s := by unfold s; zprice [a, l, price_matrix_iff.mp hp 1 1]
    have lt : Low 0 t := by unfold t; zprice [b, m]
    rw [price_matrix_iff]; intro i k
    fin_cases i <;> fin_cases k <;> simp only [basis, of_apply, Fin.zero_eta,
      Fin.mk_one, Fin.isValue, vec2_zero, vec2_one] <;>
      zprice [es, lt, price_matrix_iff.mp hp 1 0]
  have pk : Price 0 k := by
    unfold k
    have i : Price 0 (sign j : K) := by
      have i : Price 0 ((sign j : K) ^ 2) := by rw [sign_sq]; exact .one
      zprice [i]
    zprice [p, i]
  have pos : 0 < sign j * k := by
    unfold k; rw [← mul_assoc, ← pow_two, sign_sq, one_mul]
    exact K.sqrt_pos.mpr c
  refine ⟨⟨basis (gram G) s t, k, rfl, Fin.forall_fin_two.mpr ⟨div_pos ps pt, inv_pos.mpr ps⟩, pos,
    Round.Frame.diag_price v (by zprice [pk])⟩, ?_⟩
  have f := unit (K.sq_sqrt a.le) (K.sq_sqrt b.le) ps.ne' pt.ne' (gram_symm hg)
  have e : k * k = u := by unfold k; rw [← pow_two, mul_pow, sign_sq, K.sq_sqrt c.le, one_mul]
  simp only [mat, diag2_transpose, diag2_mul, transpose_smul, transpose_one,
    Matrix.smul_mul, one_mul, smul_smul]
  rw [f, mul_right_comm, e, mul_inv_cancel₀ c.ne', one_smul]
  exact Round.Frame.diag_eta

def Fits (c : Form j) (E : Profile) (x : KV 2) (r L : K) :=
  (mat c)ᵀ * glass E x DVal r L (eye E x) * mat c = η

lemma exists_form [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]
    {E : Profile} {x : KV 2}
    (h : Box E x DVal roundness) (j : Fin 2) :
    ∃ c : Form j, Fits c E x 1 1 := by
  have m := h.pure _ mem_disc_self
  have a := (m.metr _ (bot2_stack2 0 x)).isSymm
  rw [station, bot2_stack2] at a
  have p := (h.near _ mem_disc_self).fst
  change Price _ (E x - η) at p
  have f := gram_fair.det.price_sub (by simpa using m.fst) p
  rw [gram_det] at f
  have g := (gram_fair.entry 1 1).price_sub m.fst p
  change Price _ (gram (E x) 1 1 - 1) at g
  obtain ⟨c, e⟩ := mk a ((gram_fair.bound _ m.fst).mono (by simp)) (axis_pos m.fst)
    (by zprice [g]) (neg_pos.mpr (gram_neg m.fst)) (by zprice [f]) (sq_pos m.close)
    ((sq_fair.bound _ m.close).mono (by simp)) j
  refine ⟨c, ?_⟩
  rw [Fits, h.formula one_ne_zero mem_disc_self, dial, inv_one,
    show (vec2 (1 : K) 1) = fun _ => 1 by exact ext2 rfl rfl, diagonal_one, one_mul, mul_one,
    eye, bot2_stack2, h.channel_self, Flat.depth, one_pow, inv_one, one_mul, e]

/-! ## Returning to the pocket -/

open Glide Stage

variable [Ridge] [Loop]

local notation "B" => Belt.base Lane.main

def post (b : Spine K) (z) := (B).x (stance .main b z)

def place (b : Spine K) (z) (y : KV 4) :=
  z + b.a⁻¹ • bot2 y

def portal (b : Spine K) (z) (y : KV 4) :=
  stack2 (b.pocketUnit • top2 y) (post b (place b z y))

def path (b : Spine K) (z) :=
  diag2 1 (rake (stance .main b) z)

def profile (g : MetricK) : Profile :=
  fun z => Round.Frame.transferᵀ * Mer.pullG g z * Round.Frame.transfer

variable {b : Ann K}

abbrev width : ℝ := s 405

omit [Ridge] [Loop] in
lemma point_place (b : Spine K) (z : KV 2) (y : KV 4) :
    Det.shift b (root z) y = root (place b z y) := by
  simp [Det.shift, root, place, bot2, div_eq_inv_mul]

/-- We may vary E to use profile lemmas with abstract arguments. -/
structure Port (b : Ann K) (p : K) (E : Profile) : Prop extends
    Kit .main b, Rim .main b where
  pitch : p ∈ disc 0 b.p₀
  profile : E = Page.profile b.gCart

variable {p : K} {E : Profile}

section
variable (h : Port b p E) (j : Fin 2) {y : KV 4}
include h

variable [ArcTheory]

private lemma jac_portal (m : place b.toSpine (Det.cross j p) y ∈ disc (s 284) (Det.cross j p)) :
    HolAt (portal b.toSpine (Det.cross j p)) y ∧
    Glide.jac (portal b.toSpine (Det.cross j p)) y =
      b.pocketUnit • path b.toSpine (place b.toSpine (Det.cross j p) y) := by
  have g := (stance_hol h.toKit (z := Det.cross j p) h.pitch).at_disc
    ((show High _ _ from m).mono (by price []))
  constructor
  · have v : HolAt (place b.toSpine (Det.cross j p)) y :=
      ⟨0, (Hol.const _).add ((Hol.const _).smul (hol_bot2 Hol.id))⟩
    have q := g.comp v
    obtain ⟨r, f⟩ := q
    exact ⟨r, hol_stack2 ((Hol.const _).smul (hol_top2 Hol.id))
      ((Hol.const _).add ((Hol.const _).smul f))⟩
  · apply Flat.jac_eq
    intro v
    have top := (HasDifZ.const b.pocketUnit).smul' (diff_top y v)
    have w := (HasDifZ.const (Det.cross j p)).add
      ((HasDifZ.const b.a⁻¹).smul' (diff_bot y v))
    have post_d := (HasDifZ.const (B).origin).add
      ((HasDifZ.const (B).len).smul' (w.comp g))
    apply (diff_stack top post_d).congr_value
    simp only [zero_smul, zero_add]
    rw [← place, ← rake_mul g, mulVec_smul, smul_smul, ← div_eq_mul_inv, ← h.sized.len,
      ← Spine.pocketUnit, path, diag_smul, ← panel_diag, panel_mulVec, zero_mulVec,
      zero_mulVec, zero_add, add_zero, smul_mulVec, smul_mulVec, one_mulVec]

private lemma shot_portal [Belt.Geometry] (m : place b.toSpine (Det.cross j p) y ∈
    disc (s 284) (Det.cross j p)) :
    (shot .main b.toSpine (p, half j)).g y =
      let q := path b.toSpine (place b.toSpine (Det.cross j p) y)
      qᵀ * station E (portal b.toSpine (Det.cross j p) y) * q := by
  change plate _ (Det.shift _ (root (Det.cross j p)) _) = _
  have t := onward h.pitch (((show High _ _ from m).apply 0).mono (by price []))
  rw [point_place, plate_eq h.toKit t, h.profile]
  simp only [Round.Frame.met_eq, station, portal, bot2_stack2]
  rfl

end

def line (c : Form j) (u : K) (center : KV 4) (y : KV 4) :=
  center + u • (mat c *ᵥ y)

omit [Ridge] [Loop] in
lemma hol_line (c : Form j) (u center) {S} : Hol (line c u center) S :=
  (Hol.const _).add ((Hol.const _).smul ((Hol.const _).mulVecZ Hol.id))

omit [Ridge] [Loop] in
lemma jac_line (c : Form j) (u center y) :
    Glide.jac (line c u center) y = u • mat c := by
  apply Flat.jac_eq
  intro v
  exact ((HasDifZ.const center).add ((HasDifZ.const u).smul'
    (HasDifZ.id.linear (mat c).toLin'))).congr_value (by simp [smul_mulVec])

/-- A Weyl-aligned camera at a crossing. -/
structure Scene (j : Fin 2) where
  b : Ann K
  p : K
  E : Profile
  x : KV 2
  r : K
  L : K
  c : Form j
  port : Port b p E
  here : post b.toSpine (Det.cross j p) = x
  booth : Booth E x DVal roundness
  fit : Fits c E x r L
  scale : High 0 (r - 1)
  change : High 0 (L - 1)

namespace Scene
variable (d : Scene j) {y : KV 4}

abbrev U := d.b.pocketUnit
abbrev W := eye d.E d.x
abbrev z := Det.cross j d.p
def film := shot .main d.b.toSpine (d.p, half j)
def g := glass d.E d.x DVal d.r d.L
abbrev q := line d.c d.U d.W
abbrev map := lens d.E d.x DVal d.r d.L

lemma q_zero : d.q 0 = d.W := by simp [q, line]

private lemma q_price (hy : y ∈ disc width 0) :
    Price (s 404) (d.q y - d.W) := by
  have u := d.port.sized.unit
  rw [depthVal] at u
  rw [q, line, add_sub_cancel_left]
  change ExactPrice _ d.U at u
  zprice [hy, u, show Price 0 (mat d.c) from d.c.small]

private lemma cross (hy : y ∈ disc width 0) : d.q y ∈ disc DVal d.W :=
  (d.q_price hy).high (by price [])

def foot (y : KV 4) :=
  bot2 (d.map (d.q y))

abbrev st := stance .main d.b.toSpine
def request (y) := d.st d.z + d.b.len⁻¹ • (d.foot y - d.x)
def select (y) := back d.st (s 284) d.z (d.request y)

def chart (y) :=
  stack2 (d.U⁻¹ • top2 (d.map (d.q y))) (d.b.a • (d.select y - d.z))

private lemma foot_eq :
    d.foot y = channel d.E d.x DVal (bot2 (d.q y)) :=
  bot2_stack2 ..

variable [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]

private lemma foot_price (hy : y ∈ disc width 0) :
    Price (s 404) (d.foot y - d.x) := by
  rw [d.foot_eq]
  apply d.booth.price_channel (field (d.cross hy))
  have g := d.q_price hy
  exact price_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨g.apply 2, g.apply 3⟩)

omit [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory] in
private lemma set_price : Price 0 (setTo d.r d.L) := by
  have v : Price 0 (dial d.L) := by
    rw [price_matrix_iff]
    intro i j; fin_cases i <;> fin_cases j <;> simp [dial] <;> zprice [d.change]
  unfold setTo; zprice [v, d.scale]

private lemma fiber_price (hy : y ∈ disc width 0) :
    Price (s 404) (top2 (d.map (d.q y))) := by
  have t : Price (s 404) (top2 (d.q y)) := by
    have g := d.q_price hy
    have i : Price _ (d.q y 0 - 0) := g.apply 0
    have j : Price _ (d.q y 1 - 0) := g.apply 1
    rw [sub_zero] at i j
    exact price_pi_iff.mpr (Fin.forall_fin_two.mpr ⟨i, j⟩)
  have p := d.foot_price hy
  rw [map, lens, top2_stack2, ← d.foot_eq]
  exact ((d.set_price.mulVec t).mono (by simp)).sub
    (d.booth.price_shift (p.high (by price [])) p)

private lemma member (hy : y ∈ disc width 0) :
    d.request y ∈ disc (s 284) (d.st d.z) :=
  add_mem_disc (by zprice [d.port.sized.length, d.foot_price hy])

lemma map_hol :
    Hol (fun y => d.map (d.q y)) (disc width 0) :=
  (d.booth.hol_lens _ _).comp (hol_line ..) fun _ => d.cross

variable [GenericTheory] [Belt.Geometry]

lemma hol : Hol d.chart (disc width 0) := by
  obtain ⟨M, f⟩ := stance_rise d.port.toKit d.port.pitch j
  have a : Hol d.request (disc width 0) :=
    (Hol.const _).add ((Hol.const _).smul ((hol_bot2 d.map_hol).sub (.const _)))
  have s : Hol d.select (disc width 0) := f.inverse.comp a fun _ => d.member
  exact hol_stack2 ((Hol.const _).smul (hol_top2 d.map_hol))
    ((Hol.const _).smul (s.sub (.const _)))

lemma zero : d.chart 0 = 0 := by
  obtain ⟨M, f⟩ := stance_rise d.port.toKit d.port.pitch j
  have e : d.map (d.q 0) = stack2 0 d.x := by rw [d.q_zero]; exact d.booth.lens_eye ..
  have v : d.select 0 = d.z := f.back_eq mem_disc_self (by
    simp [request, foot, e])
  rw [chart, e, top2_stack2, v, sub_self, smul_zero, smul_zero]
  ext i; fin_cases i <;> rfl

private lemma select_spec (hy : y ∈ disc width 0) :
    d.select y ∈ disc (s 284) d.z ∧ d.st (d.select y) = d.request y :=
  let ⟨_, f⟩ := stance_rise d.port.toKit d.port.pitch j
  f.spec (d.member hy)

lemma price (y) (hy : y ∈ disc width 0) : Price 0 (d.chart y) := by
  have u := d.port.sized.unit
  have a := d.port.sized.a
  rw [depthVal] at u a
  change ExactPrice _ d.U at u
  have i : Price 0 (d.U⁻¹ • top2 (d.map (d.q y))) := by
    zprice [u, d.fiber_price hy]
  have k : Price 0 (d.b.a • (d.select y - d.z)) := by
    zprice [a, mem_disc.mp (d.select_spec hy).1]
  intro l; fin_cases l
  · exact i 0
  · exact i 1
  · exact k 0
  · exact k 1

private lemma relation (hy : y ∈ disc width 0) :
    place d.b.toSpine d.z (d.chart y) ∈ disc (s 284) d.z ∧
    portal d.b.toSpine d.z (d.chart y) = d.map (d.q y) := by
  have t : place d.b.toSpine d.z (d.chart y) = d.select y := by
    rw [place, chart, bot2_stack2, inv_smul_smul₀ d.port.sized.a.ne_zero, add_sub_cancel]
  have r : post d.b.toSpine (d.select y) = d.foot y := by
    have e : (B).origin + d.b.len • d.st d.z = d.x := by
      rw [d.port.sized.len]
      exact d.here
    change (B).x (d.st _) = _
    rw [(d.select_spec hy).2, Belt.x, request, ← d.port.sized.len, smul_add, ← add_assoc,
      e, smul_inv_smul₀ d.port.sized.length.ne_zero, add_sub_cancel]
  rw [portal, t, r]
  refine ⟨(d.select_spec hy).1, ?_⟩
  rw [chart, top2_stack2, U, smul_inv_smul₀ d.port.sized.unit.ne_zero]
  ext i; fin_cases i <;> rfl

private lemma chain (hy : y ∈ disc width 0) :
    path d.b.toSpine (place d.b.toSpine d.z (d.chart y)) * Glide.jac d.chart y =
      Glide.jac d.map (d.q y) * mat d.c := by
  have e := Glide.jac_congr (x := y)
    (F := portal d.b.toSpine d.z ∘ d.chart) (G := d.map ∘ d.q)
    ⟨_, fun _ h => (d.relation (disc_subset hy h)).2⟩
  have v := jac_portal d.port j (d.relation hy).1
  rw [Glide.jac_comp v.1 (d.hol.at_disc hy), v.2, Glide.jac_comp
    ((d.booth.hol_lens _ _).at_disc (d.cross hy))
    ((hol_line ..).at_disc hy), q, jac_line, Matrix.smul_mul, Matrix.mul_smul] at e
  exact smul_right_injective _ d.port.sized.unit.ne_zero e

lemma aligned (hy : y ∈ disc width 0) :
    (d.r ^ 2)⁻¹ • Glide.pull d.film.g d.chart y =
      (mat d.c)ᵀ * d.g (d.q y) * mat d.c := by
  rw [film, Glide.pull, shot_portal d.port j (d.relation hy).1, (d.relation hy).2,
    ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc]
  rw [d.chain hy, g, glass, Glide.pull, map]
  simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

def top := setTo d.r d.L * d.c.fiber

private lemma block :
    ∃ (A : KMat 2 2) (v : KV 2), (∀ i, 0 < v i) ∧
      Glide.jac d.chart 0 = panel d.top A 0 (diagonal v) := by
  have e := d.chain mem_disc_self
  have z : place d.b.toSpine d.z (d.chart 0) = d.z := by
    rw [d.zero, place, show bot2 0 = 0 by exact ext2 rfl rfl, smul_zero, add_zero]
  let a := axle d.b.toSpine j d.p
  have P : path d.b.toSpine d.z = diag2 1 (diagonal a) :=
    congrArg (diag2 1) (rake_diag d.port.toKit d.port.pitch j)
  let m := dataAt d.E d.x
  let c := vec2 (flux m 0) (star m 1)
  have C : compass m = diagonal c := d.booth.compass_diagonal
  have s (i) : 0 < c i := by
    have v := d.booth.compass_close mem_disc_self
    change Price _ (compass m - _) at v
    rw [C] at v
    have p := price_matrix_iff.mp v i i
    rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at p
    zprice +sign [p, slope_pos, slope_exact]
  have A (i) : 0 < sign j * a i := (axle_price d.port.toKit d.port.pitch j i).2
  have n (i) : a i ≠ 0 := right_ne_zero_of_mul (A i).ne'
  have Q : ∀ J : KMat 4 4,
      diag2 1 (diagonal a⁻¹) * (diag2 1 (diagonal a) * J) = J := by
    intro J
    rw [← mul_assoc, diag2_mul, diagonal_mul_diagonal,
      show (fun i => a⁻¹ i * a i) = fun _ => 1 from funext fun i => inv_mul_cancel₀ (n i),
      diagonal_one, one_mul, Round.Frame.diag_one, one_mul]
  have J := d.booth.jac_lens d.r d.L mem_disc_self
  simp only [eye, bot2_stack2, d.booth.channel_self] at J
  change Glide.jac d.map d.W = shear _ (compass m)⁻¹ _ at J
  rw [z, P, d.q_zero, J, C] at e
  have h : d.c.step • (1 : KMat 2 2) = diagonal (fun _ => d.c.step) := by
    ext; simp [diagonal_apply, one_apply]
  rw [← Q (Glide.jac d.chart 0), e, mat, h, ← panel_diag, ← panel_diag, shear,
    show (diagonal c)⁻¹ = diagonal c⁻¹ from
      Matrix.inv_eq_left_inv (by
        rw [diagonal_mul_diagonal,
          show (fun i => c⁻¹ i * c i) = fun _ => 1 from funext fun i => inv_mul_cancel₀ (s i).ne',
          diagonal_one])]
  simp only [panel_mul, one_mul, mul_zero, zero_mul, zero_add, add_zero, diagonal_mul_diagonal]
  refine ⟨_, _, fun i => ?_, rfl⟩
  change 0 < (a i)⁻¹ * ((c i)⁻¹ * d.c.step)
  rw [mul_left_comm]
  refine mul_pos (inv_pos.mpr (s i)) ?_
  have v := mul_pos (inv_pos.mpr (A i)) d.c.orientation
  rw [mul_inv, mul_comm (sign j)⁻¹, mul_assoc, inv_mul_cancel_left₀
    (left_ne_zero_of_mul (A i).ne')] at v
  exact v

lemma split (y) :
    d.chart y = d.chart (Paper.base y) + Glide.jac d.chart 0 *ᵥ (y - Paper.base y) := by
  let v := top2 (y - Paper.base y)
  have u : bot2 (y - Paper.base y) = 0 :=
    ext2 (sub_self _) (sub_self _)
  have e : d.q y - d.q (Paper.base y) =
      d.U • stack2 (d.c.fiber *ᵥ v) 0 := by
    rw [q, line, line, add_sub_add_left_eq_sub, ← smul_sub, ← mulVec_sub,
      mat, ← panel_diag, panel_mulVec, u, zero_mulVec, zero_mulVec, add_zero, mulVec_zero, add_zero]
  have l : bot2 (d.q y) = bot2 (d.q (Paper.base y)) := by
    refine ext2 (sub_eq_zero.mp ?_) (sub_eq_zero.mp ?_)
    · exact (congrFun e 2).trans (mul_zero _)
    · exact (congrFun e 3).trans (mul_zero _)
  have r : top2 (d.q y) - top2 (d.q (Paper.base y)) = d.U • (d.c.fiber *ᵥ v) :=
    ext2 (congrFun e 0) (congrFun e 1)
  have k : d.select y = d.select (Paper.base y) := by
    simp only [select, request, foot_eq, l]
  obtain ⟨_, _, _, b⟩ := d.block
  rw [b, panel_mulVec, u, mulVec_zero, zero_mulVec, mulVec_zero, add_zero, add_zero]
  have f : d.U⁻¹ • top2 (d.map (d.q y)) =
      d.U⁻¹ • top2 (d.map (d.q (Paper.base y))) + d.top *ᵥ v := by
    rw [← sub_eq_iff_eq_add', ← smul_sub, map]
    simp only [lens, l, top2_stack2, sub_sub_sub_cancel_right, ← mulVec_sub, r,
      mulVec_smul, mulVec_mulVec]
    exact inv_smul_smul₀ d.port.sized.unit.ne_zero _
  rw [chart, chart, k, f]
  ext i; fin_cases i
  · rfl
  · rfl
  · exact (add_zero _).symm
  · exact (add_zero _).symm

def card : Card K := Paper.stamp (s 210) d.r d.chart

lemma thin : Thin d.card :=
  ⟨(Paper.light_stamp d.hol (by price []) d.price
    (r := d.r) (by zprice +sign [d.scale])).mono (by price []), d.scale⟩

open D.Geo D.Geo.Meridian

variable [OrthoTheory]

omit [ArcTheory] [ElemTheory] [ZoomTheory] [IntegrationTheory] [OrbitTheory]
  [GenericTheory] [Belt.Geometry] [OrthoTheory] in
lemma broad : d.film.Broad := d.port.broad d.port.pitch

lemma base : Glide.jac d.chart 0 = d.film.basis d.card := by
  obtain ⟨A, v, p, e⟩ := d.block
  have a : d.top 0 1 = 0 := by
    simp [top, setTo, dial, d.c.triangle]
  have l : 0 < d.L := by zprice +sign [d.change]
  have r : 0 < d.r := by zprice +sign [d.scale]
  have pos (i) : 0 < d.top i i := by
    rw [top, setTo, dial, Matrix.smul_mul, Matrix.smul_apply, diagonal_mul]
    refine mul_pos r (mul_pos ?_ (d.c.diag i))
    fin_cases i
    · exact l
    · exact inv_pos.mpr l
  apply ortho_unique (d.broad.close d.thin.light)
  · have u := d.aligned mem_disc_self
    rw [d.q_zero, Glide.pull, d.zero, g, d.fit] at u
    rw [Film.scaled, Matrix.mul_smul, Matrix.smul_mul, mink_keta]
    exact u
  · rw [e]; intro i; fin_cases i
    · exact pos 0
    · exact pos 1
    · exact p 0
    · exact p 1
  · rw [e]; intro i hi; fin_cases i
    · exact a
    · exact (hi rfl).elim
    · rfl
    · rfl
  · rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; rfl

private def copy (y : KV 4) :=
  (mat d.c)ᵀ * d.g (d.q y) * mat d.c

private lemma prints :
    JoinMat (s 210) 0 (d.film.metric d.card) d.copy := by
  have v : JoinMat (s 210) (d.chart 0) d.film.g d.film.g := by
    rw [d.zero]
    have m := d.broad.hol.at_disc mem_disc_self
    exact fun i j => JoinAt.refl (nice_zoom.mpr (m.entryZ i j))
  have n : JoinMat (s 210) 0 (Glide.pull d.film.g d.chart)
      (Glide.pull d.film.g (d.film.map d.card)) := by
    refine v.pull fun i => ?_
    have e := Paper.join_stamp (n := s 210) d.hol d.price
      (fun y _ => d.split y) d.r i
    rw [d.zero, d.base] at e
    exact e
  intro i j
  exact ((JoinAt.const (d.r ^ 2)⁻¹).mul (n i j).symm).congr
    (Filter.Eventually.of_forall fun _ => rfl)
    ⟨width, fun _ hy => congrArg (fun M : KMat 4 4 => M i j) (d.aligned hy)⟩

def report := d.film.record d.card

lemma spacing :
    d.report.spacing = (d.U / 3 * d.c.fiber 1 1) * (d.r / d.L) := by
  have f : d.film.freq = d.U / 3 := one_mul _
  obtain ⟨_, _, _, e⟩ := d.block
  change d.film.freq * d.film.basis d.card 1 1 = _
  rw [f, ← d.base, e]
  change _ * d.top 1 1 = _
  rw [top, setTo, dial, Matrix.smul_mul, Matrix.smul_apply, diagonal_mul,
    vec2_one, smul_eq_mul, div_eq_mul_inv d.r, mul_assoc]
  ring

lemma share (u : Scene j) (center : d.W = u.W) (frame : d.c = u.c)
    (join : JoinMat (s 210) d.W d.g u.g) (i) (hi : Det.depth i ≤ s 210) :
    d.report.germ i = u.report.germ i := by
  have pq : d.q = u.q := by
    have : d.U = u.U := d.port.sized.same u.port.sized
    rw [q, q, frame, this, center]
  have v : JoinMat (s 210) 0 d.copy u.copy := by
    have k : JoinMat (s 210) 0 (fun y => d.g (d.q y)) (fun y => u.g (d.q y)) := by
      have e : HolAt d.q 0 := ⟨0, hol_line ..⟩
      rw [← d.q_zero] at join
      exact fun i j => (join i j).comp (fun i => JoinAt.refl (nice_zoom.mpr (e.apply i)))
    have t : JoinMat (s 210) (0 : KV 4) (fun _ => (mat d.c)ᵀ) (fun _ => (mat d.c)ᵀ) :=
      fun _ _ => JoinAt.const _
    unfold copy
    rw [← frame, ← pq]
    exact (t.mul k).mul (fun _ _ => JoinAt.const _)
  rcases i with _|⟨⟨n, w⟩, i, k⟩
  · change _ * 0 = _ * 0
    rw [mul_zero, mul_zero]
  exact ((((d.prints i k).trans (v i k)).trans (u.prints i k).symm).mono hi).iter w

end Scene

end Page
end

/-! ## Sweeping at one crossing -/

section
open Flat Page ZoomCalc Cal Ell Stage Glide Filter

variable [Request] [Design] [Block] [Ridge] [Loop]

structure Sweep (j : Fin 2) (σ : ℝ) (a : Grid (s 210))
    (E : Keys (s 210) → Profile) (b : Keys (s 210) → Ann K) (p : K) : Prop where
  flute : Flute a E σ
  gap : s 574 ≤ σ
  port {z} : z ∈ keys (s 210) → Port (b z) p (E z)
  post : Page.post (b 0).toSpine (Det.cross j p) = eqt a.p
  stance {z} : z ∈ keys (s 210) → Price (σ / 2)
    (Det.stance .main (b z).toSpine (Det.cross j p) -
     Det.stance .main (b 0).toSpine (Det.cross j p))

namespace Sweep

variable [ArcTheory] [ElemTheory] [ZoomTheory] [Belt.Geometry] [GenericTheory]
  {j : Fin 2} {σ : ℝ} {a : Grid (s 210)} {E : Keys (s 210) → Profile}
  {b : Keys (s 210) → Ann K} {p : K} {z : Keys (s 210)}

variable (h : Sweep j σ a E b p)
include h

lemma find_post (hz : z ∈ keys (s 210)) :
    ∃ q, Price (σ / 2) (q - p) ∧ Port (b z) q (E z) ∧
      Page.post (b z).toSpine (Det.cross j q) = perch a E z := by
  let B := Belt.base .main
  let x := perch a E z
  let w := B.z x
  have k := h.port hz
  have l : ExactPrice DVal B.len := k.sized.len ▸ k.sized.length
  have v : B.x w = x := by
    unfold w Belt.z Belt.x
    rw [smul_inv_smul₀ l.ne_zero, add_sub_cancel]
  have n : w 1 = 0 := by
    change _ * ((0 : K) - 0) = 0
    simp
  have d : Price (σ / 2)
      (w - Det.stance .main (b z).toSpine (Det.cross j p)) := by
    refine Price.sub_trans ?_ (h.stance hz).sub_symm
    have e := h.flute.price_perch hz
    rw [← h.post] at e
    change Price _ (x - B.x _) at e
    rw [← v, Belt.x, Belt.x, add_sub_add_left_eq_sub, ← smul_sub] at e
    zprice [e, l, h.gap]
  obtain ⟨q, m, g⟩ := stance_seek k.toKit k.pitch n (by price [h.gap]) d
  refine ⟨q, m, { k with pitch := onward k.pitch (m.high (by price [h.gap])) }, ?_⟩
  rw [Page.post, g]
  exact v

end Sweep

open D.Geo D.E.Touch

def stretch (σ : ℝ) (t : ℝ) : K := 1 + mon (σ + 1) * K.real t

structure Answer (R : Record K) (j : Fin 2) (σ : ℝ) (b : Keys (s 210) → Ann K) (p : K)
    (t : ℝ) (z : Keys (s 210)) (q : K) (c : Card K) (u : K) : Prop where
  keys : z ∈ keys (s 210)
  pitch : Price (σ / 2) (q - p)
  thin : Thin c
  spacing : ((shot .main (b z).toSpine (q, half j)).record c).spacing = R.spacing * u
  germ : ∀ i, Det.depth i ≤ s 210 →
    ((shot .main (b z).toSpine (q, half j)).record c).germ i = R.germ i
  ratio : Price (σ + 2) (u - (stretch σ t)⁻¹)

omit [Ridge] [Loop] in
private lemma stretch_cost (σ t) : Price (σ + 1) (stretch σ t - 1) := by
  rw [stretch, add_sub_cancel_left]
  zprice []

namespace Sweep
variable [ArcTheory] [ElemTheory] [ZoomTheory] [Belt.Geometry] [GenericTheory]
  [IntegrationTheory] [OrbitTheory] [EE.Theory] [OrthoTheory]
  {j : Fin 2} {σ : ℝ} {a : Grid (s 210)} {E : Keys (s 210) → Profile}
  {b : Keys (s 210) → Ann K} {p : K}

variable (h : Sweep j σ a E b p)
include h

lemma family :
    ∃ R : Record K, R.Budget ∧ ∀ t, ∃ z q c u, Answer R j σ b p t z q c u := by
  have m := h.flute.booth mem_disc_self
  obtain ⟨c, fit⟩ := exists_form m.toBox j
  have one : High 0 ((1 : K) - 1) := by simp
  let d : Page.Scene j :=
    ⟨b 0, p, E 0, eqt a.p, 1, 1, c, h.port mem_disc_self, h.post, m, fit, one, one⟩
  refine ⟨d.report, d.broad.budget d.thin.light, fun t => ?_⟩
  let L := stretch σ t
  have g : Price (σ + 1) (L - 1) := stretch_cost ..
  obtain ⟨z, hz, r, f, jt⟩ := h.flute.match_jet g
  obtain ⟨q, k, pt, post⟩ := h.find_post hz
  have val : glass (E 0) (eqt a.p) DVal 1 1 d.W =
      glass (E z) (perch a E z) DVal r L d.W :=
    Matrix.ext fun i k => (jt i k).value
  have e : eye (E z) (perch a E z) = d.W := h.flute.eye_eq hz
  have fit' : Fits c (E z) (perch a E z) r L := by
    rw [Fits, e, ← val]; exact fit
  let y : Page.Scene j :=
    ⟨b z, q, E z, perch a E z, r, L, c, pt, post, h.flute.stage hz, fit',
      f.high (by price [h.gap]), g.high (by price [h.gap])⟩
  refine ⟨z, q, y.card, r / L, hz, k, y.thin, ?_,
    fun i hi => (d.share y e.symm rfl jt i hi).symm, ?_⟩
  · change y.report.spacing = _
    have v : y.U = d.U := y.port.sized.same d.port.sized
    rw [y.spacing, d.spacing, v,
      show d.r / d.L = 1 from div_one _, mul_one]
  · change Price _ (r / L - L⁻¹)
    rw [← one_div, ← sub_div]
    zprice [g, f, h.gap]

end Sweep

omit [Ridge] [Loop] in
private lemma separation {σ : ℝ} (d : s 574 ≤ σ)
    (i j : ℝ) (ne : i ≠ j) :
    Low (σ + 1) ((stretch σ i)⁻¹ - (stretch σ j)⁻¹) := by
  have v (k) : ExactPrice 0 (stretch σ k) := by zprice [stretch_cost σ k, d]
  have l : Low (σ + 1) (stretch σ j - stretch σ i) := by
    rw [stretch, stretch, add_sub_add_left_eq_sub, ← mul_sub, ← map_sub]
    zprice [(Shadows.real _).low (sub_ne_zero.mpr ne.symm)]
  rw [inv_sub_inv (v i).ne_zero (v j).ne_zero]
  zprice [v i, v j, l]

abbrev fee (σ : ℝ) := (s 210 : ℝ) * (s 402 + (σ + 1))

lemma Sweep.find [Battery] [Badge]
    [ArcTheory] [ElemTheory] [ZoomTheory] [Belt.Geometry] [GenericTheory]
    [IntegrationTheory] [OrbitTheory] [EE.Theory] [OrthoTheory]
    {j : Fin 2} {σ : ℝ} {a : Grid (s 210)} {E : Keys (s 210) → Profile}
    {b : Keys (s 210) → Ann K} {p : K} (h : Sweep j σ a E b p) :
    ∃ z ∈ keys (s 210), ∃ q, Price (σ / 2) (q - p) ∧
      ∃ c, Thin c ∧ PassAt (b z).toSpine q (half j) c (fee σ) := by
  obtain ⟨R, B, H⟩ := h.family
  choose z q c u p using H
  have tiny (i) : Price (s 500) (u i - 1) := by
    have v : Price (σ + 1) ((stretch σ i)⁻¹ - 1) := by
      have d := stretch_cost σ i
      rw [← inv_one (G := K), inv_sub_inv (by zprice [d, h.gap]) one_ne_zero]
      zprice [d, h.gap]
    exact Price.sub_trans ((p i).ratio.mono (by price [h.gap])) (v.mono (by price [h.gap]))
  have sep (i k) (n : i ≠ k) : Low (σ + 1) (u i - u k) := by
    have d := (p i).ratio.sub (p k).ratio
    rw [sub_sub_sub_comm] at d
    zprice [d, separation h.gap _ _ n]
  let A (i) := (shot .main (b (z i)).toSpine (q i, half j)).record (c i)
  obtain ⟨i, e⟩ := (Record.sweep B A (fun i => (p i).germ) u tiny
    (fun i => (p i).spacing) (by price [h.gap]) le_rfl sep).exists
  exact ⟨_, (p i).keys, _, (p i).pitch, _, (p i).thin, e⟩

end

/-! ## The two crossings -/

section
open Flat Page Glide Bridge Stage ZoomCalc Cal Ell

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [KRespond] [Gold] [Tuned] [DiskBase] [BareDisk] [Hidden]

abbrev blur : ℝ := s 477

structure Fuel (S : KFieldM) : Prop where
  gem : Gem Hidden.D blur S Hidden.H
  price : Price (s 573) (S - Hidden.Sd1)

lemma Fuel.start : Fuel Hidden.Sd1 := by
  have w : (s 473 : ℝ) ≤ blur := by price []
  have g := Hidden.gem1
  have l := g.light
  refine ⟨{g with light := ?_}, by simp⟩
  exact { l with
    width := l.width.mono w
    sourceS := { l.sourceS with hol := fun x => (l.sourceS.hol x).mono (disc_anti w) }
    sourceH := { l.sourceH with hol := fun x => (l.sourceH.hol x).mono (disc_anti w) } }

def body (S : KFieldM) := ice S Hidden.H
def field (S : KFieldM) := profile (body S)
def offset := K.real Tuned.c * unitOff .base
def room (S : KFieldM) :=
  (Tuned.run (body S)).mark Tuned.ref offset offset
def spot (S : KFieldM) (p : K) (j : Fin 2) := Page.post (room S).toSpine (Det.cross j p)

omit [Forecast] [KRespond] [DiskBase] [BareDisk] [Hidden] in
lemma offset_ok : Window Tuned.c offset := by
  refine ⟨mul_le_mul_of_nonneg_right ?_ (mon_pos _).le, le_rfl⟩
  exact half_le_self ((Shadows.real _).pos Tuned.c_pos).le

abbrev Aim (p : K) := Price (s 550) (p - Tuned.ref)

local notation "Belt₀" => Belt.base Lane.main

structure Locker : Prop where
  adjusted {S} : Fuel S → Adjusted Tuned.θ (body S)
  nudge {S p} : Fuel S → Aim p →
    ∀ j (σ : ℝ), s 574 ≤ σ → σ ≤ s 575 →
    ∃ (a : Grid (s 210)) (g : Keys (s 210) → KFieldM),
      g 0 = S ∧
      (∀ z ∈ keys (s 210), Fuel (g z)) ∧
      (∀ z ∈ keys (s 210), ∀ X ∈ (Belt₀).area,
        Price (0.9 * σ) (body (g z) X - body S X)) ∧
      spot S p j = eqt a.p ∧
      Flute a (fun z => field (g z)) σ

namespace Room

variable {S S' : KFieldM} {p : K}

abbrev OK (S : KFieldM) := Adjusted Tuned.θ (body S)

lemma kit (h : OK S) : Kit .main (room S) :=
  Tuned.kit h _ _ _ (by simp) offset_ok offset_ok

lemma cart (h : OK S) : (room S).gCart = body S := Tuned.gCart h

lemma spine (h : OK S) : (room S).toSpine = Tuned.run (body S) := by
  unfold room
  rw [← Tuned.center h]; rfl

lemma pitch (S : KFieldM) (hp : Aim p) : p ∈ disc 0 (room S).p₀ :=
  hp.high (by price [])

lemma compare (h : OK S) (k : OK S') {σ : ℝ} (d : s 574 ≤ σ)
    (g : ∀ X ∈ (Belt₀).area, Price (0.9 * σ) (body S' X - body S X)) :
    Near (room S) (room S') (σ / 2) ∧
    ∀ p : K, Aim p → ∀ j, Price (σ / 2)
      (stance .main (room S').toSpine (Det.cross j p) -
        stance .main (room S).toSpine (Det.cross j p)) := by
  have m := Tuned.compare k h _ (by price [d]) g
  rw [← spine k, ← spine h] at m
  refine ⟨⟨fun v w => (m.chart w v).mono (by price [d]), ?_⟩, fun p hp j => ?_⟩
  · intro q v _
    rw [cart h, cart k]
    exact (g _ ⟨_, (kit h).position.box _ v, _, _, ((kit h).position.chart v).symm⟩).mono
      (by price [d])
  · exact (m.pose _ (central (kit k).regular (pitch S' hp))
      (central (kit h).regular (pitch S hp))).mono (by price [d])

variable [ArcTheory] [GenericTheory] [Belt.Geometry]

lemma rim (h : OK S) : Rim .main (room S) :=
  on_rim (kit h) (by rw [cart h]; exact h.weld)

lemma port (h : OK S) (hp : Aim p) : Page.Port (room S) p (field S) :=
  { kit h, rim h with
    pitch := pitch S hp
    profile := by rw [cart h]; rfl }

omit [ArcTheory] in
lemma equator (h : OK S) (hp : Aim p) (j) : spot S p j 1 = 0 := by
  have a := Det.equator (kit h) (pitch S hp) j
  change (0 : K) + (Belt₀).len * _ = _
  rw [a, mul_zero, zero_add]

end Room

open D.E.Touch D.Geo

variable [Battery]

class Trim where
  S : KFieldM
  fuel : Fuel S
  ok : Room.OK S
  p : K
  aim : Aim p
  u : K
  window : Glide.Window Tuned.c u
  both : ∃ P, Both (room S).toSpine p u P

section
variable [Trim]

@[instance_reducible] def mainBase : MainBase where
  g := body Trim.S
  p₀ := Trim.p
  offR := Trim.u
  offL := Trim.u
  adjusted := Trim.ok
  center := Trim.aim
  right := Trim.window
  left := Trim.window

attribute [local instance] mainBase

@[instance_reducible] def join : Join where
  Sd := Trim.S
  gem := Trim.fuel.gem
  price := Trim.fuel.price
  g := rfl

theorem passes : TrimPasses := by
  obtain ⟨P, h⟩ := Trim.both
  exact ⟨rfl, P, h.thin, h.pos, h.neg⟩

end

namespace Locker

variable [Badge] [ArcTheory] [ElemTheory] [ZoomTheory] [Belt.Geometry] [GenericTheory]
    [IntegrationTheory] [OrbitTheory] [EE.Theory] [OrthoTheory]

lemma step (l : Locker) {S p} (f : Fuel S) (hp : Aim p)
    (j) (σ : ℝ) (lo : s 574 ≤ σ) (hi : σ ≤ s 575) :
    ∃ S', Fuel S' ∧ Near (room S) (room S') (σ / 2) ∧
      ∃ q, Aim q ∧ Price (σ / 2) (q - p) ∧
        ∃ c, Thin c ∧ PassAt (room S').toSpine q (half j) c (fee σ) := by
  obtain ⟨a, g, e, y, k, c, m⟩ := l.nudge f hp j σ lo hi
  have ok := fun z hz => l.adjusted (y z hz)
  have n := fun z hz => Room.compare (l.adjusted f) (ok z hz) lo (k z hz)
  have w : Sweep j σ a (fun z => field (g z)) (fun z => room (g z)) p :=
    { flute := m
      gap := lo
      port := fun hz => Room.port (ok _ hz) hp
      post := e.symm ▸ c
      stance := fun {z} hz => by rw [e]; exact (n _ hz).2 p hp j }
  obtain ⟨z, hz, q, hq, c, thin, pass⟩ := w.find
  exact ⟨_, y z hz, (n z hz).1, q, (hq.mono (by price [lo])).sub_trans hp, hq, c, thin, pass⟩

theorem conclude (l : Locker) : Nonempty Trim := by
  have hp : Aim Tuned.ref := by unfold Aim; simp
  obtain ⟨S, f, _, p, hp, _, A, a, ha⟩ := l.step Fuel.start hp 0 (s 574) le_rfl (by price [])
  obtain ⟨S', g, n, q, hq, d, B, b, hb⟩ := l.step f hp 1 (s 575) (by price []) le_rfl
  have r := Room.rim (l.adjusted f)
  have t := Room.rim (l.adjusted g)
  have k := r.compare t (z := (p, half 0)) (Room.pitch _ hp) (Room.pitch _ hp) n (by price [])
  have m := k.safe (by price []) (by price []) a.light ha
  have slide : Price ((s 575 : ℝ) / 2) ((q, half 0) - (p, half 0)) := ⟨d, by simp⟩
  have j := (t.slide (Room.pitch _ hp) slide (by price [])).safe
    (by price []) (by price []) a.light m
  let P := ![A, B]
  obtain ⟨u, v, w⟩ := t.offset (Room.pitch _ hq) (P := P)
    (Fin.forall_fin_two.mpr ⟨a, b⟩)
    (Fin.forall_fin_two.mpr ⟨j.mono (by price []), hb.mono (by price [])⟩) Tuned.c_pos
  exact ⟨⟨S', g, l.adjusted g, q, hq, u, v, P, w⟩⟩

end Locker

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Det.mainBase
  SmoothBranching.ADS.Ext.T.Det.join
  SmoothBranching.ADS.Ext.T.Det.passes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Det
