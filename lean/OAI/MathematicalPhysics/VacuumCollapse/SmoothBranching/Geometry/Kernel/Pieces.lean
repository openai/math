module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Probe

/-!
# Piecewise estimates, then gathering

* In probe units the metric is close to flat, and this gives the
  crucial estimate on flat linearized curvature.
* We estimate the terms of the flat division, with multiple sizes
  and colors; this includes paying for the cost of drift.
* Finally we gather it all up in the widths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Bichar Ultra Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open scoped ChartNotation

open Hue ContinuousLinearMap Radial
open Function (uncurry)

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Linearized curvature in probe units -/

namespace Flat

open Coord

def record (d : ℝ) (g : Met) (y : X) : G2 4 :=
  ((g y, d • fun i => pd i g y),
   d ^ 2 • fun i j => pd i (pd j g) y)

def blank : G2 4 := ((m,0),0)

def op : G2 4 → G2 4 →L[ℝ] M :=
  fderiv ℝ ricciExpr

lemma record_jet (d : ℝ) (g : Met) (y : X) :
    jet2 (box g y d) 0 = record d g y := by
  have e (i : I) : pd i (box g y d) = d • Box.fieldBox y d (pd i g) :=
    funext (fun x => Box.pd_box ..)
  unfold jet2 record
  simp only [e, pd_const_smul, Box.pd_fieldBox]
  simp only [box, Pi.smul_apply, Box.fieldBox, smul_zero, add_zero, sq, mul_smul]
  rfl

lemma nonsingular : m.det ≠ 0 :=
  left_ne_zero_of_mul (by rw [← Matrix.det_mul, m_mul, Matrix.det_one]; exact one_ne_zero)

lemma op_blank (j : G2 4) :
    op blank j = ric2 m j.2 := by
  rw [op, fderiv_ricciExpr nonsingular, ric2_eq]
  simp [dRicExpr, blank, riemExpr, christExpr, dRiemExpr, m_inv]

lemma op_tame (B : Budget) : Tame B op blank :=
  (ricci_tame (B := B) (v := blank) (.const _) (show 1 ≲[B] m.det from by ugrow [nonsingular])).deriv

lemma versus {d : ℝ} (hd : d ≠ 0) {g h : Met} {y : X}
    (hg : IsMetricAt 2 g y) (hh : ContDiffAt ℝ 2 h y) (hs : ∀ᶠ z in 𝓝 y, (h z).IsSymm) :
    (d ^ 2)⁻¹ • ((op blank - op (record d g y)) (record d h y)) =
      P h y - linRic g h y := by
  rw [sub_apply, inv_smul_eq_iff₀ (pow_ne_zero _ hd), smul_sub]
  congr 1
  · rw [op_blank, P, jac₂_jet hh]
    exact map_smul _ _ _
  have e : y+d • (0:X) = y := by rw [smul_zero, add_zero]
  have c : ContDiffAt ℝ 2 (fun z => y+d • z) 0 :=
    contDiffAt_const.add (contDiffAt_const.fun_smul contDiffAt_id)
  have h' : ContDiffAt ℝ 2 (box h y d) 0 :=
    (e.symm ▸ hh).comp (f := fun z => y+d • z) 0 c
  have s' : ∀ᶠ z in 𝓝 (0:X), (box h y d z).IsSymm :=
    c.continuousAt.eventually (e.symm ▸ hs)
  rw [op, ← record_jet, ← record_jet, ← linRic_jet (metric_box hd hg) h' s',
    Box.linRic, e]

end Flat

namespace Probe

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

variable {W : Probe S} {i : Fin 3} {r : ℕ} {c : Hue} {a b : Hy ℝ}

namespace Fil

variable {f : Hy (Q → X → F)}

lemma scale (h : W.Fil r c a f) (u : Hy ℝ) (hb : u*a ≲[B] b) :
    W.Fil r c b (fun q y => u • f q y) :=
  (h.smul (g := fun _ _ => u) (.const (show ‖u‖ ≲[B] u from by ugrow []))).mono hb

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma prod {g : Hy (Q → X → G)} (hf : W.Fil r c a f) (hg : W.Fil r c a g) :
    W.Fil r c a (fun q y => (f q y,g q y)) :=
  ((hf.map (inl ℝ F G)).add (hg.map (inr ℝ F G))).congr
    fun _ _ _ => .of_forall (by intro; simp)

lemma feed {g : Hy (Q → X → F →L[ℝ] G)} (h : W.Fil r c a f)
    (hg : Reg P (k+24) steady b (W.read g)) :
    W.Fil r c (b*a) (fun q y => g q y (f q y)) :=
  h.bilin (.id ..) hg

end Fil

variable (W)

section
variable (hi : S.Active i)
include hi

lemma record_G :
    Reg P (k+24) steady (W.b^2)
      (fun j z => W.read (fun q => Flat.record W.d (S.s.G i q)) j z - Flat.blank) := by
  simp only [read, Flat.record, Flat.blank, Prod.mk_sub_mk, sub_zero]
  refine ((W.G_diff hi).prod (.pi fun l => ?_)).prod (.pi fun l => .pi fun t => ?_)
  · exact (W.G_pd hi l).scale W.d (by ugrow [W.db])
  · exact (W.read_reg (((S.G hi).pd t).pd l) (by omega)).scale (W.d^2) (by ugrow [W.db])

lemma op_gap :
    Reg P (k+24) steady (W.b^2)
      (W.read fun q y => Flat.op Flat.blank - Flat.op (Flat.record W.d (S.s.G i q) y)) := by
  have t := (Reg.increment (f := fun _ _ => Flat.blank) (.const (.const _)) (W.record_G hi)
    (by ugrow [W.b_small]) (fun _ _ _ => Flat.op_tame B)).neg
  simp only [add_sub_cancel, neg_sub] at t
  exact t

lemma record_H :
    W.Fil 2 linear (A*ε) (fun q => Flat.record W.d (S.s.H i q)) := by
  have h := (W.H hi).base
  refine ((h.loss (by decide)).prod (.pi fun l => ?_)).prod (.pi fun l => .pi fun t => ?_)
  · exact ((h.pd_d l).loss (by decide)).scale W.d (by ugrow [])
  · exact ((h.pd_d t).pd_d l).scale (W.d^2) (by ugrow [])

end

end Probe

variable {S : Stage}

local notation "P" => S.P
local notation "B" => S.P.B
local notation "q₀" => S.q₀
local notation "k" => S.k
local notation "ε" => S.ε
local notation "A" => S.A
local notation "τ" => S.τ
local notation "η" => S.η

/-- Principal Ricci. -/
def Stage.PH (S : Stage) (i : Fin 3) : Hy (Q → Met) :=
  fun q => Flat.P (S.s.H i q)

/-- The source part. -/
def Stage.parts (S : Stage) (i : Fin 3) : Hy (Q → Met) :=
  fun q y => S.s.D q ^ 2 • S.s.fetch i S.s.T q y

/-- Curvature difference. -/
def Stage.excess (S : Stage) (i : Fin 3) : Hy (Q → Met) :=
  fun q y => S.PH i q y - S.parts i q y

lemma Stage.parts_add (S : Stage) (i : Fin 3) [UIdx] (q : Q) (y : X) :
    S.parts i q y + S.excess i q y = S.PH i q y :=
  add_sub_cancel ..

namespace Probe

variable (W : Probe S) {i : Fin 3}
section
variable (hi : S.Active i)
include hi

lemma excess :
    W.Fil 2 linear (A*ε * W.b^2 / W.d^2) (S.excess i) := by
  refine (((W.record_H hi).feed (W.op_gap hi)).scale ((W.d^2)⁻¹) (by ugrow [])).congr
    fun q y h => ?_
  filter_upwards [W.d_pos,S.G_metric hi h,S.H_joint hi h,S.H_symm hi h,S.pulled hi h]
    with _ hd g h s e
  rw [Flat.versus hd.ne' g (h.cut (show 2 ≤ _ from by omega)).freeze s, e]
  rfl

lemma excess_pay :
    W.Fil 2 linear (A*ε/W.d) (S.excess i) :=
  (W.excess hi).mono (by ugrow [W.sq])

lemma excess_budget :
    W.Layer 2 weak A (S.excess i) :=
  .of_tiny
    (((W.excess_pay hi).mono (by ugrow [W.lo])).relax (by decide))
    (fun t => (W.excess hi).small (by ugrow [t.2,W.lo,S.small]))

lemma parts_of {c : Hue} {u : Hy ℝ}
    (h : W.Layer 0 c u (S.s.load i S.s.T)) :
    W.Layer 2 c u (S.parts i) := by
  have d : Slow S.R (k+32) 1 (uncurry (fun q (_ : X) => S.s.D q ^ 2)) S.base := by
    simp only [sq]
    exact ((S.D.mul S.D).mono (show _ ≲[B] 1 from by ugrow [])).fst_pre (x := S.base)
  exact ((h.feed (S.coat hi) (by omega)).slow (lsmul ℝ ℝ) d (by omega)).loss (by decide)

lemma parts :
    W.Layer 2 weak (A*τ^2/ε) (S.parts i) :=
  W.parts_of hi (W.load_T hi)

lemma principal_budget :
    W.Layer 2 weak A (S.PH i) :=
  (((W.parts hi).mono S.T_weight).add (W.excess_budget hi)).congr
    fun _ _ _ => .of_forall (S.parts_add ..)

lemma principal_raw :
    W.Fil 2 linear (A*ε/W.d^2) (S.PH i) :=
  ((W.H hi).base.jac.jac.map (Coord.ric2 Flat.m)).mono (by ugrow [])

lemma principal_linear :
    W.Fil 2 linear (A*τ/W.d) (S.PH i) := by
  by_cases h : ε ≲[B] τ*W.d
  · exact (W.principal_raw hi).mono (by ugrow [h])
  have p : W.Fil 2 linear (A*τ/W.d) (S.parts i) :=
    (W.parts hi).base.small (by ugrow [h,W.d_pos])
  exact (p.add ((W.excess_pay hi).mono (by ugrow [S.time_gap]))).congr
    fun _ _ _ => .of_forall (S.parts_add ..)

lemma principal_grazing (g : S.Enhanced) (hd : ε ≺[B] W.d) :
    W.Fil 2 tiny A (S.PH i) := by
  have h : W.Fil 0 tiny (A*τ^2/ε) (S.s.load i S.s.T) :=
    ⟨fun _ => (W.load_grazing hi g hd).cut (by omega)⟩
  have p := (W.parts_of hi (.of_tiny h (fun _ => h))).base.mono S.T_weight
  exact (p.add ((W.excess_pay hi).small (by ugrow [hd]))).congr
    fun _ _ _ => .of_forall (S.parts_add ..)

end

end Probe

/-! ## Pricing the derivative input -/

open Flat (Shape)
open Flat.Shape

def Stage.Hj (S : Stage) (i : Fin 3) (j : I) : Hy (Q → Met) :=
  fun q => pd j (S.s.H i q)

structure Stage.Good (S : Stage) (j : I) : Prop extends S.Enhanced where
  transv : j ≠ Flat.v

namespace Probe

variable (W : Probe S) {i : Fin 3} {j : I} {c : Hue} {a : Hy ℝ}

/-- Estimates needed for the correction and drift cost. -/
structure Price (c : Hue) (a : Hy ℝ) (f : Hy (Q → Met)) : Prop where
  size : W.Fil 2 c (a/W.d) f
  drift : W.Fil 2 c (a/W.d) (Flat.drift S.s.d f)

/-- Estimates needed for the residual. -/
structure Budgeted (c : Hue) (a : Hy ℝ) (f : Hy (Q → Met)) : Prop extends W.Price c a f where
  curvature : W.Fil 3 c (a/W.d^2) (fun q => Flat.P (f q))
  bottom : W.Used low → W.Fil 2 c a f

section

variable {W} {b : Hy ℝ} {c' : Hue} {f : Hy (Q → Met)}

lemma Price.mono (h : W.Price c a f) (hb : a ≲[B] b) :
    W.Price c b f :=
  ⟨h.size.mono (by ugrow [hb]), h.drift.mono (by ugrow [hb])⟩

lemma Price.relax (h : W.Price c a f) (hc : c ≤ c') : W.Price c' a f :=
  ⟨h.size.relax hc, h.drift.relax hc⟩

lemma Price.small (h : W.Price c a f) (hb : a ≺₀[B] b) :
    W.Price c' b f :=
  ⟨h.size.small (by ugrow [hb]), h.drift.small (by ugrow [hb])⟩

end

section

variable (hi : S.Active i)
include hi

lemma price_of
    (hs : W.Fil 1 c (a/W.d) (S.Hj i j))
    (hd : W.Fil 2 c (a/W.d) (fun q => pd j (Flat.drift S.s.d (S.s.H i) q))) :
    W.Price c a (S.Hj i j) where
  size := hs.loss (by decide)
  drift := hd.congr fun _ _ h =>
    (S.H_joint hi h).mono fun h => (Flat.drift_pd _ _ (h.cut (by omega))).symm

lemma price_linear (j : I) :
    W.Price linear (A*ε) (S.Hj i j) :=
  W.price_of hi ((W.H hi).base.pd_d j) ((W.drift_H hi).base.pd_d j)

lemma price_enhanced (g : S.Good j) (hd : W.d ≲[B] ε) :
    W.Price tiny (A*ε) (S.Hj i j) :=
  W.price_of hi
    ((W.H hi).enhanced g.toEnhanced hd _ g.transv)
    ((W.drift_H hi).enhanced g.toEnhanced hd _ g.transv)

lemma budget_of
    (h : W.Price c a (S.Hj i j))
    (hp : W.Fil 3 c (a/W.d^2) (fun q => pd j (S.PH i q)))
    (hb : W.Used low → W.Fil 2 c a (S.Hj i j)) :
    W.Budgeted c a (S.Hj i j) where
  toPrice := h
  curvature := hp.congr fun _ _ h =>
    (S.H_joint hi h).mono fun h =>
      (Flat.P_pd _ (h.cut (show 3 ≤ _ from by omega)).freeze).symm
  bottom := hb

omit hi in
lemma low_width (h : W.Used low) : W.d ≐[B] ε ^ (0.2 : ℝ) := h

lemma budget_linear (j : I) :
    W.Budgeted linear (A*τ) (S.Hj i j) :=
  W.budget_of hi ((W.price_linear hi j).mono (by ugrow [S.time_gap]))
    (((W.principal_linear hi).pd_d j).mono (by ugrow []))
    (fun u => (W.price_linear hi j).size.mono (by ugrow [S.lo,S.pos,W.low_width u]))

lemma budget_weak (j : I) :
    W.Budgeted weak (A*W.d) (S.Hj i j) :=
  W.budget_of hi (((W.price_linear hi j).mono (by ugrow [W.lo])).relax (by decide))
    (((W.principal_budget hi).base.pd_d j).mono (by ugrow [W.d_pos]))
    (fun u => (W.price_linear hi j).size.small (by ugrow [S.small,S.pos,W.low_width u]))

lemma budget_enhanced (g : S.Good j) :
    W.Budgeted tiny (A*W.d) (S.Hj i j) := by
  have u (h : W.Used low) : W.Fil 2 tiny (A*W.d) (S.Hj i j) :=
    (W.price_linear hi j).size.small (by ugrow [S.small,S.pos,W.low_width h])
  by_cases hd : W.d ≲[B] ε
  · exact W.budget_of hi ((W.price_enhanced hi g hd).mono (by ugrow [W.lo]))
      (((W.principal_budget hi).enhanced g.toEnhanced hd _ g.transv).mono (by ugrow [W.d_pos])) u
  · exact W.budget_of hi ((W.price_linear hi j).small (by ugrow [hd]))
      (((W.principal_grazing hi g.toEnhanced (by ugrow [hd])).pd_d j).mono
        (by ugrow [W.d_pos])) u

end

/-! ## The pieces -/

section

variable {W} {f : Hy (Q → Met)} {s : Shape}

lemma chi (h : W.Fil 2 c (a/W.d) f) (s : Shape) :
    W.Fil 5 c (a/W.mass s) (fun q => Flat.chi s (f q)) := by
  cases s <;> simp only [Flat.chi, Window.mass]
  · exact .zero
  · exact ((h.jac.map Flat.A').loss (by decide)).mono (by ugrow [])
  · exact .zero
  · exact (((h.jac.map Flat.C').screen.screen).map Flat.R').mono (by ugrow [])

lemma rho (h : W.Budgeted c a f) (u : W.Used s) :
    W.Fil 5 c (a/W.mass s) (fun q => Flat.rho s (f q)) := by
  cases s <;> simp only [Flat.rho, Window.mass]
  · simp only [div_one]
    exact ((h.bottom u).map Flat.uu).loss (by decide)
  · exact (h.curvature.map Flat.L).loss (by decide)
  · change W.b ≐[B] Real.sqrt W.d at u
    exact ((h.size.screen.screen.map Flat.R').loss (by decide)).mono (by ugrow [u,W.d_pos])
  · exact (h.curvature.screen.screen.map Flat.R').scale (-2) (by ugrow [])

end

/-! ### Density and offset derivatives -/

lemma density_reg (s : Shape) :
    Reg P (k+24) steady (W.mass s)
      (fun j z => Flat.density s (S.s.e (W.q j z)) W.p) :=
  W.q_eval ((W.density S.e s).cut (by omega)) (by omega)

lemma rate_reg (s : Shape) :
    Reg P (k+24) steady (W.mass s)
      (fun j z => Flat.densityRate S.s.e S.s.d (W.q j z) s W.p) :=
  W.q_eval (((W.density S.e s).deriv.apply S.d).cut (by omega)) (by omega)

def velocity : Hy (Ω → Domain → X) :=
  fun j z => Flat.offsetRate S.s.e S.s.d (W.q j z) W.p z.2

lemma velocity_reg (l : I) :
    Reg P (k+24) steady (W.thick l) (fun j z => W.velocity j z l) := by
  have row : Slow S.R (k+32) (W.thick l) (fun q => Window.row l (W.O q)) q₀ :=
    W.offsets_row S.e l
  refine ((W.q_eval ((row.deriv.apply S.d).cut (by omega)) (by omega)).apply
    Reg.self.snd).congr fun j z hz => ?_
  filter_upwards [W.O_diff j hz] with _ h
  rw [fderiv_fun_comp _ (Window.row l).differentiableAt h,
    (Window.row l).fderiv]
  rfl

/-! ### Pay the costs -/

local notation "Edge" => Negative P (k+17) 6

section

variable {W}

lemma Fil.edge {f : Hy (Q → X → F)} (h : W.Fil 5 c a f) :
    Edge c a (W.read f) :=
  (h.loss (by decide)).neg_test le_rfl

lemma vel_deriv {f : Hy (Q → X → ℝ)} (h : W.Fil 5 c a f) :
    Edge c a (fun j z => fderiv ℝ (f (W.q j z)) (W.y j z) (W.velocity j z)) := by
  simp only [deriv_sum] -- ordinary derivative evaluated at the point
  refine .sum _ (fun l j z => W.velocity j z l • W.read (fun q => pd l (f q)) j z)
    fun l _ => ?_
  exact (((h.pd l).neg_test le_rfl).smul (W.velocity_reg l)).mono (by ugrow [])

variable {s : Shape}

lemma with_density {f : Hy (Ω → Domain → ℝ)} (h : Edge c (a/W.mass s) f) :
    Edge c a (fun j z => Flat.density s (S.s.e (W.q j z)) W.p * f j z) :=
  (h.smul (W.density_reg s)).mono (by ugrow [])

lemma cost {f : Hy (Q → Met)} (h : W.Price c a f) (s : Shape) :
    Edge c a (fun j z => Flat.cost S.s.e f S.s.d (W.q j z) s W.p z.2 (W.y j z)) := by
  have t := chi h.size s
  refine .add ((t.edge.smul (W.rate_reg s)).mono (by ugrow [])) ?_
  exact with_density ((chi h.drift s).edge.add (vel_deriv t))

end

/-! ### Extract the piece -/

def AtPhase (c : Hue) (a : Hy ℝ) (F : Hy (Q → ℝ)) : Prop :=
  Reg P (k+17) c a (fun j t => F (W.phase j t))

lemma extract (s : Shape) {f : Hy (Ω → Domain → ℝ)} {F : Hy (Q → ℝ)}
    (h : Edge c a f)
    (he : ∀ (j : Hy Ω) (t : Hy Q), ‖t‖ ≲[B] 1 →
      S.R.Close (W.phase j t) q₀ →
      Ev ((∫ w in cube Offset, weight (Flat.index s) w * f j ((t,0),w)) =
        F (W.phase j t))) :
    W.AtPhase c a F := by
  have t := h.test (by omega) (weight_stamp (Flat.index s) P Param _)
  simp only [one_mul] at t
  refine (t.fix_right (x := 0) (.const _)).congr fun j t ht => ?_
  exact he j t ht ((W.phase_visit (n := 0)).close j ht)

end Probe

abbrev Family (F : Type) := Q → Shape → Flat.Param → F

def Stage.fixPiece (S : Stage) (i : Fin 3) (j : I) : Hy (Family ℝ) :=
  fun q => Flat.fixPiece (S.s.e q) (S.Hj i j q)

def Stage.defPiece (S : Stage) (i : Fin 3) (j : I) : Hy (Family ℝ) :=
  Flat.residual S.s.e (S.Hj i j) S.s.d

namespace Probe

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
def slice (W : Probe S) (s : Shape) (f : Hy (Family F)) : Hy (Q → F) :=
  fun q => f q s W.p

variable {W : Probe S} {i : Fin 3} {j : I} {c : Hue} {a : Hy ℝ}

lemma fixing (h : W.Price c a (S.Hj i j)) (s : Shape) :
    W.AtPhase c a (W.slice s (S.fixPiece i j)) := by
  refine W.extract s (with_density (chi h.size s).edge) fun _ _ _ _ => .of_forall ?_
  intro
  simp only [slice, Stage.fixPiece, Flat.fixPiece, Flat.read, moll, read, y, q, O,
    map_zero, add_zero, ← MeasureTheory.integral_const_mul]
  simp only [smul_eq_mul, mul_left_comm]

lemma costing (hi : S.Active i) (h : W.Budgeted c a (S.Hj i j))
    {s : Shape} (u : W.Used s) :
    W.AtPhase c a (W.slice s (S.defPiece i j)) := by
  refine W.extract s ((with_density (rho h u).edge).sub (cost h.toPrice s))
    fun _ _ _ hq => ?_
  filter_upwards [S.fetch hi hq, W.mem] with _ f p
  rw [slice, Stage.defPiece, Flat.residual_formula (by exact ((f.pd j).cut (by omega))) _ _ p]
  simp only [read, y, q, O, map_zero, add_zero]

end Probe

/-! ## Scan on the common wavelength scale

Here and below the scan order has one derivative spare for
interpolation.
-/

section

variable (S)

/-- Boosted coordinate. -/
def pulse : Hy (Ω → Q → Q) :=
  fun j t => S.test j + ε • t

lemma pulse_visit (n : ℕ) : Visit P S.R n q₀ (pulse S) :=
  S.stay.add (Reg.self.scale ε (by ugrow [S.reaches]))

/-- Assertion at a scanned point. -/
def Here (q : Hy Q) : Prop :=
  ∃ (j : Hy Ω) (t : Hy Q), ‖t‖ ≲[B] 1 ∧ Ev (pulse S j t = q)

/-- Scan estimate. -/
structure Scan (n : ℕ) (c : Hue) (a : Hy ℝ) (f : Hy (Q → F)) : Prop where
  reg : Reg P (n+1) c a (fun j t => f (pulse S j t))

end

namespace Here

variable {j : Hy Ω} {t q : Hy Q}

lemma instance_of (ht : ‖t‖ ≲[B] 1) : Here S (pulse S j t) :=
  ⟨j,t,ht,.of_forall rfl⟩

lemma by_pulse (h : Here S q) {u : Hy (Q → Prop)}
    (hu : ∀ (j : Hy Ω) (t : Hy Q), ‖t‖ ≲[B] 1 → Ev (u (pulse S j t))) :
    Ev (u q) := by
  obtain ⟨j,t,ht,e⟩ := h
  exact ((hu j t ht).and e).mono fun ⟨h,e⟩ => (congrArg u e).mp h

lemma close (h : Here S q) : S.R.Close q q₀ := by
  obtain ⟨j,t,ht,e⟩ := h
  refine .trans ?_ ((pulse_visit S 0).close j ht)
  have d : Ev (‖q-pulse S j t‖ = 0) :=
    e.mono fun e => norm_eq_zero.mpr (sub_eq_zero.mpr e.symm)
  exact ⟨by ugrow [d]⟩

/-- Right inverse. -/
def back (S : Stage) : Hy (Ω → Q → Q) :=
  fun j q => (S.ε)⁻¹ • (q-S.test j)

section

variable [UIdx]

lemma pulse_back (h : ε ≠ 0) (j : Ω) (q : Q) :
    pulse S j (back S j q) = q := by
  rw [pulse,back,smul_inv_smul₀ h,add_sub_cancel]

lemma back_pulse (h : ε ≠ 0) (j : Ω) (t : Q) :
    back S j (pulse S j t) = t := by
  rw [back,pulse,add_sub_cancel_left,inv_smul_smul₀ h]

lemma back_diff (S : Stage) (j : Ω) (q : Q) :
    DifferentiableAt ℝ (back S j) q :=
  (differentiableAt_const _).fun_smul (differentiableAt_id.fun_sub (differentiableAt_const _))

end

lemma nhds (h : Here S q) (u : Hy (Q → Prop)) (hu : ∀ q : Hy Q, Here S q → Ev (u q)) :
    Ev (∀ᶠ z in 𝓝 q, u z) := by
  refine h.by_pulse (u := fun x => ∀ᶠ z in 𝓝 x, u z) fun j t ht => ?_
  filter_upwards [S.ne, nhds_bound (fun z => u (pulse S j z))
    (fun z hz => hu _ (instance_of hz)) ht] with _ p h
  have g := (back_diff S j (pulse S j t)).continuousAt
  unfold ContinuousAt at g
  rw [back_pulse p] at g
  simpa only [pulse_back p] using g.eventually h

end Here

variable {n m : ℕ} {c d : Hue} {a b : Hy ℝ}

namespace Scan

variable {f g : Hy (Q → F)}

lemma diff (h : Scan S n c a f) {q : Hy Q} (hq : Here S q) :
    Ev (DifferentiableAt ℝ f q) := by
  refine hq.by_pulse (u := fun z => DifferentiableAt ℝ f z) fun j t ht => ?_
  filter_upwards [h.reg.diff j ht (by omega), S.ne] with _ h p
  have g := (show DifferentiableAt ℝ (fun z => f (pulse S j z))
      (Here.back S j (pulse S j t)) from by rwa [Here.back_pulse p]).comp _
        (Here.back_diff S j (pulse S j t))
  simpa only [Function.comp_def, Here.pulse_back p] using g

lemma cut (h : Scan S n c a f) (hm : m ≤ n) : Scan S m c a f :=
  ⟨h.reg.cut (by omega)⟩

lemma relax (h : Scan S n c a f) (hd : c ≤ d) : Scan S n d a f :=
  ⟨h.reg.relax hd⟩

lemma mono (h : Scan S n c a f) (hb : a ≲[B] b) : Scan S n c b f :=
  ⟨h.reg.mono hb⟩

lemma small (h : Scan S n c a f) (hb : a ≺₀[B] b) : Scan S n d b f :=
  ⟨h.reg.small hb⟩

lemma negligible (h : Scan S n c a f)
    (hc : ∀ q : Hy Q, Here S q → ‖f q‖ ≺₀[B] a) :
    Scan S n tiny a f :=
  ⟨h.reg.recolor fun _ ht => .of_little fun _ => hc _ (.instance_of ht)⟩

lemma congr (h : Scan S n c a f)
    (he : ∀ q : Hy Q, Here S q → Ev (f q = g q)) :
    Scan S n c a g :=
  ⟨h.reg.congr fun _ _ ht => he _ (.instance_of ht)⟩

lemma zero : Scan S n c a (fun _ => (0 : F)) :=
  ⟨.zero⟩

lemma const {x : Hy F} (hx : ‖x‖ ≲[B] a) : Scan S n steady a (fun _ => x) :=
  ⟨.const hx⟩

lemma slow (h : Slow S.R m a f q₀) (hn : n+1 ≤ m) :
    Scan S n steady a f :=
  ⟨(h.cut hn).eval (pulse_visit S _) (by omega)⟩

lemma neg (h : Scan S n c a f) : Scan S n c a (fun q => -f q) :=
  ⟨h.reg.neg⟩

lemma add (hf : Scan S n c a f) (hg : Scan S n c a g) :
    Scan S n c a (fun q => f q + g q) :=
  ⟨hf.reg.add hg.reg⟩

lemma sub (hf : Scan S n c a f) (hg : Scan S n c a g) :
    Scan S n c a (fun q => f q - g q) :=
  ⟨hf.reg.sub hg.reg⟩

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Q → F))
    (h : ∀ i ∈ s, Scan S n c a (f i)) :
    Scan S n c a (fun q => ∑ i ∈ s, f i q) :=
  ⟨.sum s (fun i j t => f i (pulse S j t)) fun i hi => (h i hi).reg⟩

lemma map (L : F →L[ℝ] G) (h : Scan S n c a f) :
    Scan S n c a (fun q => L (f q)) :=
  ⟨h.reg.map L⟩

lemma prod {g : Hy (Q → G)} (hf : Scan S n c a f) (hg : Scan S n c a g) :
    Scan S n c a (fun q => (f q,g q)) :=
  ⟨hf.reg.prod hg.reg⟩

lemma bilin [FiniteDimensional ℝ F] (L : F →L[ℝ] G →L[ℝ] E)
    {g : Hy (Q → G)} (hf : Scan S n c a f) (hg : Scan S n d b g) :
    Scan S n (c.product d) (a*b) (fun q => L (f q) (g q)) :=
  ⟨hf.reg.bilin L hg.reg⟩

lemma left (L : G →L[ℝ] F →L[ℝ] E)
    {g : Hy (Q → G)} (hf : Scan S n c a f) (hg : Scan S n steady 1 g) :
    Scan S n c a (fun q => L (g q) (f q)) :=
  ⟨(hg.reg.bilin_steady L hf.reg).mono (by ugrow [])⟩

lemma right (L : F →L[ℝ] G →L[ℝ] E)
    {g : Hy (Q → G)} (hf : Scan S n c a f) (hg : Scan S n steady 1 g) :
    Scan S n c a (fun q => L (f q) (g q)) :=
  hf.left L.flip hg

lemma deriv (h : Scan S (n+1) c a f) : Scan S n c (a/ε) (fderiv ℝ f) := by
  refine ⟨((h.reg.deriv (by omega)).scale ε⁻¹ (by ugrow [])).congr
    fun j t _ => S.ne.mono fun p => ?_⟩
  unfold pulse
  rw [fderiv_comp_smul (f := fun z => f (S.test j + z)), fderiv_comp_add_left, inv_smul_smul₀ p]

end Scan

/-- One derivative. -/
def dir (f : Q → F) (v : Q) (q : Q) : F :=
  fderiv ℝ f q v

lemma Scan.direction {f : Hy (Q → F)} (h : Scan S (n+1) c a f) (v : Q) :
    Scan S n c (a/ε) (dir f v) :=
  h.deriv.map (ContinuousLinearMap.apply ℝ F v)

/-! ## Conclusions in three tiers

* Charge: strong estimates including the vertical derivative gain.
* Fine: like charge but without the vertical gain.
* Error: can be as big as Aτ, derivatives weak instead of linear.

We may be in normal or sharp mode. In sharp mode derivatives are
tiny at their price.
-/

inductive Tier | charge | fine | error

inductive Mode | normal | sharp

open Tier Mode

def Mode.sharpen : Mode → Hue → Hue
  | normal, c => c
  | sharp, _ => tiny

variable {r : Tier} {u : Mode}

lemma Mode.sharpen_le : u.sharpen c ≤ c := by
  cases u <;> cases c <;> decide

lemma Mode.mono (h : c ≤ d) : u.sharpen c ≤ u.sharpen d := by
  cases u
  · exact h
  · change tiny ≤ tiny; decide

variable (S)

/-- Extra loss when A is large. -/
def swell : Hy ℝ := max 1 A

def Tier.value : Tier → Hy ℝ
  | charge | fine => A * ε
  | error => A * τ

open Classical in
def Tier.fee : Tier → Q → Hy ℝ
  | charge, v => if v.1 = 0 then A * Real.sqrt ε else A
  | fine, _ => A
  | error, _ => A * swell S

def Tier.quality : Tier → Hue
  | charge | fine => linear
  | error => weak

lemma swell_pos : Ev (0 < swell S) :=
  .of_forall (lt_of_lt_of_le zero_lt_one (le_max_left ..))

lemma swell_one : 1 ≲[B] swell S :=
  .of_le (.of_forall zero_le_one) (.of_forall (le_max_left ..))

lemma swell_amp : A ≲[B] swell S :=
  .of_le (S.A_pos.mono fun h => h.le) (.of_forall (le_max_right ..))

lemma swell_small : swell S * ε ≺[B] τ := by
  rcases ev_or.mp (Ev.of_forall (p := swell S = 1 ∨ swell S = A) (max_choice ..)) with h|h
  · ugrow [h,S.time_gap]
  · ugrow [h,S.amp_gap]

variable {S}

lemma Tier.separation (r : Tier) (v : Q) : r.value S ≺₀[B] r.fee S v := by
  cases r <;> simp only [value, fee]
  · split <;> ugrow [S.pos,S.small]
  · ugrow [S.small]
  · ugrow [S.τ_small,swell_one S]

/-- Tier estimate. -/
structure Track (S : Stage) (n : ℕ) (r : Tier) (u : Mode) (f : Hy (Q → F)) : Prop where
  val : Scan S (n+1) linear (r.value S) f
  pay (v : Q) : Scan S n (u.sharpen r.quality) (r.fee S v) (dir f v)

namespace Track

variable {f g : Hy (Q → F)}

lemma diff (h : Track S n r u f) {q : Hy Q} (hq : Here S q) :
    Ev (DifferentiableAt ℝ f q) :=
  h.val.diff hq

lemma cut (h : Track S n r u f) (hm : m ≤ n) :
    Track S m r u f :=
  ⟨h.val.cut (by omega), fun v => (h.pay v).cut hm⟩

lemma relax (h : Track S n r u f) : Track S n r normal f :=
  ⟨h.val, fun v => (h.pay v).relax Mode.sharpen_le⟩

lemma fine_of (h : Track S n charge u f) : Track S n fine u f :=
  ⟨h.val, fun v => (h.pay v).mono (by
    simp only [Tier.fee]
    split
    · ugrow [S.root_small]
    · exact .rfl)⟩

lemma error_of (h : Track S n fine u f) : Track S n error u f :=
  ⟨h.val.mono (by simp only [Tier.value]; ugrow [S.time_gap]),
    fun v => ((h.pay v).mono (by simp only [Tier.fee]; ugrow [swell_one S])).relax
      (Mode.mono (by decide))⟩

lemma congr (h : Track S n r u f)
    (he : ∀ q : Hy Q, Here S q → Ev (f q = g q)) :
    Track S n r u g where
  val := h.val.congr he
  pay v := (h.pay v).congr fun _ hq =>
    (hq.nhds (fun z => f z = g z) he).mono fun e =>
      DFunLike.congr_fun (EventuallyEq.fderiv_eq e) v

lemma zero : Track S n r u (fun _ => (0 : F)) :=
  ⟨.zero, fun _ => Scan.zero.congr fun _ _ =>
    .of_forall (by intro; simp [dir])⟩

lemma neg (h : Track S n r u f) : Track S n r u (fun q => -f q) :=
  ⟨h.val.neg, fun v => (h.pay v).neg.congr fun _ _ =>
    .of_forall (by intro; rw [dir,dir,fderiv_fun_neg]; rfl)⟩

lemma add (hf : Track S n r u f) (hg : Track S n r u g) :
    Track S n r u (fun q => f q + g q) where
  val := hf.val.add hg.val
  pay v := ((hf.pay v).add (hg.pay v)).congr fun _ hq =>
    ((hf.diff hq).and (hg.diff hq)).mono fun ⟨h,g⟩ =>
      DFunLike.congr_fun (fderiv_fun_add h g).symm v

lemma sub (hf : Track S n r u f) (hg : Track S n r u g) :
    Track S n r u (fun q => f q - g q) :=
  (hf.add hg.neg).congr fun _ _ => .of_forall (sub_eq_add_neg ..).symm

lemma sum {ι : Type} (s : Finset ι) (f : Hy (ι → Q → F))
    (h : ∀ i ∈ s, Track S n r u (f i)) :
    Track S n r u (fun q => ∑ i ∈ s, f i q) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (by simp [hj]))

lemma map (L : F →L[ℝ] G) (h : Track S n r u f) :
    Track S n r u (fun q => L (f q)) :=
  ⟨h.val.map L, fun v => ((h.pay v).map L).congr fun _ hq =>
    (h.diff hq).mono fun d => (HasTan.clm L (.of_diff d)).eq.symm⟩

lemma prod {g : Hy (Q → G)} (hf : Track S n r u f) (hg : Track S n r u g) :
    Track S n r u (fun q => (f q,g q)) :=
  ((hf.map (inl ℝ F G)).add (hg.map (inr ℝ F G))).congr
    fun _ _ => .of_forall (by intro; simp)

lemma left (L : G →L[ℝ] F →L[ℝ] E)
    (hf : Track S n r u f) {g : Hy (Q → G)}
    (hg : Slow S.R m 1 g q₀) (hm : n+2 ≤ m) :
    Track S n r u (fun q => L (g q) (f q)) where
  val := hf.val.left L (.slow hg hm)
  pay v := by
    have g' : Scan S n steady 1 g := .slow hg (by omega)
    have d : Scan S n steady 1 (dir g v) :=
      .slow ((hg.cut hm).deriv.apply (.fixed v)) le_rfl
    refine (((hf.pay v).left L g').add
      (((hf.val.cut (by omega)).left L d).small (r.separation v))).congr
        fun _ hq => ?_
    filter_upwards [hf.diff hq, g'.diff hq] with _ f g
    rw [add_comm]
    exact ((HasTan.clm L (.of_diff g)).clm_apply (.of_diff f)).eq.symm

lemma right (L : F →L[ℝ] G →L[ℝ] E)
    (hf : Track S n r u f) {g : Hy (Q → G)}
    (hg : Slow S.R m 1 g q₀) (hm : n+2 ≤ m) :
    Track S n r u (fun q => L (f q) (g q)) :=
  hf.left L.flip hg hm

end Track

/-! ## Bridge to scans at probe scale -/

namespace Probe

variable (W : Probe S)

def unzoom : Hy (Q → Q) :=
  fun t => (W.d⁻¹ • t.1,(Real.sqrt W.d)⁻¹ • t.2)

def turn : Hy (Ω → Q → Q) :=
  fun _ t => W.unzoom (ε • t)

lemma unzoom_right [UIdx] (hd : 0 < W.d) (t : Q) :
    W.zoom (W.unzoom t) = t :=
  Prod.ext (smul_inv_smul₀ hd.ne' _) (smul_inv_smul₀ (Real.sqrt_pos.mpr hd).ne' _)

lemma turn_eq [UIdx] (hd : 0 < W.d) (j : Ω) (t : Q) :
    W.phase j (W.turn j t) = pulse S j t := by
  rw [phase,turn,unzoom_right W hd,pulse]

lemma turn_reg : Reg P n steady 1 W.turn := by
  unfold turn unzoom
  simp only [Prod.smul_fst,Prod.smul_snd,smul_smul]
  exact (Reg.self.fst.scale _ (by ugrow [W.lo])).prod
    (Reg.self.snd.scale _ (by ugrow [W.lo,W.ds]))

variable {W} {f : Hy (Q → ℝ)}

lemma AtPhase.scan (h : W.AtPhase c a f) : Scan S (k+16) c a f :=
  ⟨((show Reg .. from h).comp W.turn_reg (by omega)).congr
    fun _ _ _ => W.d_pos.mono fun hd => congrArg _ (W.turn_eq hd _ _)⟩

lemma AtPhase.pay (h : W.AtPhase c a f) (v : Q) :
    Scan S (k+15) c (‖W.unzoom v‖ * a) (dir f v) := by
  have g := (((show Reg .. from h).deriv (by omega)).comp W.turn_reg (by omega))
  refine ⟨((Reg.const (x := W.unzoom v) .rfl).bilin_steady
    (ContinuousLinearMap.apply ℝ ℝ) g).congr fun j t ht => ?_⟩
  filter_upwards [h.scan.diff (.instance_of (j := j) ht), W.d_pos] with _ hf hd
  rw [← W.turn_eq hd] at hf ⊢
  have hz : HasFDerivAt (W.phase j) W.zoom (W.turn j t) :=
    W.zoom.hasFDerivAt.const_add _
  change fderiv ℝ (f ∘ W.phase j) _ (W.unzoom v) = _
  rw [(hf.hasFDerivAt.comp _ hz).fderiv]
  rw [comp_apply,W.unzoom_right hd,dir]

lemma unzoom_cost (W : Probe S) (v : Q) :
    ‖W.unzoom v‖ ≲[B] W.d⁻¹ := by
  unfold unzoom
  vgrow [W.ds,W.d_pos]

lemma unzoom_vert (W : Probe S) {v : Q} (hv : v.1 = 0) :
    ‖W.unzoom v‖ ≲[B] (Real.sqrt W.d)⁻¹ := by
  simp only [unzoom,hv,smul_zero]
  vgrow []

/-! ### Per piece estimates -/

variable (W) {i : Fin 3}

lemma fair (v : Q) : ‖W.unzoom v‖ * (A*ε) ≲[B] charge.fee S v := by
  simp only [Tier.fee]
  split
  next hv => ugrow [W.unzoom_vert hv,W.lo,W.d_pos,S.pos]
  next => ugrow [W.unzoom_cost v,W.lo]

lemma cheap (hd : ¬ W.d ≲[B] ε) (v : Q) :
    ‖W.unzoom v‖ * (A*ε) ≺₀[B] charge.fee S v := by
  simp only [Tier.fee]
  split
  next hv => ugrow [W.unzoom_vert hv,hd,W.d_pos,S.pos]
  next => ugrow [W.unzoom_cost v,hd]

variable (hi : S.Active i) {j : I} (g : u = sharp → S.Good j)
include hi g

lemma charge_slice (s : Shape) :
    Track S (k+15) charge u (W.slice s (S.fixPiece i j)) := by
  have h := fixing (W.price_linear hi j) s
  refine ⟨h.scan, fun v => ?_⟩
  cases u
  · exact (h.pay v).mono (W.fair v)
  · by_cases hd : W.d ≲[B] ε
    · exact ((fixing (W.price_enhanced hi (g rfl) hd) s).pay v).mono (W.fair v)
    · exact (h.pay v).small (W.cheap hd v)

lemma error_slice {s : Shape} (hs : W.Used s) :
    Track S (k+15) error u (W.slice s (S.defPiece i j)) := by
  refine ⟨(costing hi (W.budget_linear hi j) hs).scan, fun v => ?_⟩
  have p : ‖W.unzoom v‖ * (A*W.d) ≲[B] error.fee S v := by
    simp only [Tier.fee]
    ugrow [W.unzoom_cost v,swell_one S]
  cases u
  · exact ((costing hi (W.budget_weak hi j) hs).pay v).mono p
  · exact ((costing hi (W.budget_enhanced hi (g rfl)) hs).pay v).mono p

end Probe

/-! ## Gathering pieces -/

lemma Scan.gather {f : Hy (Family ℝ)}
    (hc : ∀ q : Hy Q, Here S q → Ev (Flat.Across (n+1) f q))
    (h : ∀ (W : Probe S) (s : Shape), W.Used s → Scan S n c a (W.slice s f)) :
    Scan S n c a (fun q => Flat.gather (f q)) := by
  refine Scan.sum _ (fun s q => ∫ p in Flat.square, f q s (Flat.active s p))
    fun s _ => ⟨.integral _ Flat.square_compact _ ?_ ?_⟩
  · intro j t ht p hp
    filter_upwards [hc _ (.instance_of (j := j) ht), hp] with _ hc hp
    have d : ContDiffAt ℝ (n+1 : ℕ) (pulse S j) t :=
      contDiffAt_const.add (contDiffAt_const.fun_smul contDiffAt_id)
    exact (hc.comp d).projected s _ hp
  · intro p hp
    let W := S.window p hp
    exact (h ⟨W.activate s⟩ s (W.activate_used s)).reg

lemma Track.gather {f : Hy (Family ℝ)}
    (hc : ∀ q : Hy Q, Here S q → Ev (Flat.Across (n+2) f q))
    (h : ∀ (W : Probe S) (s : Shape), W.Used s → Track S n r u (W.slice s f)) :
    Track S n r u (fun q => Flat.gather (f q)) where
  val := Scan.gather hc fun W s hs => (h W s hs).val
  pay v :=
    (Scan.gather (f := fun q s p => dir (fun t => f t s p) v q)
      (fun q hq => (hc q hq).mono fun h => h.dir contDiffAt_const)
      (fun W s hs => (h W s hs).pay v)).congr fun q hq =>
        (hc q hq).mono fun h => ((h.cut (by omega)).gather_dir v).symm

variable (S) {i : Fin 3} (hi : S.Active i) {j : I} (g : u = sharp → S.Good j)
include hi g

lemma Stage.charged :
    Track S (k+15) charge u (S.s.charge i j) :=
  Track.gather (f := S.fixPiece i j)
    (fun _ hq => (S.fetch hi hq.close).mono fun h => ((h.pd j).cut (by omega)).fixPiece)
    (fun W s _ => W.charge_slice hi g s)

lemma Stage.costed :
    Track S (k+15) error u (S.s.deficit i j) := by
  refine (Track.gather (f := S.defPiece i j) ?_ (fun W _ => W.error_slice hi g)).congr
    fun _ hq => (S.deficit hi hq.close j).mono Eq.symm
  intro q hq
  filter_upwards [S.fetch hi hq.close,
    ((S.d.cut (show k+17 ≤ _ from by omega)).jet hq.close).cd] with _ h d
  exact Flat.residual_across ((h.pd j).cut (by omega)) d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
