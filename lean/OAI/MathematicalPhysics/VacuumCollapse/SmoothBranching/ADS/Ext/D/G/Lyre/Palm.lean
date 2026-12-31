module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sheen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin.Calibration

/-!
# Unboosting at a point; assembling the guarantee

* Physical polarization identities (ordinary coordinates).
* Unboosting a secular window. Symbol, TT tests, badges.
* Assembly of `Lyre.Theory` and `Lyre.Sharp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false

@[expose] public section
noncomputable section
section

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

open SW SW.Rosen Lyre.Dilation

/-! ## The ordinary drift -/

namespace Shape
variable {R : Type} [Field R] [Algebra ℚ R]
variable {g : Geo.Mat R} {Γ G P : Mat2 R}

omit [Algebra ℚ R] in
theorem e_single : (e : SW.Vec R) = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [e, Rosen.gauge, vec]

theorem drift (s : Shape g Γ) {m} (t : Shape m Γ) :
    ∃ w : SW.Vec R, w 3 = 0 ∧ g = m + EE.sym e w := by
  have hf : (EE.half : R) + EE.half = 1 := by
    rw [EE.half, ← map_add, show (2 : ℚ)⁻¹ + 2⁻¹ = 1 by ring, map_one]
  refine ⟨fun i => (if i = 0 then EE.half else 1) * (g 0 i - m 0 i),
    by simp only [s.col, t.col, sub_self, mul_zero], ?_⟩
  ext i j
  simp only [sym_eq, Matrix.add_apply, Matrix.vecMulVec_apply, e_single, Pi.single_apply]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  · rw [← add_mul, hf, one_mul, add_sub_cancel]
  · rw [s.symm.apply 0 i, t.symm.apply 0 i, add_sub_cancel]
  · exact s.minor t hi hj

theorem coframe [SW.Theory] (s : Shape g Γ) (sy : Γ.IsSymm) (hs : Γ * G = 1)
    (ho : Pᵀ * Γ * P = 1) :
    (Setup (metric Γ) (metric G) e e ∧
      SW.sq (metric G) e = 0 ∧ Coframe (metric Γ) (metric G) e e (co Γ P 0)) ∧
    (Setup g g⁻¹ e e ∧ SW.sq g⁻¹ e = 0 ∧ Coframe g g⁻¹ e e (co Γ P 0)) ∧
    g⁻¹ *ᵥ e = metric G *ᵥ e := by
  have a := SW.Theory.setup_rosen sy hs (one_mul _) (l := 1) 0
  have b := SW.Theory.sq_rosen G 0 1
  have c := SW.Theory.coframe_rosen sy hs ho (one_mul _) (l := 1) 0
  rw [show mom G 0 1 = e by simp [mom, omega, e, Rosen.gauge]] at a b c
  obtain ⟨w, hw, eq⟩ := s.drift (model sy)
  have dot : w ⬝ᵥ (metric G *ᵥ e) = 0 := by
    simp [dotProduct, Fin.sum_univ_four, Matrix.mulVec, metric, e, Rosen.gauge, vec, hw]
  have hi : g * g⁻¹ = 1 := by
    apply Matrix.mul_nonsing_inv
    rw [s.det]
    exact (Matrix.isUnit_det_of_right_inverse hs).neg
  have out := drift_coframe a b c dot
    (show (metric Γ + EE.sym e w) * g⁻¹ = 1 from by rw [← eq]; exact hi)
  rw [← eq] at out
  exact ⟨⟨a, b, c⟩, ⟨⟨s.symm, hi, a.gauge⟩, by rw [SW.sq, out.1]; exact b, out.2⟩, out.1⟩

end Shape

/-! ## The physical coframe -/

variable [Zoom]

namespace Perch

variable (d : Perch) (a : Coord K)

/-- du in cart. -/
def ray : K4 := (d.J a)⁻¹ᵀ *ᵥ e

def co (v : Vec2 K) := Rosen.co (d.lower a) (d.frame a) v

/-- Possibly tilted physical covectors. -/
def staff (v : Vec2 K) (i : Fin 2) := d.unit • ((d.J a)⁻¹ᵀ *ᵥ d.co a v i)

/-- Polarizations with amplitude. -/
def sigil (v : Vec2 K) (j) := (d.quarter a)⁻¹ • pols (d.staff a v) j

theorem sigil_eq (v j) : d.sigil a v j =
    (d.unit ^ 2 * (d.quarter a)⁻¹) • ((d.J a)⁻¹ᵀ * pols (d.co a v) j * (d.J a)⁻¹) := by
  have h := shift_pols (d.J a)⁻¹ᵀ (d.co a v) j
  rw [Matrix.transpose_transpose] at h
  unfold sigil staff
  rw [pols_smul, smul_smul, mul_comm, ← h]

namespace Facet
variable {d a} {g : K4 → Geo.Mat K} {c : ℝ} (s : d.Facet g a c)
include s

theorem pair_eq (x y) :
    ((d.J a)⁻¹ᵀ *ᵥ x) ⬝ᵥ ((g (d.pos a))⁻¹ *ᵥ ((d.J a)⁻¹ᵀ *ᵥ y)) =
      (d.unit ^ 2)⁻¹ * (x ⬝ᵥ ((d.field g a)⁻¹ *ᵥ y)) := by
  have eq : ((d.J a)ᵀ * g (d.pos a) * d.J a)⁻¹ =
      (d.unit ^ 2)⁻¹ • (d.field g a)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [mul_smul_comm, ← smul_mul_assoc, ← inv_pow]
    exact Matrix.mul_nonsing_inv (d.field g a) (isUnit_iff_ne_zero.mpr s.field_det.low.ne_zero)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv] at eq
  rw [Matrix.mulVec_transpose _ x, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec y,
    Matrix.mulVec_mulVec, eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem frame [SW.Theory] :
    d.ray a ⬝ᵥ ((g (d.pos a))⁻¹ *ᵥ d.ray a) = 0 ∧
    (∀ i, d.staff a 0 i ⬝ᵥ ((g (d.pos a))⁻¹ *ᵥ d.ray a) = 0) ∧
    (∀ i j, d.staff a 0 i ⬝ᵥ ((g (d.pos a))⁻¹ *ᵥ d.staff a 0 j) =
      if i = j then 1 else 0) := by
  obtain ⟨_, b, p⟩ :=
    (s.shape.coframe s.screen.symm s.screen.inverse s.screen.ortho).2.1
  simp only [staff, ray, co]
  unfold SW.sq at b
  refine ⟨by rw [s.pair_eq, b, mul_zero], fun i => ?_, fun i j => ?_⟩
  · rw [smul_dotProduct, s.pair_eq, p.ray_dot, mul_zero, smul_zero]
  · rw [smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, s.pair_eq, p.pair,
      smul_smul, ← pow_two, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ s.unit_low.ne_zero)]

open Pen.Armor

theorem price_ray : Price (-9 * c) (d.ray a) :=
  (s.J_inv.transposeZ.mulVec (price_gauge Price.one)).mono (by simp)

theorem price_staff {v} (hv : Price 0 v) : Price (-10 * c) (d.staff a v) :=
  fun i => (s.unit.smul (s.J_inv.transposeZ.mulVec
    ((price_co s.screen.lower s.screen.frame hv).apply i))).mono (by linarith)

theorem price_sigil {v} (hv : Price 0 v) (j) : Price (-20 * c) (d.sigil a v j) :=
  (s.screen.quarter.low.inv.smul ((price_pols (s.price_staff hv)).apply j)).mono (by linarith)

end Facet

open Pen.Armor.Coin

namespace Clear

variable {d} {X : Type} [Arcs X] {f : X → Coord K} {v : X → Vec2 K} {U : Set X}
variable (h : d.Clear f U) (w : Hol (fun x => (d.J (f x))⁻¹) U) (t : Hol v U)
include w

theorem ray : Hol (fun x => d.ray (f x)) U := w.transposeZ.mulVecZ (.const _)

include h t
variable [ArcTheory]

theorem staff : Hol (fun x => d.staff (f x) (v x)) U := by
  have c : Hol (fun x => d.co (f x) (v x)) U :=
    fun _ ha m => arc_co (h.lower ha m) (h.frame ha m) (t ha m)
  exact hol_pi_iff.mpr (fun i => (Hol.const _).smul (w.transposeZ.mulVecZ (c.apply i)))

theorem sigil [ElemTheory] (j) : Hol (fun x => d.sigil (f x) (v x) j) U := by
  have p : Hol (fun x => pols (d.staff (f x) (v x))) U :=
    fun _ ha m => arc_pols (h.staff w t ha m)
  exact h.quarter_inv.smul (p.apply j)

end Clear

variable {d a} {g : K4 → Geo.Mat K} {w c : ℝ}

theorem Facet.approx [ArcTheory] [ElemTheory] (s : d.Facet g a c)
    {v} {A} (hv : Price A v) (pos : 0 < A) (j) :
    Price (A - 20 * c) (d.sigil a v j - d.sigil a 0 j) := by
  let U := disc 0 (0 : Vec2 K)
  have q : d.Clear (fun _ => a) U := ⟨.const _, fun _ _ => s.screen⟩
  apply ((q.sigil (.const _) .id j).price_sub_disc
    (fun x hx => s.price_sigil (by simpa using (mem_disc.mp hx).price) j)
    (mem_disc.mpr (by rw [sub_zero]; exact hv.high pos))
    mem_disc_self ((sub_zero v).symm ▸ hv)).mono
  linarith

namespace Rack

variable [TransferTheory] [FilterTheory] [ArcTheory]
variable (h : d.Rack g w c)
include h

theorem ray : LiftsOn d.ray d.lit := h.dual_lifts.mulVec (.const _)

theorem staff (v) : LiftsOn (fun a => d.staff a v) d.lit :=
  have co : LiftsOn (fun a => d.co a v) d.lit :=
    lifts_co h.lower_lifts (h.frame.lifts.mono (Set.subset_univ _)) (.const _)
  .pi (fun i => (LiftsOn.const _).smul (h.dual_lifts.mulVec (co.apply i)))

end Rack

end Perch

/-! ## The staff and badge -/

theorem Perch.Screen.sigil_eq_token {d : Perch} {a} (f : d.Screen a)
    {α} (ha : α ≠ 0) {L} (hL : L = (d.J a * diag α)⁻¹)
    (v j) :
    (α * d.unit) ^ 2 • (Lᵀ * (clipInv d.tiny (d.quarter a) • pols (d.co a v) j) * L) =
      d.sigil a (α • v) j := by
  rw [hL, Matrix.mul_inv_rev, inv_diag ha, Matrix.transpose_mul, diag_symm,
    mul_smul_comm, smul_mul_assoc, f.clip,
    mul_assoc _ (diag α⁻¹), ← mul_assoc _ _ (d.J a)⁻¹, mul_assoc _ _ (diag α⁻¹)]
  have push :
      diag α⁻¹ * pols (d.co a v) j * diag α⁻¹ = α⁻¹ ^ 2 • pols (d.co a (α • v)) j :=
    push_pols _ _ _ ha _
  rw [push, mul_smul_comm, smul_mul_assoc, d.sigil_eq, smul_smul, smul_smul]
  congr 1
  field_simp

variable [Request] [Design] [Forecast] {m : Menu}

namespace Skin

open ZoomCalc.KC

variable [Pen.Press] [Camera]
variable {s : Skin m} {p : Concert m} {h : Hue m} {a : Coord K}

namespace Act

variable (g : s.Act p) (l : s.b.Lit h a)
include g l

local notation "d" => s.perch h

theorem facet : (d).Facet p.A.gCart a s.fineFee := (g.rack h).facet a l

omit g l [Pen.Press] [Camera] in
theorem du : s.kit.du h a = (d).ray a := by rw [Perch.ray, Shape.e_single]; rfl

theorem cov : s.kit.cov h a = (d).staff a 0 := by
  funext i
  rw [Perch.staff, Perch.co, (g.facet l).screen.lower_inv]
  rfl

theorem amp : s.kit.amp h a = ((d).quarter a)⁻¹ := by
  rw [Perch.quarter, (g.facet l).screen.lower_inv]
  rfl

theorem badge (v j) : s.kit.badge h v j a = cmat ((d).sigil a (s.b.alpha • v) j) := by
  let t := s.old h 0
  have k := g.legacy h 0
  have u := t.warp_unwarp k.beta_ne a
  have inside : t.warp (t.unwarp a) ∈ (d).lit := by rw [u]; exact l
  have y := (k.see inside).clip_jac
  rw [View.jac, u] at y
  exact congrArg cmat ((g.facet l).screen.sigil_eq_token k.beta_ne y v j)

omit l in
theorem tilt {v} (hv : Price 0 v) : Price s.dilation (s.b.alpha • v : Vec2 K) :=
  (g.alpha_exact.price.smul hv).mono (by simp)

theorem badge_price {v} (hv : Price 0 v) (j) :
    Price (-s.cost) (s.kit.badge h v j a) := by
  rw [g.badge l]
  exact ((g.facet l).price_sigil ((g.tilt hv).mono (by eprice [g.pos])) j).cmat.mono
    (by eprice [g.pos])

theorem ribbonAt [SW.Theory] [ArcTheory] [ElemTheory] :
    s.RibbonAt h a (p.A.gCart ((s.b.chart h).pos a)) := by
  have f := g.facet l
  have r := f.frame
  exact
    { null := by rw [du]; exact r.1
      orth := by rw [du, g.cov l]; exact r.2.1
      pair := by rw [g.cov l]; exact r.2.2
      du := by rw [du]; exact f.price_ray.mono (by eprice [g.pos])
      cov := by
        rw [g.cov l]
        exact (f.price_staff Price.zero).mono (by eprice [g.pos])
      amp := by rw [g.amp l]; simpa using f.screen.quarter.inv
      approx := fun v hv j => by
        rw [g.badge l, g.cov l, g.amp l]
        have b := (f.approx (g.tilt hv) (by eprice [g.pos]) j).cmat
        rw [cmat_sub] at b
        exact b.mono (by eprice [g.pos]) }

omit l

variable [TransferTheory] [FilterTheory] [ArcTheory]

local notation "u" => s.kit.du h
local notation "C" => s.kit.cov h
local notation "w" => s.kit.amp h

theorem ribbon_lifts :
    LiftsOn u (d).lit ∧ LiftsOn C (d).lit ∧ LiftsOn w (d).lit := by
  have k := g.rack h
  exact
    ⟨k.ray.congr (fun _ _ => du.symm),
      (k.staff 0).congr (fun _ hx => (g.cov hx).symm),
      k.clipped_lifts.congr (fun _ hx => (g.facet hx).screen.clip.trans (g.amp hx).symm)⟩

variable [ElemTheory]

omit [TransferTheory] [FilterTheory] in
theorem ribbon_hol {X : Type} [Arcs X] {U : Set X} {f : X → Coord K}
    (lit : ∀ x ∈ U, s.b.Lit h (f x)) (P : Hol ((d).frame ∘ f) U)
    (J : Hol (fun x => ((d).J (f x))⁻¹) U) :
    (Hol (u ∘ f) U ∧ Hol (C ∘ f) U ∧ Hol (w ∘ f) U) ∧
      ∀ v j, Hol (s.kit.badge h v j ∘ f) U := by
  have t : (d).Clear f U := ⟨P, fun _ hx => (g.facet (lit _ hx)).screen⟩
  exact
    ⟨⟨(Perch.Clear.ray J).congr (fun _ _ => du.symm),
      (t.staff J (.const _)).congr (fun _ hx => (g.cov (lit _ hx)).symm),
      t.quarter_inv.congr (fun _ hx => (g.amp (lit _ hx)).symm)⟩,
     fun v j => (t.sigil J (.const _) j).cmat.congr (fun _ hx => (g.badge (lit _ hx) v j).symm)⟩

include l in
theorem ribbon_width :
    let D := disc (s.desk h) a
    (Hol u D ∧ Hol C D ∧ Hol w D) ∧ ∀ v j, Hol (s.kit.badge h v j) D := by
  intro D
  have k := g.rack h
  obtain ⟨t, det⟩ := k.det_constant l
  have p := (g.podium_range h).2.1
  have q : D ⊆ disc (s.podium h) a := fun _ hx =>
    High.mono hx (by linarith only [p, g.fine_pos])
  exact g.ribbon_hol (f := id)
    (fun _ hx => k.wide a l (q hx))
    ((k.frame.hol a).mono q)
    (((k.J.hol a).mono q).matrix_invZ (fun _ hx => det _ (High.mono hx p)))

end Act

end Skin

theorem Kit.badge_symm (k : Kit m K) (h v j a) :
    (k.badge h v j a).IsSymm := by
  have t (c : Fin 2 → K4) : (pols c j)ᵀ = pols c j := by
    unfold pols
    split <;> simp [sym_eq, Matrix.transpose_vecMulVec, add_comm]
  unfold badge token
  apply Matrix.IsSymm.map
  simp only [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, t,
    Matrix.transpose_transpose, mul_assoc]

theorem Kit.Echo.ribbon {k : Kit m K} {φ h a b} (u : k.Echo φ h a b) :
    k.du h b = φ.iso.m *ᵥ k.du h a ∧
    (∀ i, k.cov h b i = φ.iso.m *ᵥ k.cov h a i) ∧ k.amp h b = k.amp h a := by
  have eq : (k.b.jac h b)⁻¹ᵀ = φ.iso.m * (k.b.jac h a)⁻¹ᵀ := by
    rw [u.jac, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv φ.iso.orth, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  refine ⟨?_, fun _ => ?_, ?_⟩ <;>
    simp only [Kit.du, Kit.cov, Kit.amp, eq, u.pol, Matrix.mulVec_smul, Matrix.mulVec_mulVec]

namespace Skin.Cast

variable [Pen.Press] [Camera] [CameraLaw] [Jump] [Return]
variable [ChartTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
variable {s : Skin m} {p : Concert m} (g : s.Cast p)
include g

theorem glimmer (h v j) : s.Glint h v j where
  symm := s.kit.badge_symm h v j
  lifts := g.act.project.badge ..
  price l hv := g.act.badge_price l hv j
  width l := (g.act.ribbon_width l).2 v j
  hol l P J := (g.act.ribbon_hol l P J).2 v j
  slide ax la lb eq := (g.echo ax la lb eq).badge v j

theorem ribbon [SW.Theory] (h) : s.Ribbon p.A h where
  bound l := g.act.ribbonAt l
  lifts := g.act.ribbon_lifts
  width l := (g.act.ribbon_width l).1
  hol l P J := (g.act.ribbon_hol l P J).1
  slide ax la lb eq := (g.echo ax la lb eq).ribbon

end Skin.Cast

/-! ## Unboosting secular windows -/

omit [Request] [Design] [Forecast] in
/-- Unboosted phase direction is principal plus a small tilt. -/
theorem unweight {A N : ℝ} (pos : 0 ≤ A)
    {n α : K} (freq : ExactPrice (-N) n) (dil : ExactPrice A α)
    {u v : K4} (eq : v = n⁻¹ • (diag α *ᵥ u)) (hv : Price 0 v) (low : Low 0 (v 0)) :
    ∃ t : K, ExactPrice (-(N + 2 * A)) t ∧ Price A (t⁻¹ • u - e) := by
  let r := ![α ^ 2, α, α, 1]
  have undo (i) : u i = n * v i / r i := by
    have ne : r i ≠ 0 := by fin_cases i <;> simp [r, dil.ne_zero]
    rw [eq, diag, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul,
      mul_inv_cancel_left₀ freq.ne_zero, mul_comm, mul_div_cancel_right₀ _ ne]
  have t : ExactPrice (-(N + 2 * A)) (u 0) := by
    rw [undo, show -(N + 2 * A) = -N - 2 * A by ring]
    simpa using! (freq.mul ⟨hv.apply 0, low⟩).div (dil.pow 2)
  refine ⟨_, t, fun i => ?_⟩
  simp only [Shape.e_single, Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i h; subst i
    rw [inv_mul_cancel₀ t.ne_zero, sub_self]
    exact .zero
  · rename_i h
    have l : Low A (r i) := by
      fin_cases i
      · exact (h rfl).elim
      · exact dil.low
      · exact dil.low
      · exact ExactPrice.one.low.mono pos
    rw [undo i, sub_zero]
    exact (t.low.inv.mul ((freq.price.mul (hv.apply i)).div l)).mono (by linarith)

omit [Request] [Design] [Forecast] in
theorem Unboost.Mark.logo {b : Unboost} {w z g} (p : b.Mark w z g) {cols a}
    (amp : w.amp z = algebraMap K KC a)
    (badge : ∀ i, cols i = (b.unit ^ 2 * w.amp z) • (b.J⁻¹ᵀ * b.tilt i * b.J⁻¹)) :
    b.Logo w z cols a where
  amp := amp
  badge := badge
  test f i := by
    have shift := pair_shift b.J⁻¹ᵀ (b.tilt i) (f (w.chart z))
    rw [Matrix.transpose_transpose] at shift
    rw [p.test, badge, smul_pair, shift, Unboost.F, pair_smul,
      p.jac, p.scale, Matrix.det_mul, Unboost.diag_det]
    field_simp [p.alpha, p.unit, p.good.amp_ne p.sec _ p.here]

namespace Skin.Local
open ZoomCalc.KC

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "a" => s.boost r z

local notation "h" => Score.anchor (score i)
local notation "d" => s.perch h
local notation "x" => Window.chart (s.window i) z
local notation "k" => s.b.mom r true x
local notation "b" => s.unboost i z

variable (g : s.Local p i z) (q : (score i).sec)
include g q

theorem phase_real :
    ∃ t : K, ExactPrice (-(s.hard + 2 * s.dilation)) t ∧
      Price s.dilation (t⁻¹ • (((d).J a)ᵀ *ᵥ k) - e) := by
  have n : ExactPrice (-s.hard) (s.b.freq r) := by
    have l := (g.holds.sec q).mul g.ratio_exact
    rw [add_zero] at l
    exact l
  have err := g.holds.boosts _ g.lit (g.live _)
  rw [ite_eq_left q] at err
  have hi : High 0 (s.b.boost r a - s.kit.p r a) := err.high (show 0 < _ from by eprice [g.pos])
  apply unweight (v := s.b.boost r a) (by eprice [g.pos]) n g.alpha_exact
  · simp only [Roll.boost, beta_eq s q, leading_of_sec q, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mulVec_mulVec]
    rfl
  · simpa using hi.price.add g.model.price
  · simpa using (g.p_exact (Score.sec_normal q)).low.add (hi.apply 0)

theorem phaseKC :
    ∃ t : K, ExactPrice (-(s.hard + 2 * s.dilation)) t ∧
      Price s.dilation ((t : KC)⁻¹ • ((b).Jᵀ *ᵥ cvec k) - e) := by
  obtain ⟨t, l, y⟩ := g.phase_real q
  have hy := y.cvec
  rw [cvec_sub, cvec_smul, ofK_inv, cvec_mulVec, cmat_transpose,
    Dilation.e, c_gauge, ofK_one] at hy
  exact ⟨_, l, hy⟩

local notation "y" => nominal p.A (Window.chart (s.window i) z)

omit g q [Pen.Press] [Camera] in
theorem background :
    (b).Y y = cmat ((d).field p.A.gCart a) := by
  rw [Perch.field, cmat_smul, cmat_mul, cmat_mul, ofK_pow, ofK_inv, cmat_transpose]
  rfl

omit g [Pen.Press] [Camera] in
theorem scale : (w).scale = ((b).α * (b).unit)⁻¹ ^ 2 := by
  rw [scale_eq, View.size, ofK_inv, ofK_pow, ofK_mul, inv_pow]
  rw [show (s.view r).beta = s.b.alpha from beta_eq s q]
  rfl

variable [ArcTheory]

theorem jac : (w).jac z = (b).J * diag (b).α := by
  have boost (t : K) : cmat (diag t) = diag (t : KC) := by
    ext j k₁ : 1
    by_cases e : j = k₁
    · subst k₁
      fin_cases j <;> simp [cmat, diag]
    · simp [cmat, diag, e]
  simp only [g.jac_eq, View.jac, cmat_mul]
  rw [show Matrix.diagonal (s.view r).stretch = diag s.b.alpha from by rw [← beta_eq s q]; rfl,
    boost]
  rfl

theorem face [SW.Theory] (good : (w).Good) :
    (b).Face w z y k s.dilation s.hard := by
  have f := g.facet g.lit
  have c := f.screen
  have shape : Shape ((b).Y y) (b).Γ := by
    rw [background]
    exact f.shape.map _
  obtain ⟨⟨s₁, n₁, c₁⟩, ⟨s₂, n₂, c₂⟩, ray⟩ :=
    shape.coframe c.symm_c c.inverse_c c.ortho_c
  have det : Low (w).fee (b).J.det := by
    have h₁ := f.J_det.ofK
    rw [c_det] at h₁
    exact h₁.mono (by change _ ≤ s.fee; eprice [g.pos])
  have dil : ExactPrice s.dilation (b).α := g.alpha_exact.ofK
  have small : s.fineFee ≤ (w).fee := by change _ ≤ s.fee; eprice [g.pos]
  have unit : Low (w).fee (b).unit := f.unit_low.ofK.mono small
  exact
    { good := good
      sec := q
      here := g.here
      J := det.ne_zero
      unit := unit.ne_zero
      alpha := dil.ne_zero
      jac := g.jac q
      scale := scale q
      gauge := by rw [g.sec_gauge q, g.b_eq q, neg_neg]
      m := m_eq
      u := u_eq
      «h» := h_eq
      fine := ((g.ratio_exact.pow 2).ofK).ne_zero
      model := ⟨s₁, n₁, c₁⟩
      physical := ⟨s₂, n₂, c₂⟩
      ray := ray
      jac_price := f.J.cmat.mono (neg_le_neg small)
      jac_det := det
      jac_inv := by
        have j := f.J_inv.cmat
        rw [cmat_inv] at j
        exact j.mono (by change -s.fee ≤ _; eprice [g.pos])
      u_price := f.unit.ofK.mono (neg_le_neg small)
      u_low := unit
      dilation := dil
      lower := c.lower.cmat
      upper := c.upper.cmat
      pol := c.frame.cmat.mono (neg_nonpos.mpr g.fee_pos.le)
      vel := g.vel.cvec
      bg := by
        rw [background]
        exact f.field_price.cmat.mono (by change -s.fee ≤ _; eprice [g.pos])
      bg_inv := by
        rw [background, ← cmat_inv]
        exact f.field_inv.cmat.mono (by change -s.fee ≤ _; eprice [g.pos])
      phase := g.phaseKC q }

theorem logo [SW.Theory] (good : (w).Good) : s.Logo i z := by
  have amp : (w).amp z = ofK (((d).quarter a)⁻¹) :=
    congrArg ofK (g.facet g.lit).screen.clip
  apply (g.face q good).toMark.logo
  · rw [g.amp g.lit]
    exact amp
  intro j
  rw [g.badge g.lit, (d).sigil_eq, amp,
    cmat_smul, ofK_mul, ofK_pow, cmat_mul, cmat_mul, cmat_transpose, cmat_inv,
    c_pols]
  unfold Perch.co
  simp only [c_co, cvec_smul]
  rfl

end Skin.Local

end

/-! ## The transition oscillator guarantee -/

open ZoomCalc DSL Head D.Geo DSL.Geo

theorem theory [Request] [Design] [Forecast] [Flute] [E.Size]
    [ArcTheory] [ElemTheory] [GenericTheory] [FilterTheory] [TransferTheory] [IntegrationTheory]
    [Axis.Theory] [Axis.RenderTheory] [Axis.RingTheory] [ClockTheory] [SW.Theory]
    [ChartTheory] [Pen.Press] [Camera] [CameraLaw] [Jump] [OrthoTheory] [Return]
    [Heads] : Theory where
  furnish {_ _ _ s} r b f setup := by
    have g := Skin.cast_session r b f setup
    have a := g.act
    have w := g.whistleOK
    have k := a.prelude w (fun _ => g.accord)
    have u := k.armor setup
    exact
      { toArmor := u
        glint := g.glimmer
        has := fun φ i => s.has_freq φ i
        footprint := g.footprint
        site := g.site
        same := g.same u.issued
        attached := fun h => (a.scroll h).attaches
        pad := fun h _ ⟨_, l, e⟩ => e ▸ (a.scroll h).root ((a.scroll h).attaches l)
        price := fun _ m => a.price m.2
        propels := a.propels
        focus := a.focus
        exhibition := a.exhibition
        xi := by
          intro i m _ hx
          obtain ⟨_, hz, rfl⟩ := (k.prepared _ m).cover hx
          have v := ((a.playing m).point hz).whistles w
          exact ⟨v.unit, v.hol⟩
        ribbon := g.ribbon
        logo := fun _ m q _ hz => ((a.playing m).point hz).logo q (k.prepared _ m).good
        unboost := fun _ m q _ hz => ((a.playing m).point hz).face q (k.prepared _ m).good }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Lyre.theory

open SW.Rosen

theorem sharp [Request] [Design] [Forecast] [Flute] [E.Size]
    [ArcTheory] [TransferTheory] [FilterTheory]
    [ChartTheory] [Pen.Press] [Camera] [CameraLaw] [Jump] [Heads] : Sharp where
  furnish {_ _ _ s} r b f setup h e L price l := by
    have a := (Skin.cast_session r b f setup).act
    have p := a.archive e price l
    have d : 1000 * s.hard ≤ s.dilation - 5 * s.fineFee := by eprice [a.pos]
    refine ⟨(((p.dilation.price.mul p.unit).pow 2).ofK.mul price).mono ?_, fun z hz => ?_⟩
    · change 1000 * s.hard ≤ _
      push_cast
      have : s.fee ≤ s.dilation := by eprice [a.pos]
      linarith only [a.fine_pos, this, d]
    · change Price (1000 * s.hard) (KC.cmat _ - metric (KC.cmat _))
      rw [← c_metric, ← KC.cmat_sub]
      exact (p.seen hz).error.cmat.mono d

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Lyre.sharp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
