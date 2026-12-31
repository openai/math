module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthResetNeedle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd

/-!
# Reset payload imprints

Mask and detector aperture factors. The needle addresses three
coordinates in the next triple ("B" coordinates); we send this
through the projection on a screen. The detector is unchirped but
can create an effective screen using one more, thinner needle.
Frequencies here are actual in width coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Accelerate FastAdditive

section
namespace Gauge.Drift

variable {K : Scale} {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {x : ℋ E} {m n : ℕ} {f : ℋ (E → X n)} {d a b : ℝ} {A : ℋ (Mat m n)}

theorem kdot {k : ℋ (X n)} (hf : K.Wander d b f x) (hk : K.Bd a k) :
    K.Wander d (a+b) (fun y => dotProduct k (f y)) x :=
  Drift.sum (f := fun i y => k i • f y i) Finset.univ fun i _ =>
    (hf.apply i).ksmul (hk.coord i)

theorem kmv (hf : K.Wander d b f x) (h : K.Bd a A) :
    K.Wander d (a+b) (fun y => A.mv (f y)) x :=
  .pi fun i => hf.kdot (h.coord i)

theorem kmv₀ (hf : K.Wander d b f x) (h : K.Bd 0 A) :
    K.Wander d b (fun y => A.mv (f y)) x :=
  (hf.kmv h).kmono (zero_add _).le

theorem kgo {f : ℋ (E → X 3)} {m : ℋ Tx} (hf : K.Wander d b f x) (h : Tx.Reg K m) :
    K.Wander d b (fun y => m.go (f y)) x :=
  (hf.kmv₀ h.linear).add (.const _)

theorem kback {f : ℋ (E → X 3)} {m : ℋ Tx} (hf : K.Wander d b f x) (h : Tx.Reg K m) :
    K.Wander d b (fun y => m.back (f y)) x :=
  (hf.sub (.const m.d)).kmv₀ h.inverse

end Gauge.Drift
end

namespace Fifth.Bus.Imprint
open scoped Price

open Ep (K)

/-- Triple-coordinate delta. -/
def tripleNeedle [Cur] (r : ℝ) (u : X 3) : ℝ :=
  K.needle r (u 0) * K.needle r (u 1) * K.needle r (u 2)

/-- Mask delta as a function of the receiving label. -/
def pin [Cur] (r : ℝ) (t : Far.Triple) (y : X 3) : ℝ :=
  tripleNeedle r (t.B.inv.mv y)

/-- Forward first input label to output label (including tx), via screen τ. -/
def forward (c : Collision 3) (tx : Tx) (τ : X 4) (y : X 3) : X 3 :=
  tx.go (c.out.proj.mv (((c.leaf 0).screen τ).mv y))

/-- Receiver-label mask as first input amplitude. -/
def factor [Cur] (c : Collision 3) (tx : Tx) (τ : X 4) (t : Far.Triple)
    (r : ℝ) (y : X 3) : ℝ :=
  pin r t (forward c tx τ y)

/-! ## Detector -/

/-- Functional for detector virtual screen, carried by input 2. -/
def τ (c : Collision 3) : X 4 :=
  (dotProduct (c.leaf 2).cov c.out.ray)⁻¹ • (c.leaf 2).cov

/-- Input frequencies to realize `k` by signed projection. -/
def freq (c : Collision 3) (k : X 4) : Fin 3 → X 3 :=
  let p := c.leaf 0
  ![(p.screen (τ c)).tp.mv k, 0,
    Pi.single 2 (-dotProduct k p.ray / dotProduct (c.leaf 2).cov p.ray)]

open Ep (qbar)

section

variable [Epoch]
@[price_unfold] def taper := 0.895*qbar
@[price_unfold] def mask := 0.92*qbar
@[price_unfold] def screen := 0.96*qbar

/-- Additional (thinner) delta, producing the virtual screen. See `stamp_proj`. -/
def stamp [Cur] (c : Collision 3) (y : X 3) : ℝ :=
  K.needle screen (y 2 / dotProduct (c.leaf 2).cov c.out.ray)

def extra [Cur] (c : Collision 3) (tx : Tx) (t : Far.Triple) (y : X 3) :
    Fin 3 → ℝ :=
  ![factor c tx (τ c) t mask y, 1, stamp c y]

def cis (x : ℝ) : ℂ := Complex.exp (Complex.I*x)

def envelope [Cur] (c : Collision 3) (tx : Tx) (t : Far.Triple)
    (j : Fin 3) (y : X 3) : ℂ :=
  K.window taper y * (extra c tx t y j : ℂ)

/-- Full detector payload profile. -/
def detector [Cur] (c : Collision 3) (tx : Tx) (t : Far.Triple) (k : X 4)
    (j : Fin 3) (y : X 3) : ℂ :=
  envelope c tx t j y * cis (dotProduct (freq c k j) y)

end

theorem τ_out {c : Collision 3} (h : dotProduct (c.leaf 2).cov c.out.ray ≠ 0) :
    dotProduct (τ c) c.out.ray = 1 := by
  rw [τ, smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ h]

/-- Signed product of the three input phase factors gives frequency k. -/
theorem phase {c : Collision 3} (hc : c.Ok)
    (h : dotProduct (c.leaf 2).cov c.out.ray ≠ 0)
    (hτ : dotProduct (τ c) (c.leaf 0).ray ≠ 0)
    (k x : X 4) :
    let g := fun j => dotProduct (freq c k j) ((c.leaf j).proj.mv x)
    g 0 + g 1 - g 2 = dotProduct k x := by
  simp only [freq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_dotProduct, add_zero]
  rw [dotProduct_comm, Mat.dot_tp_mv, (hc.leaf 0).screen_proj hτ,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, single_dotProduct, Label.proj_phase,
    τ, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (inv_ne_zero h)]
  ring

/-- `factor` reproduces `pin` on the screen. -/
lemma factor_screen [Cur] {c : Collision 3} {tx : Tx} {l : X 4}
    (hc : c.Ok) (htx : tx.Ok) (hlo : dotProduct l c.out.ray ≠ 0)
    (hl0 : dotProduct l (c.leaf 0).ray ≠ 0) (t : Far.Triple) (r : ℝ) (y : X 3) :
    factor c tx l t r ((c.leaf 0).proj.mv ((c.out.screen l).mv (tx.back y))) = pin r t y := by
  rw [factor, forward, (hc.leaf 0).screen_proj_zero hl0 (Label.dot_screen hlo _),
    hc.out.proj_screen, htx.go_back]

lemma stamp_proj [Epoch] [Cur] (c : Collision 3) (x : X 4) :
    stamp c ((c.leaf 2).proj.mv x) = K.needle screen (dotProduct (τ c) x) := by
  rw [stamp, τ, Label.proj_phase, smul_dotProduct, div_eq_inv_mul]
  rfl

lemma detector_supp [Epoch] [Cur] {c : Collision 3} {tx : Tx} {t : Far.Triple}
    {k : X 4} {j : Fin 3} {y : X 3}
    (h : detector c tx t k j y ≠ 0) :
    ‖y‖ < K.val ^ (-taper) := by
  apply K.window_supp
  intro he
  exact h (by simp [detector, envelope, he])

variable {c : ℋ (Collision 3)} (hc : Collision.Reg K c)
include hc

lemma gap {i : Far.RayId 3} (hi : some 2 ≠ i) :
    K.Mag 0 (dotProduct (c.leaf 2).cov (c.atLeg i).ray) := by
  refine ⟨((hc.leaf 2).cov.bd.dot (hc.atLeg i).ray.bd).mono (add_zero 0).le, ?_⟩
  have h := (hc.atLeg (some 2)).bil_cov (hc.atLeg i) (hc.sep _ _ hi)
  simpa only [Mat.bil_eq_dot, Label.mv_cov] using! h

lemma τ_bd : K.Bd 0 (τ c) := by
  have h := gap hc (i := none) (by decide)
  simpa only [neg_zero, zero_add] using! h.inv.bd.smul (hc.leaf 2).cov.bd

lemma τ_zero : K.Mag 0 (dotProduct (τ c) (c.leaf 0).ray) := by
  have ho := gap hc (i := none) (by decide)
  have hi := gap hc (i := some 0) (by decide)
  simpa only [neg_zero, zero_add, τ, smul_dotProduct, smul_eq_mul] using! ho.inv.mul hi

lemma freq_bd {a : ℝ} {k : ℋ (X 4)} (hk : K.Bd a k) :
    K.Bd a (freq c k) := by
  have h := (hc.leaf 0).screen_bd (τ_bd hc) (τ_zero hc).lo
  refine (h.tp.mv₀ hk).vecCons (Scale.Bd.zero.vecCons (.singleton ?_))
  apply Scale.Bd.pi
  intro i
  have hd := ((hk.dot (hc.leaf 0).ray.bd).neg.div (gap hc (i := some 0) (by decide)).lo)
  by_cases hi : i = 2
  · simpa [hi] using! hd
  · simp only [Pi.single_eq_of_ne hi]
    exact .zero

omit hc
variable {t : ℋ Far.Triple} {tx : ℋ Tx} {r d : ℝ}

lemma sym_triple (hr : 0 ≤ r) (x : ℋ (X 3)) :
    K.Sym r (3*r) (tripleNeedle r) x := by
  let h := K.needle_isNeedle hr
  have p (i : Fin 3) :=
    ((Gauge.Drift.kid (K := K) (d := r) x).apply i).kthen (h.sym (x i))
  exact (((p 0).kmul (p 1)).kmul (p 2)).kmono (by price)

lemma sym_pin (ht : Far.Triple.Reg K t) (hr : 0 ≤ r) (x : ℋ (X 3)) :
    K.Sym r (3*r) (pin r t) x :=
  ((Gauge.Drift.kid x).kmv₀ ht.invB).kthen (sym_triple hr _)

include hc

lemma wander_forward (htx : Tx.Reg K tx)
    {l : ℋ (X 4)} (hl : K.Bd 0 l) (h0 : K.Lo 0 (dotProduct l (c.leaf 0).ray))
    (x : ℋ (X 3)) :
    K.Wander d (-d) (forward c tx l) x :=
  (((Gauge.Drift.kid x).kmv₀ ((hc.leaf 0).screen_bd hl h0)).kmv₀ hc.out.proj).kgo htx

lemma sym_factor (htx : Tx.Reg K tx) (ht : Far.Triple.Reg K t)
    {l : ℋ (X 4)} (hl : K.Bd 0 l) (h0 : K.Lo 0 (dotProduct l (c.leaf 0).ray))
    (hr : 0 ≤ r) (x : ℋ (X 3)) :
    K.Sym r (3*r) (factor c tx l t r) x :=
  (wander_forward hc htx hl h0 x).kthen (sym_pin ht hr _)

variable [Epoch] [Ladder]

lemma sym_stamp (x : ℋ (X 3)) :
    K.Sym screen screen (stamp c) x := by
  have h := (K.needle_isNeedle (r := screen) (by price))
  have g := (((Gauge.Drift.kid (d := screen) x).apply 2).ksmul
    (gap hc (i := none) (by decide)).inv.bd).kmono (b := -screen) (by price)
  refine (g.kthen (h.sym _)).congr ?_
  evt []
  exact Filter.Eventually.of_forall (fun _ => by rw [stamp, div_eq_inv_mul]; rfl)

variable (htx : Tx.Reg K tx) (ht : Far.Triple.Reg K t)
include htx ht

lemma sym_extra (j : ℋ (Fin 3)) (x : ℋ (X 3)) :
    K.Sym screen (3*mask) (fun y => extra c tx t y j) x := by
  obtain ⟨i, hi⟩ := Ev.exists_const j
  suffices K.Sym screen (3*mask) (fun y => extra c tx t y i) x from
    this.congr (by evt [hi]; rw [hi])
  fin_cases i
  · exact (sym_factor hc htx ht (τ_bd hc) (τ_zero hc).lo (by price) x).kcost (by price)
  · exact (Gauge.Sym.kfixed 1).kmono (by price)
  · exact (sym_stamp hc x).kmono (by price)

lemma sym_envelope (j : ℋ (Fin 3)) (x : ℋ (X 3)) :
    K.Sym screen (3*mask) (envelope c tx t j) x :=
  (((K.sym_window taper x).kcost (by price)).clm Complex.ofRealCLM).kmul₀
    ((sym_extra hc htx ht j x).clm Complex.ofRealCLM)

lemma sym_detector (hd : screen ≤ d) {k : ℋ (X 4)} (hk : K.Bd d k)
    (j : ℋ (Fin 3)) (x : ℋ (X 3)) :
    K.Sym d (3*mask) (detector c tx t k j) x := by
  have hp := (((Gauge.Drift.kid (d := d) x).kdot ((freq_bd hc hk).coord j)).kmono
    (add_neg_cancel d).le).kcis
  exact (((sym_envelope hc htx ht j x).kcost hd).kmul hp).kmono (add_zero _).le

end Fifth.Bus.Imprint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
