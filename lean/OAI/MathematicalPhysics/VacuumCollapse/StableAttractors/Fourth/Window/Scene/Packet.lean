module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Costs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Strip.RadBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Born packet splitting

Square partition of unity on the spacetime torus. Localize and
freeze the host principal symbol at the cell center. Fourier modes
near the cone are rerouted through radiative evolution (the detuning
law guarantees their spatial frequencies are in the right range).
Far modes produce an elliptic response via symbol inversion.

Near a buffer we have improved spectral control of all localized waves;
on cells touching a buffer we use only the radiative route. This keeps
the elliptic responses off all sections used for traces. Also, in
the thick regime every mode is allowed down the radiative route, and
we just set the splitters to 1 and 0 (this is still done with the same
packet machinery, which just reproduces the wave then).

The proof works cell by cell (`per_cell`). It treats costs (L² and a
derivative budget) and wave constraints (wavefront and position
control). For costs it's important that we work relative to the L²
size of the **localized** input, in order to be able to do the square
sum over cells at the end (`assemble`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Packet

set_option autoImplicit false

open StableAttractors StableAttractors.Torus
open scoped StableAttractors.Accelerate StableAttractors.FastAdditive

open Axial

open scoped StableAttractors.Dominance StableAttractors.EvRW StableAttractors.Price

/-! ## Cell geometry -/

def pitch (w : Window) := |w.τ| ^ (0.1 : ℝ)

def grid (w : Window) : Grid 4 := Grid.of (fun _ => pitch w)

abbrev Cell (w : Window) := (grid w).Cell

section
variable {w : Window}

def center (c : Cell w) := (grid w).center c

def χ (c : Cell w) := cx ((grid w).win c)

def region (c : Cell w) := orbit ((grid w).box (center c) 1)

/-- Reserve this cell for radiative evolution, to keep the
elliptic response off the buffers. -/
def Bypass (c : Cell w) : Prop :=
  ∃ x ∈ region c, x 0 ∈ w.buffers

lemma in_region {c : Cell w} {x} (h : χ c x ≠ 0) : x ∈ region c := by
  refine (grid w).win_tsupp c (subset_tsupport _ ?_)
  exact Complex.ofReal_ne_zero.mp h

end

variable {W : ℋ Window} (s : Scene W)

lemma res_mag (i) : s.K.Mag (s.m/10) (Nat.cast (R := ℝ) ((grid W).N i)) := by
  have hp : s.K.Mag (s.m/10) (pitch W) := by unfold pitch; dominance only [s.carrier]
  have diff : Ev (|((grid W).N i : ℝ) - pitch W| ≤ 4) := by
    evt []
    have h : 0 ≤ pitch W := by unfold pitch; positivity
    have lo : pitch W ≤ ((grid W).N i : ℝ) := Grid.of_N_ge (fun _ => pitch W) i
    have hi : ((grid W).N i : ℝ) ≤ max 4 (pitch W + 1) := Grid.of_N_le _ _
    price
  dominance only [diff, hp, s.mpos]

lemma cell_card : s.K.Modt (Nat.cast (R := ℝ) (Fintype.card (Cell W))) := by
  simp only [Cell, Grid.card_cell, Nat.cast_mul, Fin.prod_univ_four]
  dominance! only [res_mag s 0, res_mag s 1, res_mag s 2, res_mag s 3]

variable {c : ℋ (Cell W)} {x y : ℋ (X 4)}

/-- Region is tiny up to periods. -/
lemma wrap (hx : Ev (x ∈ region c)) :
    ∃ k : ℋ (Z 4), s.K.Bd (-s.m/10) (x + step k - center c) := by
  simp only [region, orbit, Grid.box, Set.mem_ofPred_eq] at hx
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp hx
  refine ⟨k, Scale.Bd.pi fun i => ?_⟩
  simp only [Pi.sub_apply]
  dominance! only [res_mag s i, hk.mono (fun h => h i),
    Ev.all (Nat.cast_nonneg (α := ℝ) ((grid W).N i))]

lemma close_by (hx : Ev (x ∈ region c)) (hy : Ev (y ∈ region c)) :
    ∃ k : ℋ (Z 4), s.K.Bd (-s.m/10) (x + step k - y) := by
  obtain ⟨k, hk⟩ := wrap s hx
  obtain ⟨j, hj⟩ := wrap s hy
  refine ⟨k-j, (hk.sub hj).congr ?_⟩
  evt []; rw [step_sub]; abel

variable {s}

lemma position (l : s.Lens) (hx : Ev (x ∈ region c)) (hy : Ev (y ∈ region c))
    (h : l.pos (X.tail y)) : l.pos (X.tail x) := by
  obtain ⟨k, hk⟩ := close_by s hx hy
  apply l.stable _ _ h (-tailZ k)
  simp only [step_neg]
  refine (hk.tail.mono (by wp s)).congr ?_
  evt []
  change X.tail x + step (tailZ k) - X.tail y = _
  abel

lemma same_slice {u : ℝ} {f : Signal} (h : Per f) (k : Z 4) :
    atU u f = atU (u + step k 0) f := by
  funext y
  let j : Z 4 := Pi.single 0 (k 0)
  change f (X.cons u y) = f (X.cons (u + step k 0) y)
  rw [← h (X.cons u y) j]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [j, step_apply]

/-- A window-like multiplier. -/
structure Trim (s : Scene W) (a : ℝ) (f : ℋ Signal) : Prop where
  reg : s.K.RegT f
  sup : s.K.SupT a f
  tiny : s.Tiny (s.m/10) f

lemma curtain (s : Scene W) (c : ℋ (Cell W)) : Trim s 0 (χ c) := by
  have hp : Ev (Per (χ c)) := Ev.all ((grid W).win_test c).1
  suffices h : ∀ x : ℋ (X 4), s.K.g.Sym ⊤ (χ c) x
      (fun _ => s.K.val ^ (s.m/10)) (s.K.val ^ (0 : ℝ)) by
    obtain ⟨r, sup, t⟩ := (Scale.regT_sym_iff hp _ _).mp h
    exact ⟨r, sup, fun k hk => Scale.Bd.pi (t k hk)⟩
  intro x
  have r : s.K.g.Sym ⊤ ((grid W).win c) x (grid W).res 1 := by
    refine ⟨fun n hn => Ev.all (((grid W).win_smooth c).of_le
      (WithTop.coe_le_coe.mpr hn)).contDiffAt, ?_⟩
    intro v _ _
    obtain ⟨C, _, h⟩ := Grid.win_pds_le v
    dominance +defeq only [Ev.all (h (grid W) c x)]
  simp only [Real.rpow_zero]
  exact (r.clm Complex.ofRealCLM).cost (fun i => (res_mag s i).1.dom)

variable {a b : ℝ} {f g : ℋ Signal} {l : s.Lens} {α : Prop}

namespace Trim

lemma pd (hf : Trim s a f) (i) : Trim s (a+s.m/10) (pd i f) :=
  ⟨hf.reg.pd i, hf.reg.sup_pd hf.sup (fun k hk => (hf.tiny k hk).coord _),
    fun k hk => hf.tiny k (hk.of_pd hf.reg)⟩

lemma pass (hf : Trim s a f) (l : s.Lens) (α) : Pass (l.stamp α) f :=
  (hf.tiny.mono (by wp s)).pass hf.reg _ _

lemma mult (hf : Trim s a f) : s.strip.Mult f := (hf.pass s.plain True).mult

lemma mul (hf : Trim s a f) (hg : s.Cost b g) : s.Cost (a+b) (f*g) :=
  hg.by_mult hf.mult hf.sup

end Trim

lemma window (hf : s.Cost a f) (c : ℋ (Cell W)) : s.Cost a (χ c * f) :=
  ((curtain s c).mul hf).pay (by price)

/-! ## Freezing error

Compare a signal processed inside a cell, with another signal obtained
by processing on the full medium after multiplication by the window.
-/

/-- Variation of a host field on a cell is small since derivatives are cheap. -/
lemma variation (rf : s.K.RegT f) (hf : ∀ i, s.K.SupT s.σ (pd i f))
    (c : ℋ (Cell W)) :
    s.K.SupT (-s.δ) ((f - fun _ => f (center c)) * χ c) := by
  intro x
  change s.K.Bd _ ((f x - f (center c)) * χ c x)
  by_cases h : Ev (χ c x = 0)
  · dominance only [h]
  obtain ⟨k, hk⟩ := wrap s ((Ev.not_iff.mpr h).mono fun h => in_region h)
  have d : s.K.g.Dom (f (x+step k) - f (center c))
      (s.K.val ^ s.σ * ‖x+step k-center c‖) :=
    Gauge.dom_segment fun z _ => ⟨(diff rf).mono (fun h => h z), fun i => (hf i z).dom⟩
  have e : Ev (f (x+step k) = f x) := rf.per.mono fun h => h x k
  evrw [e] at d
  dominance only [d, hk, (curtain s c).sup x, show s.σ - s.m/10 ≤ -s.δ by wp s]

/-- Cost comparison through the generator calculations. Left = working
with frozen coefficients; right = on full medium after first multiplying
input by χ. Error (accounting for the χ factor) saves δ. -/
structure Twin (s : Scene W) (c : ℋ (Cell W)) (a : ℝ) (f g : ℋ Signal) : Prop where
  left : s.Cost a f
  error : s.Cost (a-s.δ) (g - χ c * f)

namespace Twin
open scoped StableAttractors.Est

lemma right (h : Twin s c a f g) : s.Cost a g :=
  ((h.error.pay (by wp s)).add (window h.left c)).congr (Ev.all (sub_add_cancel ..))

lemma pay (h : Twin s c a f g) (hab : a ≤ b) : Twin s c b f g :=
  ⟨h.left.pay hab, h.error.pay (by price)⟩

variable {f' g' : ℋ Signal}

lemma add (h : Twin s c a f g) (h' : Twin s c a f' g') :
    Twin s c a (f+f') (g+g') :=
  ⟨h.left.add h'.left, (h.error.add h'.error).congr (by evt []; ring)⟩

lemma sub (h : Twin s c a f g) (h' : Twin s c a f' g') :
    Twin s c a (f-f') (g-g') :=
  ⟨h.left.sub h'.left, (h.error.sub h'.error).congr (by evt []; ring)⟩

lemma neg (h : Twin s c a f g) : Twin s c a (-f) (-g) :=
  ⟨h.left.neg, h.error.neg.congr (by evt []; ring)⟩

lemma smul (h : Twin s c a f g) {z : ℋ ℂ} (hz : s.K.Bd b z) :
    Twin s c (b+a) (z • f) (z • g) := by
  refine ⟨h.left.smul hz, ((h.error.smul hz).pay (by price)).congr ?_⟩
  evt []; rw [smul_sub, mul_smul_comm]

lemma half (h : Twin s c a f g) : Twin s c a ((1/2 : ℂ) • f) ((1/2 : ℂ) • g) :=
  (h.smul (b := 0) (by est <;> norm_num)).pay (by price)

lemma sum {ι : Type*} [Fintype ι] {F G : ℋ (ι → Signal)}
    (h : ∀ i, Twin s c a (F i) (G i)) :
    Twin s c a (∑ i, F i) (∑ i, G i) := by
  refine ⟨Cost.sum (fun i => (h i).left), ?_⟩
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Cost.sum fun i => (h i).error

lemma freeze {y} {r p q : ℋ Signal} (h : Twin s c a f g) (hr : s.Trio y r p q) :
    Twin s c a (r (center c) • f) (r*g) := by
  have hb := hr.host.sup (center c)
  refine ⟨(h.left.smul hb).pay (by price), ?_⟩
  have m := hr.host.toSoft.mult.sub (Strip.mult_const hb.modt)
  have d := h.left.by_mult (m.mul (curtain s c).mult)
    (variation hr.host.reg hr.host_pd c)
  apply ((h.error.times hr.host.toField).add (d.pay (by price))).congr
  evt []
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma first_err (hf : s.Cost a f) (c : ℋ (Cell W)) (i) :
    s.Cost (a+s.m-s.δ) (Dop i (χ c * f) - χ c * Dop i f) := by
  refine ((((curtain s c).pd i).mul hf).pay (by wp s)).congr ?_
  evt [dop_mul (curtain s c).reg hf.reg i] with e
  rw [e, add_sub_cancel_right]

variable (hf : s.Budget a f) (c : ℋ (Cell W))
include hf

lemma t : Twin s c (a+s.m) (Dop 1 f) (Dop 1 (χ c * f)) :=
  ⟨hf.val.t, first_err hf.val _ _⟩

lemma y₁ (i) : Twin s c (a+s.m) (Yop i f) (Yop i (χ c * f)) :=
  ⟨hf.y i, first_err hf.val _ _⟩

lemma yy (i j) :
    Twin s c (a+2*s.m) (Yop i (Yop j f)) (Yop i (Yop j (χ c * f))) := by
  refine ⟨hf.yy i j, ?_⟩
  have win := curtain s c
  have d := win.pd j.succ.succ
  have h₁ := first_err (hf.y j) c i.succ.succ
  have h₂ := (d.pd i.succ.succ).mul hf.val
  have h₃ := d.mul (hf.y i)
  apply (((h₂.pay (by wp s)).add (h₃.pay (by wp s))).add (h₁.pay (by wp s))).congr
  evt [dop_mul win.reg hf.val.reg j.succ.succ, dop_mul d.reg hf.val.reg i.succ.succ]
    with e e'
  unfold Yop
  rw [e, map_add, e', add_sub_assoc]

lemma budget : s.Budget a (χ c * f) :=
  ⟨⟨window hf.val c, fun i => (y₁ hf c i).right⟩, fun i j => (yy hf c i j).right⟩

end Twin

/-- Frozen generator: like `swift`, coefficients evaluated at a point. -/
def ice (w : Window) (P : Principal) (z : X 4) (f : Signal) :=
  -(∑ i, cx (P.c i) z • Yop i f) - cx P.v z • Dop 1 f +
  (1/2 : ℂ) • cx P.b z • carrierInv w •
    (∑ i, ∑ j, cx (P.γ i j) z • Yop i (Yop j f))

variable {S : ℋ (Supply W)}

/-- Correct cost for frozen generator output and small error relative to applying
`swift` after multiplication by χ. Uses the budget on f. -/
lemma freeze (v : s.Synced S) (hf : s.Budget a f) (c : ℋ (Cell W)) :
    Twin s c (a+s.m) (ice W S.H (center c) f) (swift W S.H (χ c * f)) := by
  simp only [ice, swift, seat, blow_apply, hess]
  refine .add (.sub (.neg (.sum fun i => (Twin.y₁ hf c i).freeze (v.c i).toTrio))
    ((Twin.t hf c).freeze v.v.toTrio)) ?_
  refine .half (.freeze ?_ v.b.toTrio)
  exact ((Twin.sum fun i => Twin.sum fun j =>
    (Twin.yy hf c i j).freeze (v.γ i j).toTrio).smul s.bd_iτ).pay (by price)

section
variable {K : Scale}

lemma dop_reg (rf : K.RegT f) (i) : K.RegT (Dop i f) :=
  (rf.pd i).congr ((dop_eq rf i).mono Eq.symm)

lemma lf (rf : K.RegT f) : Ev (linearFc 4 f = fc f) :=
  rf.continuous_cplx.mono fun h => linearFc_apply h

lemma dop_fc (rf : K.RegT f) :
    Ev (∀ i k, fc (Dop i f) k = (Complex.I * lat k i) * fc f k) := by
  refine Ev.forall_finite.mpr fun i => ?_
  evt [dop_eq rf i, rf.fc_pd i] with e h
  rw [e]; exact h

lemma dop_lf (rf : K.RegT f) :
    Ev (∀ i k, linearFc 4 (Dop i f) k = (Complex.I * lat k i) * linearFc 4 f k) := by
  refine Ev.forall_finite.mpr fun i => ?_
  evt [dop_fc rf, lf rf, lf (dop_reg rf i)] with h e e'
  rw [e, e']; exact h i

/-- Symbol calculation for the frozen generator. Here and in
`exact_cell` we can use the everywhere linear Fourier coefficients
as all waves are regular. -/
lemma symbol (rf : K.RegT f) (P : ℋ Principal) (x : ℋ (X 4)) (w : ℋ Window) :
    Ev (∀ k, linearFc 4 (Dop 0 f - ice w P x f) k =
      (Complex.I * P.frozen w x (lat k)) * linearFc 4 f k) := by
  evt [dop_lf rf, Ev.forall_finite.mpr (fun i => dop_lf (dop_reg rf i))] with h h₂
  intro k
  simp only [ice, map_sub, map_add, map_neg, map_smul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, Yop, h₂, h, smul_eq_mul,
    Principal.frozen, Principal.linear, Principal.quadratic, quad, Principal.metric, Pi.mul_apply,
    Fin.sum_univ_two, X.tail_apply, cx, carrierInv]
  push_cast
  rw [mul_inv]
  field_simp
  ring

end

/-! ## Cell split by Fourier multipliers -/

/-- Exact action of a filter. -/
structure Filtered (K : Scale) (m : ℋ (Z 4 → ℂ)) (f g : ℋ Signal) : Prop where
  reg : K.RegT g
  fc_eq : Ev (∀ k, fc g k = m k * fc f k)

def Small (K : Scale) (b : ℝ) (m : ℋ (Z 4 → ℂ)) :=
  ∀ k : ℋ (Z 4), K.Bd b (m k)

variable {K : Scale} {m : ℋ (Z 4 → ℂ)}

lemma filtered (rf : K.RegT f) (h : Small K b m) :
    Filtered K m f (multiplier m f) := by
  have p : K.FPoly m := .of_modt fun k => (h k).modt
  exact ⟨rf.mult p, (rf.fc_mult p).mono fun e k => congrFun e k⟩

def Ysym (i : Fin 2) (k : Z 4) := Complex.I * lat k i.succ.succ

namespace Filtered

lemma dy (h : Filtered K m f g) (i) :
    Filtered K (Ysym i * m) f (Yop i g) := by
  refine ⟨dop_reg h.reg _, ?_⟩
  evt [h.fc_eq, dop_fc h.reg] with e d
  intro k
  simp only [Yop, d, e, Pi.mul_apply, Ysym, mul_assoc]

lemma of_spec (h : Filtered K m f g) (hb : Small K b m)
    {k : ℋ (Z 4)} (hk : K.Spec g k) : K.Spec f k := by
  intro n
  apply hk
  evrw [h.fc_eq.mono (fun e => e k)]
  dominance only [n, hb k]

lemma ne (h : Filtered K m f g) {k : ℋ (Z 4)} (hk : K.Spec g k) :
    Ev (m k ≠ 0) := by
  evt [hk.ne_zero, h.fc_eq] with hk e
  intro hm
  exact hk (by rw [e, hm, zero_mul])

lemma cost (h : Filtered s.K m f g) (hf : s.Cost a f) (hb : Small s.K b m) :
    s.Cost (a+b) g := by
  refine ⟨⟨h.reg, fun k hk => hf.band.on_spec (h.of_spec hb hk)⟩,
    hf.l2.compare_fc hf.reg h.reg ?_⟩
  intro k _ c hc
  evt [h.fc_eq, hb k c hc] with e b
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

lemma bypass_zero (h : Filtered K m f g) (he : Ev (m = 0)) : Ev (g = 0) := by
  apply h.reg.eq_of_fc Scale.RegT.zero
  evt [h.fc_eq, he] with e z
  funext k
  rw [e, z]; simp [fc]

end Filtered

section
variable {w : Window} (P : Principal) (c : Cell w)

/-- Modes routed to radiation. -/
def shell : Set (Z 4) :=
  {k | w.Born → w.Cone P (center c) (lat k) ∨ Bypass c}

open Classical in
def ray (k : Z 4) : ℂ := if k ∈ shell P c then 1 else 0

open Classical in
def inverse (k : Z 4) : ℂ :=
  if k ∈ shell P c then 0
  else (Complex.I * P.frozen w (center c) (lat k))⁻¹

lemma ray_or (k : Z 4) : ray P c k = 1 ∨ ray P c k = 0 := by
  unfold ray; split <;> simp

def size (k : Z 4) := ‖X.tail (X.tail (lat k))‖

lemma shell_miss {k : Z 4} (hp : 0 ≤ w.opening) (h : k ∉ shell P c) :
    0 ≤ w.opening * (|w.τ| + size k ^ 2 / |w.τ|) ∧
    w.opening * (|w.τ| + size k ^ 2 / |w.τ|) < |P.frozen w (center c) (lat k)| :=
  ⟨by positivity, lt_of_not_ge fun e => h fun _ => .inl e⟩

lemma inverse_exact (hp : 0 ≤ w.opening) (k : Z 4) :
    1 - ray P c k =
      (Complex.I * P.frozen w (center c) (lat k)) * inverse P c k := by
  unfold ray inverse
  split
  · simp
  next h =>
    obtain ⟨hn, hl⟩ := shell_miss P c hp h
    rw [mul_inv_cancel₀ (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (abs_pos.mp (hn.trans_lt hl)))), sub_zero]

end

section
variable (s) (P : ℋ Principal) (c : ℋ (Cell W))

include s in
lemma opening_nn : Ev (0 ≤ W.opening) := by
  unfold opening; evt [s.pos_w] with h; positivity

lemma ray_small : Small s.K 0 (ray P c) := by
  intro k; apply Scale.Bd.of_le
  evt []
  rcases ray_or P c k with h|h <;> simp [h]

lemma y_le (i) (k : Z 4) : ‖Ysym i k‖ ≤ size k := by
  unfold Ysym size
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact norm_le_pi_norm (X.tail (X.tail (lat k))) i

/-- Price of inversion off-shell. -/
lemma invoice (k : ℋ (Z 4)) :
    s.K.Bd s.coin ((|W.τ| + size k ^ 2 / |W.τ|) * ‖inverse P c k‖) := by
  have h : Ev (W.opening * (|W.τ| + size k ^ 2 / |W.τ|) * ‖inverse P c k‖ ≤ 1) := by
    evt [opening_nn s] with op
    unfold inverse
    split
    · simp
    next h =>
      obtain ⟨hn, hl⟩ := shell_miss P c op h
      rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [← div_eq_mul_inv]
      exact ((div_lt_one (hn.trans_lt hl)).mpr hl).le
  unfold coin
  dominance only [h, s.opening_mag, opening_nn s]

lemma inverse_small : Small s.K s.fee (inverse P c) := by
  intro k
  unfold fee
  dominance only [invoice s P c k, s.carrier]

lemma inverse_y (i) : Small s.K (s.fee + s.m) (Ysym i * inverse P c) := by
  intro k
  simp only [Pi.mul_apply, fee]
  dominance only [invoice s P c k, s.carrier, Ev.all (y_le i k)]

lemma inverse_yy (i j) :
    Small s.K (s.fee + 2*s.m) (Ysym i * (Ysym j * inverse P c)) := by
  intro k
  simp only [Pi.mul_apply, fee]
  dominance only [invoice s P c k, s.carrier, Ev.all (y_le i k), Ev.all (y_le j k)]

end

variable {e : ℋ Signal}

/-- Hence the elliptic response has a gain (roughly m), and one has
the corresponding bounds with up to two screen derivatives. -/
lemma elliptic {P : ℋ Principal} (hf : s.Cost a f)
    (he : Filtered s.K (inverse P c) f e) :
    s.Budget (a + s.fee) e :=
  ⟨⟨he.cost hf (inverse_small s P c), fun i =>
    ((he.dy i).cost hf (inverse_y s P c i)).pay (by price)⟩, fun i j =>
    (((he.dy j).dy i).cost hf (inverse_yy s P c i j)).pay (by price)⟩

/-- Exact split at frozen level: `f - g = (∂U - ice)e`. -/
lemma exact_cell {P : ℋ Principal} (rf : s.K.RegT f)
    (hg : Filtered s.K (ray P c) f g)
    (he : Filtered s.K (inverse P c) f e)
    (ri : s.K.RegT (ice W P (center c) e)) :
    Ev (f - g = Dop 0 e - ice W P (center c) e) := by
  have l : s.K.RegT (f-g) := rf.sub hg.reg
  have r : s.K.RegT (Dop 0 e - ice W P (center c) e) := (dop_reg he.reg 0).sub ri
  apply l.eq_of_fc r
  evt [lf l, lf r, lf rf, lf hg.reg, lf he.reg, symbol he.reg P (center c) W,
    hg.fc_eq, he.fc_eq, opening_nn s] with l r F G E sym G' E' h
  rw [← l, ← r]
  funext k
  rw [sym, map_sub, Pi.sub_apply, F, G, E, G', E', ← mul_assoc,
    ← inverse_exact _ _ h]
  ring

/-- Hence `χ*f - χ*g = (∂U - swift)(χ*e)` up to small error. -/
lemma error (v : s.Synced S) (rf : s.K.RegT f)
    (hg : Filtered s.K (ray S.H c) f g)
    (he : Filtered s.K (inverse S.H c) f e)
    (b : s.Budget (a + s.fee) e) :
    s.Cost (a - s.coin) (defect W S.H (χ c * f) (χ c * g) (χ c * e)) := by
  have fr := freeze v b c
  refine ((fr.error.sub (Twin.first_err b.val c 0)).pay (by unfold fee coin; wp s)).congr ?_
  evt [exact_cell rf hg he fr.left.reg] with eq
  unfold defect
  rw [← mul_sub _ f, eq]
  ring

/-! ## Wavefront control on one cell -/

/-- Supported near cell. This will also be used in summation. -/
def Here (c : ℋ (Cell W)) (f : ℋ Signal) :=
  Ev (∀ x, x ∉ region c → f x = 0)

lemma here_mul : Here c (χ c * f) := by
  apply Ev.all; intro _ x h
  exact mul_eq_zero_of_left (not_ne_iff.mp (fun e => h (in_region e))) _

lemma Here.mem (h : Here c f) (hx : Ev (f x ≠ 0)) : Ev (x ∈ region c) := by
  unfold Here at h
  evt [h, hx] with h n; by_contra k; exact n (h _ k)

lemma Here.dop (h : Here c f) (rf : K.RegT f) (i) : Here c (Dop i f) := by
  unfold Here at *
  evt [h, dop_eq rf i] with h e
  rw [e]
  have closed : IsClosed (region c) := isClosed_orbit ((grid W).isCompact_box _ _)
  intro y hy
  have he : f =ᶠ[nhds y] fun _ => 0 :=
    (closed.isOpen_compl.eventually_mem hy).mono (fun z hz => h z hz)
  simp [pd, he.fderiv_eq]

lemma Here.dd (h : Here c f) (rf : K.RegT f) (i j) : Here c (Dop i (Dop j f)) :=
  (h.dop rf j).dop (dop_reg rf j) i

lemma Here.defect (hf : Here c f) (hg : Here c g) (he : Here c e)
    (re : K.RegT e) (P : ℋ Principal) :
    Here c (defect W P f g e) := by
  unfold Here at hf hg ⊢
  evt [hf, hg, Ev.forall_finite.mpr (he.dop re),
    Ev.forall_finite.mpr (fun i => Ev.forall_finite.mpr (he.dd re i))]
    with hf hg d d₂
  intro x hx
  simp [Scene.defect, swift, seat, blow_apply, hess, Yop, hf x hx, hg x hx,
    fun i => d i x hx, fun i j => d₂ i j x hx]

/-- Localization before and after filtering is enough for position control. -/
lemma spot (l : s.Lens) (rf : s.K.RegT f) (hf : Here c f)
    (h : s.Loc4 l.pos f)
    (hg : Filtered s.K m f g) (hm : Small s.K b m) :
    s.Loc4 l.pos (χ c * g) := by
  intro x hx
  have xin : Ev (x ∈ region c) := (here_mul (f := g)).mem (by dominance only [hx])
  by_contra nh
  have v : s.K.VanishT f := by
    intro y
    by_contra hy
    exact nh (position l xin (hf.mem (by dominance only [hy])) (h y hy))
  have w : s.K.VanishT g :=
    hg.reg.vanish_iff.mpr fun k hk => rf.vanish_iff.mp v k (hg.of_spec hm hk)
  apply hx
  change s.K.Negl (χ c x * g x)
  dominance only [(curtain s c).sup x, w x]

/-- The spacetime frequency part of a lens law. -/
def ConeLaw (l : s.Lens) (α : Prop) (g : ℋ Signal) :=
  ∀ k : ℋ (Z 4), s.K.Spec g k → l.Focus α (lat k)

lemma outer (rg : s.K.RegT g) (h : ConeLaw l α g) : ConeLaw l α (χ c * g) := by
  intro k hk
  obtain ⟨j, hj, h₀⟩ := hk.of_mul (curtain s c).reg rg
  have ht := ((curtain s c).tiny j hj).mono (b := s.m-s.δ) (by wp s)
  simpa only [lat_join] using (h _ h₀).tiny ht

lemma Here.slice {u : ℋ ℝ} {k : ℋ (Z 3)}
    (h : Here c f) (hk : K.Spec (atU u f) k) :
    ∃ y : ℋ (X 3), Ev (X.cons u y ∈ region c) := by
  have : Ev (∃ y, f (X.cons u y) ≠ 0) := by
    evt [hk.ne_zero] with hn
    by_contra! h
    exact hn (by simp [show atU u f = 0 from funext h, fc])
  obtain ⟨y, hy⟩ := Ev.exists_iff.mp this
  exact ⟨y, h.mem hy⟩

/-- If this cell touches the shore (buffers with margin), the wave already
has the improved angular bound everywhere. Indeed for a spatial frequency to
arise globally it must appear on some slice touching the cell; this slice must
(up to periods) also be on the shore, since the margin absorbs motions as
small as a cell. -/
lemma on_shore (hf : Law l.broad f) (hf_c : Here c f)
    (hx : Ev (x ∈ region c)) (hs : s.Shore True (x 0)) :
    ConeLaw l True f := by
  intro k hk
  have base : l.Focus _ (lat k) := hf.cone k hk
  refine ⟨base.aim, base.tuned, fun _ => ?_⟩
  obtain ⟨u, hu⟩ := hk.exists_atU hf.reg
  obtain ⟨y, hy⟩ := hf_c.slice hu
  obtain ⟨j, hd⟩ := close_by s hy hx
  have hj := hs.near ((hd.coord 0).mono (by wp s))
  exact hf.slim (u + step j 0) hj _ (hu.congr
    (hf.reg.per.mono fun h => same_slice h _) (Ev.all rfl))

/-- Filtering to radiation guarantees the angular bound. Thick:
automatic. Born: either bypass (so cell on shore) or near frozen cone
(then angular bound via detuning). -/
lemma ray_angle (hf : Law l.broad f) (hf_c : Here c f)
    (v : s.Synced S)
    (hg : Filtered s.K (ray S.H c) f g) :
    ConeLaw l True g := by
  intro k hk
  have h₀ := hg.of_spec (ray_small s S.H c) hk
  by_cases ht : ¬ Ev W.Born
  · exact (hf.thick (Ev.not_iff.mpr ht)).cone k h₀
  have hb := not_not.mp ht
  by_cases h : Ev (Bypass c)
  · unfold Bypass at h
    obtain ⟨x, hx⟩ := Ev.exists_iff.mp h
    rw [Ev.and_iff] at hx
    exact on_shore hf hf_c hx.1 (.of_buffer hx.2) k h₀
  have cone : Ev (W.Cone S.H (center c) (lat k)) := by
    evt [hb, Ev.not_iff.mpr h, hg.ne hk] with hb h ne
    by_contra off
    exact ne (by simp [ray, shell, hb, off, h])
  exact Lens.Focus.on_cone (hf.cone k h₀) v hb (hf.band.on_spec h₀) cone

/-- The outer window restores localization after any such filter;
this is also true of the extra slice law, by the shore lemma. -/
lemma Filtered.law (h : Filtered s.K m f g) (hf : Law l.broad f)
    (hf_c : Here c f) (hm : Small s.K b m)
    (hb : s.strip.Band (χ c * g)) :
    Law l.broad (χ c * g) := by
  have loc := spot l hf.reg hf_c hf.loc h hm
  have up (β) (cone : ConeLaw l β f) : ConeLaw l β (χ c * g) :=
    outer h.reg fun _ hk => cone _ (h.of_spec hm hk)
  refine ⟨hb, loc, up _ hf.cone, fun u hu k hk => ?_⟩
  obtain ⟨y, hy⟩ := here_mul.slice hk
  exact (law_rad hb loc (up True (on_shore hf hf_c hy hu))).slim u hu k hk

/-- The bypass mechanism enforces zero elliptic response on buffers. -/
lemma e_flush {P : ℋ Principal} (he : Filtered K (inverse P c) f e)
    (u : ℋ ℝ) (hu : Ev (u ∈ W.buffers)) :
    Ev (atU u (χ c * e) = 0) := by
  by_cases h : Ev (Bypass c)
  · have z : Ev (inverse P c = 0) := by
      evt [h] with h
      funext k; simp [inverse, shell, h]
    evt [he.bypass_zero z] with z
    rw [z, mul_zero]; rfl
  evt [Ev.not_iff.mpr h, hu] with h hu
  funext y
  have z : χ c (X.cons u y) = 0 := by
    by_contra k; exact h ⟨_, in_region k, hu⟩
  exact mul_eq_zero_of_left z _

/-- All requirements of a split are met, at cell level. Use with f
the localized input (so `χ c * f` has **two** localization factors). -/
lemma per_cell (hf : Law l.broad f) (hf_c : Here c f) (hf₂ : s.K.L2T a f)
    (v : s.Synced S)
    (hg : Filtered s.K (ray S.H c) f g)
    (he : Filtered s.K (inverse S.H c) f e) :
    Split S l a (χ c * f) (χ c * g) (χ c * e) := by
  have sm := ray_small s S.H c
  have sm' := inverse_small s S.H c
  have cf : s.Cost a f := ⟨hf.band, hf₂⟩
  have b := elliptic cf he
  have ec := error v hf.reg hg he b
  have gc := window ((hg.cost cf sm).pay (b := a) (by price)) c
  have ee := Twin.budget b c
  exact ⟨law_rad gc.band (spot l hf.reg hf_c hf.loc hg sm)
      (outer hg.reg (ray_angle hf hf_c v hg)),
    he.law hf hf_c sm' ee.val.band,
    gc, ee, e_flush he, ec⟩

/-! ## Summing localized estimates -/

section
open MeasureTheory
variable {w : Window}

lemma local_mass {f : Signal} (h : Continuous f) (w : Window) :
    ∑ c : Cell w, n2t (χ c * f) ^ 2 = n2t f ^ 2 := by
  have hc (c : Cell w) : Continuous (χ c * f) :=
    (Complex.continuous_ofReal.comp ((grid w).win_smooth c).continuous).mul h
  simp only [n2t, norm2_sq]
  rw [← integral_finsetSum]
  swap; exact fun c _ => integrable_μ ((hc c).norm.pow 2)
  apply integral_congr_ae
  filter_upwards with x
  simp only [χ, cx, Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, ← Finset.sum_mul, Grid.sum_win_sq, one_mul]

/-- Finite overlap. -/
lemma overlap (x : X 4) (t : Finset (Cell w)) (h : ∀ c ∈ t, x ∈ region c) :
    (t.card : ℝ) ≤ 81 := by
  have hh (c) (hc : c ∈ t) : center c ∈ orbit ((grid w).box x 1) := by
    obtain ⟨k, hk⟩ := h c hc
    refine ⟨-k, fun i => ?_⟩
    have := hk i
    rw [step_neg]
    simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
    price
  have := (grid w).card_center_box x zero_le_one t hh
  norm_num at this; exact_mod_cast this

/-- Recombination bound (for cell-supported waves). -/
lemma mass_sum {f : Cell w → Signal} (hc : ∀ c, Continuous (f c))
    (hl : ∀ c x, x ∉ region c → f c x = 0) :
    n2t (∑ c, f c) ^ 2 ≤ 81 * ∑ c, n2t (f c) ^ 2 := by
  classical
  simp only [n2t, norm2_sq]
  rw [← integral_finsetSum, ← integral_const_mul]
  swap; exact fun c _ => integrable_μ ((hc c).norm.pow 2)
  have u : Continuous (∑ c, f c) := by
    simpa only [← Finset.sum_apply] using continuous_finsetSum Finset.univ (fun c _ => hc c)
  apply integral_mono (integrable_μ (u.norm.pow 2)) (integrable_μ
    (continuous_const.mul (continuous_finsetSum _ (fun c _ => (hc c).norm.pow 2))))
  intro x
  simp only [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply]
  let t := Finset.univ.filter (fun c : Cell w => x ∈ region c)
  have z (c) (h : c ∉ t) : f c x = 0 := hl c x (by simpa [t] using h)
  rw [← Finset.sum_subset (Finset.subset_univ t) (fun c _ => z c),
      ← Finset.sum_subset (Finset.subset_univ t) (f := fun c => ‖f c x‖^2)
        (fun c _ h => by simp [z c h])]
  calc
    _ ≤ (∑ c ∈ t, ‖f c x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t.card : ℝ) * ∑ c ∈ t, ‖f c x‖^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => 1) (fun c => ‖f c x‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right (overlap x t fun _ h => (Finset.mem_filter.mp h).2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end

lemma relative {x y : ℋ ℝ} (hx : K.Modt x)
    (h : ∀ a, K.Bd a x → K.Bd (a+b) y) {r : ℝ} (hr : b < r) (lo : ℝ) :
    Ev (y^2 ≤ K.val^(2*r) * (x^2 + K.val^lo)) := by
  by_cases n : K.Negl x
  · dominance only [h (lo/2) (n _), hr]
  obtain ⟨t, ht⟩ := hx.mag n
  dominance only [ht, h t ht.1, hr]

variable {F G E : ℋ (Cell W → Signal)}

/-- Combine localized cost estimates, relative to the L² cost of the
localized original. For input cost a and target b, charge an overhead b-a
per cell. Convert to an actual relative inequality to be summed, paying
an arbitrarily small extra exponent (r instead of b-a) plus arbitrarily
small floor (needed because cost estimates don't see negligible values;
manageable thanks to the polynomial number of cells). -/
lemma combine (hf : s.Cost a f)
    (localize : ∀ c : ℋ (Cell W), Here c (F c))
    (charge : ∀ (c : ℋ (Cell W)) (t : ℝ), s.K.L2T t (χ c * f) →
      s.Cost (t+(b-a)) (F c)) :
    s.Cost b (∑ c, F c) := by
  have band (c : ℋ (Cell W)) := (charge c a (window hf c).l2).band
  refine ⟨(Law.many (cell_card s) (fun c => blank_law (band c))).band, ?_⟩
  intro z hz
  obtain ⟨r, hr, hz'⟩ := exists_between (show b-a < z-a by price)
  suffices s.K.L2T (a+r) (∑ c, F c) from this z (by price)
  obtain ⟨p, hp⟩ := cell_card s
  apply Scale.l2_le_sq (r := 81 * (s.K.val^(2*r) *
    (n2t f ^ 2 + Fintype.card (Cell W) * s.K.val ^ (2*a-p))))
  · dominance +defeq only [hp, hf.l2.bd]
  have cont : Ev (∀ c, Continuous (F c)) :=
    Ev.forall_dep.mpr fun c => (band c).reg.continuous_cplx
  have here : Ev (∀ c x, x ∉ region c → F c x = 0) := Ev.forall_dep.mpr localize
  have rel : Ev (∀ c, n2t (F c)^2 ≤ s.K.val^(2*r) *
      (n2t (χ c * f)^2 + s.K.val^(2*a-p))) :=
    Ev.forall_dep.mpr fun c => relative (window hf c).l2.bd.modt
      (fun _ p => (charge c _ p).l2) hr _
  evt [cont, here, hf.reg.continuous_cplx, rel] with cont here hf rel
  have q := Finset.sum_le_sum (s := Finset.univ) (fun c _ => rel c)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, local_mass hf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at q
  exact (mass_sum cont here).trans (mul_le_mul_of_nonneg_left q (by norm_num))

lemma restore {w : Window} (f : Signal) : ∑ c : Cell w, χ c * (χ c * f) = f := by
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, χ, cx, ← mul_assoc, ← sq,
    ← Complex.ofReal_pow,
    ← Finset.sum_mul, ← Complex.ofReal_sum, Grid.sum_win_sq, Complex.ofReal_one, one_mul]

lemma recombine {w : Window} (P : Principal) (f : Signal) (G E : Cell w → Signal) :
    ∑ c, defect w P (χ c * (χ c * f)) (G c) (E c) =
      defect w P f (∑ c, G c) (∑ c, E c) := by
  have h : swift w P (∑ c, E c) = ∑ c, swift w P (E c) :=
    map_sum (swift_lin w P).lm _ _
  simp only [defect, Finset.sum_sub_distrib, restore, map_sum, h]

/-- Hence, splits on cells can be added up: all costs combine
this way as differentiation preserves support in regions. -/
lemma assemble (hf : s.Cost a f)
    (g_here : ∀ c : ℋ (Cell W), Here c (G c))
    (e_here : ∀ c : ℋ (Cell W), Here c (E c))
    (split : ∀ (c : ℋ (Cell W)) (t : ℝ), s.K.L2T t (χ c * f) →
      Split S l t (χ c * (χ c * f)) (G c) (E c)) :
    Split S l a f (∑ c, G c) (∑ c, E c) := by
  have sp (c : ℋ (Cell W)) := split c a (window hf c).l2
  have r (c : ℋ (Cell W)) := (sp c).wave.reg
  refine ⟨Law.many (cell_card s) (fun c => (sp c).rad),
    Law.many (cell_card s) (fun c => (sp c).wave),
    combine hf g_here (fun c t p => (split c t p).cost.pay (by price)),
    ⟨⟨combine hf e_here (fun c t p => (split c t p).budget.val.pay (by price)), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i
    simp only [map_sum]
    exact combine hf (fun c => (e_here c).dop (r c) _)
      fun c t p => ((split c t p).budget.y i).pay (by price)
  · intro i j
    simp only [map_sum]
    exact combine hf (fun c => (e_here c).dd (r c) _ _)
      fun c t p => ((split c t p).budget.yy i j).pay (by price)
  · intro u hu
    have z : Ev (∀ c, atU u (E c) = 0) :=
      Ev.forall_dep.mpr (fun c => (sp c).buffer u hu)
    evt [z] with z
    funext y
    change (∑ c, E c) (X.cons u y) = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun c _ => congrFun (z c) y
  · refine Cost.congr ?_ (Ev.all (recombine S.H f G E))
    exact combine hf (fun c => Here.defect here_mul (g_here c) (e_here c) (r c) _)
      fun c t p => (split c t p).error.pay (by price)

/-! ## Splitter -/

def sandwich {w : Window} (q : Cell w → Z 4 → ℂ) : Signal →ₗ[ℂ] Signal :=
  Lin.lm (f := fun f => ∑ c, χ c * multiplier (q c) (χ c * f))
    (.sum_fn _ fun _ => (Lin.mul_const_left _).comp
      ((lm_lin _).comp (Lin.mul_const_left _)))

lemma sandwich_apply {w : Window} (q : Cell w → Z 4 → ℂ) (f : Signal) :
    sandwich q f = ∑ c, χ c * multiplier (q c) (χ c * f) :=
  rfl

/-- Linear source splitter by Fourier packets. -/
public def splitter (w : Window) (P : Principal) : Splitter :=
  (sandwich (w := w) (ray P), sandwich (w := w) (inverse P))

public theorem splits (v : s.Synced S) :
    s.Splits S (splitter W S.H) := by
  intro l a f law hf
  simp only [splitter, sandwich_apply]
  refine assemble hf (fun c => here_mul) (fun c => here_mul) ?_
  intro c t p
  have law' := ((curtain s c).pass l _).mul law
  exact per_cell law' here_mul p v
    (filtered law'.reg (ray_small s S.H c))
    (filtered law'.reg (inverse_small s S.H c))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene.Packet
