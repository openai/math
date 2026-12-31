module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.PlateauScreen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

/-!
# Evaluated states near a focus

The `Stamp` and `Glint` estimates use time and spatially-rescaled jets.
`Stamp` records regularity with basic weights; `Glint` is for nonlinear
backgrounds only and records more precise estimates and the leading wave.
`Nick` is an order of smallness predicate (e.g. on differences).
Use together with `Focus` from `Core` on residual values.
All are countably internal.

`SnapshotAPI` relates these to slice observations (actual physical fields,
also after a constant phase shift).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

namespace Branching.Stab.Laser.Polar.Reef
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def halfEven (f : WaveFn) : WaveFn :=
  fun z ↦ (2:ℝ)⁻¹ • (f z + f (z.1,z.2 + Real.pi))

def halfOdd (f : WaveFn) : WaveFn :=
  fun z ↦ (2:ℝ)⁻¹ • (f z - f (z.1,z.2 + Real.pi))

namespace Pier

variable (p : Pier)

/-- Smooth jets in time and rescaled spatial variables, with size bound. -/
abbrev Con (z : Hy (V 4)) (s : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  SmoothJetAt p.cost s (fun y ↦ f (sh (rho p.a z) y)) (base p.a z)

/-- Similar, also allowing differentiation in the oscillation angle. -/
abbrev Angle (z : Hy (V 4)) (θ s : Hy ℝ) (f : Hy (V 4 × ℝ → E)) : Prop :=
  SmoothJetAt p.cost s (fun y ↦ f (sh (rho p.a z) y.1, y.2)) (base p.a z, θ)

/-- Basic snapshot bounds. -/
structure Stamp (d : ℝ) (j : ℕ) (u : Hy State) : Prop where
  mean (z : Hy (V 4)) : Ev (diamond d z) → p.Con z (p.a^2) u.1
  phase (h : Half) (z : Hy (V 4)) : Ev (diamond d z) →
    p.Con z (p.a^j * rho p.a z) (u.2.1 h)
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) →
    p.Angle z θ (p.a / rho p.a z) u.2.2
  circle : Ev (∀ z, diamond d z →
    Function.Periodic (fun θ ↦ u.2.2 (z,θ)) (2 * Real.pi) ∧
    circleMean (fun θ ↦ u.2.2 (z,θ)) = 0)
  clear (z : Hy (V 4)) : Ev (diamond d z) → Away z →
    SmoothJetAt p.cost (p.a^2) u.1 z
  hush (z : Hy (V 4)) : Ev (diamond d z) → Away z → p.Cold z →
    Ev (∀ᶠ y in 𝓝 z, ∀ θ, u.2.2 (y,θ) = 0)

/-- Refined snapshot estimates for nonlinear backgrounds.
`w` is the expected leading wave in the chart (e.g. the sum of two
beams at punctured chart points). -/
structure Glint (d : ℝ) (w : Hy WaveFn) (u : Hy State) : Prop where
  odd (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) → Ev (frac p.a z ≤ 1/2) →
    p.Angle z θ (p.a / rho p.a z * (frac p.a z + p.a^2))
      (halfOdd u.2.2 - p.a • w)
  even (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) →
    p.Angle z θ (p.a^2 / rho p.a z * (frac p.a z + p.a^2)) (halfEven u.2.2)
  rapid (n : ℕ) (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) → p.Cold z →
    p.Angle z θ (p.a / rho p.a z * frac p.a z ^ n) u.2.2
  rapid_even (n : ℕ) (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) → p.Cold z →
    p.Angle z θ (p.a^2 / rho p.a z * frac p.a z ^ n) (halfEven u.2.2)

/-- Small amplitude. -/
structure Nick (d : ℝ) (n : ℕ) (u : Hy State) : Prop where
  mean (z : Hy (V 4)) : Ev (diamond d z) → ‖u.1 z‖ ≲[p.cost] p.a^n
  phase (h : Half) (z : Hy (V 4)) : Ev (diamond d z) →
    u.2.1 h z ≲[p.cost] p.a^n * rho p.a z
  wave (z : Hy (V 4)) (θ : Hy ℝ) : Ev (diamond d z) →
    ‖u.2.2 (z,θ)‖ ≲[p.cost] p.a^n / rho p.a z

end Pier

namespace Cove

variable (c : Cove)

/-- Observation with shift in all phases. -/
def cam (b : ℝ) (u : State) (θ : ℝ) : MeanFn :=
  fun x ↦ c.media u x + b^4 • c.wave u (x, c.phase b u x / b^4 + θ)

/-- Its variation. -/
def camD (b : ℝ) (u v : State) (θ : ℝ) : MeanFn :=
  fun x ↦ deriv (fun t : ℝ ↦ c.cam b (u + t • v) θ x) 0

lemma cam_zero (b u) : c.cam b u 0 = c.phys b u := by
  funext x; simp [cam,phys]

lemma camD_zero (b u v) : c.camD b u v 0 = c.vary b u v := by
  funext x; simp [camD,vary,cam_zero]

lemma cam_shift (b u θ x) :
    c.cam b u (θ - c.phase b u x / b^4) x =
      c.media u x + b^4 • c.wave u (x,θ) := by
  simp [cam]

def equation (u : MeanFn) : MeanFn :=
  fun x ↦ Reduced.form.resid (c.param x, j2 u x)

def dEquation (u v : MeanFn) : MeanFn :=
  fun x ↦ (Reduced.form.lin (c.param x, j2 u x)).resid (j2 v x)

variable {c} {u v : State} {b θ : ℝ} {x : V 4}

lemma camD_apply (hb : b ≠ 0)
    (hu : DifferentiableAt ℝ (fun t ↦ c.wave u (x,t)) (c.phase b u x / b^4 + θ))
    (hv : DifferentiableAt ℝ (fun t ↦ c.wave v (x,t)) (c.phase b u x / b^4 + θ)) :
    c.camD b u v θ x =
      c.slow v x +
      c.bend b v x • deriv (fun t ↦ c.wave u (x,t)) (c.phase b u x / b^4 + θ) +
      b^4 • c.wave v (x,c.phase b u x / b^4 + θ) := by
  have m : HasDerivAt (fun t : ℝ ↦ c.media (u + t • v) x) (c.slow v x) 0 := by
    simp [media_eq]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (c.slow v x)).const_add
      (c.slow u x)).const_add (c.base x)
  let φ := fun t : ℝ ↦ c.phase b (u + t • v) x / b^4 + θ
  have n : HasDerivAt φ (c.bend b v x / b^4) 0 := by
    apply HasDerivAt.add_const
    apply HasDerivAt.div_const
    conv => arg 1; ext; rw [split_phase]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (c.bend b v x)).const_add
      (c.bend b u x)).const_add (c.phase b 0 x)
  have e : φ 0 = c.phase b u x / b^4 + θ := by simp [φ]
  have h := m.add (((hu.hasDerivAt.scomp_of_eq 0 n e.symm).add
    ((hasDerivAt_id' (0:ℝ)).smul (hv.hasDerivAt.scomp_of_eq 0 n e.symm))).const_smul (b^4))
  conv at h =>
    arg 2
    rw [zero_smul, zero_add, one_smul, Function.comp_apply, e,
      smul_add, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ hb), ← add_assoc]
  exact h.deriv

end Cove

namespace Pier

structure Lag (p : Pier) (d : ℝ) (j : ℕ) (u : Hy State) : Prop where
  offset (h : Half) (z : Hy (V 4)) : Ev (diamond d z) →
    p.Con z (rho p.a z) (p.c.offset p.a u h ∘ p.c.chart)
  phase (z : Hy (V 4)) : Ev (diamond d z) →
    p.Con z (rho p.a z) (fun y ↦ p.c.phase p.a u (p.c.chart y) - y 0)
  bend (z : Hy (V 4)) : Ev (diamond d z) →
    p.Con z (p.a^j * rho p.a z) (p.c.bend p.a u ∘ p.c.chart)

end Pier

/-- Outgoing interface: all-orders accuracy transfers to observed fields. -/
class SnapshotAPI : Prop where
  lag {p : Pier} {d : ℝ} {j : ℕ} {u : Hy State} :
    p.Hall d → p.Stamp d j u → p.Lag d j u
  cam {p : Pier} {d : ℝ} {u : Hy State} :
    p.Hall d → p.Stamp d 2 u → (∀ n, p.Focus d n (p.c.error p.a u)) →
    ∀ (θ : Hy ℝ) (x : Hy (V 4)), Ev (x ∈ p.c.diamond d) →
    ‖p.c.equation (p.c.cam p.a u θ) x‖ ≺[p.ω.poly] 1
  camD {p : Pier} {d : ℝ} {u v : Hy State} {f : Hy MeanFn} :
    p.Hall d → p.Stamp d 2 u → p.Stamp d 0 v →
    (∀ n, p.Focus d n (p.c.error p.a u)) →
    (∀ n, p.Focus d n (p.c.dError f p.a u v)) →
    ∀ (θ : Hy ℝ) (x : Hy (V 4)), Ev (x ∈ p.c.diamond d) →
    ‖p.c.dEquation (p.c.cam p.a u θ) (p.c.camD p.a u v θ) x - p.a^4 • f x‖ ≺[p.ω.poly] 1

namespace Pier

section
variable {p : Pier} {d e : ℝ} {n m : ℕ} {u v : Hy State}

private lemma narrow {z : Hy (V 4)} (le : e ≤ d) (hz : Ev (diamond e z)) :
    Ev (diamond d z) := hz.mono fun hz ↦ hz.mono le

lemma Stamp.mono (h : p.Stamp d n u) (le : e ≤ d) : p.Stamp e n u where
  mean z hz := h.mean z (narrow le hz)
  phase i z hz := h.phase i z (narrow le hz)
  wave z θ hz := h.wave z θ (narrow le hz)
  circle := h.circle.mono fun a z hz ↦ a z (hz.mono le)
  clear z hz := h.clear z (narrow le hz)
  hush z hz := h.hush z (narrow le hz)

lemma Glint.mono {w : Hy WaveFn} (h : p.Glint d w u) (le : e ≤ d) : p.Glint e w u where
  odd z θ hz := h.odd z θ (narrow le hz)
  even z θ hz := h.even z θ (narrow le hz)
  rapid i z θ hz := h.rapid i z θ (narrow le hz)
  rapid_even i z θ hz := h.rapid_even i z θ (narrow le hz)

lemma Focus.mono {r : Hy Res} (h : p.Focus d n r) (le : e ≤ d) : p.Focus e n r where
  eik i z hz := h.eik i z (narrow le hz)
  wave z θ hz := h.wave z θ (narrow le hz)

private lemma pdown (p : Pier) (le : m ≤ n) : p.a^n ≲[p.cost] p.a^m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [pow_add]
  simpa using (Budget.Bound.rfl (x:=p.a^m)).mul (p.ω.a_sub.bound.pow k)

lemma Focus.down {r : Hy Res} (h : p.Focus d n r) (le : m ≤ n) : p.Focus d m r where
  eik i z hz hz' := (h.eik i z hz hz').trans (pdown p le)
  wave z θ hz := (h.wave z θ hz).trans (pdown p le)

namespace Nick

lemma mono (h : p.Nick d n u) (le : e ≤ d) : p.Nick e n u where
  mean z hz := h.mean z (narrow le hz)
  phase i z hz := h.phase i z (narrow le hz)
  wave z θ hz := h.wave z θ (narrow le hz)

lemma down (h : p.Nick d n u) (le : m ≤ n) : p.Nick d m u where
  mean z hz := (h.mean z hz).trans (pdown p le)
  phase i z hz := (h.phase i z hz).trans ((pdown p le).mul .rfl)
  wave z θ hz := (h.wave z θ hz).trans (by ugrow [pdown p le])

lemma zero : p.Nick d n 0 where
  mean _ _ := by simp; exact .zero
  phase _ _ _ := .zero
  wave _ _ _ := by simp; exact .zero

omit [NormedSpace ℝ E] in
private lemma plus {x y : Hy E} {b : Hy ℝ}
    (hx : ‖x‖ ≲[p.cost] b) (hy : ‖y‖ ≲[p.cost] b) :
    ‖x+y‖ ≲[p.cost] b :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hx.add hy)

lemma add (h : p.Nick d n u) (g : p.Nick d n v) : p.Nick d n (u+v) where
  mean z hz := plus (h.mean z hz) (g.mean z hz)
  phase i z hz := (h.phase i z hz).add (g.phase i z hz)
  wave z θ hz := plus (h.wave z θ hz) (g.wave z θ hz)

lemma by_rate {b : Hy ℝ} (h : p.Nick d n u) (hb : b * p.a^n ≲[p.cost] p.a^m) :
    p.Nick d m (b • u) where
  mean z hz := by
    simp only [Prod.smul_fst, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow [h.mean z hz,hb]
  phase i z hz := by
    change b * u.2.1 i z ≲[p.cost] _
    ugrow [h.phase i z hz,hb]
  wave z θ hz := by
    simp only [Prod.smul_snd, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    ugrow [h.wave z θ hz,hb]

lemma smul {b : Hy ℝ} (h : p.Nick d n u) (hb : b ≲[p.cost] 1) :
    p.Nick d n (b • u) := h.by_rate (by ugrow [hb])

lemma neg (h : p.Nick d n u) : p.Nick d n (-u) := by
  simpa using h.smul (b:=-1) (.neg .rfl)

lemma sub (h : p.Nick d n u) (g : p.Nick d n v) : p.Nick d n (u-v) :=
  h.add g.neg

lemma sum {ι : Type} {s : Finset ι} {f : Hy (ι → State)}
    (h : ∀ i ∈ s, p.Nick d n (f i)) : p.Nick d n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (p:=p) (d:=d) (n:=n)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun _ hi ↦ h _ (by simp [hi])))

end Nick
end

section
variable {p : Pier} {z : Hy (V 4)} {s θ : Hy ℝ}

lemma Con.bound {f : Hy (V 4 → E)} (h : p.Con z s f) :
    ‖f z‖ ≲[p.cost] s :=
  .trans (.of_abs_le (p.ω.a_pos.mono fun ha ↦ by rw [sh_base ha.ne'])) h.val

lemma Angle.bound {f : Hy (V 4 × ℝ → E)} (h : p.Angle z θ s f) :
    ‖f (z,θ)‖ ≲[p.cost] s :=
  .trans (.of_abs_le (p.ω.a_pos.mono fun ha ↦ by rw [sh_base ha.ne'])) h.val

lemma Stamp.nick {n : ℕ} {d : ℝ} {u : Hy State} (h : p.Stamp d n u) : p.Nick d 0 u where
  mean z hz := (h.mean z hz).bound.trans (pdown p (by decide))
  phase i z hz := by
    have k := (h.phase i z hz).bound
    simp only [Real.norm_eq_abs] at k
    ugrow [k,pdown p (Nat.zero_le n)]
  wave z θ hz := (h.wave z θ hz).bound.trans (by ugrow [p.ω.a_sub])

end

/-! ### Countably internal tests -/

namespace Pl

variable {X : Type}

theorem tiny (f g : Hy (X → ℝ)) :
    Plateau (fun x : Hy X ↦ f x ≺ g x) := by
  refine ⟨fun n x ↦ ¬ |g x| ≤ (n+1:ℝ)*|f x|, fun x ↦ ?_⟩
  simp only [ev_not]
  refine ⟨fun h n hn ↦ h ⟨_, by positivity, hn⟩, ?_⟩
  rintro h ⟨c,_,hc⟩
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact h n (hc.mono fun e ↦ e.trans
    (mul_le_mul_of_nonneg_right (hn.le.trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)))

theorem nev (f : Hy (X → Prop)) :
    Plateau (fun x : Hy X ↦ ¬ Ev (f x)) :=
  (Plateau.ev (fun x ↦ ¬ f x)).congr fun _ ↦ ev_not

theorem naway (f : Hy (X → V 4)) :
    Plateau (fun x : Hy X ↦ ¬ Away (f x)) := by
  refine (tiny (fun x ↦ ‖f x‖) (fun _ ↦ 1)).congr fun x ↦ ?_
  rw [Away, not_not]
  rw [near_nhds_iff]
  simp only [dist_zero_right]

variable (W : Scale) (L : ℝ)

theorem ncold (c : Hy (X → Cove)) (a : Hy (X → ℝ)) (z : Hy (X → V 4)) :
    Plateau (fun x : Hy X ↦ ¬ Pier.Cold ⟨c x, L, a x, W⟩ (z x)) := by
  have h (i : Half) :
      Plateau (fun x : Hy X ↦ Pier.Active ⟨c x, L, a x, W⟩ i (z x)) :=
    (tiny (fun x ↦ ((c x).origin i (z x)).1) (fun _ ↦ 1)).and
      (tiny (fun x ↦ rad (((c x).origin i (z x)).2 - skyDir 0)) a)
  refine ((Plateau.ev (fun x ↦ 0 < rz (z x))).and ((h .out).or (h .back))).congr fun x ↦ ?_
  simp only [Cold, not_forall, not_not]
  constructor
  · rintro ⟨hh,h|h⟩ <;> exact ⟨hh,_,h⟩
  · rintro ⟨hh,_|_,h⟩
    exact ⟨hh,Or.inl h⟩
    exact ⟨hh,Or.inr h⟩

lemma bound (f g : Hy (X → ℝ)) :
    Plateau (fun x : Hy X ↦ f x ≲[W.sub] g x) :=
  (Exterior.wide_sub W).pair f g

lemma jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Hy (X → ℝ)) (f : Hy (X → E → F)) (z : Hy (X → E)) :
    Plateau (fun x : Hy X ↦ SmoothJetAt W.sub (s x) (f x) (z x)) :=
  (((Exterior.wide_sub W).jet s f z).and
    (Plateau.ev (fun x ↦ ContDiffAt ℝ ∞ (f x) (z x)))).congr fun _ ↦
      ⟨fun h ↦ ⟨h.1,fun _ ↦ h.2⟩, fun h ↦ ⟨h.jet,h.sm⟩⟩

/-!
Automation helpers for plateau proofs.
Here `In` is internal dependence; goals of this type close by reflexivity
when arguments use internal expressions.
-/

variable {Y : Type}

def diag (f : Hy X → Hy Y) : Hy (X → Y) := fun x ↦ f x
def In (f : Hy X → Hy Y) : Prop := @f = fun x : Hy X ↦ (diag f x : Hy Y)

lemma ev' (f : Hy X → Hy Prop) (hf : In f) :
    Plateau (fun x : Hy X ↦ Ev (@f @x)) := by
  rw [show @f = _ from hf]; exact Plateau.ev (diag f)

lemma nev' (f : Hy X → Hy Prop) (hf : In f) :
    Plateau (fun x : Hy X ↦ ¬Ev (@f @x)) := by
  rw [show @f = _ from hf]; exact nev (diag f)

lemma naway' (f : Hy X → Hy (V 4)) (hf : In f) :
    Plateau (fun x : Hy X ↦ ¬Away (@f @x)) := by
  rw [show @f = _ from hf]; exact naway (diag f)

lemma ncold' (c : Hy X → Hy Cove) (a : Hy X → Hy ℝ) (z : Hy X → Hy (V 4))
    (hc : In c) (ha : In a) (hz : In z) :
    Plateau (fun x : Hy X ↦ ¬Cold ⟨@c @x, L, @a @x, W⟩ (@z @x)) := by
  unfold In at *
  rw [hc,ha,hz]
  exact ncold W L (diag c) (diag a) (diag z)

lemma bound' (f g : Hy X → Hy ℝ) (hf : In f) (hg : In g) :
    Plateau (fun x : Hy X ↦ (@f @x) ≲[W.sub] (@g @x)) := by
  unfold In at *
  rw [hf,hg]
  exact bound W (diag f) (diag g)

lemma jet' {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Hy X → Hy ℝ) (f : Hy X → Hy (E → F)) (z : Hy X → Hy E)
    (hs : In s) (hf : In f) (hz : In z) :
    Plateau (fun x : Hy X ↦ SmoothJetAt W.sub (@s @x) (@f @x) (@z @x)) := by
  unfold In at *
  rw [hs,hf,hz]
  exact jet W (diag s) (diag f) (diag z)

end Pl

attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.stamp_iff] Stamp
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.glint_iff] Glint
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.nick_iff] Nick
attribute [mk_iff _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.focus_iff] Focus

variable {X : Type} (W : Scale) (L d : ℝ) (n : ℕ)
  (c : Hy (X → Cove)) (a : Hy (X → ℝ))

local macro "snap_plateau" : tactic =>
  `(tactic| repeat' first
    | with_reducible apply Plateau.and
    | with_reducible apply Plateau.all
    | apply Pl.ev'; rfl
    | with_reducible apply Plateau.imp
      · first | apply Pl.nev'; rfl | apply Pl.naway'; rfl | apply Pl.ncold' <;> rfl
    | with_reducible apply Plateau.countable; intro i
    | apply Pl.jet' <;> rfl
    | apply Pl.bound' <;> rfl)

theorem Stamp.plateau (u : Hy (X → State)) :
    Plateau (fun x : Hy X ↦ Stamp ⟨c x, L, a x, W⟩ d n (u x)) := by
  simp only [stamp_iff]
  snap_plateau

theorem Glint.plateau (w : Hy (X → WaveFn)) (u : Hy (X → State)) :
    Plateau (fun x : Hy X ↦ Glint ⟨c x, L, a x, W⟩ d (w x) (u x)) := by
  simp only [glint_iff]
  snap_plateau

theorem Nick.plateau (u : Hy (X → State)) :
    Plateau (fun x : Hy X ↦ Nick ⟨c x, L, a x, W⟩ d n (u x)) := by
  simp only [nick_iff]
  snap_plateau

theorem Focus.plateau (r : Hy (X → Res)) :
    Plateau (fun x : Hy X ↦ Focus ⟨c x, L, a x, W⟩ d n (r x)) := by
  simp only [focus_iff]
  snap_plateau

end Pier

/-- MVT for moving evaluations. -/
lemma jet_jump {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {β : Budget} {s : Hy ℝ} {f : Hy (F → E)} {x y : Hy F}
    (h : ∀ z : Hy F, Ev (z ∈ segment ℝ x y) → SmoothJetAt β s f z) :
    ‖f y - f x‖ ≲[β] s * ‖y-x‖ := by
  have sm : Ev (∀ z ∈ segment ℝ x y, ContDiffAt ℝ ∞ f z) :=
    ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ (h z hz).sm
  have mv : Ev (∃ z ∈ segment ℝ x y, ‖f y-f x‖ ≤ ‖fderiv ℝ f z‖ * ‖y-x‖) :=
    sm.mono fun g ↦ by
      have c : ContinuousOn (fderiv ℝ f) (segment ℝ x y) := fun z hz ↦
        ((g z hz).continuousAt_fderiv (by decide)).continuousWithinAt
      have k : IsCompact (segment ℝ x y) := by
        rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
      obtain ⟨z,hz,m⟩ := k.exists_isMaxOn
        ⟨_,left_mem_segment ..⟩ c.norm
      exact ⟨z,hz,(convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (g z hz).differentiableAt (by decide)) (fun _ hz ↦ m hz)
        (left_mem_segment ..) (right_mem_segment ..)⟩
  obtain ⟨z,hz⟩ := ev_exists.mp mv
  obtain ⟨a,b⟩ := ev_and.mp hz
  exact .trans (.of_le (.of_forall (norm_nonneg _)) b) ((h z a).fderiv.val.mul .rfl)

namespace Pier

variable {p : Pier} {d : ℝ} {u v : Hy State} {n j : ℕ}
  {z : Hy (V 4)} {θ τ : Hy ℝ}

lemma Stamp.jump (h : p.Stamp d j u) (hz : Ev (diamond d z)) :
    ‖u.2.2 (z,τ)-u.2.2 (z,θ)‖ ≲[p.cost] p.a / rho p.a z * ‖τ-θ‖ := by
  have j := jet_jump (β:=p.cost) (s:=p.a / rho p.a z)
    (f:=fun w ↦ u.2.2 (sh (rho p.a z) w.1, w.2))
    (x:=(base p.a z, θ)) (y:=(base p.a z, τ)) (fun w hw ↦
      (h.wave z w.2 hz).congr_point (by
        filter_upwards [hw] with i m
        obtain ⟨a,b,_,_,e,k⟩ := m
        rw [← k]
        apply Prod.ext
        · simp [← add_smul,e]
        · rfl))
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero,
    max_eq_right (norm_nonneg _)] at j
  exact .trans (.of_ev_eq (p.ω.a_pos.mono fun ha ↦ by rw [sh_base ha.ne'])) j

variable {x : Hy (V 4)}

lemma Nick.bend (h : p.Nick d n u) (hx : Ev (diamond d (p.c.toChart x))) (b : Hy ℝ) :
    p.c.bend b u x ≲[p.cost] p.a^n * rho p.a (p.c.toChart x) := by
  have m i : mix i (frac b (p.c.toChart x)) (sp (p.c.toChart x)) ≲[p.cost] 1 :=
    .of_abs_le (.of_forall (by
      intro
      unfold mix fringe cap
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
        abs_of_nonneg (Real.smoothTransition.nonneg _), abs_one]
      exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)))
  exact .add (by simpa using (m .out).mul (h.phase .out _ hx))
    (by simpa using (m .back).mul (h.phase .back _ hx))

lemma Nick.phase_diff (h : p.Nick d n (u-v)) (hx : Ev (diamond d (p.c.toChart x))) (b : Hy ℝ) :
    p.c.phase b u x - p.c.phase b v x ≲[p.cost] p.a^n * rho p.a (p.c.toChart x) :=
  .trans (.of_ev_eq (.of_forall (by
    intro
    rw [Cove.split_phase _ u, Cove.split_phase _ v, map_sub, Pi.add_apply, Pi.add_apply,
      Pi.sub_apply, add_sub_add_left_eq_sub]))) (h.bend hx b)

lemma Nick.cam (h : p.Nick d n (u-v)) (s : p.Stamp d j u)
    (hx : Ev (diamond d (p.c.toChart x))) (θ : Hy ℝ) :
    ‖p.c.cam p.a u θ x - p.c.cam p.a v θ x‖ ≲[p.cost] p.a^n := by
  let z : Hy (V 4) := p.c.toChart x
  let θu : Hy ℝ := p.c.phase p.a u x / p.a^4 + θ
  let θv : Hy ℝ := p.c.phase p.a v x / p.a^4 + θ
  have shift : θu-θv ≲[p.cost] (p.a^n * rho p.a z) / p.a^4 := by
    unfold θu θv z
    simp only [add_sub_add_right_eq_sub, ← sub_div]
    ugrow [h.phase_diff hx p.a]
  have t : p.a^4 ≲[p.cost] rho p.a z :=
    .of_le (.of_forall (by intro; positivity)) (.of_forall (le_rho ..))
  have j : ‖p.a^4 • (u.2.2 (z,θu) - u.2.2 (z,θv))‖ ≲[p.cost] p.a^n := by
    have g := s.jump (z:=z) (τ:=θu) (θ:=θv) hx
    simp only [Real.norm_eq_abs] at g
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [g,shift,p.ω.a_sub]
  have k : ‖p.a^4 • (u.2.2 (z,θv)-v.2.2 (z,θv))‖ ≲[p.cost] p.a^n := by
    simp only [norm_smul, Real.norm_eq_abs]
    have g := h.wave z θv hx
    simp only [Prod.snd_sub,Pi.sub_apply] at g
    ugrow [g,t]
  refine .trans (.of_ev_eq (.of_forall ?_)) (Nick.plus (h.mean z hx) (Nick.plus j k))
  intro
  rw [← smul_add,sub_add_sub_cancel,Cove.cam,Cove.cam,add_sub_add_comm,
    ← smul_sub,Cove.media,Cove.media,add_sub_add_left_eq_sub]
  rfl

end Pier

end

end Branching.Stab.Laser.Polar.Reef

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
