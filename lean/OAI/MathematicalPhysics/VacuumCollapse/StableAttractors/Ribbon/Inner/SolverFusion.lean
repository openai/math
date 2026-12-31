module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSite
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.Phase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn

/-!
# Fusion and operator prices

At each tube point package the symbol estimates with parameter costs,
edge spatial costs, and **small** angular costs, into one predicate (`Phase.J`).
Take this angular cost to be the square of the carrier weight rh (`Fuse`).
Pair such costs with edge localization weights.
A fused symbol has its mean in the edge class; and if periodic, its
oscillation has the carrier weights, just by angular Poincaré.
Conversely a carrier is fused (`fuse_h`):
one adjusts the weight at each derivative order separately.
This way all nonlinear estimates admit a unified symbol calculus.

Then we bound the differential operators on fused symbols. In particular,
by alignment and transverse Taylor estimates, differentiation in the
W-boosted frame only costs W after multiplying by depth, even including
the fast phase (we suppress soft factors here). In unboosted frame,
only the e-derivative can cost W²; after subtracting an explicit fast
term, it's back to W there too.

In fact we have this with each summand (indexing by tube-wall coordinates)
separately estimated. Thus, with control on the boosted metric components
we also obtain second-order costs W² on the principal term (with depth
squared). This is formulated both for the metric change and for application
of a linearized wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance Est

open ER Filter Topology

variable {P ι E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Trading weights for derivatives -/

lemma trade_weight {G : Gauge} {f : ℋ (P → E)} {x : ℋ P}
    {c d : ℋ (ι → ℝ)} {r a : ℋ ℝ} {m : Mask ι}
    (h : ∀ j : ℕ, G.Sym ⊤ f x c (a * r ^ j) m)
    (hd : ∀ i, G.Dom (r * c i) (d i)) :
    G.Sym ⊤ f x d a m := by
  refine ⟨(h 0).uc, fun w hk hw => ((h w.length).bound w hk hw).trans ?_⟩
  simpa only [mul_assoc, List.prod_map_mul, List.map_const', List.prod_replicate] using
    (Gauge.Dom.list_prod w (c := fun i => r * c i) (fun i _ => hd i)).mul_left a

/-! ### The fused phase -/

/-- Carrier costs; to be paired with all powers of `rc * rh`. -/
abbrev Core (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) : Phase P ι (X 4) (Fin 4) where
  g := T.K.g
  p := p
  x := x
  w := T.w (x 3)
  c := T.s.core T.R
  ang := 1

/-- Fused costs; to be paired with all powers of `rc`. -/
abbrev Fuse (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) : Phase P ι (X 4) (Fin 4) :=
  {Core T p x with c := T.s.edge T.R x, ang := (T.s.rh x)^2}

variable {T : Test ι} {p : ℋ P} {x : ℋ (X 4)} {g : ℋ (P → Tube)}
  {f : ℋ (P → CirclePt → E)} {a : ℋ ℝ} {r : ℋ (X 4 → ℝ)}

-- Parens in these notation blocks to avoid generating unexpanders.

local notation "rh" => (T.s.rh x)
local notation "rc" => (T.s.rc x)
local notation "core" => (T.s.core T.R)
local notation "edge" => (T.s.edge T.R x)
local notation "W" => (T.s.W T.R x)
local notation "ℓ" => (T.s.ℓ)
local notation "A" => (Fuse T p x)
local notation "C" => (Core T p x)

lemma h_iff : T.H p f r ↔
    ∀ x' : ℋ (X 4), T.In x' → ∀ j : ℕ, (Core T p x').J f
      (r x' * (T.s.rc x' * T.s.rh x') ^ j) :=
  ⟨fun h y hy j t => h y hy t j, fun h y hy t j => h y hy j t⟩

section
variable (v : T.Valid) (hx : T.In x)
include v hx

lemma core_edge (i : Fin 4) : T.K.g.Dom (rh^2 * core i) (edge i) := by
  unfold Span.core Span.edge Span.cap
  cases i using tx_cases
  · simp only [ixt_zero]; dominance only [v.rh hx]
  · rename_i i
    simp only [ixt_tx]
    dominance +defeq only [v.rh hx, v.sep, v.rh_W x, v.W x, v.ti_size hx.time i]
  · simp only [ixt_last]; dominance only [v.rh hx]

/-- A carrier is fused. At derivative order k, spend 2k weights. -/
lemma fuse_h (h : T.H p f r) (j : ℕ) :
    (A).J f (r x * rc^j) := by
  intro t
  refine trade_weight (c := ((C).atAngle t).cost) (r := rh^2) ?_ ?_
  · intro k
    apply (h x hx t (j+2*k)).mono
    dominance only [v.rc hx, v.rh hx]
  · rintro (i|(i|_))
    · change T.K.g.Dom (rh^2 * T.w (x 3) i) (T.w (x 3) i)
      dominance only [v.rh hx]
    · exact core_edge v hx i
    · change T.K.g.Dom (rh^2 * 1) (rh^2)
      simp only [mul_one]; exact .refl

lemma fuse_core (h : (A).J f a) : (C).J f a := by
  intro t
  apply (h t).cost
  rintro (_|(i|_))
  · exact .refl
  · exact (v.caps hx.time i).2.2.2.2.1
  · change T.K.g.Dom (rh^2) 1
    dominance only [v.rh hx]

/-- For periodic fields, oscillations of fused symbols have carrier bounds. -/
lemma core_osc [Finite ι] [CompleteSpace E] (j : ℕ) (h : (A).J f (a * rc^j))
    (hp : Ev (∀ v, Cyc.Per (f v))) :
    (C).J (fun v => Cyc.osc (f v)) (a * (rc * rh)^j) := by
  apply fuse_core v hx
  apply (h.osc_pow hp j).mono
  change T.K.g.Dom (a * rc^j * (rh^2)^j) _
  dominance only [v.rh hx]
end

variable [Finite ι] [CompleteSpace E] in
lemma h_osc (h : T.H p f r) : T.H p (fun v => Cyc.osc (f v)) r :=
  h_iff.mpr fun _ hy j => (h_iff.mp h _ hy j).osc

variable [Finite ι] [CompleteSpace E] in
lemma h_mean (v : T.Valid) (h : T.H p f r) :
    T.Edg p (fun v => Cyc.mean (f v)) r :=
  fun _ hy j => (fuse_h v hy h j).mean

/-! ### Scenes -/

namespace Site
variable (S : Site T p g x)
include S

lemma promote {u : ℋ (P → X 4 → E)}
    (h : (baseBox T p x).J (fun z => u z.1 z.2) a) :
    (A).Base u a := by
  apply h.cost
  rintro (i|i)
  · change T.K.g.Dom (T.w (x 3) i / T.R ^ (0.5:ℝ)) (T.w (x 3) i)
    dominance only [S.valid.sep]
  · exact (S.valid.caps S.at_time i).2.2.2.1

abbrev ground : Scene T p x (P × X 4) (ι ⊕ Fin 4) where
  pt := (p, x)
  cost := (A).box.cost
  mask := Mask.simple.left
  run := fun z => z
  near := (baseScene T p x).near
  bound h := S.promote h.data

abbrev sky (t : ℋ ℝ) : Scene T p x (P × CirclePt) (ι ⊕ Fin 4 ⊕ Unit) where
  pt := (p, x, t)
  cost := ((A).atAngle t).cost
  mask := Mask.simple.left
  run := fun z => (z.1, z.2.1)
  near := by evt []; exact (continuous_fst.prodMk continuous_snd.fst).continuousAt
  bound h := (S.promote h.data).lift t

end Site

local notation "par" => (T.s.par x)
local notation "d" => (T.s.dep x)
local notation "F" => (fee T)

/-! ### Derivative prices -/

/-- Cost of a tube-coordinate derivative with phase. -/
def speed (T : Test ι) (x : ℋ (X 4)) (i : Fin 4) : ℋ ℝ :=
  if i = 0 then (T.s.W T.R x)^2 else T.s.edge T.R x i

lemma Boost.wt_zero (w : ℝ) : Boost.wt w 0 = w⁻¹ := rfl
lemma Boost.wt_last (w : ℝ) : Boost.wt w 3 = w := rfl
lemma Boost.wt_tx (w : ℝ) (i) : Boost.wt w (tx i) = 1 := by
  rw [Boost.wt, ite_eq_right (tx_ne_zero _), ite_eq_right (tx_ne_last _)]

local notation "wt" => (Boost.wt W)
local notation "c" => (speed T x)

namespace Site

variable (S : Site T p g x)
include S

variable (T x) in
abbrev Basics : Prop :=
  Ev (0 < F) ∧ Ev (1 ≤ F) ∧ T.K.g.Dom F T.R ∧
  Ev (0 < T.R) ∧ (¬T.K.g.Dom T.R 1) ∧
  Ev (0 < ℓ) ∧ T.K.g.Dom (T.R ^ (10 ^ 50 : ℝ)) ℓ⁻¹ ∧
  Ev (0 < d) ∧ T.K.g.Dom d 1 ∧
  Ev (0 < W) ∧ T.K.g.Dom T.R W ∧ T.K.g.Dom W ℓ⁻¹

/-- Basic prices for `dominance only [S.basic, ...]`. -/
lemma basic : Basics T x := by
  obtain ⟨⟨pf, of'⟩, pd, od⟩ := S.rates
  refine ⟨pf, of', ?_, S.valid.R_pos, S.valid.R_wide, S.valid.ℓ_pos, ?_, pd, od, S.valid.W x⟩
  · dominance only [S.valid.sep, S.fee_le]
  · dominance only [S.valid.sep]

lemma spatial (i : Fin 4) :
    Ev (0 < edge i) ∧ T.K.g.Dom (edge i) ℓ⁻¹ ∧
      T.K.g.Dom (edge i * par i) W := by
  obtain ⟨_, h, _, _, hc, _, hp⟩ := S.valid.caps (x := x) S.at_time i
  exact ⟨h, hc.trans (S.valid.core i).2.2, hp⟩

lemma phase_price : T.K.g.Dom ((rh)^2 / T.s.lam) (W^2) := by
  unfold Span.lam
  dominance only [S.valid.rh_W x, S.valid.sep]

lemma speed_price (i : Fin 4) :
    Ev (0 < c i) ∧ T.K.g.Dom (edge i) (c i) ∧
    T.K.g.Dom (ξ T.s i * rh^2) (c i) ∧ T.K.g.Dom (c i) (ℓ^2)⁻¹ ∧
    T.K.g.Dom (c i * par i) (W^2) := by
  by_cases hi : i = 0
  · subst i
    simp only [speed, ite_eq_left, Span.edge, Span.cap, ixt_zero, ξ, Pi.single_eq_same]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      dominance only [S.basic, S.par_cost 0, S.phase_price]
  · simp only [speed, ite_eq_right hi, ξ, Pi.single_eq_of_ne hi, zero_mul]
    refine ⟨(S.spatial i).1, .refl, .zero, ?_, ?_⟩ <;>
      dominance only [S.spatial i, S.basic]

lemma wt_price (i : Fin 4) :
    Ev (0 < wt i) ∧ T.K.g.Dom W⁻¹ (wt i) ∧ T.K.g.Dom (wt i) W := by
  cases i using tx_cases <;>
    simp only [Boost.wt_zero, Boost.wt_tx, Boost.wt_last] <;>
    refine ⟨?_, ?_, ?_⟩ <;> dominance only [S.basic]

lemma wt_not_small (i : Fin 4) (h : i ≠ 0) : T.K.g.Dom (1 : ℋ ℝ) (wt i) := by
  simp only [Boost.wt, ite_eq_right h]
  split_ifs
  · dominance only [S.basic]
  · exact .refl

lemma wt_not_large (i : Fin 4) (h : i ≠ 3) : T.K.g.Dom (wt i) 1 := by
  simp only [Boost.wt, ite_eq_right h]
  split_ifs
  · dominance only [S.basic]
  · exact .refl

lemma dj_free (i k : Fin 4) :
    Free T p x 3 (fun v y => (g v).djFrame T.s y i k) (F^2 * par i) := by
  unfold Tube.djFrame Mat.mm Free Box.J
  est_core [S.fine_free (S.geo.dj i), S.one_free S.geo.frm]
  dominance only

lemma dj_cost (i k : Fin 4) :
    (A).Base (fun v y => (g v).djFrame T.s y i k) (F^2 * par i) :=
  S.promote (S.dj_free i k).data

lemma along_center :
    (A).Here fun z => Tube.CenterOK T.s (g z.1) (axisKey z.2) := by
  evt [S.geo.center _ (S.valid.axis_in S.mem)] with h
  have hc : Continuous axisKey := by unfold axisKey; fun_prop
  exact ((continuous_fst.prodMk (hc.comp continuous_snd)).continuousAt (x := (p, x))).eventually h

variable [Fintype ι]

/-- Transpose of the boosted depth-scaled Jacobian applied to the label
covector has size (soft factor)/W. In unboosted frame: on the n component
it vanishes along the center *to second order*; on the screen to first. -/
lemma dj_label (k : Fin 4) :
    (A).Base (fun v y => (g v).djFrame T.s y 0 k) (T.R^4 / W / wt k) := by
  have gain (n : ℕ) (hn : n ≤ 1) :=
    S.valid.transverse_gain (p := p) S.mem (u := fun v y => (g v).djFrame T.s y 0 k)
      (a := F^2) n hn (fun y hy w hw => by
        have S' : Site T p g y := ⟨⟨S.geo, hy⟩, S.valid⟩
        have hd := S'.dj_free 0 k
        simp only [Span.par, ixt_zero, mul_one] at hd
        exact S'.promote (u := fun v => pds w (fun z => (g v).djFrame T.s z 0 k))
          (free_iff.mp hd w (by omega)))
  cases k using tx_cases
  · apply (S.dj_cost 0 0).mono
    simp only [Span.par, ixt_zero, Boost.wt_zero]
    dominance only [S.basic]
  · rename_i i
    apply (gain 0 (by decide) ?_).mono
    · simp only [Boost.wt_tx]
      dominance only [S.basic]
    · evt [S.along_center] with h
      exact h.mono fun _ hz => ⟨hz.screen i, by simp⟩
  · apply (gain 1 (by decide) ?_).mono
    · simp only [Boost.wt_last]
      dominance only [S.basic]
    · evt [S.along_center] with h
      exact h.mono fun _ hz => ⟨hz.null, fun _ => hz.d_null⟩

/-- In boosted frame and after paying for coordinate derivatives,
the same Jacobian has size (soft factor)*W. For a transverse covector
it vanishes on n *everywhere*. -/
lemma dj_weighted (i k : Fin 4) :
    (A).Base (fun v y => (g v).djFrame T.s y i k) (T.R^4 * W / wt k / c i) := by
  cases i using tx_cases
  · apply (S.dj_label k).mono
    simp only [speed, ite_eq_left]
    dominance only [S.basic]
  · rename_i i
    by_cases hk : k = 3
    · subst k
      apply Gauge.Sym.zero.congr
      evt [S.geo.point _ S.mem] with h
      exact h.mono fun _ hz => hz.n_tangent i
    · apply (S.dj_cost _ _).mono
      simp only [speed, ite_eq_right (tx_ne_zero _)]
      dominance only [S.wt_not_large k hk, S.basic, S.wt_price k, S.spatial (tx i)]
  · apply (S.dj_cost _ _).mono
    change T.K.g.Dom (F^2 * par 3) (T.R^4 * W / wt k / (edge 3))
    simp only [Span.par, Span.edge, Span.cap, ixt_last]
    dominance only [S.basic, S.wt_price k]

end Site

/-! ### Derivative bounds

Pay `speed` for a `cov` (phase-including coordinate derivative). Thus
in `dD` (including depth factor), each summand costs W² times soft
factor. On angle-independent inputs we save a W. In `eD` (frame) we
record instead the sharp boosted cost W and its consequences in the
unboosted frame, including a decomposition with the fast term `fast`. -/

namespace Site

variable (S : Site T p g x)
include S

lemma cov_bound (h : (A).J f a) (i) :
    (A).J (fun v => cov T.s i (f v)) (a * c i) := by
  apply Phase.J.add
  · exact (h.derive (.inl i)).mono ((S.speed_price i).2.1.mul_left _)
  · apply (h.spin.scale (ξ T.s i)).mono
    change T.K.g.Dom (ξ T.s i * (a * rh^2)) _
    dominance only [S.speed_price i]

end Site

variable {u : ℋ (P → X 4 → E)}

lemma cov_of_space {b : ℋ ℝ} (h : (A).Base u a) (i) (hd : (A).Base (fun v => pd i (u v)) b) :
    (A).J (fun v => cov T.s i (fun z => u v z.1)) b := by
  apply hd.lift.congr
  evt [h.lift.cat 1] with h
  exact h.mono fun _ hz => (pd_eval_cov T.s i hz.diff1).symm

lemma cov_base (h : (A).Base u a) (i) :
    (A).J (fun v => cov T.s i (fun z => u v z.1)) (a * edge i) :=
  cov_of_space h i (h.partialY i)

/-- Removing the fast part in the e-derivative leaves just spatial derivatives. -/
lemma eD_zero (s : Span) (g : Tube) (f : CirclePt → E) (z : CirclePt) :
    g.eD s f z 0 - (g.djFrame s z.1 0 0 / s.lam) • Phase.spin f z =
      ∑ i, g.djFrame s z.1 i 0 • pd (.inl i) f z := by
  simp only [Tube.eD, cov, ξ, Pi.single_apply, smul_add, Finset.sum_add_distrib,
    ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [smul_smul, div_eq_mul_inv, Phase.spin, add_sub_cancel_right]

namespace Site

variable (S : Site T p g x)
include S

lemma dentry (i k) :
    (A).Base (fun v y => (g v).dj T.s y i k) (F * par i) :=
  (S.dj_i S.ground i).apply k

lemma dD_bound (h : (A).J f a) :
    (A).J (fun v => (g v).dD T.s (f v)) (a * T.R * W^2) := by
  refine .arr fun k => .total fun i =>
    ((S.dentry i k).lift.smul (S.cov_bound h i)).mono ?_
  dominance only [S.speed_price i, S.basic]

/-- First derivative of a background with one free derivative. -/
lemma dD_free (h : Free T p x 1 u a) :
    (A).J (fun v => (g v).dD T.s (fun z => u v z.1)) (F * a) := by
  refine .arr fun k => .total fun i =>
    ((S.dentry i k).lift.smul (cov_of_space (b := a) (S.promote h.data) i ?_)).mono ?_
  · exact S.promote (free_iff.mp h [i] le_rfl)
  · dominance only [S.par_cost i]

lemma dD_base (h : (A).Base u a) :
    (A).J (fun v => (g v).dD T.s (fun z => u v z.1)) (a * T.R * W) := by
  refine .arr fun k => .total fun i =>
    ((S.dentry i k).lift.smul (cov_base h i)).mono ?_
  dominance only [S.spatial i, S.basic]

lemma eD_base (h : (A).Base u a) :
    (A).J (fun v => (g v).eD T.s (fun z => u v z.1)) (a * T.R^2 * W) := by
  refine .arr fun k => .total fun i =>
    ((S.dj_cost i k).lift.smul (cov_base h i)).mono ?_
  dominance only [S.spatial i, S.basic]

variable [Fintype ι]

lemma eD_weight (h : (A).J f a) (k) :
    (A).J (fun v z => (g v).eD T.s (f v) z k)
      (a * T.R^4 * W / wt k) := by
  refine .total fun i =>
    ((S.dj_weighted i k).lift.smul (S.cov_bound h i)).mono ?_
  dominance only

lemma eD_n (h : (A).J f a) :
    (A).J (fun v z => (g v).eD T.s (f v) z 3)
      (a * T.R^4) := by
  apply (S.eD_weight h 3).mono
  change T.K.g.Dom (a * T.R^4 * W / W) _
  dominance only

lemma eD_bound (h : (A).J f a) :
    (A).J (fun v => (g v).eD T.s (f v))
      (a * T.R^4 * W^2) := by
  refine .arr fun k => (S.eD_weight h k).mono ?_
  dominance only [S.wt_price k, S.basic]

end Site

def fastCoef (s : Span) (g : Tube) (x : X 4) : ℝ :=
  g.djFrame s x 0 0 / s.lam

/-- The fast part of `eD` in unboosted frame: angular part of row e,
zero in all other rows. See `Site.eD_error`. -/
def fast (s : Span) (g : Tube) (f : CirclePt → E) (z : CirclePt) : Four E :=
  Pi.single 0 (fastCoef s g z.1 • Phase.spin f z)

namespace Site

variable (S : Site T p g x)
include S

lemma fastCoef_bound :
    (A).Base (fun v => fastCoef T.s (g v)) (T.R^2 / T.s.lam) := by
  unfold fastCoef
  simp only [div_eq_mul_inv]
  apply ((S.dj_cost 0 0).mul (.const .refl)).mono
  dominance only [S.basic, S.par_cost 0]

lemma fast_inv_bound :
    (A).Base (fun v y => (fastCoef T.s (g v) y)⁻¹) (T.R * T.s.lam) := by
  simp only [fastCoef, mul_inv_rev, inv_inv, div_eq_mul_inv]
  apply ((Gauge.Sym.const Gauge.Dom.refl).mul (S.djFrame_inv S.ground)).mono
  dominance only [S.basic]

lemma fast_bound (h : (A).J f a) :
    (A).J (fun v => fast T.s (g v) (f v)) (a * T.R^2 * W^2) := by
  refine .arr fun k => ?_
  by_cases hk : k = 0
  · simp only [hk, fast, Pi.single_eq_same]
    apply (S.fastCoef_bound.lift.smul h.spin).mono
    change T.K.g.Dom (_ * (a * rh ^ 2)) _
    dominance only [S.phase_price]
  · simp only [fast, Pi.single_eq_of_ne hk]
    exact Phase.J.zero

variable [Fintype ι]

lemma eD_error (h : (A).J f a) :
    (A).J (fun v z => (g v).eD T.s (f v) z - fast T.s (g v) (f v) z)
      (a * T.R^4 * W) := by
  refine .arr fun k => ?_
  by_cases hk : k = 0
  · simp only [hk, Pi.sub_apply, fast, Pi.single_eq_same, fastCoef, eD_zero]
    refine .total fun i => ?_
    apply ((S.dj_cost i 0).lift.smul (h.derive (.inl i))).mono
    change T.K.g.Dom (_ * (a * edge i)) _
    dominance only [S.spatial i, S.basic]
  · simp only [Pi.sub_apply, fast, Pi.single_eq_of_ne hk, sub_zero]
    apply (S.eD_weight h k).mono
    dominance only [S.wt_not_small k hk]

end Site

/-! ### Boosted principal coefficient -/

local notation "boost" => (inFrame (Boost.frame W))

lemma bil_diff (q r : Ten ℝ) (v w : X 4) :
    Raw.bil (q - r) v w = Raw.bil q v w - Raw.bil r v w := by
  simp only [Raw.bil, unpack, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

namespace Site

variable (S : Site T p g x)
include S

lemma W_ne : Ev (W ≠ 0) := by
  evt [(S.valid.W x).1] with h
  exact h.ne'

lemma regular_around :
    (A).Around fun z => Tube.Regular T.s (g z.1) z.2.1 :=
  Phase.around_iff.mpr fun t => S.regular (S.sky t)

variable [Fintype ι]

lemma dj_boost (i) :
    (A).Base (fun v y => (Boost.frame W).tp.mv ((g v).djFrame T.s y i))
      (T.R^4 * W / c i) := by
  apply Box.J.arr
  intro k
  simp only [Boost.transpose, Boost.vec]
  apply ((Gauge.Sym.const Gauge.Dom.refl).mul (S.dj_weighted i k)).mono
  dominance only

variable {q : ℋ (P → CirclePt → Ten ℝ)} {b : ℋ ℝ}

lemma bil_boost (h : (A).J q b) (i j) :
    (A).J (fun v z => (T.s.dep z.1)⁻¹ *
      Raw.bil (q v z)
        ((Boost.frame W).tp.mv ((g v).djFrame T.s z.1 i))
        ((Boost.frame W).tp.mv ((g v).djFrame T.s z.1 j)))
      (T.R^8 * W^2 * b / d / c i / c j) := by
  intro t
  unfold Box.J
  est_core [h t, (S.dj_boost i).lift t, (S.dj_boost j).lift t, S.idep (S.sky t)]
  dominance only

lemma principal_sharp (i j) :
    (A).J (fun v z => (g v).A T.s z.1 i j)
      (T.R^8 * W^2 * 1 / d / c i / c j) := by
  have h : (A).J (fun _ _ => Uframe 0) 1 := fun _ => Gauge.Sym.fixed _
  apply (S.bil_boost h i j).congr
  evt [S.regular_around, S.W_ne] with hr hW
  filter_upwards [hr] with z hz
  rw [← Tube.A'_zero, hz.point.A'_boost _ _ _ hW, (inFrame_linear _).map_zero]

lemma principal_change
    (h : (A).J (fun v z => Uframe (boost (q v z)) - Uframe 0) b) (i j) :
    (A).J (fun v z => (g v).A' T.s z.1 (q v z) i j - (g v).A T.s z.1 i j)
      (T.R^8 * W^2 * b / d / c i / c j) := by
  apply (S.bil_boost h i j).congr
  evt [S.regular_around, S.W_ne] with hr hW
  filter_upwards [hr] with z hz
  rw [← Tube.A'_zero, hz.point.A'_boost _ _ _ hW, hz.point.A'_boost _ _ _ hW,
    (inFrame_linear _).map_zero, bil_diff, mul_sub]

lemma principal_err (hf : (A).J f a)
    (h : (A).J (fun v z => Uframe (boost (q v z)) - Uframe 0) b) :
    (A).J (fun v z => (g v).principalDiff T.s (f v) z (q v z))
      (T.R^8 * W^2 * b / d * a) := by
  unfold Tube.principalDiff
  refine .total fun i => .total fun j => ?_
  apply ((S.principal_change h i j).smul (S.cov_bound (S.cov_bound hf j) i)).mono
  dominance only

end Site

/-! ### Application of either linear wave -/

variable (T p x) in
/-- Coefficient bounds for either linear wave. Two estimates on the
principal coefficients lead respectively to
* `Site.circle` with loss W⁴;
* `Site.circle_sharp` with loss W²/depth. -/
structure Priced (L : ℋ (P → Lin E)) : Prop where
  a (i j) : (A).Base (fun v y => (L v).a y i j) (F * (par i * par j))
  a' (i j) : (A).J (fun v z => (L v).a z.1 i j) (T.R^8 * W^2 * 1 / d / c i / c j)
  b (i) : (A).Base (fun v y => (L v).b y i) (F^50 * par i)
  potential : (A).Base (fun v => (L v).c) (F^50)

namespace Site
variable (S : Site T p g x)
include S

lemma pricedM [Fintype ι] : Priced T p x (fun v => (g v).linM T.s) :=
  ⟨S.Aij S.ground, S.principal_sharp, S.bm S.ground, S.potential_clm S.ground⟩

lemma pricedC [Fintype ι] : Priced T p x (fun v => (g v).linC T.s) :=
  ⟨S.Aij S.ground, S.principal_sharp, S.bc S.ground, S.cc S.ground⟩

variable {L : ℋ (P → Lin E)}

lemma circle_any (hL : Priced T p x L) (hf : (A).J f a)
    {b : ℋ ℝ} (hb : T.K.g.Dom (T.R ^ 50 * W ^ 2) b)
    (ha : ∀ i j, (A).J (fun v z => (L v).a z.1 i j) (b / c i / c j)) :
    (A).J (fun v => (L v).circle T.s (f v)) (a * b) := by
  refine ((Phase.J.total fun i => .total fun j =>
    ((ha i j).smul (S.cov_bound (S.cov_bound hf j) i)).mono ?_).add
    (.total fun i => ((hL.b i).lift.eval (S.cov_bound hf i)).mono ?_)).add
    ((hL.potential.lift.eval hf).mono ?_) |>.congr ?_
  · dominance only
  · dominance only [S.basic, S.speed_price i, hb]
  · dominance only [S.basic, hb]
  · evt [hf.cat 2] with h
    exact h.mono fun z hz => lin_circle T.s (L z.1) hz

lemma circle (hL : Priced T p x L) (hf : (A).J f a) :
    (A).J (fun v => (L v).circle T.s (f v)) (a * (T.R^50 * W^4)) :=
  S.circle_any hL hf (by dominance only [S.basic]) fun i j =>
    (hL.a i j).lift.mono (by dominance only [S.basic, S.speed_price i, S.speed_price j])

lemma circle_sharp (hL : Priced T p x L) (hf : (A).J f a) :
    (A).J (fun v => (L v).circle T.s (f v)) (a * (T.R^50 * W^2 / d)) :=
  S.circle_any hL hf (by dominance only [S.basic]) fun i j =>
    (hL.a' i j).mono (by dominance only [S.basic])

end Site

/-! ### Linear leads are ready for the paraxial solver -/

section
variable [Fintype ι]

lemma readyM (hg : T.Geo p g) (ht : T.Valid) :
    T.Ready p (fun q => (g q).metricLead T.s) :=
  (waveM hg ht).ready ht

lemma readyTT (hg : T.Geo p g) (ht : T.Valid) :
    T.Ready p (fun q => (g q).ttLead T.s) :=
  (readyM hg ht).block _ _

lemma readyGauge (hg : T.Geo p g) (ht : T.Valid) :
    T.Ready p (fun q => (g q).gaugeLead T.s) :=
  (readyM hg ht).block _ _

lemma readyC (hg : T.Geo p g) (ht : T.Valid) :
    T.Ready p (fun q => ((g q).linC T.s).lead) :=
  (waveC hg ht).ready ht

end

/-! ### Exact identities for linear differential operators -/

section
variable (s : Span) (i : Fin 4) {u v : CirclePt → E} {z : CirclePt}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma cov_congr (h : u =ᶠ[𝓝 z] v) : cov s i u z = cov s i v z := by
  unfold cov
  rw [pd_congr _ h, pd_congr _ h]

lemma cov_add (hu : CAt 1 u z) (hv : CAt 1 v z) :
    cov s i (fun y => u y + v y) z = cov s i u z + cov s i v z := by
  unfold cov
  rw [pd_add _ hu.diff1 hv.diff1, pd_add _ hu.diff1 hv.diff1, smul_add]
  abel

lemma cov_sub (hu : CAt 1 u z) (hv : CAt 1 v z) :
    cov s i (fun y => u y - v y) z = cov s i u z - cov s i v z := by
  unfold cov
  rw [pd_sub _ hu.diff1 hv.diff1, pd_sub _ hu.diff1 hv.diff1, smul_sub]
  abel

lemma cov_clm (hu : CAt 1 u z) (L : E →L[ℝ] G) :
    cov s i (fun y => L (u y)) z = L (cov s i u z) := by
  unfold cov
  rw [pd_clm _ _ hu.diff1, pd_clm _ _ hu.diff1, map_add, map_smul]

lemma cat_cov (hu : CAt 2 u z) : CAt 1 (cov s i u) z :=
  (hu.pd _ (by decide)).add (contDiffAt_const.smul (hu.pd _ (by decide)))

lemma cov_cov_clm (hu : CAt 2 u z) (L : E →L[ℝ] G) (j : Fin 4) :
    cov s i (cov s j (fun y => L (u y))) z = L (cov s i (cov s j u) z) := by
  rw [← cov_clm _ _ (cat_cov _ _ hu)]
  apply cov_congr
  exact (hu.lower (by decide : ((1:ℕ):ℕ∞) ≤ 2)).ev_nat.mono fun _ h => cov_clm _ _ h L

variable (B : Tube)

lemma principal_clm (hu : CAt 2 u z) (L : E →L[ℝ] G) (q : Ten ℝ) :
    B.principalDiff s (fun y => L (u y)) z q = L (B.principalDiff s u z q) := by
  simp only [Tube.principalDiff, map_sum, map_smul, cov_cov_clm _ _ hu]

lemma eD_add (hu : CAt 1 u z) (hv : CAt 1 v z) :
    B.eD s (fun y => u y + v y) z = B.eD s u z + B.eD s v z := by
  funext k
  simp only [Tube.eD, Pi.add_apply, cov_add _ _ hu hv, smul_add, Finset.sum_add_distrib]

lemma eD_sub (hu : CAt 1 u z) (hv : CAt 1 v z) :
    B.eD s (fun y => u y - v y) z = B.eD s u z - B.eD s v z := by
  funext k
  simp only [Tube.eD, Pi.sub_apply, cov_sub _ _ hu hv, smul_sub, Finset.sum_sub_distrib]

lemma eD_clm (hu : CAt 1 u z) (L : E →L[ℝ] G) (k : Fin 4) :
    B.eD s (fun y => L (u y)) z k = L (B.eD s u z k) := by
  simp only [Tube.eD, cov_clm _ _ hu, map_sum, map_smul]

lemma dD_add (hu : CAt 1 u z) (hv : CAt 1 v z) :
    B.dD s (fun y => u y + v y) z = B.dD s u z + B.dD s v z := by
  funext k
  simp only [Tube.dD, Pi.add_apply, cov_add _ _ hu hv, smul_add, Finset.sum_add_distrib]

lemma dD_sub (hu : CAt 1 u z) (hv : CAt 1 v z) :
    B.dD s (fun y => u y - v y) z = B.dD s u z - B.dD s v z := by
  funext k
  simp only [Tube.dD, Pi.sub_apply, cov_sub _ _ hu hv, smul_sub, Finset.sum_sub_distrib]

lemma fast_clm (hu : CAt 1 u z) (L : E →L[ℝ] G) (k : Fin 4) :
    fast s B (fun y => L (u y)) z k = L (fast s B u z k) := by
  simp only [fast, Pi.single_apply]
  split
  · simp only [Phase.spin, pd_clm _ _ hu.diff1, map_smul]
  · rw [map_zero]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
