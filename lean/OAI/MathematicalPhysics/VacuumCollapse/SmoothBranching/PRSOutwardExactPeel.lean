module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreGLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDetection

/-!
# Peeling off regularity in a high-norm surjectivity argument

Implements the upgrade part of PRS III.G2 (“Solution at the energy level”,
closing the energy approximation argument) and III.I (“The full linear estimate”),
here in abstract dual form. We need not construct the spaces with the least
regularity: we use low estimates just for tests. This version lets us **use the
Neumann-series argument transposed**, in particular without uniform estimates
in high norms for energy approximants.

After taking the principal inverse as coordinates, the system has unknowns
`(y, v)`, where `y` is a force in an isotropic Sobolev (space-time) hierarchy and
`v` are controls. Seek surjectivity onto `(y, w)`, where `w` are auxiliary data.
Subtracting the partial identity solution gains one derivative on forces, with
an acceptable cost. Thus in the obstruction test for surjectivity we can
*peel away* one order at a time, to get an obstruction bounded even with
respect to level zero on forces. This justifies testing against the rough
energy approximation; one contraction suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

namespace PRS.Outward.Exact
open scoped FilterAll

open Ultra

variable {Y V W : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

/-- Peel hypotheses. `b` is the budget (affordable losses), `χ` the levels
on forces through order `s`, `c` the cost gauge for controls, `e` the cost
gauge for auxiliary data, and `d` the rough norm used in the approximation
step (`contract`). -/
structure Peel (b : Budget) (s : ℕ) (χ : Hy (ℕ → Gauge Y)) (c : Hy (Gauge V))
    (e : Hy (Gauge W)) (d : Hy (Gauge Y))
    (L : Hy (Y × V →ₗ[ℝ] Y × W)) : Prop where
  y_valid (j : ℕ) : EvValid (χ j)
  y_complete : Ev (χ s).Complete
  y_sep : Ev (χ s).Separated
  c_valid : EvValid c
  c_complete : Ev c.Complete
  e_valid : EvValid e
  e_sep : Ev e.Separated
  d_valid : EvValid d
  cost {y : Hy Y} : y ≲g[b, χ s] 1 → y ≲g[b, d] 1
  cheap {y : Hy Y} :
    Ev ((χ s).mem y) → y ≲g[b, d] 1 → y ≲g[b, χ 0] 1
  top {y : Hy Y} {v : Hy V} {a : Hy ℝ} :
    y ≲g[b, χ s] a → v ≲g[b, c] a →
    L (y, v) ≲g[b, (χ s).prod e] a
  gain {j : ℕ} : j < s → ∀ y : Hy Y,
    Ev ((χ s).mem y) → y ≲g[b, χ j] 1 →
    ((y, 0) - L (y, 0)) ≲g[b, (χ (j + 1)).prod e] 1
  contract {f : Hy Y} : Ev ((χ s).mem f) → Ev (d f 1) →
    ∃ (y : Hy Y) (v : Hy V),
      Ev ((χ s).mem y) ∧ y ≲g[b, χ 0] 1 ∧ v ≲g[b, c] 1 ∧
      Ev (d (f - (L (y, v)).1) (1 / 2)) ∧ (L (y, v)).2 ≺₀g[b, e] 1
  extras {w : Hy W} : w ≲g[b, e] 1 →
    ∃ (y : Hy Y) (v : Hy V),
      Ev ((χ s).mem y) ∧ y ≲g[b, χ 0] 1 ∧ v ≲g[b, c] 1 ∧
      (L (y, v)).1 ≲g[b, d] 1 ∧ (w - (L (y, v)).2) ≺₀g[b, e] 1

namespace Peel

variable {b : Budget} {s : ℕ} {χ : Hy (ℕ → Gauge Y)} {c : Hy (Gauge V)}
    {e : Hy (Gauge W)} {d : Hy (Gauge Y)} {L : Hy (Y × V →ₗ[ℝ] Y × W)}
    (h : Peel b s χ c e d L)
include h

private theorem src : EvValid ((χ s).prod c) :=
  filter_all _ => (¡(h.y_valid s)).prod ¡(h.c_valid)

private theorem tgt : EvValid ((χ s).prod e) :=
  filter_all _ => (¡(h.y_valid s)).prod ¡(h.e_valid)

private theorem op : ⇑L ≲g[b, ((χ s).prod c).op ((χ s).prod e)] 1 := by
  apply (h.src.op_iff h.tgt).2
  intro x a hx
  obtain ⟨hy, hv⟩ := ((h.y_valid s).prod_iff h.c_valid).mp hx
  simpa using h.top hy hv

private theorem maps {y : Hy Y} {v : Hy V} (hy : Ev ((χ s).mem y))
    (hv : Ev (c.mem v)) : Ev ((χ s).mem (L (y, v)).1) := by
  filter_upwards [hy, hv, h.op.mem, (h.y_valid s).ev, h.c_valid.ev]
    with i hy hv hL hp hq
  obtain ⟨a, hy⟩ := hy
  obtain ⟨r, hv⟩ := hv
  obtain ⟨M, hL⟩ := hL
  have hp' : ((χ s).prod c) (y, v) (max a r) :=
    ⟨hp.mono hy (le_max_left ..), hq.mono hv (le_max_right ..)⟩
  exact ⟨_, (hL.2 hp').1⟩

omit h in
private theorem pick {T : Type*} (U : T → Prop) (f : T → ℝ) (hne : ∃ x, U x)
    (hb : ∃ C : ℝ, ∀ x, U x → |f x| ≤ C) :
    ∃ x, U x ∧ ∀ y, U y → |f y| ≤ 3 / 2 * |f x| := by
  let S := (fun x => |f x|) '' {x | U x}
  have hn : S.Nonempty := Set.Nonempty.image _ hne
  have hu : BddAbove S := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact hC x hx⟩
  have h (y) (hy : U y) : |f y| ≤ sSup S := le_csSup hu ⟨y, hy, rfl⟩
  by_cases hp : 0 < sSup S
  · obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := exists_lt_of_lt_csSup hn
      (show (2 / 3) * sSup S < sSup S by linarith)
    exact ⟨x, hx, fun y hy => by linarith [h y hy]⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy => by linarith [h y hy, abs_nonneg (f x)]⟩

private theorem shrinks (m : Hy (Y →ₗ[ℝ] ℝ))
    (bound : ∀ y : Hy Y, Ev ((χ s).mem y) → y ≲g[b, d] 1 → m y ≲[b] 1)
    (step : ∀ y : Hy Y, Ev ((χ s).mem y) → Ev (d y 1) →
      ∃ r : Hy Y, Ev ((χ s).mem r) ∧ Ev (d r (1 / 2)) ∧ m y - m r ≺₀[b] 1)
    (y : Hy Y) (hy : Ev ((χ s).mem y)) (hyd : y ≲g[b, d] 1) :
    m y ≺₀[b] 1 := by
  let U : Hy (Y → Prop) := fun x => (χ s).mem x ∧ d x 1
  obtain ⟨C, _, _, he⟩ := b.uniform U (fun x => m x) (fun _ => 1)
    fun x hx => bound x (ev_and.mp hx).1 (.of_ball (ev_and.mp hx).2)
  have : Ev (∃ x, U x ∧ ∀ y, U y → |m y| ≤ 3 / 2 * |m x|) := by
    filter_upwards [he, (h.y_valid s).ev, h.d_valid.ev] with i he hp hq
    exact pick _ m ⟨0, hp.zero_mem, hq.zero_of_nonneg zero_le_one⟩ ⟨_, he⟩
  obtain ⟨x, hx⟩ := ev_exists.mp this
  obtain ⟨r, hr, hrd, hm⟩ := step x (hx.mono fun h => h.1.1) (hx.mono fun h => h.1.2)
  have hmx : m x ≺₀[b] 1 := by
    refine GRel.pre (b.of_at (b.const 4) ?_) hm
    filter_upwards [hr, hrd, hx, (h.y_valid s).ev, h.d_valid.ev] with i hr hd hx hp hq
    have h' := hx.2 _ ⟨hp.smul_mem 2 hr, by simpa using hq.smul 2 hd⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
    linarith [abs_sub_abs_le_abs_sub (m x) (m r)]
  obtain ⟨a, hball, ha⟩ := hyd
  have ha' : a + 1 ≲[b] 1 := GRel.add ha (.refl _)
  have ha'' : (a + 1) * m x ≺₀[b] 1 := by simpa using GRel.mul_right ha' hmx
  refine GRel.pre (b.of_at (b.const (3 / 2)) ?_) ha''
  filter_upwards [hy, hball, hx, (h.y_valid s).ev, h.d_valid.ev] with i hy hd hx hp hq
  have ha0 := hq.nonneg hd
  have ha1 : 0 < a + 1 := by linarith
  have hball' : d ((a + 1)⁻¹ • y) 1 :=
    hq.mono (hq.smul _ hd) (by rw [abs_of_pos (by positivity), inv_mul_le_iff₀ ha1]; linarith)
  have h' := hx.2 _ ⟨hp.smul_mem _ hy, hball'⟩
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ ha1] at h'
  rw [abs_mul, abs_of_pos ha1]
  linarith

omit h in
private theorem add {x y z : Hy ℝ}
    (hx : x ≺₀[b] 1) (hy : y ≺₀[b] 1) (he : Ev (z = x + y)) :
    z ≺₀[b] 1 :=
  GRel.pre (b.of_bound (.of_abs_le (he.mono fun h => by rw [h])))
    (GRel.add hx hy)

omit h in
private theorem sub {x y z : Hy ℝ}
    (hx : x ≺₀[b] 1) (hy : y ≺₀[b] 1) (he : Ev (z = x - y)) :
    z ≺₀[b] 1 :=
  add hx (GRel.pre (b.of_bound (.neg .rfl)) hy) (by simpa [sub_eq_add_neg] using he)

/-- A functional killing affordable outputs (up to negligible errors) is
negligible. Induction hypothesis: also tests at level `j`. Pulling back
along the residual after a partial identity solve gains one test level. -/
private theorem detect (j : ℕ) (hj : j ≤ s) (m : Hy (Y × W →ₗ[ℝ] ℝ))
    (kill : ∀ x : Hy (Y × V), x ≲g[b, (χ s).prod c] 1 → m (L x) ≺₀[b] 1)
    (error : ∀ w : Hy W, w ≺₀g[b, e] 1 → m (0, w) ≺₀[b] 1)
    (bound : ∀ y : Hy Y, Ev ((χ s).mem y) →
      y ≲g[b, χ j] 1 → ∀ w : Hy W, w ≲g[b, e] 1 → m (y, w) ≲[b] 1)
    (test : ∀ y : Hy Y, Ev ((χ s).mem y) →
      y ≲g[b, χ j] 1 → m (L (y, 0)) ≺₀[b] 1) :
    ∀ g : Hy (Y × W), g ≲g[b, (χ s).prod e] 1 → m g ≺₀[b] 1 := by
  induction j generalizing m with
  | zero =>
    have annih (y : Hy Y) (hy : Ev ((χ s).mem y)) (hy' : y ≲g[b, χ 0] 1)
        (v : Hy V) (hv : v ≲g[b, c] 1) : m (L (y, v)) ≺₀[b] 1 := by
      refine add (test y hy hy') (kill (0, v) ?_) ?_
      · exact ((h.y_valid s).prod_iff h.c_valid).mpr ⟨(h.y_valid s).zero, hv⟩
      · exact .of_forall (by intro; rw [← map_add, ← map_add]; simp)
    have force (f : Hy Y) (hf : Ev ((χ s).mem f)) (hfd : f ≲g[b, d] 1) :
        m (f, 0) ≺₀[b] 1 := by
      refine h.shrinks (m.comp (LinearMap.inl ..)) ?_ ?_ f hf hfd
      · exact fun y hy hd => bound y hy (h.cheap hy hd) 0 h.e_valid.zero
      · intro g hg hd
        obtain ⟨y, v, hy, hy', hv, hres, he⟩ := h.contract hg hd
        refine ⟨g - (L (y, v)).1, ?_, hres, sub (annih y hy hy' v hv) (error _ he) ?_⟩
        · exact filter_all _ => (¡(h.y_valid s)).sub_mem ¡hg ¡(h.maps hy hv.mem)
        · refine .of_forall ?_
          intro
          simp only [LinearMap.comp_apply, LinearMap.inl_apply, ← map_sub]
          congr 1
          ext <;> simp
    intro g hg
    obtain ⟨hf, hw⟩ := ((h.y_valid s).prod_iff h.e_valid).mp hg
    obtain ⟨y, v, hy, hy', hv, hf', hw'⟩ := h.extras hw
    have hr := h.d_valid.sub (h.cost hf) hf'
    refine add (GRel.add (annih y hy hy' v hv) (error _ hw')) (force _ ?_ hr) ?_
    · exact filter_all _ => (¡(h.y_valid s)).sub_mem ¡(hf.mem) ¡(h.maps hy hv.mem)
    · refine .of_forall ?_
      intro
      rw [← map_add, ← map_add]
      congr 1
      ext <;> simp
  | succ j ih =>
    intro g hg
    -- pull back m by one force-correction step
    let n : Hy (Y × W →ₗ[ℝ] ℝ) :=
      m.comp (LinearMap.id - (L.comp (LinearMap.inl ..)).comp (LinearMap.fst ..))
    have maps_step {y : Hy Y} (hy : Ev ((χ s).mem y)) :
        Ev ((χ s).mem (y - (L (y, 0)).1)) := by
      have hv : Ev (c.mem 0) := filter_all _ => (¡(h.c_valid)).zero_mem
      exact filter_all _ => (¡(h.y_valid s)).sub_mem ¡hy ¡(h.maps hy hv)
    have eqn (z : Hy (Y × W)) (hz : z ≲g[b, (χ s).prod e] 1) :
        m z - n z ≺₀[b] 1 := by
      have hz' := (((h.y_valid s).prod_iff h.e_valid).mp hz).1
      have hm := kill (z.1, 0) (((h.y_valid s).prod_iff h.c_valid).mpr ⟨hz', h.c_valid.zero⟩)
      change m z - m (z - L (z.1, 0)) ≺₀[b] 1
      simpa using hm
    refine add (eqn g hg) (ih (by omega) n ?_ ?_ ?_ ?_ g hg) (.of_forall (by simp))
    · intro x hx
      obtain ⟨hy, hv⟩ := ((h.y_valid s).prod_iff h.c_valid).mp hx
      exact sub (kill x hx) (eqn _ (h.top hy hv)) (.of_forall (by simp))
    · intro w hw
      change m ((0, w) - L (0, 0)) ≺₀[b] 1
      simpa only [Prod.mk_zero_zero, map_zero, sub_zero] using error w hw
    · intro y hy hy' w hw
      obtain ⟨hf, hv⟩ := ((h.y_valid (j + 1)).prod_iff h.e_valid).mp (h.gain hj y hy hy')
      have hv' : w - (L (y, 0)).2 ≲g[b, e] 1 := by
        simpa [sub_eq_add_neg] using h.e_valid.add hw hv
      refine bound _ ?_ hf _ hv'
      exact maps_step hy
    · intro y hy hy'
      obtain ⟨hf, _⟩ := ((h.y_valid (j + 1)).prod_iff h.e_valid).mp (h.gain hj y hy hy')
      change m (L (y, 0) - L ((L (y, 0)).1, 0)) ≺₀[b] 1
      simp only [← map_sub, Prod.mk_sub_mk, sub_zero]
      refine test _ ?_ hf
      exact maps_step hy

/-- Lift at the top level with affordable cost. -/
theorem lifts : Gauge.Lifts b ((χ s).prod c) ((χ s).prod e) L := by
  refine Gauge.lifts_of_dual h.src h.tgt ?_ ?_ h.op.mem ?_
  · exact filter_all _ =>
      (¡(h.y_valid s)).complete_prod ¡(h.c_valid) ¡(h.y_complete) ¡(h.c_complete)
  · exact filter_all _ => fun _ h0 => Prod.ext ((¡(h.y_sep)) h0.1) ((¡(h.e_sep)) h0.2)
  · intro m hm kill
    have bd {R} [GRel R b] (y : Hy (Y × W)) (hy : GBound R ((χ s).prod e) y 1) :
        R (m y) 1 := by
      obtain ⟨a, hy, hb⟩ := hy
      exact GRel.pre (b.of_bound (.of_abs_le (filter_all _ =>
        ((¡hm) _ _ ¡hy).trans (le_abs_self _)))) hb
    refine h.detect s le_rfl m kill ?_ ?_ ?_
    · intro w hw
      exact bd _ (((h.y_valid s).prod_iff h.e_valid).mpr ⟨(h.y_valid s).zero, hw⟩)
    · intro y _ hy w hw
      exact bd _ (((h.y_valid s).prod_iff h.e_valid).mpr ⟨hy, hw⟩)
    · intro y _ hy
      exact kill _ (((h.y_valid s).prod_iff h.c_valid).mpr ⟨hy, h.c_valid.zero⟩)

end Peel

/-! ## The statement before passing to force-coordinates -/

/-- Tame inverse to the leading part, used to put force coordinates
on trial solutions. Top force order `s`, state one higher. The last
condition guarantees the energy-approximation trials (which we will
also take at high regularity) are among these trials. -/
structure Resolvent (b : Budget) (s : ℕ) (χ : Hy (ℕ → Gauge Y))
    (P U : Hy (Y → Y)) : Prop where
  linear : Ev (GLin (χ s) U)
  step {j : ℕ} {y : Hy Y} {a : Hy ℝ} : j ≤ s → Ev ((χ s).mem y) →
    y ≲g[b, χ j] a →
    U y ≲g[b, χ (j + 1)] a ∧ (y - P (U y)) ≲g[b, χ (j + 1)] a
  into {u : Hy Y} : Ev ((χ (s + 1)).mem u) → u ≲g[b, χ 1] 1 →
    Ev ((χ s).mem (P u)) → P u ≲g[b, χ 0] 1 →
    ∃ y : Hy Y, Ev ((χ s).mem y) ∧ y ≲g[b, χ 0] 1 ∧ Ev (U y = u)

/-- Hypotheses before adding controls and observations. -/
structure Tame (b : Budget) (s : ℕ) (χ : Hy (ℕ → Gauge Y))
    (d : Hy (Gauge Y)) (P : Hy (Y → Y)) : Prop where
  valid (j : ℕ) : EvValid (χ j)
  lower {j k : ℕ} {u : Hy Y} {a : Hy ℝ} :
    j ≤ k → u ≲g[b, χ k] a → u ≲g[b, χ j] a
  complete : Ev (χ s).Complete
  sep : Ev (χ s).Separated
  d_valid : EvValid d
  cost {y : Hy Y} : y ≲g[b, χ s] 1 → y ≲g[b, d] 1
  cheap {y : Hy Y} : Ev ((χ s).mem y) → y ≲g[b, d] 1 → y ≲g[b, χ 0] 1
  linear : Ev (GLin (χ (s + 1)) P)
  resolvent : ∃ U, Resolvent b s χ P U

/-- Full operator used with peel:
`(u,v) ↦ (P u + A v, O u + D v)`. -/
structure Engine (b : Budget) (s : ℕ) (χ : Hy (ℕ → Gauge Y))
    (c : Hy (Gauge V)) (e : Hy (Gauge W)) (d : Hy (Gauge Y))
    (P : Hy (Y → Y)) (A : Hy (V → Y)) (O : Hy (Y → W)) (D : Hy (V → W)) : Prop
    extends Tame b s χ d P where
  c_valid : EvValid c
  c_complete : Ev c.Complete
  e_valid : EvValid e
  e_sep : Ev e.Separated
  act : Runs b c (χ s) A
  observe : Ev (GLin (χ (s + 1)) O)
  read {u : Hy Y} {a : Hy ℝ} :
    Ev ((χ (s + 1)).mem u) → u ≲g[b, χ 1] a → O u ≲g[b, e] a
  aux : Runs b c e D

namespace Engine

variable {b : Budget} {s : ℕ} {χ : Hy (ℕ → Gauge Y)} {c : Hy (Gauge V)}
    {e : Hy (Gauge W)} {d : Hy (Gauge Y)} {P U : Hy (Y → Y)} {A : Hy (V → Y)}
    {O : Hy (Y → W)} {D : Hy (V → W)} (h : Engine b s χ c e d P A O D)

/-- Target approximately solved. Error tolerance is infinitesimal in
the energy norm on forces, negligible (relative to budget) on auxiliaries. -/
@[expose] def Matched (_h : Engine b s χ c e d P A O D) (f : Hy Y) (w : Hy W) : Prop :=
  ∃ (u : Hy Y) (v : Hy V), Ev ((χ (s + 1)).mem u) ∧ u ≲g[b, χ 1] 1 ∧
    Ev ((χ s).mem (P u)) ∧ v ≲g[b, c] 1 ∧
    f - (P u + A v) ≺₀g[d] 1 ∧
    w - (O u + D v) ≺₀g[b, e] 1

variable {f g : Hy Y} {w z : Hy W}

theorem Matched.add {h : Engine b s χ c e d P A O D} (hf : h.Matched f w) (hg : h.Matched g z) :
    h.Matched (f + g) (w + z) := by
  obtain ⟨u, v, hu, hu', hp, hv, hd, he⟩ := hf
  obtain ⟨x, y, hx, hx', hq, hy, hd', he'⟩ := hg
  have pl : Ev (P (u + x) = P u + P x) := filter_all _ => (¡(h.linear)).add ¡hu ¡hx
  refine ⟨u + x, v + y, ?_, (h.valid 1).add hu' hx', ?_, h.c_valid.add hv hy,
    (h.d_valid.add hd hd').congr ?_, (h.e_valid.add he he').congr ?_⟩
  · exact filter_all _ => (¡(h.valid (s + 1))).add_mem ¡hu ¡hx
  · filter_upwards [hp, hq, pl, (h.valid s).ev] with i hp hq pl v
    rw [pl]
    exact v.add_mem hp hq
  · filter_upwards [pl, h.act.linear, hv.mem, hy.mem] with i hp ha hv hy
    rw [hp, ha.add hv hy]
    abel
  · filter_upwards [h.observe, h.aux.linear, hu, hx, hv.mem, hy.mem] with i p q hu hx hv hy
    rw [p.add hu hx, q.add hv hy]
    abel

include h

theorem state {u : Hy Y} (hu : Ev ((χ (s + 1)).mem u)) (hu' : u ≲g[b, χ 1] 1)
    (hp : Ev ((χ s).mem (P u))) : h.Matched (P u) (O u) := by
  refine ⟨u, 0, hu, hu', hp, h.c_valid.zero,
    h.d_valid.zero.congr ?_, h.e_valid.zero.congr ?_⟩
  · filter_upwards [h.act.linear, h.c_valid.ev] with i p q
    simp [p.zero q]
  · filter_upwards [h.aux.linear, h.c_valid.ev] with i p q
    simp [p.zero q]

theorem control {v : Hy V} (hv : v ≲g[b, c] 1) : h.Matched (A v) (D v) := by
  have hp : Ev (P 0 = 0) := filter_all _ => (¡(h.linear)).zero ¡(h.valid (s + 1))
  refine ⟨0, v, ?_, (h.valid 1).zero, ?_, hv,
    h.d_valid.zero.congr ?_, h.e_valid.zero.congr ?_⟩
  · exact filter_all _ => (¡(h.valid (s + 1))).zero_mem
  · filter_upwards [hp, (h.valid s).ev] with i hp g
    rw [hp]; exact g.zero_mem
  · exact hp.mono fun hp => by simp [hp]
  · filter_upwards [h.observe, (h.valid (s + 1)).ev] with i p q
    simp [p.zero q]

omit h in
theorem Matched.transfer {h : Engine b s χ c e d P A O D} (hf : h.Matched f w)
    (hg : g - f ≺₀g[d] 1) (hz : z - w ≺₀g[b, e] 1) : h.Matched g z := by
  obtain ⟨u, v, hu, hu', hp, hv, hd, he⟩ := hf
  refine ⟨u, v, hu, hu', hp, hv, ?_, ?_⟩
  · simpa using h.d_valid.add hg hd
  · simpa using h.e_valid.add hz he

section Coordinates
variable (r : Resolvent b s χ P U)
include r

omit h in
private theorem run : Runs b (χ s) (χ (s + 1)) U where
  linear := r.linear
  bound hx := (r.step le_rfl hx.mem hx).1

variable {L : Hy (Y × V →ₗ[ℝ] Y × W)}

omit h r in
private theorem extend {X Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
    {p : Gauge X} {F : X → Z} (hp : p.Valid) (hF : GLin p F) :
    ∃ L : X →ₗ[ℝ] Z, ∀ x, p.mem x → L x = F x := by
  let f : hp.dom →ₗ[ℝ] Z :=
    { toFun := fun x => F x
      map_add' := fun x y => hF.add x.2 y.2
      map_smul' := fun a x => hF.smul a x.2 }
  obtain ⟨L, hL⟩ := f.exists_extend
  exact ⟨L, fun x hx => LinearMap.congr_fun hL ⟨x, hx⟩⟩

private def Coord (_h : Engine b s χ c e d P A O D) (_r : Resolvent b s χ P U)
    (L : Hy (Y × V →ₗ[ℝ] Y × W)) : Prop :=
  Ev (∀ y v, (χ s).mem y → c.mem v →
    L (y, v) = (P (U y) + A v, O (U y) + D v))

private theorem coord : ∃ L, h.Coord r L := by
  unfold Coord
  suffices Ev (∃ L : Y × V →ₗ[ℝ] Y × W, ∀ y v, (χ s).mem y → c.mem v →
      L (y, v) = (P (U y) + A v, O (U y) + D v)) from ev_exists.mp this
  filter_upwards [h.linear, h.observe, r.linear, (run r).maps, h.act.linear, h.aux.linear,
    (h.valid s).ev, h.c_valid.ev] with i hp ho hu hm ha hd hq hc
  obtain ⟨p, p'⟩ := extend hq (hp.comp hu hm)
  obtain ⟨o, o'⟩ := extend hq (ho.comp hu hm)
  obtain ⟨a, a'⟩ := extend hc ha
  obtain ⟨t, t'⟩ := extend hc hd
  refine ⟨(p.coprod a).prod (o.coprod t), fun y v hy hv => ?_⟩
  change (p y + a v, o y + t v) = _
  rw [p' y hy, a' v hv, o' y hy, t' v hv]

private theorem rematch (l : h.Coord r L)
    (hf : f ≲g[b, d] 1) (hm : h.Matched f w) :
    ∃ (y : Hy Y) (v : Hy V),
      Ev ((χ s).mem y) ∧ y ≲g[b, χ 0] 1 ∧ v ≲g[b, c] 1 ∧
      f - (L (y, v)).1 ≺₀g[d] 1 ∧ w - (L (y, v)).2 ≺₀g[b, e] 1 := by
  obtain ⟨u, v, hu, hu', hp, hv, hd, he⟩ := hm
  have hb : P u ≲g[b, d] 1 := by
    simpa using h.d_valid.sub (h.d_valid.sub hf (hd.bound.mono (Budget.base_le _)))
      (h.cost (h.act.bound hv))
  obtain ⟨y, hy, hy', eqn⟩ := r.into hu hu' hp (h.cheap hp hb)
  have hl : Ev (L (y, v) = (P u + A v, O u + D v)) := by
    filter_upwards [l, hy, hv.mem, eqn] with i l hy hv e
    rw [l _ _ hy hv, e]
  refine ⟨y, v, hy, hy', hv, hd.congr ?_, he.congr ?_⟩
  all_goals exact hl.mono fun h => by rw [h]

private theorem can_peel (l : h.Coord r L)
    (energy : ∀ f : Hy Y, Ev ((χ s).mem f) → Ev (d f 1) → h.Matched f 0)
    (extra : ∀ w : Hy W, w ≲g[b, e] 1 → ∃ f : Hy Y, f ≲g[b, d] 1 ∧ h.Matched f w) :
    Peel b s χ c e d L where
  y_valid := h.valid
  y_complete := h.complete
  y_sep := h.sep
  c_valid := h.c_valid
  c_complete := h.c_complete
  e_valid := h.e_valid
  e_sep := h.e_sep
  d_valid := h.d_valid
  cost := h.cost
  cheap := h.cheap
  top {y v a} hy hv := by
    obtain ⟨hu, hp⟩ := r.step le_rfl hy.mem hy
    have hf : P (U y) ≲g[b, χ s] a := by
      simpa using (h.valid s).sub hy (h.lower (by omega) hp)
    refine GBound.congr (x := (P (U y) + A v, O (U y) + D v))
      (((h.valid s).prod_iff h.e_valid).mpr ⟨(h.valid s).add hf (h.act.bound hv),
          h.e_valid.add (h.read hu.mem (h.lower (by omega) hu)) (h.aux.bound hv)⟩) ?_
    exact filter_all _ => ((¡l) _ _ ¡(hy.mem) ¡(hv.mem)).symm
  gain {j} hj y hy hy' := by
    obtain ⟨hu, hp⟩ := r.step hj.le hy hy'
    have hur : Ev ((χ (s + 1)).mem (U y)) := filter_all _ => (¡((run r).maps)) _ ¡hy
    refine GBound.congr (x := (y - P (U y), -O (U y))) (((h.valid _).prod_iff h.e_valid).mpr
      ⟨hp, h.e_valid.neg (h.read hur (h.lower (by omega) hu))⟩) ?_
    filter_upwards [l, h.act.linear, h.aux.linear, h.c_valid.ev, hy] with i l ha hd hc hy
    rw [l _ _ hy hc.zero_mem, ha.zero hc, hd.zero hc]
    simp
  contract {f} hf hd := by
    obtain ⟨y, v, hy, hy', hv, hf', hw⟩ := h.rematch r l (.of_ball hd) (energy f hf hd)
    refine ⟨y, v, hy, hy', hv, ?_, ?_⟩
    · exact (h.d_valid.little_one.mp hf') _ (by norm_num)
    · simpa using h.e_valid.neg hw
  extras {w} hw := by
    obtain ⟨f, hf, hm⟩ := extra w hw
    obtain ⟨y, v, hy, hy', hv, hf', hw⟩ := h.rematch r l hf hm
    refine ⟨y, v, hy, hy', hv, ?_, hw⟩
    simpa using h.d_valid.sub hf (hf'.bound.mono (Budget.base_le _))

end Coordinates

/-- High regularity resolution under approximate solvability in energy cost.
For auxiliary targets alone we allow affordable (even large) force error. -/
theorem solve
    (energy : ∀ f : Hy Y, Ev ((χ s).mem f) → Ev (d f 1) → h.Matched f 0)
    (extra : ∀ w : Hy W, w ≲g[b, e] 1 → ∃ f : Hy Y, f ≲g[b, d] 1 ∧ h.Matched f w)
    {R} [GRel R b] {a : Hy ℝ} (hf : GBound R (χ s) f a) (hw : GBound R e w a) :
    ∃ (u : Hy Y) (v : Hy V),
      GBound R (χ (s + 1)) u a ∧ GBound R c v a ∧
      Ev (P u + A v = f) ∧ Ev (O u + D v = w) := by
  obtain ⟨U, r⟩ := h.resolvent
  obtain ⟨L, l⟩ := h.coord r
  obtain ⟨x, hx, hx'⟩ := (h.can_peel r l energy extra).lifts.lift (y := (f, w))
    (((h.valid s).prod_iff h.e_valid).mpr ⟨hf, hw⟩)
  obtain ⟨hy, hv⟩ := ((h.valid s).prod_iff h.c_valid).mp hx
  refine ⟨_, _, (run r).pass hy, hv, ev_and.mp ?_⟩
  filter_upwards [hy.mem, hv.mem, l, hx'] with i hy hv l' hx'
  exact Prod.mk.inj ((l' _ _ hy hv).symm.trans hx')

end Engine

/-! ## Taking finitely many chambers -/

variable {ι : Type*}

omit [AddCommGroup Y] [Module ℝ Y] in
theorem cell_mem {p : ι → Gauge Y} {x : ι → Y} (hx : (Gauge.pi p).mem x) (i : ι) :
    (p i).mem (x i) :=
  let ⟨_, h⟩ := hx
  ⟨_, h.2 i⟩

variable {R : Hy ℝ → Hy ℝ → Prop}

omit [AddCommGroup Y] [Module ℝ Y] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.slot {p : Hy (ι → Gauge Y)} {x : Hy (ι → Y)} {a : Hy ℝ}
    (hx : GBound R (Gauge.pi p) x a) (i : ι) : GBound R (p i) (x i) a :=
  hx.map (.of_forall fun _ h => h.2 i)

omit [AddCommGroup Y] [Module ℝ Y] in
theorem ev_slot {p : Hy (ι → Gauge Y)} {x : Hy (ι → Y)}
    (hx : Ev ((Gauge.pi p).mem x)) (i : ι) : Ev ((p i).mem (x i)) :=
  hx.mono fun h => cell_mem h i

variable [Finite ι]

theorem pile_ev {P : Hy (ι → Prop)} (h : ∀ i : ι, Ev (P i)) : Ev (∀ i, P i) := by
  exact Filter.eventually_all.mpr h

theorem pile_mem {p : ι → Gauge Y} (hp : ∀ i, (p i).Valid) {x : ι → Y}
    (h : ∀ i, (p i).mem (x i)) : (Gauge.pi p).mem x := by
  choose a ha using h
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddAbove
  exact ⟨max 0 c, le_max_left .., fun i =>
    (hp i).mono (ha i) ((hc (Set.mem_range_self i)).trans (le_max_right ..))⟩

theorem pile_valid {p : Hy (ι → Gauge Y)} (hp : ∀ i : ι, EvValid (p i)) :
    EvValid (Gauge.pi p) :=
  filter_all _ => Gauge.pi_valid ¡(pile_ev hp)

theorem pile {b} [GRel R b] [Nonempty ι]
    {p : Hy (ι → Gauge Y)} {x : Hy (ι → Y)} {a : Hy ℝ}
    (hp : ∀ i : ι, EvValid (p i)) (h : ∀ i : ι, GBound R (p i) (x i) a) :
    GBound R (Gauge.pi p) x a := by
  refine (gbound_pi_iff (pile_ev hp)).mpr fun k => ?_
  have : ∃ i : ι, Ev (k = i) := by
    by_contra! hn
    have : Ev (∀ i, k ≠ i) := pile_ev (fun i => ev_not.mpr (hn i))
    obtain ⟨_, ht⟩ := this.exists_point
    exact ht _ rfl
  obtain ⟨i, hi⟩ := this
  exact (h i).map (hi.mono fun he => by rw [he]; simp)

theorem pile_complete {p : ι → Gauge Y} (hp : ∀ i, (p i).Valid)
    (h : ∀ i, (p i).Complete) : (Gauge.pi p).Complete := by
  intro f hf hc
  have step (i : ι) :
      ∃ x, (p i).mem x ∧ (p i).Tendsto (fun n => f n i) Filter.atTop x := by
    apply h i _ (fun n => cell_mem (hf n) i)
    intro ε he
    obtain ⟨N, hN⟩ := hc ε he
    exact ⟨N, fun j hj k hk => (hN j hj k hk).2 i⟩
  choose x hx ht using step
  refine ⟨x, pile_mem hp hx, fun ε he => ?_⟩
  have : ∀ᶠ n in Filter.atTop, ∀ i, p i (f n i - x i) ε :=
    Filter.eventually_all.mpr fun i => ht i ε he
  exact this.mono fun _ h => ⟨he.le, h⟩

theorem pile_linear {p : Hy (ι → Gauge Y)} {P : Hy (ι → Y → W)}
    (h : ∀ i : ι, Ev (GLin (p i) (P i))) :
    Ev (GLin (Gauge.pi p) (fun u i => P i (u i))) := by
  filter_upwards [pile_ev h] with k hk
  exact ⟨fun hx hy => funext fun i => (hk i).add (cell_mem hx i) (cell_mem hy i),
    fun a _ hx => funext fun i => (hk i).smul a (cell_mem hx i)⟩

variable [Nonempty ι]

theorem Tame.pi {b} {s : ℕ} {χ : Hy (ι → ℕ → Gauge Y)}
    {d : Hy (ι → Gauge Y)} {P : Hy (ι → Y → Y)}
    (h : ∀ i : ι, Tame b s (χ i) (d i) (P i)) :
    Tame b s (fun j => Gauge.pi (fun i => χ i j)) (Gauge.pi d) (fun u i => P i (u i)) where
  valid j := pile_valid fun i => (h i).valid j
  lower hj hu := pile (fun i => (h i).valid _) fun i => (h i).lower hj (hu.slot i)
  complete := by
    filter_upwards [pile_ev (fun i => (h i).valid s), pile_ev (fun i => (h i).complete)]
      with k hk hk'
    exact pile_complete hk hk'
  sep := by
    filter_upwards [pile_ev (fun i => (h i).sep)] with k hk
    exact fun _ h => funext fun i => hk i (h.2 i)
  d_valid := pile_valid fun i => (h i).d_valid
  cost hu := pile (fun i => (h i).d_valid) fun i => (h i).cost (hu.slot i)
  cheap hu hd := pile (fun i => (h i).valid _) fun i => (h i).cheap (ev_slot hu i) (hd.slot i)
  linear := pile_linear fun i => (h i).linear
  resolvent := by
    choose U hr using fun i => (h i).resolvent
    refine ⟨fun y i => U i (y i), pile_linear ?_, ?_, ?_⟩
    · exact fun i => (hr i).linear
    · intro j y a hj hy ha
      have h' (i : ι) := (hr i).step hj (ev_slot hy i) (ha.slot i)
      exact ⟨pile (fun i => (h i).valid _) fun i => (h' i).1,
        pile (fun i => (h i).valid _) fun i => (h' i).2⟩
    · intro u hu hu' hp hp'
      choose y hy hy' hy'' using fun i => (hr i).into (ev_slot hu i) (hu'.slot i)
        (ev_slot hp i) (hp'.slot i)
      refine ⟨fun i => y i, ?_, pile (fun i => (h i).valid _) hy', ?_⟩
      · filter_upwards [pile_ev (fun i => (h i).valid s), pile_ev hy] with k hk hk'
        exact pile_mem hk hk'
      · filter_upwards [pile_ev hy''] with k hk
        exact funext hk

end PRS.Outward.Exact

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
