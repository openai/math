module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumSetup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring

/-!
# Estimates for a fixed panel: ordinary constants

We use the wiring estimates of `Stab.Ha`: cubical estimates, including
in particular two-point estimates, and a Taylor estimate for changing the
field carried to a fixed panel. On a compact set of legal field jets, we
record ordinary uniform bounds. We will subsequently transfer these to
our panels, which need not be standard at level 0.

See `exists_cubeBound` and `exists_squareBound`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section

open Stab Ultra Param Ha EAlg WJ Feas Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

open Ground (Iso)
open Ha.Wiring

local notation "U" => Ground G
local notation "J" => Jet1 G

/-- Compact constraint set on the input jets. -/
structure Seat (K : Set J) : Prop where
  cp : IsCompact K
  good : ∀ z ∈ K, Reduced.Good z.1

structure Seated (K : Set J) (s : Scene) (T : Set ℝ) (f : U) : Prop where
  cd : OneNear (s.region T) f
  mem : ∀ y ∈ s.region T, f.j1.uncurry y ∈ K

/-- A direction of size Z on all sensors. -/
structure Key (s : Scene) (T : Set ℝ) (m : U) (Z : ℝ) : Prop where
  cd : OneNear (s.region T) m
  size : ∀ y ∈ s.region T, ‖m.j1.uncurry y‖ ≤ Z

/-- For each output order and box dimension, the environment and
direction cubes are bounded by a power of the input bound. -/
def CubeBound (s : Scene) (K : Set J) (k d n : ℕ) : Prop :=
  ∀ T, Time s.setup.span T →
  ∀ (b : Box) (f : Cu U), b.dim = d → b.At (Seated K s T f) →
  ∀ M : ℝ, 2 ≤ M →
    (∀ y ∈ s.region T, Gauge.ofNorm.box b (f.j1.uncurry y) M) →
  ∀ (m : U) (Z : ℝ), 0 ≤ Z → Key s T m Z →
    (Iso k T).box b (s.env f) (M ^ n) ∧
    (Iso k T).box b (s.denv f m) (M ^ n * Z)

/-- Taylor estimate in one direction. -/
def SquareBound (s : Scene) (K : Set J) (k : ℕ) (C : ℝ) : Prop :=
  0 < C ∧ ∀ T, Time s.setup.span T →
    ∀ f, Seated K s T f →
    ∀ Z, 0 < Z → Z ≤ C⁻¹ → ∀ m, Key s T m Z →
      Iso k T (s.env (f + m) - s.env f - s.denv f m) (C * Z^2)

section

variable {s : Scene} {b : Hy Box}

private lemma fixed_mix (hs : Panel s) (hd : Std 0 b.dim) (k : ℕ) (B : Budget) :
    Mix B b k s.setup s :=
  let ⟨_, hp⟩ := hs.per
  Mix.fixed hd (hs.shape.of_le le_top) hp

variable [Wiring.API] {K : Set J} {T : Hy (Set ℝ)}

private lemma ready_cube (hs : Panel s) (hk : Seat K) (hd : Std 0 b.dim)
    {u : HC U} (hu : Ev (b.At (Seated K s T u))) :
    CReady orthodox b T s (s.region T) u := by
  obtain ⟨L, hL, e⟩ := ((fixed_mix hs hd 0 _).envBase_safe (R := s.region T)).compact
  refine ⟨.of_forall (fun _ => Subset.rfl), _, hL.prod hk.cp, fun y hy => ?_, ?_⟩
  · exact Reduced.C_cd contDiffAt_id (hk.good _ hy.2)
  · filter_upwards [hu, e] with i t g _ p z hz using ⟨g p z hz, (t p).mem z hz⟩

private lemma ready_point (hs : Panel s) (hk : Seat K)
    {u : Hy U} (hu : Ev (Seated K s T u)) : PointReady orthodox T s u := by
  obtain ⟨L, hL, c, e⟩ := (ready_cube hs hk (b := default) (.const _) (u := u)
    (hu.mono fun h _ _ => h)).safe
  refine ⟨hu.mono (·.cd), _, hL, c, ?_⟩
  exact e.mono fun h => h.vertex (Finset.empty_subset _)

end

private lemma poly_cap {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}
    {x : Hy E} {M r : Hy ℝ} (hp : EvValid p) (hM : Ev (2 ≤ M)) (hr : Ev (0 ≤ r))
    (h : x ≲g[Budget.poly 0 M, p] r) : Ev (p x (M ^ fresh 0 * r)) := by
  obtain ⟨C, v, -, e⟩ := hp.out h
  obtain ⟨d, s, g⟩ := (Budget.bound_one _).mp v
  filter_upwards [hp, hM, hr, e, g, huge_fresh _ s] with i cp m l a q t
  rw [abs_of_nonneg l] at a
  refine cp.mono a (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (q.trans ?_)) l)
  rw [max_eq_right m, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans m) t.le

private lemma pointTouch {s : Hy Scene} {T : Hy (Set ℝ)} {m : Hy U} {Z : Hy ℝ}
    (h : Ev (Key s T m Z)) (B : Budget) : PointTouch B (s.region T) m Z :=
  ⟨h.mono (·.cd), fun _ hz => .of_le (.of_forall (norm_nonneg _))
    ((h.and hz).mono fun e => e.1.size _ e.2)⟩

section
variable [Wiring.API] {s : Scene} {K : Set J}

lemma exists_cubeBound (hs : Panel s) (hk : Seat K) (k d : ℕ) :
    ∃ n, CubeBound s K k d n := by
  suffices Ev (CubeBound s K k d (fresh 0)) from
    let ⟨_, h⟩ := this.exists_point
    ⟨_, h⟩
  unfold CubeBound
  repeat ((first | apply ev_forall.mpr | apply ev_imp.mpr); intro)
  rename_i T hT b f hd hf M hM e m Z hZ hm
  have db : Std 0 b.dim := (Std.const d).congr (hd.mono Eq.symm)
  let B := Budget.poly 0 M
  have mix := fixed_mix hs db k B
  have ready := ready_cube hs hk db hf
  have t : Touch B b (s.region T) f 1 := by
    refine ⟨hf.mono (fun h _ p => (h p).cd), fun y hy =>
      ⟨M, (e.and hy).mono fun l => l.1 _ l.2, (Budget.bound_one _).mpr ?_⟩⟩
    refine ⟨1, .const _, ?_⟩
    filter_upwards [hM] with i m
    rw [max_eq_right m, Real.rpow_one, abs_of_nonneg (zero_le_two.trans m)]
  have ok : EvValid ((Iso k T (E := Ambient)).box b) :=
    (EvValid.box (.of_forall Ground.Iso_valid) b)
  have a := poly_cap ok hM (.of_forall zero_le_one) (mix.env ready t hT)
  simp only [mul_one] at a
  exact a.and (poly_cap ok hM hZ (mix.denv ready t (pointTouch hm B).touch hT))

omit [API] in
private lemma Key.normalize {T : Set ℝ} {m : U} {Z : ℝ}
    (h : Key s T m Z) (hp : 0 < Z) : Key s T (Z⁻¹ • m) 1 where
  cd := h.cd.smul _
  size y hy := by
    rw [Ground.j1_smul]
    change ‖Z⁻¹ • m.j1.uncurry y‖ ≤ _
    rw [norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ hp, mul_one]
    exact h.size y hy

omit [API] in
private lemma fresh_cap {E : Type} [AddCommGroup E] [Module ℝ E] {p : Hy (Gauge E)}
    {x : Hy E} {r : Hy ℝ} (hp : EvValid p) (hr : Ev (0 ≤ r))
    (h : x ≲g[Budget.level 0, p] r) : Ev (p x (fresh 0 * r)) := by
  obtain ⟨C, v, -, e⟩ := hp.out h
  obtain ⟨D, std, b⟩ := (Budget.bound_one _).mp v
  filter_upwards [hp, hr, e, b, huge_fresh _ std] with i cp l a q t
  rw [abs_of_nonneg l] at a
  exact cp.mono a (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (q.trans t.le)) l)

lemma exists_squareBound (hs : Panel s) (hk : Seat K) (k : ℕ) :
    ∃ C, SquareBound s K k C := by
  let L : Hy ℝ := fresh 0
  have H : Huge 0 L := huge_fresh
  have lpos := H 0 (.const _)
  suffices Ev (SquareBound s K k L) from
    let ⟨_, h⟩ := this.exists_point
    ⟨_, h⟩
  unfold SquareBound
  refine lpos.and ?_
  repeat ((first | apply ev_forall.mpr | apply ev_imp.mpr); intro)
  rename_i T hT f hf Z hp hz m hm
  let B := Budget.level 0
  have hz' : Z ≺[B] 1 := by
    apply Budget.infinitesimal_level_iff.mpr
    intro e se pos
    filter_upwards [hp, hz, lpos, pos, H _ (se.map (·⁻¹))] with i p z l u g
    rw [abs_of_pos p]
    exact z.trans_lt ((inv_lt_comm₀ l u).mpr g)
  have t := pointTouch (m := Z⁻¹ • m) ((hm.and hp).mono fun g => g.1.normalize g.2) B
  have e := (fixed_mix hs (b := default) (.const _) k B).env_taylor hT
    (ready_point hs hk hf) t hz' 0
  refine fresh_cap (.of_forall Ground.Iso_valid) (.of_forall (sq_nonneg _)) (e.congr ?_)
  filter_upwards [hp] with i p
  refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ rfl) ?_
  · refine congrArg₂ orthodox.env ?_ (congrArg (f + ·) (smul_inv_smul₀ p.ne' _))
    simp only [smul_zero, add_zero]
  · exact (orthodox.denv_smul ..).symm.trans (congrArg _ (smul_inv_smul₀ p.ne' _))

end

/-! ## Transfer

From here on our constants (including the derivative order)
can be standard at level YY instead of fully standard.
We are interested in both YY-bounded estimates and estimates with
subpower losses. We work for budgets closed under YY-powers.
-/

/-- Uniform compactness in an open set. -/
lemma bank_warm {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    (S : Hy (Set E)) {P : E → Prop} (o : IsOpen {x | P x})
    (h : ∀ x : Hy E, Ev (x ∈ S) → Warm P x) :
    ∃ K : Hy (Set E), Std YY K ∧ Ev (IsCompact K ∧ K ⊆ {x | P x} ∧ S ⊆ K) := by
  obtain ⟨_, ⟨r, sr, rb⟩, -, e⟩ := Budget.uniform lim (· ∈ S) (‖·‖) (fun _ => 1)
    (fun x hx => (h x hx).lim)
  have away (z : Hy (E × E)) (hz : Ev (z.1 ∈ S ∧ ¬ P z.2)) :
      1 ≲[lim] dist z.2 z.1 := by
    by_contra near
    simp only [dist_eq_norm_sub] at near
    have w := (h z.1 hz.left).perturb near
    exact ev_not.mp hz.right (w.of_isOpen (.const _) (.of_forall o))
  obtain ⟨_, ⟨d, sd, db⟩, -, a⟩ := Budget.uniform lim (fun z : E × E => z.1 ∈ S ∧ ¬P z.2)
    (fun _ => 1)
    (fun z => dist z.2 z.1) away
  let F (r d : ℝ) := Metric.closedBall (0:E) r ∩ ⋂ y : {y // ¬P y},
    {x | 1 ≤ d * dist y.val x}
  refine ⟨_, sr.map₂ sd F, ?_⟩
  filter_upwards [rb, db, e, a] with i r' d' e' a'
  refine ⟨(isCompact_closedBall ..).inter_right (isClosed_iInter fun y =>
    isClosed_le continuous_const (continuous_const.mul (continuous_const.dist continuous_id))),
    fun x hx => ?_, fun x hx => ?_⟩
  · show P x
    by_contra n
    have : 1 ≤ d * dist x x := mem_iInter.mp hx.2 ⟨x, n⟩
    norm_num at this
  · simp only [abs_one, mul_one, abs_norm] at e'
    refine ⟨mem_closedBall_zero_iff.mpr ((e' _ hx).trans ((le_abs_self _).trans r')),
      mem_iInter.mpr fun y => ?_⟩
    have b := a' (x, y.val) ⟨hx, y.property⟩
    rw [abs_one, abs_of_nonneg dist_nonneg] at b
    exact b.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans d') dist_nonneg)

/-- The short closed slab containing an event. -/
def bay (s : Scene) (x : V 4) : Set ℝ :=
  let t := slabNo s.setup.span (x 0) * s.setup.span
  Icc t (t+s.setup.span)

namespace Panel

variable {s : Scene} (p : Panel s)
include p

lemma time (x : V 4) : Time s.setup.span (bay s x) :=
  ⟨.Icc (lt_add_of_pos_right _ p.shape.span_pos), .Icc p.shape.span_pos _ _⟩

lemma mem (x : V 4) : x 0 ∈ bay s x :=
  Ico_subset_Icc_self ((slabNo_eq_iff p.shape.span_pos).mp rfl)

lemma dist {x y : V 4} (hy : y ∈ s.region (bay s x)) :
    |y 0 - x 0| ≤ s.setup.span := by
  obtain ⟨xl, xu⟩ := p.mem x
  obtain ⟨yl, yu⟩ := hy.2
  exact abs_le.mpr ⟨by linarith only [xu, yl], by linarith only [yu, xl]⟩

end Panel

namespace Fixed

variable {s : Hy Scene} (p : Fixed s)
variable {x y : Hy (V 4)}
include p

lemma ear (hy : Ev (y ∈ s.region (bay s x))) : InEar x y := by
  refine ⟨?_, (hy.and p.panel).mono fun e => e.2.sensor _ e.1.1⟩
  apply Budget.Bound.trans _ (p.std.map fun s => s.setup.span).level_bound
  exact Budget.Bound.of_abs_le ((hy.and p.panel).mono fun e =>
    (e.2.dist e.1).trans (le_abs_self _))

/-- All the fields of a ready family are sensed in one seat. -/
lemma seat {ι : Type} [Nonempty ι] (ok : Hy (ι → Prop)) (f : Hy (ι → Fld))
    (h : ∀ i : Hy ι, Ev (ok i) → ReadyAt (f i) x) :
    ∃ K : Hy (Set J), Std YY K ∧ Ev (Seat K) ∧
      Ev (∀ i, ok i → Seated K s (bay s x) (Ground.curry (f i))) := by
  let R : Hy (Set (V 4)) := s.region (bay s x)
  let S : Hy (Set J) := {z | ∃ i, ok i ∧ ∃ y ∈ R, j1 (f i) y = z}
  have openSet : IsOpen {z : J | Reduced.Good z.1} :=
    Reduced.isOpen_good.preimage continuous_fst
  have warm (z : Hy J) (hz : Ev (z ∈ S)) : Warm (fun z : J => Reduced.Good z.1) z := by
    obtain ⟨i, hi⟩ := ev_exists.mp hz
    obtain ⟨y, hy⟩ := ev_exists.mp hi.right
    have t := h i hi.left y (p.ear hy.left)
    exact (warm_preimage (.const Prod.fst) (.of_forall continuous_fst)
      t.lim t.good).congr hy.right
  obtain ⟨K, sk, e⟩ := bank_warm S openSet warm
  refine ⟨K, sk, e.mono (fun g => ⟨g.1, fun _ h => g.2.1 h⟩), ev_forall.mpr fun i =>
    ev_imp.mpr fun hi => ?_⟩
  have cd : Ev (∀ y ∈ R, ContDiffAt ℝ 1 (f i) y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => (h i hi y (p.ear hy)).cd
  filter_upwards [cd, e, hi] with j c t g
  refine ⟨?_, fun y hy => ?_⟩
  · intro y hy; rw [Ground.uncurry_curry]; exact c y hy
  · rw [Ground.uncurry_j1, Ground.uncurry_curry]
    exact t.2.2 ⟨i, g, y, hy, rfl⟩

end Fixed

structure Tap (B : Budget) (r : Hy ℝ) (m : Hy Fld) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < r)
  cd (y : Hy (V 4)) : InEar x y → Ev (ContDiffAt ℝ 1 m y)
  size (y : Hy (V 4)) : InEar x y → ‖j1 m y‖ ≲[B] r

namespace Fixed

variable {s : Hy Scene} (p : Fixed s) {B : Budget} {r : Hy ℝ}
variable {k : Hy ℕ} {m : Hy Fld} {x : Hy (V 4)}
include p

lemma key (h : Tap B r m x) :
    ∃ Z : Hy ℝ, Z ≲[B] r ∧ Ev (0 < Z) ∧ Ev (Key s (bay s x) (Ground.curry m) Z) := by
  let R : Hy (Set (V 4)) := s.region (bay s x)
  obtain ⟨C, v, pos, e⟩ := B.uniform (· ∈ R) (‖j1 m ·‖) (fun _ => r)
    (fun y hy => h.size y (p.ear hy))
  refine ⟨C*r, ((B.bound_one.mpr v).mul_left .rfl),
    (pos.and h.pos).mono (fun g => mul_pos g.1 g.2), ?_⟩
  have cd : Ev (∀ y ∈ R, ContDiffAt ℝ 1 m y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => h.cd y (p.ear hy)
  filter_upwards [cd, e, h.pos] with i c e' g
  refine ⟨?_, fun y hy => ?_⟩
  · intro y hy; rw [Ground.uncurry_curry]; exact c y hy
  · rw [Ground.uncurry_j1, Ground.uncurry_curry]
    simpa only [abs_norm, abs_of_pos g] using e' y hy

variable [Wiring.API]

def recv (s : Scene) (f : Fld) := s.env (Ground.curry f)
def vary (s : Scene) (f m : Fld) := s.denv (Ground.curry f) (Ground.curry m)

/-- Cubical estimate for the fixed panel, at any event. -/
lemma box (Bpow : B.StdPowers YY) (sk : Std YY k)
    {b : Hy Box} (hd : Std YY b.dim) {f : HC Fld}
    (hf : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) → ReadyAt (vertex a f) x)
    (hj : ∀ y : Hy (V 4), InEar x y → j1 f y ≲g[B, Gauge.ofNorm.box b] 1)
    (hm : Tap B r m x) :
    recv s f ≲g[B, (Iso k (bay s x)).box b] 1 ∧
    vary s f m ≲g[B, (Iso k (bay s x)).box b] r := by
  obtain ⟨K, t, seatK, seated⟩ := p.seat (· ⊆ b.axes) (vertex · f) hf
  obtain ⟨Z, z, zp, vz⟩ := p.key hm
  have opt : Std YY (CubeBound s K k b.dim) := by ustd [p.std, t, sk, hd]
  obtain ⟨n, sn, c⟩ := opt.ev_exists.mp
    ((p.panel.and seatK).mono fun e => exists_cubeBound e.1 e.2 _ _)
  have evn : EvValid ((Gauge.ofNorm (E := J)).box b) :=
    EvValid.box (.of_forall Gauge.ofNorm_valid) b
  obtain ⟨A, a, -, size⟩ := evn.uniform_const (· ∈ s.region (bay s x)) (fun y => j1 f y) 1
    (fun y hy => hj y (p.ear hy))
  let L : Hy ℝ := max 2 A ^ n
  have pay : L ≲[B] 1 :=
    B.bound_one.mpr (Bpow.pow_ok sn (B.max_ok (B.const _) (B.bound_one.mp a)))
  suffices h : Ev (((Iso k (bay s x)).box b) (recv s f) L ∧
                   ((Iso k (bay s x)).box b) (vary s f m) (L * Z)) from
    ⟨⟨_, h.left, pay⟩, ⟨_, h.right, pay.mul_left z⟩⟩
  filter_upwards [p.panel, c, seated, vz, zp, evn, size] with i g c' w h z' v e
  refine c' _ (g.time _) b (Ground.curry f) rfl ?_ _ (le_max_left ..) ?_ _ _ z'.le h
  · intro _ ht
    simpa only [vertex_bits] using w _ ht
  · intro y hy
    simp only [Ground.uncurry_j1, Ground.uncurry_curry]
    exact v.mono (e y hy) (le_max_right ..)

/-- Square estimate over the short slab. -/
lemma square (Bpow : B.StdPowers YY) (sk : Std YY k)
    {f : Hy Fld} (hf : ReadyAt f x) (hm : Tap B r m x) (tiny : r ≺[B] 1) :
    (recv s (f + m) - recv s f - vary s f m) ≲g[B, Iso k (bay s x)] r ^ 2 := by
  obtain ⟨K, t, e, seat⟩ := p.seat (fun _ : Unit => True) (fun _ => f) (fun _ _ => hf)
  obtain ⟨Z, z, zp, vz⟩ := p.key hm
  have opt : Std YY (SquareBound s K k) := by ustd [p.std, t, sk]
  obtain ⟨C, sc, c⟩ := opt.ev_exists.mp ((p.panel.and e).mono fun g =>
    exists_squareBound g.1 g.2 _)
  have zt : Z ≺[lim] 1 := fun e => tiny ((e.mono Bpow.level_le).trans z)
  have lt := Budget.infinitesimal_level_iff.mp zt _ (sc.map (·⁻¹))
    (c.mono fun g => inv_pos.mpr g.1)
  refine ⟨C * Z^2, ?_, ?_⟩
  · filter_upwards [p.panel, c, seat, zp, lt, vz] with i g e' h z' lt' v
    have ca : Ground.curry (f + m) = Ground.curry f + Ground.curry m := rfl
    simp only [recv, vary, ca]
    exact e'.2 _ (g.time x) (Ground.curry f) (h () trivial) _ z' ((le_abs_self _).trans lt'.le)
      (Ground.curry m) v
  · simp only [sq]
    exact (B.bound_one.mpr (Bpow.std_ok sc)).mul_left (z.mul z)

end Fixed

/-! ### Two fields on one short slab -/

namespace Switch

/-- Clip the comparison length to one. -/
def width (a : ℝ) := if a ∈ Ioc 0 1 then a else 1

lemma band (a) : width a ∈ Ioc 0 1 := by
  unfold width
  split
  · assumption
  · exact ⟨one_pos, le_rfl⟩

lemma width_le {a} (h : 0 < a) : width a ≤ a := by
  unfold width
  split
  · exact le_rfl
  · exact le_of_not_gt fun e => ‹a ∉ Ioc 0 1› ⟨h, e.le⟩

def dot : Box := ⟨∅, fun _ => 1, fun _ => one_pos, fun _ => le_rfl⟩

def edge (a : ℝ) : Box :=
  dot.extend 0 (width a) (band a).1 (band a).2

lemma dim (a) : (edge a).dim = 1 := by simp [Box.dim, edge, Box.extend, dot]

variable {E F : Type}

def pair (x y : E) : Cu E := cjoin 0 x y

lemma vertex_pair (x y : E) (z : Finset ℕ) :
    vertex z (pair x y) = if 0 ∈ z then y else x := rfl

lemma pair_map [CIdx] (f : E → F) (x y : E) :
    f (pair x y) = pair (f x) (f y) :=
  apply_ite f ..

variable {a r : Hy ℝ} {B : Budget} [AddCommGroup F] [Module ℝ F]

lemma edge_box {p : Hy (Gauge F)} (hp : EvValid p) (f : Hy (E → F))
    {x y : Hy E} :
    f (pair x y) ≲g[B, p.box (edge a)] r ↔
      f x ≲g[B, p] r ∧ (f y - f x) ≲g[B, p] r * width a := by
  simp only [pair_map]
  unfold pair edge
  rw [hp.box_cjoin_iff (.of_forall (Finset.notMem_empty _))]
  exact ⟨fun ⟨v, w⟩ => ⟨v.of_const_box, w.of_const_box⟩,
    fun ⟨v, w⟩ => ⟨v.const_box hp dot, w.const_box hp dot⟩⟩

end Switch

section
variable {B : Budget} {x : Hy (V 4)} {f g : Hy Fld}

lemma ready_congr (h : ReadyAt f x) (e : Ev (f = g)) : ReadyAt g x := by
  intro y hy
  refine ⟨?_, Budget.Bound.trans ?_ (h y hy).lim, (h y hy).good.congr
    (e.mono fun v => congrFun v _)⟩
  · filter_upwards [e, (h y hy).cd] with i e c
    exact e ▸ c
  · exact Budget.Bound.of_ev_eq (e.mono fun v => congrArg (fun f => ‖j1 f y‖) v.symm)

lemma Tap.zero : Tap B 1 0 x where
  pos := .of_forall one_pos
  cd _ _ := .of_forall contDiffAt_const
  size y _ := by
    refine Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
    intro
    have z : grad (0 : Fld) y = 0 := by
      funext i
      simp [grad, pd]
    simp [j1, z]

end

namespace Fixed

variable {B : Budget} {a r : Hy ℝ} {k : Hy ℕ}
variable {s : Hy Scene} (p : Fixed s) {f g m : Hy Fld} {x : Hy (V 4)}
include p

lemma from_iso {u : Hy (Ground Ambient)}
    (c : Ev (ContDiff ℝ ∞ u.uncurry)) (g : u ≲g[B, Iso k (bay s x)] r) :
    JetAt B k r u.uncurry x := by
  have ck : Ev (ContDiff ℝ k u.uncurry) := c.mono fun d => d.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨v, h, b⟩ := g
  refine ⟨ck.mono (·.contDiffAt), Budget.Bound.trans ?_ b⟩
  apply Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
  filter_upwards [ck, h, p.panel] with i d e v
  exact ((Ground.Iso_jnorm_iff (v.time x).len (fun _ _ _ => d.contDiffAt)).mp e).2 x (v.mem x)

lemma recv_cd : Ev (ContDiff ℝ ∞ (recv s f).uncurry) :=
  p.panel.mono fun g => g.room _

lemma vary_cd : Ev (ContDiff ℝ ∞ (vary s f m).uncurry) :=
  p.panel.mono fun g => g.dir _ _

variable [Wiring.API] (hp : B.StdPowers YY) (sk : Std YY k)
include hp sk

lemma taylor (hf : ReadyAt f x) (hm : Tap B r m x) (tiny : r ≺[B] 1) :
    JetAt B k (r^2) (room s (f + m) - room s f - dir s f m) x := by
  refine p.from_iso ?_ (p.square hp sk hf hm tiny)
  filter_upwards [p.panel] with i g using
    ((g.room (f + m)).sub (g.room f)).sub (g.dir f m)

lemma cost (hf : ReadyAt f x) (hg : ReadyAt g x)
    (ha : Ev (0 < a))
    (e : ∀ y : Hy (V 4), InEar x y → ‖j1 g y - j1 f y‖ ≲[B] a)
    (hm : Tap B r m x) :
    JetAt B k 1 (room s f) x ∧
    JetAt B k r (dir s f m) x ∧
    JetAt B k a (room s g - room s f) x ∧
    JetAt B k (r * a) (dir s g m - dir s f m) x := by
  have h : ∀ v : Hy (Finset ℕ), ReadyAt (vertex v (Switch.pair f g)) x := by
    intro v
    have : Ev (f = vertex v (Switch.pair f g) ∨ g = vertex v (Switch.pair f g)) :=
      .of_forall (by intro; rw [Switch.vertex_pair]; split <;> simp)
    exact (ev_or.mp this).elim (ready_congr hf) (ready_congr hg)
  have d : Std YY (Switch.edge a).dim :=
    (Std.const 1).congr (.of_forall (Switch.dim _).symm)
  have n : EvValid (Gauge.ofNorm (E := J)) := .of_forall Gauge.ofNorm_valid
  have hj (y : Hy (V 4)) (hy : InEar x y) :
      j1 (Switch.pair f g) y ≲g[B, Gauge.ofNorm.box (Switch.edge a)] 1 := by
    apply (Switch.edge_box n (fun f => j1 f y)).mpr
    rw [gbound_ofNorm_iff, gbound_ofNorm_iff]
    have a₁ := (hf y hy).lim.mono hp.level_le
    refine ⟨a₁, ?_⟩
    have e' : ‖j1 g y - j1 f y‖ ≲[B] 1 :=
      (Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall (norm_sub_le ..))).trans (((hg y hy).lim.mono hp.level_le).add a₁)
    have cases : Ev (Switch.width a = a ∨ Switch.width a = 1) :=
      .of_forall (by intro; unfold Switch.width; split <;> simp)
    simp only [one_mul]
    rcases ev_or.mp cases with c | c
    · exact (e y hy).trans (.of_ev_eq (c.mono Eq.symm))
    · exact e'.trans (.of_ev_eq (c.mono Eq.symm))
  obtain ⟨u, v⟩ := p.box hp sk d (fun z _ => h z) hj hm
  have iso : EvValid (Iso k (bay s x) (E := Ambient)) := .of_forall Ground.Iso_valid
  obtain ⟨b, c⟩ := (Switch.edge_box iso (recv s)).mp u
  obtain ⟨w, z⟩ := (Switch.edge_box iso (fun f => vary s f m)).mp v
  simp only [one_mul] at c
  have le : Switch.width a ≲[B] a :=
    .of_le (.of_forall (Switch.band _).1.le) (ha.mono Switch.width_le)
  refine ⟨p.from_iso p.recv_cd b, p.from_iso p.vary_cd w,
    (p.from_iso ?_ c).mono le, (p.from_iso ?_ z).mono (Budget.Bound.mul .rfl le)⟩
  · filter_upwards [p.panel] with i t using (t.room g).sub (t.room f)
  · filter_upwards [p.panel] with i t using (t.dir g m).sub (t.dir f m)

lemma base (hf : ReadyAt f x) (hm : Tap B r m x) :
    JetAt B k 1 (room s f) x ∧ JetAt B k r (dir s f m) x :=
  let ⟨b, c, _⟩ := p.cost hp sk hf hf (.of_forall one_pos)
    (fun _ _ => by simp only [sub_self, norm_zero]; exact .zero) hm
  ⟨b, c⟩

lemma lip (hf : ReadyAt f x) (hg : ReadyAt g x) (ha : Ev (0 < a))
    (e : ∀ y : Hy (V 4), InEar x y → ‖j1 f y - j1 g y‖ ≲[B] a) :
    JetAt B k a (room s f - room s g) x :=
  (p.cost hp sk hg hf ha e .zero).2.2.1

end Fixed

/-! ### Subpower versions and formal paths -/

variable [Scale] [Fact Scale.Ok]
variable {f g m : Hy Fld} {x : Hy (V 4)} {a b : Hy ℝ}

namespace Fixed

variable [Wiring.API] {s : Hy Scene} (p : Fixed s)
include p

lemma regular {u : Hy (ℝ → Fld)}
    (hu : ∀ t : Hy ℝ, Lim t → ReadyAt (u t) x)
    (h : ∀ y : Hy (V 4), InEar x y → Regular (fun t => j1 (u t) y)) :
    Regular (fun t => room s (u t) x) := by
  refine ⟨0, .const _, .of_boxes fun d hd => ?_⟩
  simp only [Real.rpow_zero]
  have pow := sub_powers hd.dim
  have hj (y : Hy (V 4)) (hy : InEar x y) :
      j1 (u d.readTime) y ≲g[sub, Gauge.ofNorm.box (d.box hh)] 1 := by
    have e := (h y hy).sharpen (.const 0) fun t ht => by
      simpa only [Real.rpow_zero] using (hu t ht y hy).lim.mono level_le_sub
    apply (gbound_box_ofNorm_iff pow).mpr
    simpa only [Real.rpow_zero] using e.box hd
  have c := (p.box sub_powers (.const 0) hd.dim (f := u d.readTime)
    (fun v hv => hu _ (hd.vertex_lim hv)) hj .zero).1
  exact (gbound_box_ofNorm_iff pow).mp (box_value (k := 0) c (p.panel.mono (·.mem x)))

end Fixed

lemma Tap.heard (h : Heard a m x) : Tap sub (hh ^ a) m x where
  pos := scaleOk.rpow_pos _
  cd y hy := (h y hy).cd
  size y hy := ((h y hy).j1_zero (k := 0)).val

lemma heard_diff (hf : ReadyAt f x) (hg : ReadyAt g x)
    (e : Heard a (f - g) x) (y : Hy (V 4)) (hy : InEar x y) :
    ‖j1 f y - j1 g y‖ ≲[sub] hh ^ a :=
  (Budget.Bound.of_ev_eq (((hf y hy).cd.and (hg y hy).cd).mono fun g =>
    congrArg norm (j1_sub_germ g.1 g.2).eq_of_nhds.symm)).trans ((Tap.heard e).size y hy)

namespace Fixed

variable [Wiring.API] {s : Hy Scene} (p : Fixed s)
include p

omit [Scale] [Fact Scale.Ok] in
lemma bound {k : Hy ℕ} (sk : Std YY k) (hf : ReadyAt f x) :
    JetAt lim k 1 (room s f) x :=
  (p.base (Budget.level_powers YY) sk hf .zero).1

omit [Fact Scale.Ok] in
lemma typed (hf : ReadyAt f x) :
    Typed 0 0 (room s f) x :=
  fun _ sk => jet_of_lim (p.bound sk hf)

lemma slope (hf : ReadyAt f x) (h : Heard b m x) :
    Typed 0 b (dir s f m) x :=
  fun _ sk => Jet.zero_iff.mpr (p.base sub_powers sk hf (.heard h)).2

lemma lip_typed (hf : ReadyAt f x) (hg : ReadyAt g x)
    (e : ∀ y : Hy (V 4), InEar x y → ‖j1 f y - j1 g y‖ ≲[sub] hh ^ a) :
    Typed 0 a (room s f - room s g) x :=
  fun _ sk => Jet.zero_iff.mpr (p.lip sub_powers sk hf hg (scaleOk.rpow_pos _) e)

lemma lip_heard (hf : ReadyAt f x) (hg : ReadyAt g x)
    (e : Heard a (f - g) x) :
    Typed 0 a (room s f - room s g) x :=
  p.lip_typed hf hg (heard_diff hf hg e)

lemma slope_lip (hf : ReadyAt f x) (hg : ReadyAt g x)
    (e : Heard a (f - g) x) (h : Heard b m x) :
    Typed 0 (a+b) (dir s f m - dir s g m) x := by
  intro k sk
  have g := (p.cost sub_powers sk hg hf (scaleOk.rpow_pos _)
    (heard_diff hf hg e) (.heard h)).2.2.2
  refine Jet.zero_iff.mpr (g.mono (.of_ev_eq ?_))
  filter_upwards [scaleOk.pos] with i p
  rw [Real.rpow_add p, mul_comm]

lemma taylor_typed (hf : ReadyAt f x) (h : Heard a m x)
    (sa : Std YY a) (pa : Ev (0 < a)) :
    Typed 0 (2*a) (room s (f + m) - room s f - dir s f m) x := by
  intro k sk
  have g := p.taylor sub_powers sk hf (.heard h) (scaleOk.strict_rpow sa pa)
  refine Jet.zero_iff.mpr (g.mono (.of_ev_eq ?_))
  filter_upwards [scaleOk.pos] with i p
  rw [sq, two_mul, Real.rpow_add p]

end Fixed

end

/-!
## Clean tickets

On a clean ticket we use the bare panel for the field,
the painted panel for directions.
-/
section

open Stab Ultra Param Ha EAlg WJ Feas Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

section
variable [Bench] [Scope]

private def touchSpace (tk : Station) (x : V 4) : Submodule ℝ Fld where
  carrier := {m | Touche tk m x}
  zero_mem' := ⟨contDiffAt_const, fun _ _ _ => contDiffAt_const⟩
  add_mem' h g := ⟨h.1.add g.1, fun y a b => (h.2 y a b).add (g.2 y a b)⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun y a b => (h.2 y a b).const_smul c⟩

lemma touch_extended {tk : Station} {s : Scene} (p : Panel s)
    (d : denvT tk = dir s (uT tk))
    (span : (sceneT tk).setup.span = s.setup.span)
    (a : ∀ y, rad (sp y) ≤ 0.121 →
      ContDiffAt ℝ 1 (uT tk) y ∧ Reduced.Good (uT tk y))
    (m : Fld) (x : V 4) (hm : Touche tk m x) :
    dstateExtT tk m x = dstateT tk m x := by
  let T := bay s x
  have listen : orthodox.ListenOK s (Ground.curry (uT tk)) (s.region T) := by
    constructor
    · intro y hy
      rw [Ground.uncurry_curry]
      exact (a y (p.sensor _ hy.1)).1
    · intro y hy
      rw [Ground.uncurry_j1, Ground.uncurry_curry]
      exact Reduced.C_cd contDiffAt_id (a y (p.sensor _ hy.1)).2
  have g := listen.feed (p.shape.of_le le_top).smooth
  have near (m : Fld) (h : Touche tk m x) :
      OneNear (s.region T) (Ground.curry m) := by
    intro y hy
    rw [Ground.uncurry_curry]
    exact h.2 _ (p.sensor _ hy.1) (span.symm ▸ p.dist hy)
  let l : touchSpace tk x →ₗ[ℝ] State :=
    { toFun := fun z => dstateT tk z.val x
      map_add' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        unfold dstateT
        rw [d]
        refine Prod.ext ?_ (j2_add_germ hu.1 hv.1).eq_of_nhds
        exact congrFun (g.denv_add p.shape (p.time x).listens (near _ hu) (near _ hv)
          (p.mem x)) (sp x)
      map_smul' := by
        rintro r ⟨u, hu⟩
        unfold dstateT
        rw [d]
        refine Prod.ext ?_ (congrFun (j2_smul_field r u) x)
        exact congrFun (congrFun (orthodox.denv_smul s
          (Ground.curry (uT tk)) r (Ground.curry u)) (x 0)) (sp x) }
  obtain ⟨f, e⟩ := l.exists_extend
  have e' : ∃ L : Fld →ₗ[ℝ] State, ∀ m, Touche tk m x → L m = dstateT tk m x :=
    ⟨f, fun m h => LinearMap.congr_fun e ⟨m, h⟩⟩
  exact Classical.epsilon_spec e' m hm

end

variable [Cal.Device] [Cal.Program] [Bench] [Stock] [Scope] [BoothOK]

namespace NearTicket
variable {tk : Hy Station} (h : NearTicket tk) {x : Hy (V 4)}
include h

lemma firm (hx : Ev (sp x ∈ ki)) : Firm (uT tk) x :=
  have b : JetAt lim 2 1 (uT tk) x :=
    (h.bound hx).of_le (.of_forall (by omega))
  ⟨b.cd, (b.j2 (k := 0)).val, h.warm hx⟩

lemma ready : ReadyAt (uT tk) x :=
  fun _ e => (h.firm (e.radius.mono fun g => kiwi (g.trans (by norm_num)))).prior

lemma extended :
    Ev (∀ m x, Touche tk m x → dstateExtT tk m x = dstateT tk m x) := by
  have a : Ev (∀ y, rad (sp y) ≤ 0.121 →
      ContDiffAt ℝ 1 (uT tk) y ∧ Reduced.Good (uT tk y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    have g := h.firm (hy.mono fun g => kiwi (g.trans (by norm_num)))
    exact g.prior.cd.and g.good.ev_good
  filter_upwards [painted_fixed.panel, h.dir_eq, h.heart, a] with i p d e a'
  exact touch_extended p d (by rw [e]; rfl) a'

lemma env_bound [Wiring.API] {k : Hy ℕ} (sk : Std YY k) :
    JetAt lim k 1 (envT tk) x :=
  (bare_fixed.bound sk h.ready).congr (h.room_eq.mono fun e => e.eventuallyEq)

end NearTicket

open BoothOK

theorem clean [Wiring.API] : DrumClean where
  field h := (ticket h.ticket).bound (h.radius.mono kiwi)
  good h := (ticket h.ticket).warm (h.radius.mono kiwi)
  env_bound h _ := fun sk => (ticket h).env_bound sk
  denv_typed h g :=
    (painted_fixed.slope (ticket h).ready g).congr
      ((ticket h).dir_eq.mono fun e => (congrFun e _).eventuallyEq)
  env_sub h g e :=
    (bare_fixed.lip_heard (ticket h).ready (ticket g).ready e).congr
      (((ticket h).room_eq.and (ticket g).room_eq).mono fun b =>
        (congrArg₂ (· - ·) b.1 b.2).eventuallyEq)
  denv_sub h g e m :=
    (painted_fixed.slope_lip (ticket h).ready (ticket g).ready e m).congr
      (((ticket h).dir_eq.and (ticket g).dir_eq).mono fun b =>
        (congrArg₂ (· - ·) (congrFun b.1 _) (congrFun b.2 _)).eventuallyEq)
  env_cd h := (ticket h).env_cd
  denv_cd h := (ticket h).denv_cd
  period h := (ticket h).period
  periodic_u h := by
    filter_upwards [(ticket h).period, (ticket h).periodic_u] with _ e p
    rw [e]; exact p
  periodic_state h := by
    filter_upwards [(ticket h).period, (ticket h).state_periodic] with _ e p
    rw [e]; exact p
  span_lim h := (ticket h).std_span.level_bound
  extends_touch h := (ticket h).extended

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.clean

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
