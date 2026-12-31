module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreGLin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpaceFacts
public import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Curve lifting lemma

For the nonlinear correction step of PRS (III.I). There are two unknowns:
`x`, which has high and low norms, and `z`. We have
`F(t,x,z) ≈ (x,Lz)`, or more precisely we want equality, with dependence
continuous (low norm for `x`) on a parameter `t`. The estimates on `F` are
of two kinds:

* contraction type in low norm, on high norm balls;
* invariant region in high norm.

Both suffice on small neighborhoods. We need quantitative linear surjectivity
for `L`, but no bounded linear choice of right inverse. To solve we iterate
both updates: simply take the output for `x`, while for `z` improve by lifting
the defect. We keep continuity while doing so by approximate convex selection.

After the elementary lemma we move to the form convenient in application,
with all the hypotheses externalized, including Lipschitz smallness
against a loss budget only on tiny neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

@[expose] public section

noncomputable section

open Render Ultra Filter
open scoped Topology

variable {X Z Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
variable [AddCommGroup Y] [Module ℝ Y]

local notation "I" => unitInterval

/-! ## Curves -/

def Trail {E : Type*} [Sub E] (p : Gauge E) (f : I → E) : Prop :=
  ∀ t, p.Tendsto f (𝓝 t) (f t)

section

variable {p : Gauge X}

theorem trail_const (hp : p.Valid) (x : X) : Trail p (fun _ => x) :=
  fun _ _ hr => .of_forall fun _ => by rw [sub_self]; exact hp.zero_of_nonneg hr.le

private theorem trail_limit (hp : p.Valid) (hc : p.Complete)
    {f : ℕ → I → X} {B : ℝ} (hm : ∀ n t, p.mem (f n t)) (hf : ∀ n, Trail p (f n))
    (hd : ∀ n t, p (f (n+1) t - f n t) (B * (1/2)^n)) :
    ∃ g : I → X, Trail p g ∧ ∀ t, p.Tendsto (fun n => f n t) atTop (g t) := by
  let := hp.completeSpace hc
  let v n t : hp.Space := ⟨_, hm n t⟩
  have hd' (t) (n) : dist (v n t) (v (n+1) t) ≤ B * (1/2)^n := by
    rw [dist_comm, dist_eq_norm]
    exact hp.norm_le (hd n t)
  have hhalf : (1/2 : ℝ) < 1 := by norm_num
  choose u hu using fun t => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hhalf (hd' t))
  have hpow : Tendsto (fun n : ℕ => B * (1/2)^n / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hhalf).const_mul B
      ).div_const (1 - 1/2)
  have hun : TendstoUniformly v u atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn t
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ hhalf (hd' t) (hu t) n).trans_lt hn
  have huc := hun.continuous (Eventually.of_forall (fun n => show Continuous (v n) from
    continuous_iff_continuousAt.mpr fun t => hp.tendsto_iff.mpr (hf n t))).frequently
  exact ⟨fun t => (u t).val, fun t => hp.tendsto_iff.mp (huc.tendsto t),
    fun t => hp.tendsto_iff.mp (hu t)⟩

end

/-! ## Approximate path lifts -/

private theorem combo_ball {p : Gauge X} (hp : p.Valid)
    {x y : X} {a b r : ℝ} (hx : p x r) (hy : p y r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    p (a • x + b • y) r := by
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul] using
    hp.add (hp.smul a hx) (hp.smul b hy)

private theorem approx_lift {r : Gauge Z} {s : Gauge Y}
    (hr : r.Valid) (hs : s.Valid)
    {L : Z → Y} (hl : GLin r L) {B ε : ℝ} (hε : 0 < ε)
    {f : I → Y} (hf : Trail s f) (hsur : ∀ t, ∃ z, r z B ∧ L z = f t) :
    ∃ g : I → Z, Trail r g ∧
      ∀ t, r (g t) B ∧ s (f t - L (g t)) ε ∧ (f t = 0 → g t = 0) := by
  let V t : Set hr.Space :=
    {z | r z.val B ∧ s (f t - L z.val) ε ∧ (f t = 0 → z.val = 0)}
  have hV (t) : Convex ℝ (V t) := by
    intro z hz w hw a b ha hb hab
    change r (a • z.val + b • w.val) B ∧ s (f t - L (a • z.val + b • w.val)) ε ∧
      (f t = 0 → a • z.val + b • w.val = 0)
    refine ⟨combo_ball hr hz.1 hw.1 ha hb hab, ?_, fun h => by simp [hz.2.2 h, hw.2.2 h]⟩
    rw [hl.add (hr.smul_mem a z.mem) (hr.smul_mem b w.mem), hl.smul _ z.mem, hl.smul _ w.mem]
    simpa only [smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] using
      combo_ball hs hz.2.1 hw.2.1 ha hb hab
  have hloc (t) : ∃ z, ∀ᶠ u in 𝓝 t, z ∈ V u := by
    obtain ⟨z, hz, hlz⟩ := hsur t
    by_cases ht : s (f t) (ε/2)
    · refine ⟨⟨0, hr.zero_mem⟩, ?_⟩
      filter_upwards [hf t _ (half_pos hε)] with u hu
      exact ⟨hr.zero_of_nonneg (hr.nonneg hz), show s (f u - L 0) ε by
        rw [hl.zero hr, sub_zero]; simpa using hs.add hu ht, fun _ => rfl⟩
    · refine ⟨⟨z, B, hz⟩, ?_⟩
      filter_upwards [hf t _ (half_pos hε)] with u hu
      refine ⟨hz, show s (f u - L z) ε by rw [hlz]; exact hs.mono hu (half_le_self hε.le), ?_⟩
      intro he
      exact (ht (by simpa [he] using hs.neg hu)).elim
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hV hloc
  exact ⟨fun t => (g t).val, fun t => hr.tendsto_iff.mp (g.continuous.tendsto t), hg⟩

/-! ## Elementary lifting -/

/-- Geometry for the two unknowns. `p` high, `q` low. No completeness
assumption in the range. -/
structure Rig (p q : Gauge X) (r : Gauge Z) (s : Gauge Y) : Prop where
  gate : Gate p q
  rv : r.Valid
  sv : s.Valid
  qsep : q.Separated
  rsep : r.Separated
  ssep : s.Separated
  qc : q.Complete
  rc : r.Complete

structure LiftCond (p q : Gauge X) (r : Gauge Z) (s : Gauge Y)
    (F : I → X → Z → X) (G : I → X → Z → Y) (L : Z → Y) (C δ R : ℝ) :
    Prop extends Rig p q r s where
  one : 1 ≤ C
  pos : 0 < δ
  radius : 0 ≤ R
  linear : GLin r L
  bounded : ∃ K, r.op s L K
  surj {e : ℝ} {y} : 0 < e → s y e → ∃ z, r z (C*e) ∧ L z = y
  start (t) : q (F t 0 0) δ ∧ s (G t 0 0) δ
  safe (t) {x z} : p x R → r z (2*C*δ) → p (F t x z) R
  lip {t u x x' z z' e} :
    p x R → p x' R → r z (2*C*δ) → r z' (2*C*δ) → 0 < e →
    dist t u ≤ C*e → q (x - x') (C*e) → r (z - z') (C*e) →
    q (F t x z - F u x' z') (e/4) ∧ s (G t x z - G u x' z') (e/4)

theorem GLin.tendsto {r : Gauge Z} {s : Gauge Y} {L : Z → Y}
    (hl : GLin r L) (hr : r.Valid) (hs : s.Valid) (hb : ∃ K, r.op s L K)
    {ι : Type*} {l : Filter ι} {f : ι → Z} {z : Z}
    (hf : r.Tendsto f l z) (hz : r.mem z) :
    s.Tendsto (fun i => L (f i)) l (L z) := by
  obtain ⟨K, hk, hb⟩ := hb
  intro ε hε
  filter_upwards [hf _ (div_pos hε (show 0 < K+1 by positivity))] with i hi
  have hm : r.mem (f i) := by simpa using hr.add_mem ⟨_, hi⟩ hz
  rw [← hl.sub hr hm hz]
  exact hs.mono (hb hi) ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity)).trans (mul_div_cancel₀ ε (by positivity)).le)

namespace LiftCond

variable {p q : Gauge X} {r : Gauge Z} {s : Gauge Y}
variable {F : I → X → Z → X} {G : I → X → Z → Y} {L : Z → Y} {C δ R : ℝ}
variable (h : LiftCond p q r s F G L C δ R)
include h

theorem Cpos : 0 < C := zero_lt_one.trans_le h.one

private theorem continuous {ι : Type} {l : Filter ι}
    {t : I} {x : X} {z : Z} {u : ι → I} {v : ι → X} {w : ι → Z}
    (hu : Tendsto u l (𝓝 t)) (hv : q.Tendsto v l x) (hw : r.Tendsto w l z)
    (hx : p x R) (hz : r z (2*C*δ)) (hvr : ∀ i, p (v i) R) (hwr : ∀ i, r (w i) (2*C*δ)) :
    q.Tendsto (fun i => F (u i) (v i) (w i)) l (F t x z) ∧
    s.Tendsto (fun i => G (u i) (v i) (w i) - L (w i)) l (G t x z - L z) := by
  suffices hc : (q.prod s).Tendsto (fun i => (F (u i) (v i) (w i), G (u i) (v i) (w i))) l
      (F t x z, G t x z) by
    obtain ⟨hf, hg⟩ := Gauge.tendsto_prod.mp hc
    exact ⟨hf, hg.sub h.sv (h.linear.tendsto h.rv h.sv h.bounded hw ⟨_, hz⟩)⟩
  intro ε hε
  have he : 0 < ε*4 := by positivity
  have he' := mul_pos h.Cpos he
  filter_upwards [Metric.tendsto_nhds.mp hu _ he', hv _ he', hw _ he'] with i hi hv hw
  have hi := h.lip (hvr i) hx (hwr i) hz he hi.le hv hw
  rw [mul_div_cancel_right₀ _ (by norm_num)] at hi
  exact hi

private structure Trial (_h : LiftCond p q r s F G L C δ R)
    (e : ℝ) (x : I → X) (z : I → Z) : Prop where
  xc : Trail q x
  zc : Trail r z
  xr (t) : p (x t) R
  slack (t) : r (z t) (2*C*δ - 2*C*e)
  defect (t) : q (F t (x t) (z t) - x t) e ∧ s (G t (x t) (z t) - L (z t)) e
  pinned (t) : F t 0 0 = 0 → G t 0 0 = 0 → x t = 0 ∧ z t = 0

private theorem zero : Trial h δ 0 0 where
  xc := trail_const h.gate.tgt 0
  zc := trail_const h.rv 0
  xr _ := h.gate.src.zero_of_nonneg h.radius
  slack _ := sub_self (2*C*δ) ▸ h.rv.zero
  defect t := by simpa [h.linear.zero h.rv] using h.start t
  pinned _ _ _ := ⟨rfl, rfl⟩

private theorem free {e : ℝ} {z : Z} (hz : r z (2*C*δ - 2*C*e)) (he : 0 < e) :
    r z (2*C*δ) :=
  have := h.Cpos
  h.rv.mono hz (sub_le_self _ (by positivity))

private theorem improve {e : ℝ} (he : 0 < e)
    {x z} (a : Trial h e x z) :
    ∃ x' z', Trial h (e/2) x' z' ∧
      ∀ t, q (x' t - x t) (C*e) ∧ r (z' t - z t) (C*e) := by
  let x' t := F t (x t) (z t)
  let d t := G t (x t) (z t) - L (z t)
  have zr t := h.free (a.slack t) he
  have xc t := h.continuous tendsto_id (a.xc t) (a.zc t) (a.xr t) (zr t) a.xr zr
  obtain ⟨g, gc, hg⟩ := approx_lift h.rv h.sv h.linear (show 0 < e/4 by positivity)
    (show Trail s d from fun t => (xc t).2) (fun t => h.surj he (a.defect t).2)
  let z' t := z t + g t
  have sx t := h.safe t (a.xr t) (zr t)
  have sz t : r (z' t) (2*C*δ - 2*C*(e/2)) := by
    rw [show 2*C*δ - 2*C*(e/2) = 2*C*δ - 2*C*e + C*e by ring]
    exact h.rv.add (a.slack t) (hg t).1
  have cx t := h.gate.tgt.mono (a.defect t).1 (le_mul_of_one_le_left he.le h.one)
  have cz t : r (z' t - z t) (C*e) := by simpa [z'] using (hg t).1
  refine ⟨x', z', ⟨fun t => (xc t).1, fun t => (a.zc t).add h.rv (gc t),
    sx, sz, fun t => ?_, ?_⟩, fun t => ⟨cx t, cz t⟩⟩
  · obtain ⟨bx, by'⟩ := h.lip (sx t) (a.xr t) (h.free (sz t) (half_pos he)) (zr t)
      he (show dist t t ≤ C*e by rw [dist_self]; exact (mul_pos h.Cpos he).le) (cx t) (cz t)
    refine ⟨h.gate.tgt.mono bx (by linarith), ?_⟩
    have rg := h.sv.add by' (hg t).2.1
    change s (G t (x' t) (z' t) - L (z t + g t)) (e/2)
    rw [h.linear.add ⟨_, zr t⟩ ⟨_, (hg t).1⟩]
    simpa only [d, sub_add_sub_cancel, sub_sub, show e/4 + e/4 = e/2 by ring] using rg
  · intro t hf hy
    obtain ⟨hx, hz⟩ := a.pinned t hf hy
    have hd : d t = 0 := by simp [d, hx, hz, hy, h.linear.zero h.rv]
    simp [x', z', hx, hz, hf, (hg t).2.2 hd]

end LiftCond

structure Joined (q : Gauge X) (r : Gauge Z)
    (F : I → X → Z → X) (G : I → X → Z → Y) (L : Z → Y)
    (x : I → X) (z : I → Z) : Prop where
  xc : Trail q x
  zc : Trail r z
  fixed (t) : F t (x t) (z t) = x t ∧ G t (x t) (z t) = L (z t)
  pinned (t) : F t 0 0 = 0 → G t 0 0 = 0 → x t = 0 ∧ z t = 0

private theorem zero_limit {p : Gauge X} (hp : p.Valid) (hs : p.Separated)
    {x : X} {f : ℕ → X} (hf : p.Tendsto f atTop x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ n, p (f n) (a n)) :
    x = 0 :=
  hs (hp.closed fun _ hr => hp.ball_of_tendsto hf
    ((ha.eventually (gt_mem_nhds hr)).mono fun n hn => hp.mono (hb n) hn.le))

theorem LiftCond.solve {p q : Gauge X} {r : Gauge Z} {s : Gauge Y}
    {F : I → X → Z → X} {G : I → X → Z → Y} {L : Z → Y} {C δ R : ℝ}
    (h : LiftCond p q r s F G L C δ R) :
    ∃ x z, Joined q r F G L x z ∧ ∀ t, p (x t) R ∧ r (z t) (2*C*δ) := by
  let e (n : ℕ) := δ * (1/2)^n
  have ep n : 0 < e n := mul_pos h.pos (by positivity)
  have et : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num)).const_mul δ
  -- Iterate through trails.
  let W (n : ℕ) := {a : (I → X) × (I → Z) // Trial h (e n) a.1 a.2}
  have step (n) (a : W n) : ∃ b : W (n+1), ∀ t,
      q (b.1.1 t - a.1.1 t) (C*δ * (1/2)^n) ∧ r (b.1.2 t - a.1.2 t) (C*δ * (1/2)^n) := by
    obtain ⟨x, z, h', hd⟩ := h.improve (ep n) a.2
    rw [show e n / 2 = e (n+1) by simp only [e, pow_succ]; ring] at h'
    exact ⟨⟨(x, z), h'⟩, fun t => mul_assoc C δ _ ▸ hd t⟩
  choose g hg using step
  let a := Nat.rec (motive := W) ⟨(0, 0), by simpa [e] using h.zero⟩ g
  have xr n t := (a n).2.xr t
  have zr n t := h.free ((a n).2.slack t) (ep n)
  obtain ⟨x, xc, hx⟩ := trail_limit h.gate.tgt h.qc (f := fun n => (a n).1.1)
    (fun n t => ⟨_, h.gate.ball (xr n t)⟩) (fun n => (a n).2.xc)
    (fun n t => (hg n (a n) t).1)
  obtain ⟨z, zc, hz⟩ := trail_limit h.rv h.rc (f := fun n => (a n).1.2)
    (fun n t => ⟨_, zr n t⟩) (fun n => (a n).2.zc) (fun n t => (hg n (a n) t).2)
  have bx t := h.gate.closed (hx t) (.of_forall fun n => xr n t)
  have bz t := h.rv.ball_of_tendsto (hz t) (.of_forall fun n => zr n t)
  refine ⟨x, z, ⟨xc, zc, fun t => ?_, ?_⟩, fun t => ⟨bx t, bz t⟩⟩
  · obtain ⟨hv, hw⟩ := h.continuous (tendsto_const_nhds (x := t))
      (hx t) (hz t) (bx t) (bz t) (fun n => xr n t) (fun n => zr n t)
    exact ⟨sub_eq_zero.mp (zero_limit h.gate.tgt h.qsep (hv.sub h.gate.tgt (hx t)) et
      fun n => ((a n).2.defect t).1),
      sub_eq_zero.mp (zero_limit h.sv h.ssep hw et fun n => ((a n).2.defect t).2)⟩
  · intro t hf hy
    have h0 n := (a n).2.pinned t hf hy
    exact ⟨h.qsep (h.gate.tgt.ball_of_tendsto (hx t) (.of_forall fun n => by
      rw [(h0 n).1]; exact h.gate.tgt.zero)),
      h.rsep (h.rv.ball_of_tendsto (hz t) (.of_forall fun n => by rw [(h0 n).2]; exact h.rv.zero))⟩

/-! ## External form -/

variable {b : Budget} {p q : Hy (Gauge X)} {r : Hy (Gauge Z)} {s : Hy (Gauge Y)}
variable {F : Hy (I → X → Z → X)} {G : Hy (I → X → Z → Y)} {L : Hy (Z → Y)}
variable {C δ R : Hy ℝ}

structure Liftable (b : Budget)
    (p q : Hy (Gauge X)) (r : Hy (Gauge Z)) (s : Hy (Gauge Y))
    (F : Hy (I → X → Z → X)) (G : Hy (I → X → Z → Y))
    (L : Hy (Z → Y)) (R : Hy ℝ) : Prop where
  geometry : Ev (Rig p q r s)
  positive : Ev (0 < R)
  tiny : R ≺₀[b] 1
  runs : Runs b r s L
  surj {y : Hy Y} : y ≲g[b, s] 1 → ∃ z : Hy Z, z ≲g[b, r] 1 ∧ Ev (L z = y)
  safe {t : Hy I} {x : Hy X} {z : Hy Z} : x ≲g[b, p] R → z ≺₀g[b, r] R →
    F t x z ≺₀g[b, p] R ∧ G t x z ≺₀g[b, s] R
  lip {t u : Hy I} {x y : Hy X} {z w : Hy Z} {a : Hy ℝ} :
    x ≲g[b, p] R → y ≲g[b, p] R → z ≺₀g[b, r] R → w ≺₀g[b, r] R →
    dist t u ≲[b] a → x - y ≲g[b, q] a → z - w ≲g[b, r] a →
    F t x z - F u y w ≺₀g[b, q] a ∧ G t x z - G u y w ≺₀g[b, s] a

theorem Runs.cover (h : Runs b r s L) (hr : EvValid r) (hs : EvValid s)
    (hl : ∀ y : Hy Y, y ≲g[b, s] 1 → ∃ z : Hy Z, z ≲g[b, r] 1 ∧ Ev (L z = y)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (1 ≤ C ∧ ∀ e (y : Y), 0 < e → s y e →
      ∃ z, r z (C*e) ∧ L z = y) := by
  have hp : EvValid (r.push L) := by
    filter_upwards [hr.ev, h.linear] with _ hr h
    exact hr.push (fun _ _ => h.add) (fun a _ => h.smul a)
  have ho : id ≲g[b, s.op (r.push L)] 1 := by
    refine hs.op_of_unit hp (.of_forall fun _ _ _ => rfl) fun y hy => ?_
    obtain ⟨z, hz, he⟩ := hl y (.of_ball hy)
    refine hz.map ?_
    filter_upwards [hr.ev, he] with _ hr he a ha
    rw [← he]
    exact hr.push_apply _ ha
  obtain ⟨C, hc, hb⟩ := ho
  refine ⟨C+1, GRel.add hb (.refl _), ?_⟩
  filter_upwards [hc] with _ hc
  refine ⟨le_add_of_nonneg_left hc.1, fun e y he hy => ?_⟩
  obtain ⟨z, he, hz⟩ := hc.2 hy ((C+1)*e) (by rw [add_mul, one_mul]; exact lt_add_of_pos_right _ he)
  exact ⟨z, hz, he⟩

theorem tiny_ball {x : Hy X} {a : Hy ℝ} (hp : EvValid p)
    (hx : x ≺₀g[b, p] a) (ha : Ev (0 < a)) : Ev (p x a) := by
  filter_upwards [hp.little_iff.mp (hx.little_mono b.base_le) 1 one_pos, ha] with _ hx ha
  rwa [one_mul, abs_of_pos ha] at hx

private theorem quarter {x : Hy X} {a : Hy ℝ} (hp : EvValid p)
    (hx : x ≺₀g[b, p] a) (ha : Ev (0 < a)) : Ev (p x (a/4)) := by
  filter_upwards [hp.little_iff.mp (hx.little_mono b.base_le) (1/4) (by norm_num), ha] with _ hx ha
  rwa [abs_of_pos ha, one_div_mul_eq_div] at hx

private theorem product_tiny (hc : C ≲[b] 1) (hd : δ ≺₀[b] R) :
    2 * C * δ ≺₀[b] R := by
  simpa only [one_mul] using GRel.mul_right (GRel.mul_right (.const 2) hc) hd

namespace Liftable
open scoped FilterAll

variable (h : Liftable b p q r s F G L R)
include h

private theorem pv : EvValid p := h.geometry.mono Rig.gate |>.mono Gate.src
private theorem qv : EvValid q := h.geometry.mono Rig.gate |>.mono Gate.tgt
private theorem rv : EvValid r := h.geometry.mono Rig.rv
private theorem sv : EvValid s := h.geometry.mono Rig.sv

private theorem start :
    ∃ δ : Hy ℝ, δ ≺₀[b] R ∧ Ev (0 < δ ∧ ∀ t, q (F t 0 0) δ ∧ s (G t 0 0) δ) := by
  have hp : EvValid (q.prod s) :=
    filter_all _ => Gauge.Valid.prod ¡(h.qv.ev) ¡(h.sv.ev)
  obtain ⟨C, hc, hp, hg⟩ := hp.uniform (R := b.Little) (fun _ => True)
    (fun t => (F t 0 0, G t 0 0)) (fun _ => R) fun t _ =>
      let ⟨hx, hy⟩ := h.safe (t := t) h.pv.zero h.rv.zero
      (h.qv.prod_iff h.sv).mpr
        ⟨hx.map (filter_all _ => fun _ => (¡(h.geometry)).gate.ball), hy⟩
  exact ⟨C * |R|, GRel.scale hc _,
    filter_all _ => ⟨mul_pos ¡hp (abs_pos_of_pos ¡(h.positive)), fun _ => (¡hg) _ trivial⟩⟩

private theorem safe_ev (hc : C ≲[b] 1) (hd : δ ≺₀[b] R) :
    Ev (∀ t x z, p x R → r z (2*C*δ) → p (F t x z) R) := by
  simp only [ev_forall, ev_imp]
  intro t x z hx hz
  exact tiny_ball h.pv (h.safe (.of_ball hx)
    ((GBound.of_ball hz).trans_rel (product_tiny hc hd))).1 h.positive

private theorem lip_ev (hc : C ≲[b] 1) (hd : δ ≺₀[b] R) :
    Ev (∀ t u x y z w e,
      p x R → p y R → r z (2*C*δ) → r w (2*C*δ) → 0 < e →
      dist t u ≤ C*e → q (x - y) (C*e) → r (z - w) (C*e) →
      q (F t x z - F u y w) (e/4) ∧ s (G t x z - G u y w) (e/4)) := by
  simp only [ev_forall, ev_imp]
  intro t u x y z w e hx hy hz hw he ht hxy hzw
  have hd' := product_tiny hc hd
  have hc' : C * e ≲[b] e := by simpa only [one_mul] using hc.mul (.refl e)
  obtain ⟨hf, hg⟩ := h.lip (.of_ball hx) (.of_ball hy)
    ((GBound.of_ball hz).trans_rel hd') ((GBound.of_ball hw).trans_rel hd')
    ((Budget.Bound.of_le (.of_forall dist_nonneg) ht).trans hc')
    ((GBound.of_ball hxy).trans hc') ((GBound.of_ball hzw).trans hc')
  exact (quarter h.qv hf he).and (quarter h.sv hg he)

theorem solve :
    ∃ (x : Hy (I → X)) (z : Hy (I → Z)), Ev (Joined q r F G L x z) ∧
      ∀ t : Hy I, x t ≺₀g[b, p] 1 ∧ z t ≺₀g[b, r] 1 := by
  obtain ⟨C, hc, hl⟩ := h.runs.cover h.rv h.sv (fun _ => h.surj)
  obtain ⟨δ, hd, hs⟩ := h.start
  have hv : Ev (LiftCond p q r s F G L C δ R) := by
    filter_upwards [h.geometry, hl, hs, h.positive, h.runs.linear,
      (h.runs.op h.rv h.sv).mem, h.safe_ev hc hd, h.lip_ev hc hd]
      with _ hg hl hs hp lin hb safe lip
    exact ⟨hg, hl.1, hs.1, hp.le, lin, hb, fun he hy => hl.2 _ _ he hy,
      hs.2, fun t _ _ => safe t _ _, fun hx => lip _ _ _ _ _ _ _ hx⟩
  obtain ⟨x, hv⟩ := ev_exists.mp (hv.mono LiftCond.solve)
  obtain ⟨z, hv⟩ := ev_exists.mp hv
  refine ⟨x, z, hv.mono And.left, fun t => ?_⟩
  exact ⟨⟨_, hv.mono (fun h => (h.2 t).1), h.tiny⟩,
    ⟨_, hv.mono (fun h => (h.2 t).2), GRel.pre (GRel.bound (product_tiny hc hd)) h.tiny⟩⟩

end Liftable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
