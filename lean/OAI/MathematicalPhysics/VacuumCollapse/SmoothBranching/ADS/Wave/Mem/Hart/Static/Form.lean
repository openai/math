module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.StaticAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartStaticAverage

/-!
# Galerkin variational principle and elliptic estimates

Reflecting proof, ADS hmem. Internal lemmas for `Static.API`.

We want to solve eigenproblems and have coercivity on the complement of
some modes, and we also want a cut-off-dependent elliptic estimate
(the cut-off is measured in K). We develop a variational argument at
Galerkin cutoff `ceiling`. Constrained spheres have the right compactness
at this level (see `GalTheory`). Also we give ways of getting elliptic
control: differentiating with the lowering ladder, or an interpolation
argument using a variational method at a positive Sobolev order.

The variational argument will be used both for solutions (including
through an energy on many species) and for estimates like coercivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Pack
open scoped ComplexConjugate

/-- Group some contracts for the stationary proof. -/
class Backing : Prop where
  integ : IntegrationTheory
  generic : GenericTheory
  linChange : LinChangeTheory
  arc : ArcTheory
  kip : KIPTheory
  mode : ModeTheory
  rotate : RotateTheory
  gal : GalTheory
  sob : SobTheory
  quad : QuadTheory
  force : ForceTheory
  trap : TrapTheory
  kernel : Point.Kernel
  spectral : Point.Spectral
  apex : Point.Apex

theorem backing [IntegrationTheory] [GenericTheory] [LinChangeTheory] [KIPTheory]
    [ModeTheory] [RotateTheory] [GalTheory] [SobTheory] [QuadTheory] [ForceTheory] [TrapTheory]
    [Point.Kernel] [Point.Spectral] [Point.Apex] [ArcTheory] : Backing := by
  constructor <;> assumption

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Hart.Static.backing

namespace Backing
attribute [scoped instance] integ generic linChange kip mode rotate gal sob quad force trap
  kernel spectral apex arc
end Backing

open scoped Backing
variable [Zoom]

/-! ## Basics -/

abbrev cut (v : Orbital) : Orbital := kProj ceiling v

abbrev Ceil : Orbital → Prop := Gal ceiling

section
variable (v w : Orbital)

theorem cut_add : cut (v + w) = cut v + cut w := map_add (galMap _) v w
theorem cut_sub : cut (v - w) = cut v - cut w := map_sub (galMap _) v w
theorem cut_real (c : K) : cut (c • v) = c • cut v := (galMap _).map_smul_of_tower c v
theorem cut_smul (c : KC) : cut (c • v) = c • cut v := (galMap _).map_smul c v

theorem ip_symm : (kip2 v w).re = (kip2 w v).re := by
  rw [← kip2_conj_symm, KC.conj_re]

end

variable {v w z : Orbital}

section

/- Versions with vector notation. -/

theorem soft_add (hv : SoftZ v) (hw : SoftZ w) : SoftZ (v + w) := hv.add hw
theorem soft_sub (hv : SoftZ v) (hw : SoftZ w) : SoftZ (v - w) := hv.sub hw
theorem soft_neg (hv : SoftZ v) : SoftZ (-v) := hv.neg
theorem soft_real (hv : SoftZ v) (c : K) : SoftZ (c • v) := hv.const_smul c
theorem soft_c (hv : SoftZ v) (c : KC) : SoftZ (c • v) := hv.const_smul c

variable [Backing]

theorem cut_span (hv : SoftZ v) : Ceil (cut v) := Gal.kProj _ hv

theorem ip_cut (hv : Ceil v) (hw : SoftZ w) : kip2 v (cut w) = kip2 v w := by
  rw [cut, kip2_kProj _ hv.soft hw, hv.proj]

theorem ip_sq (hv : SoftZ v) : (kip2 v v).re = knorm2 v ^ 2 := by
  rw [hv.integrableZ.kip2_self, KC.ofK_re]

theorem ip_unit (hv : SoftZ v) : kip2 v v = 1 ↔ knorm2 v = 1 := by
  rw [hv.integrableZ.kip2_self, KC.ofK_eq_one]
  simpa only [one_pow] using sq_eq_sq₀ (knorm2_nonneg v) (show (0:K) ≤ 1 from zero_le_one)

theorem ip_le (hv : SoftZ v) (hw : SoftZ w) : (kip2 v w).abs ≤ knorm2 v * knorm2 w :=
  hv.integrableZ.kip2_abs_le hw.integrableZ

theorem norm_sob (hv : SoftZ v) (j : ℕ) : knorm2 v ≤ sob j v :=
  (sob_zero hv).ge.trans (sob_mono hv (Nat.zero_le _))

end

/-! ## Forms -/

abbrev Op := Orbital → Orbital

/-- Operator symmetric on soft states; also a bandwidth and liftability
condition for use with Galerkin compactness. -/
structure Form (T : Op) : Prop where
  adj {v w : Orbital} : SoftZ v → SoftZ w → kip2 v (T w) = kip2 (T v) w
  clear {A X : Type} [Reps A X] {s : Set A} {p : ℝ} {u : A → Orbital}
    (hp : 10 ≤ p) : ClearOn p u s → ClearOn p (fun x => T (u x)) s

def score (T : Op) (v : Orbital) : K := (kip2 v (T v)).re

/-- Spectral shift. -/
def shift (T : Op) (e : K) : Op := fun v => T v - e • v

variable {T U : Op}

namespace Form
open scoped OClear

theorem soft (h : Form T) (hv : SoftZ v) : SoftZ (T v) := by
  obtain ⟨p, hp⟩ := hv
  have c : Clear (max 10 p) (fun _ : K => T v) :=
    h.clear (le_max_left ..) ((ClearOn.const hp).widen (le_max_right ..))
  exact (c.band 0 trivial).softZ

theorem linear (h : Form T) : PacketOp T :=
  ⟨h.soft, fun hv => ⟨_, h.soft hv, fun hw => h.adj hv hw⟩⟩

theorem identity : Form id := ⟨fun _ _ => rfl, fun _ hx => hx⟩

theorem plus (h : Form T) (g : Form U) : Form (fun v => T v + U v) where
  adj hv hw := by rw [kip2_add_right, kip2_add_left, h.adj hv hw, g.adj hv hw]
  clear p hx := (h.clear p hx).add (g.clear p hx)

theorem minus (h : Form T) (g : Form U) : Form (fun v => T v - U v) where
  adj hv hw := by rw [kip2_sub_right, kip2_sub_left, h.adj hv hw, g.adj hv hw]
  clear p hx := (h.clear p hx).sub (g.clear p hx)

theorem scale (h : Form T) (e : K) : Form (fun v => e • T v) where
  adj hv hw := by rw [kip2_real_right, kip2_real_left, h.adj hv hw]
  clear p hx := (h.clear p hx).smul (.const _)

theorem shift (h : Form T) (e : K) : Form (shift T e) :=
  h.minus (identity.scale _)

theorem sandwich (h : Form T) (g : Form U) : Form (fun v => T (U (T v))) where
  adj hv hw := by
    rw [h.adj hv (g.soft (h.soft hw)), g.adj (h.soft hv) (h.soft hw),
      h.adj (g.soft (h.soft hv)) hw]
  clear p hx := h.clear p (g.clear p (h.clear p hx))

variable [Backing]

theorem project : Form cut where
  adj hv hw := kip2_kProj _ hv hw
  clear p hx := hx.proj (le_trans (by norm_num) p) _

theorem rank (hv : Ceil v) : Form (fun w => kip2 v w • v) where
  adj _ _ := by rw [kip2_smul_right, kip2_smul_left, kip2_conj_symm, mul_comm]
  clear p hx := by oclear [band_ceiling hv]

theorem score_real (h : Form T) (hv : SoftZ v) (c : K) :
    score T (c • v) = c ^ 2 * score T v := by
  rw [score, h.linear.map_real hv, kip2_real_left, kip2_real_right, KC.smul_re, KC.smul_re,
    ← mul_assoc, sq, score]

end Form

/-! ## The sphere argument -/

/-- Real subspace with compact sphere upon cutoff. -/
structure Sector (P : Orbital → Prop) : Prop where
  add {v w : Orbital} : P v → P w → P (v + w)
  real {v : Orbital} : P v → ∀ c : K, P (c • v)
  compact (j : ℕ) : CompactZ {v : MapZ Y KC | Ceil v ∧ sob j v = 1 ∧ P v}

variable {P : Orbital → Prop}

theorem Sector.sub (p : Sector P) (hv : P v) (hw : P w) : P (v - w) := by
  simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using p.add hv (p.real hw (-1))

/-- Minimizer on a unit Sobolev sphere. -/
structure Lowest (P : Orbital → Prop) (T : Op) (j : ℕ) (v : Orbital) : Prop where
  span : Ceil v
  sector : P v
  norm : sob j v = 1
  least {w : Orbital} : Ceil w → P w → sob j w = 1 → score T v ≤ score T w

variable [Backing] {j : ℕ}

theorem Sector.all : Sector (fun _ => True) where
  add _ _ := trivial
  real _ _ := trivial
  compact j := by simpa using compact_gal_sphere ceiling 1 j

theorem span_clear {s : Set (MapZ Y KC)} (h : ∀ v ∈ s, Ceil v.val) :
    ClearOn 10 MapZ.val s :=
  ⟨MapZ.unbundle .id, fun _ hx => band_ceiling (h _ hx)⟩

theorem Form.minimize (h : Form T) (p : Sector P)
    (hv : Ceil v) (pv : P v) (nv : sob j v = 1) : ∃ u, Lowest P T j u := by
  let s := {u : MapZ Y KC | Ceil u ∧ sob j u = 1 ∧ P u}
  have c : CompactZ s := p.compact j
  have a : ClearOn 10 MapZ.val s := span_clear fun _ hx => hx.1
  obtain ⟨u, ⟨gu, nu, pu⟩, m⟩ := c.exists_isMinOn
    ⟨⟨v, hv.soft.lifts⟩, hv, nv, pv⟩ (a.ip (h.clear le_rfl a)).re
  exact ⟨_, gu, pu, nu, fun hw pw nw => @m ⟨_, hw.soft.lifts⟩ ⟨hw, nw, pw⟩⟩

theorem Lowest.bound (m : Lowest P T j v) (h : Form T) (p : Sector P)
    (hw : Ceil w) (pw : P w) :
    score T v * sob j w ^ 2 ≤ score T w := by
  by_cases z : sob j w = 0
  · rw [z, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, (sob_eq_zero hw.soft j).mp z]
    simp [score]
  have pos := lt_of_le_of_ne (sob_nonneg j w) (Ne.symm z)
  have b := m.least (hw.smulK (sob j w)⁻¹) (p.real pw _) (by
    rw [sob_smulK, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ z])
  rw [h.score_real hw.soft, inv_pow, ← div_eq_inv_mul] at b
  exact (le_div_iff₀ (pow_pos pos _)).mp b

/-- Euler test, using real perturbations. -/
theorem Form.zero_of_null (h : Form T) (p : Sector P)
    (hv : Ceil v) (pv : P v)
    (nn : ∀ u, Ceil u → P u → 0 ≤ score T u)
    (z : score T v = 0)
    (pw : P (cut (T v))) : cut (T v) = 0 := by
  let w := cut (T v)
  have hw : Ceil w := cut_span (h.soft hv.soft)
  have g (t : K) : 0 ≤ t * (2 * knorm2 w ^ 2) + score T w := by
    have a := nn _ ((hv.smulK t).add hw) (p.add (p.real pv t) pw)
    have ip : (kip2 w (T v)).re = knorm2 w ^ 2 := by
      rw [← ip_cut hw (h.soft hv.soft)]
      exact ip_sq hw.soft
    rw [score, h.linear.map_add ((hv.smulK t).soft) hw.soft, h.linear.map_real hv.soft] at a
    simp only [kip2_add_left, kip2_add_right, kip2_real_left, kip2_real_right,
      KC.add_re, KC.smul_re] at a
    rw [h.adj hv.soft hw.soft, ip_symm (T v) w, ip, ← score, z] at a
    unfold score
    linarith only [a]
  by_contra ne
  have hn := hw.soft.integrableZ.knorm2_pos.mpr ne
  have a := g ((-1 - score T w) / (2 * knorm2 w ^ 2))
  rw [div_mul_cancel₀ _ (by positivity)] at a
  linarith only [a]

theorem Lowest.euler (m : Lowest P T j v) (h : Form T) (p : Sector P)
    (g : Form U) (u : ∀ w, Ceil w → score U w = sob j w ^ 2)
    (pt : P (cut (T v))) (pu : P (cut (U v))) :
    cut (T v) = score T v • cut (U v) := by
  let A : Op := fun w => T w - score T v • U w
  have f : Form A := h.minus (g.scale _)
  have e (w : Orbital) (hw : Ceil w) :
      score A w = score T w - score T v * sob j w ^ 2 := by
    rw [score, ← u w hw, show A w = _ - _ from rfl, kip2_sub_right, kip2_real_right,
      KC.sub_re, KC.smul_re]
    rfl
  have c : cut (A v) = cut (T v) - score T v • cut (U v) := by
    unfold A
    rw [cut_sub, cut_real]
  rw [← sub_eq_zero, ← c]
  refine f.zero_of_null p m.span m.sector (fun w hw pw => ?_) ?_ ?_
  · rw [e w hw]; exact sub_nonneg.mpr (m.bound h p hw pw)
  · rw [e v m.span, m.norm, one_pow, mul_one, sub_self]
  · rw [c]; exact p.sub pt (p.real pu _)

theorem Lowest.unit (m : Lowest P T 0 v) : knorm2 v = 1 :=
  (sob_zero m.span.soft).symm.trans m.norm

theorem Lowest.eigen (m : Lowest P T 0 v) (h : Form T) (p : Sector P)
    (pt : P (cut (T v))) :
    cut (T v) = score T v • v := by
  have c : cut (id v) = v := m.span.proj
  rw [m.euler h p Form.identity _ pt (c.symm ▸ m.sector), c]
  intro w hw
  rw [sob_zero hw.soft]; exact ip_sq hw.soft

theorem Form.minimize_full (h : Form T) (hv : Ceil v) (nv : knorm2 v = 1) :
    ∃ w, Ceil w ∧ knorm2 w = 1 ∧ cut (T w) = score T w • w ∧ score T w ≤ score T v := by
  have e : sob 0 v = 1 := (sob_zero hv.soft).trans nv
  obtain ⟨w, m⟩ := h.minimize .all hv trivial e
  exact ⟨w, m.span, m.unit, m.eigen h .all trivial, m.least hv trivial e⟩

private theorem Form.small_eigen (h : Form T) (hv : Ceil v) (nv : knorm2 v = 1) :
    ∃ w, Ceil w ∧ w ≠ 0 ∧ ∃ e : K,
      cut (T w) = e • w ∧ |e| ≤ knorm2 (cut (T v)) := by
  let B : Op := fun w => T (cut (T w))
  have f : Form B := h.sandwich .project
  have r {z} (hz : Ceil z) : score B z = knorm2 (cut (T z)) ^ 2 := by
    have t := h.soft hz.soft
    have g := cut_span t
    change (kip2 z (T _)).re = _
    rw [h.adj hz.soft g.soft, ip_symm, ← ip_cut g t, ip_sq g.soft]
  obtain ⟨w, hw, wn, bw, low⟩ := f.minimize_full hv nv
  rw [r hw, r hv, sq_le_sq₀ (knorm2_nonneg _) (knorm2_nonneg _)] at low
  rw [r hw] at bw

  let y := cut (T w)
  have hy : Ceil y := cut_span (h.soft hw.soft)
  change cut (T y) = knorm2 y ^ 2 • w at bw
  by_cases e : y + knorm2 y • w = 0
  · have nz : w ≠ 0 := fun z => by simp [z] at wn
    refine ⟨w, hw, nz, - knorm2 y, ?_, ?_⟩
    · rw [neg_smul, ← add_eq_zero_iff_eq_neg]; exact e
    · rwa [abs_neg, abs_of_nonneg (knorm2_nonneg _)]
  · refine ⟨_, hy.add (hw.smulK _), e, knorm2 y, ?_, ?_⟩
    · rw [h.linear.map_add hy.soft (hw.smulK _).soft, h.linear.map_real hw.soft, cut_add,
        cut_real, bw, smul_add, sq, mul_smul, add_comm]
    · rwa [abs_of_nonneg (knorm2_nonneg _)]

/-- Extracting an eigenvalue near a quasimode. -/
theorem Form.extract (h : Form T) (hv : Ceil v) (nv : knorm2 v = 1) (e : K) :
    ∃ w, Ceil w ∧ knorm2 w = 1 ∧ ∃ x : K,
      cut (T w) = x • w ∧ |x - e| ≤ knorm2 (cut (T v - e • v)) := by
  obtain ⟨z, g, nz, a, E, l⟩ := (h.shift e).small_eigen hv nv
  have pos := g.soft.integrableZ.knorm2_pos.mpr nz
  have zz : cut z = z := g.proj
  change cut (T z - e • z) = _ at E
  rw [cut_sub, cut_real, zz, sub_eq_iff_eq_add, ← add_smul] at E
  refine ⟨_, g.smulK (knorm2 z)⁻¹, ?_, a + e, ?_, ?_⟩
  · rw [knorm2_smulK, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  · rw [h.linear.map_real g.soft, cut_real, E, smul_comm]
  · rw [add_sub_cancel_right]; exact l

/-! ## Basic estimates -/

theorem sob_neg (j : ℕ) (v : Orbital) : sob j (-v) = sob j v := by
  simpa using sob_smulK j (-1) v

theorem sob_sub_le (hv : SoftZ v) (hw : SoftZ w) (j : ℕ) :
    sob j (v - w) ≤ sob j v + sob j w := by
  simpa only [sob_neg, sub_eq_add_neg] using sob_add_le hv (soft_neg hw) j

theorem sob_add (hv : SoftZ v) (hw : SoftZ w) (j : ℕ) :
    sob j (v + w) ≲ₖ sob j v + sob j w :=
  .of_le (sob_nonneg ..) (sob_add_le hv hw j)

theorem sob_sub (hv : SoftZ v) (hw : SoftZ w) (j : ℕ) :
    sob j (v - w) ≲ₖ sob j v + sob j w :=
  .of_le (sob_nonneg ..) (sob_sub_le hv hw j)

theorem sob_cut (hv : SoftZ v) (j : ℕ) : sob j (cut v) ≲ₖ sob j v :=
  .of_le (sob_nonneg ..) (sob_kProj_le hv j _)

theorem sob_weaker (hv : SoftZ v) {i} (hij : i ≤ j) : sob i v ≲ₖ sob j v :=
  .of_le (sob_nonneg ..) (sob_mono hv hij)

theorem norm_weaker (hv : SoftZ v) (j : ℕ) : knorm2 v ≲ₖ sob j v :=
  .of_le (knorm2_nonneg ..) (norm_sob hv j)

theorem norm_add (hv : SoftZ v) (hw : SoftZ w) :
    knorm2 (v + w) ≲ₖ knorm2 v + knorm2 w :=
  .of_le (knorm2_nonneg ..) (hv.integrableZ.knorm2_add_le hw.integrableZ)

theorem norm_sub (hv : SoftZ v) (hw : SoftZ w) :
    knorm2 (v - w) ≲ₖ knorm2 v + knorm2 w := by
  simpa only [knorm2_neg, sub_eq_add_neg] using norm_add hv (soft_neg hw)

theorem norm_cut (hv : SoftZ v) : knorm2 (cut v) ≲ₖ knorm2 v :=
  .of_le (knorm2_nonneg ..) (knorm2_kProj_le _ hv)

theorem ip_bound (hv : SoftZ v) (hw : SoftZ w) :
    (kip2 v w).abs ≲ₖ knorm2 v * knorm2 w :=
  .of_le (KC.abs_nonneg _) (ip_le hv hw)

omit [Backing] in
theorem bound_add_split {b : Ultra.Budget} {x y R : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y ≲ₖ[b] R ↔ x ≲ₖ[b] R ∧ y ≲ₖ[b] R :=
  ⟨fun h => ⟨(KBound.of_le hx (le_add_of_nonneg_right hy)).trans h,
    (KBound.of_le hy (le_add_of_nonneg_left hx)).trans h⟩, fun h => h.1.add h.2⟩

omit [Backing] in
theorem tiny_add_split {b : Ultra.Budget} {x y R : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x + y ≺ₖ[b] R ↔ x ≺ₖ[b] R ∧ y ≺ₖ[b] R :=
  ⟨fun h => ⟨(KBound.of_le hx (le_add_of_nonneg_right hy)).trans_strict h,
    (KBound.of_le hy (le_add_of_nonneg_left hx)).trans_strict h⟩, fun h => h.1.add h.2⟩

/-! ## High-mode coercivity -/

/-- A convenient comparison with the point-trap energy. Used on
states with little low-mode content. -/
def Tight (T : Op) : Prop :=
  ∀ v, SoftZ v → score T v ≲ₖ knorm2 v ^ 2 → Point.energy v ≲ₖ knorm2 v ^ 2

/-- Low spectral projections are small relative to R. -/
def HighTail (v : Orbital) (R : K) : Prop :=
  ∀ n : ℕ, knorm2 (kProj n v) ≺ₖ R

variable {R e L : K}

theorem high_of_tiny (hv : SoftZ v) (small : knorm2 v ≺ₖ R) : HighTail v R :=
  fun _ => (KBound.of_le (knorm2_nonneg _) (knorm2_kProj_le _ hv)).trans_strict small

theorem high_tight (hv : SoftZ v) (high : HighTail v (knorm2 v)) :
    ¬ Point.energy v ≲ₖ knorm2 v ^ 2 := by
  intro h
  obtain ⟨r, -, hr⟩ := kbound_iff.mp h
  rw [abs_of_nonneg (sq_nonneg (knorm2 v))] at hr
  obtain ⟨B, n, g⟩ := Point.Apex.peak.tight (r + 1)
  have le := g v hv
  rw [map_add, map_one] at le
  have sm := (high n).pow (by decide : (2:ℕ) ≠ 0)
  have sm' := ((KBound.real B).mul_left (.refl (knorm2 (kProj n v) ^ 2))).trans_strict sm
  have lt := sm'.lt
  rw [abs_of_nonneg (sq_nonneg (knorm2 v))] at lt
  linarith only [(abs_le.mp hr).2, le, (abs_lt.mp lt).2]

theorem score_shift (hv : SoftZ v) :
    score (shift T e) v = score T v - e * knorm2 v ^ 2 := by
  rw [score, shift, kip2_sub_right, kip2_real_right, KC.sub_re, KC.smul_re, ip_sq hv, score]

theorem Tight.shift (h : Tight T) (he : e ≲ₖ 1) : Tight (shift T e) := by
  intro v hv s
  apply h v hv
  rw [score_shift hv] at s
  simpa only [sub_add_cancel] using s.add (he.mul_left (.refl (knorm2 v ^ 2)))

theorem Tight.force (h : Tight T) (f : Form T)
    (hv : Gal L v) (high : HighTail v R)
    (b : knorm2 (kProj L (T v)) ≲ₖ R) :
    knorm2 v ≺ₖ R := by
  intro no
  apply high_tight hv.soft (fun n => (high n).trans_bound no)
  apply h v hv.soft
  have tv := f.soft hv.soft
  have ip := ip_bound hv.soft (softZ_kProj L tv)
  rw [kip2_kProj L hv.soft tv, hv.proj] at ip
  rw [score, sq]
  calc
    _ ≲ₖ (kip2 v (T v)).abs := .of_abs_le (by
      rw [abs_of_nonneg (KC.abs_nonneg _)]
      exact KC.abs_re_le_abs _)
    _ ≲ₖ _ := ip.trans ((KBound.refl _).mul (b.trans no))

/-- Single-order version of `Ellipse`. -/
def Elliptic (j : ℕ) (T : Op) : Prop :=
  ∀ {e : K} {v}, e ≲ₖ 1 → Ceil v →
    sob j v ≲ₖ knorm2 v + sob j (cut (T v - e • v))

omit [Backing] in
theorem Elliptic.shift (h : Elliptic j T) (he : e ≲ₖ 1) : Elliptic j (shift T e) := by
  intro a v ha hv
  change _ ≲ₖ _ + sob j (cut (T v - e • v - a • v))
  rw [sub_sub, ← add_smul]
  exact h (he.add ha) hv

theorem sob_low (hv : SoftZ v) (n j : ℕ) :
    sob j (kProj n v) ≲ₖ knorm2 (kProj n v) := by
  have b := sob_kProj_le_pow (softZ_kProj n hv) 0 j n
  rw [kProj_idem _ hv, zero_add, sob_zero (softZ_kProj n hv)] at b
  refine (KBound.of_le (sob_nonneg ..) b).trans (KBound.mul_left ?_ .rfl)
  have a : K.sqrt (1 + (n:K)) ≲ₖ 1 := by kgrow []
  simpa only [one_pow] using a.pow j

/-! ## Ladder commutation -/

/-- A one-derivative cost for the commutator. -/
def Ladder (j : ℕ) (T : Op) : Prop :=
  ∀ v, SoftZ v → ∀ i,
    sob j (kAnnih 1 i (T v) - T (kAnnih 1 i v)) ≲ₖ sob (j + 1) v

theorem Ladder.shift (a : Ladder j T) (h : Form T) (e : K) :
    Ladder j (shift T e) := by
  intro v hv i
  dsimp only [Static.shift]
  rw [(packetOp_kAnnih 1 i).map_sub (h.soft hv) (soft_real hv e),
    (packetOp_kAnnih 1 i).map_real hv, sub_sub_sub_cancel_right]
  exact a _ hv _

theorem HighTail.lower (a : HighTail v R) (hv : SoftZ v) (i : Fin 2) :
    HighTail (kAnnih 1 i v) R := by
  intro n
  let w := kProj (n + 1 : ℕ) v
  have hw : SoftZ w := softZ_kProj _ hv
  have e : kAnnih 1 i w = kProj n (kAnnih 1 i v) := by
    unfold w
    rw [kAnnih_kProj unitary_one i _ hv, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [← e, ← sob_zero (softZ_kAnnih _ _ hw)]
  calc
    _ ≲ₖ sob (0 + 1) w := .of_le (sob_nonneg ..) (sob_kAnnih hw 0 i)
    _ ≲ₖ knorm2 w := sob_low hv (n + 1) _
    _ ≺ₖ _ := a (n + 1)

private theorem ladder_force (f : Form T) (tight : Tight T) (a : ∀ k < j, Ladder k T)
    (hv : Gal L v) (high : HighTail v R)
    (b : sob j (kProj L (T v)) ≲ₖ R) (c : sob j v ≲ₖ R) :
    sob j v ≺ₖ R := by
  induction j generalizing v L with
  | zero =>
    rw [sob_zero hv.soft]
    exact tight.force f hv high ((norm_weaker (softZ_kProj _ (f.soft hv.soft)) _).trans b)
  | succ j ih =>
    have st := f.soft hv.soft
    have sp := softZ_kProj L st
    have n := tight.force f hv high ((norm_weaker sp _).trans b)
    have lo (i : Fin 2) : sob j (kAnnih 1 i v) ≺ₖ R := by
      have r := hv.kAnnih i
      refine ih (fun k hk => a k (by omega)) r (high.lower hv.soft i) ?_
        ((KBound.of_le (sob_nonneg ..) (sob_kAnnih hv.soft j i)).trans c)
      let w := kAnnih 1 i (T v) - T (kAnnih 1 i v)
      have sw : SoftZ w := soft_sub (softZ_kAnnih _ _ st) (f.soft r.soft)
      rw [show T (kAnnih 1 i v) = kAnnih 1 i (T v) - w from (sub_sub_cancel ..).symm,
        ← galMap_apply, map_sub, galMap_apply, galMap_apply,
        ← kAnnih_kProj unitary_one i _ st]
      refine (sob_sub (softZ_kAnnih _ _ sp) (softZ_kProj _ sw) j).trans (KBound.add ?_ ?_)
      · exact (KBound.of_le (sob_nonneg ..) (sob_kAnnih sp j i)).trans b
      · exact (KBound.of_le (sob_nonneg ..) (sob_kProj_le sw j _)).trans
          ((a j (by omega) v hv.soft i).trans c)
    refine (sob_succ hv.soft j).1.trans_strict (n.add ?_)
    rw [Fin.sum_univ_two]
    exact (lo 0).add (lo 1)

theorem ladder_ellipse (f : Form T) (tight : Tight T) (a : ∀ k < j, Ladder k T) :
    Elliptic j T := by
  intro e v he hv
  refine not_kstrict.mp fun no => ?_
  obtain ⟨n, b⟩ := (tiny_add_split (knorm2_nonneg _) (sob_nonneg ..)).mp no
  exact ladder_force (f.shift e) (tight.shift he) (fun k hk => (a k hk).shift f e)
    hv (high_of_tiny hv.soft n) b.bound .rfl .rfl

/-! ## Interpolation

We'll show that high-mode coercivity and the elliptic estimate at
twice a given order imply the elliptic estimate at the order itself.
We'll use this to get the odd-order estimates when we directly have
the even ones (in a regime where we can compare with point-trap
estimates by a direct perturbation). This avoids needing a more
general interpolation theorem or complex analysis in K. -/

theorem form_sobOp (j : ℕ) : Form (sobOp j) := by
  let s := fun m : Y => ((K.sqrt (1 + kDeg m) ^ j : K) : KC)
  have l : Lifts s :=
    (((LiftsOn.const 1).add lifts_kDeg).sqrt.pow _).ofK
  have a : LiftsOn s gridZ.set := l.restrict _
  change Form (kSymbolOp 1 s)
  constructor
  · intro v w hv hw
    rw [kip2_kSymbolOp unitary_one a hv hw]
    simp only [s, KC.conj_ofK]
  · intro A X _ _ _ _ hp c
    exact ⟨liftsOn_kSymbolOp unitary_one
        (a.comp LiftsOn.id.snd (fun _ hx => hx.2)) c.lifts c.band,
      fun _ hx => band_kSymbolOp unitary_one a (le_trans (by norm_num) hp) (c.band _ hx)⟩

theorem project_sobOp (hv : SoftZ v) (L : K) (j : ℕ) :
    kProj L (sobOp j v) = sobOp j (kProj L v) := by
  have f := form_sobOp j
  refine kCoeff_ext unitary_one (softZ_kProj _ (f.soft hv)) (f.soft (softZ_kProj _ hv))
    (fun m _ => ?_)
  rw [kCoeff_kProj unitary_one _ (f.soft hv), kCoeff_sobOp unitary_one hv,
    kCoeff_sobOp unitary_one (softZ_kProj _ hv), kCoeff_kProj unitary_one _ hv]
  split
  · rfl
  · rw [smul_zero]

theorem ceil_sobOp (hv : Ceil v) (j : ℕ) : Ceil (sobOp j v) :=
  ⟨(form_sobOp j).soft hv.soft, by rw [project_sobOp hv.soft, hv.proj]⟩

theorem score_sobOp (hv : SoftZ v) (j : ℕ) :
    score (sobOp (j+j)) v = sob j v ^ 2 := by
  have f := form_sobOp j
  have sw := f.soft hv
  have d : sobOp (j+j) v = sobOp j (sobOp j v) := by
    refine kCoeff_ext unitary_one ((form_sobOp _).soft hv) (f.soft sw) (fun m _ => ?_)
    rw [kCoeff_sobOp unitary_one hv, kCoeff_sobOp unitary_one sw, kCoeff_sobOp unitary_one hv,
      pow_add, mul_smul]
  rw [score, d, f.adj hv sw]
  exact ip_sq sw

theorem HighTail.weight (a : HighTail v R) (hv : SoftZ v) (j : ℕ) :
    HighTail (sobOp j v) R := by
  intro n
  rw [project_sobOp hv]
  exact (sob_low hv n j).trans_strict (a n)

/- Suppose that on the order j sphere the order j elliptic estimate fails
at a minimizer v (at spectral parameter 0, by shifting). Write P
for cutoff, w=P T v and y=B w for B=sobOp(2j).

By the Euler equation v+P T y=q B v. By the order 2j estimate the
L² size of B v is controlled by R=1+(L² size of y). Thus the same
holds for P T y. But low modes of y are tiny, since those of w are.
High-mode coercivity then forces the L² size of y to be tiny.
This contradicts the order 2j estimate on v. -/

private theorem interp_contra (f : Form T) (tight : Tight T)
    (hv : Ceil v) (vn : sob j v = 1)
    (bound : sob (j+j) v ≲ₖ knorm2 v + sob (j+j) (cut (T v)))
    {q : K} (sm : q ≺ₖ 1)
    (eqn : v + cut (T (sobOp (j+j) (cut (T v)))) = q • sobOp (j+j) v)
    (vt : knorm2 v ≺ₖ 1) (rt : sob j (cut (T v)) ≺ₖ 1) :
    False := by
  let w := cut (T v)
  let y := sobOp (j+j) w
  let R := 1 + knorm2 y
  have hw : Ceil w := cut_span (f.soft hv.soft)
  have hy : Ceil y := ceil_sobOp hw _
  have ⟨one, yn⟩ : 1 ≲ₖ R ∧ knorm2 y ≲ₖ R :=
    (bound_add_split zero_le_one (knorm2_nonneg _)).mp .rfl
  have ht : HighTail w R := high_of_tiny hw.soft
    ((norm_weaker hw.soft j).trans_strict (rt.trans_bound one))
  have r := vt.trans_bound one
  have b : knorm2 (cut (T y)) ≲ₖ R := by
    rw [show cut (T y) = q • sobOp (j+j) v - v from eq_sub_of_add_eq' eqn]
    refine (norm_sub (soft_real (ceil_sobOp hv _).soft q) hv.soft).trans (KBound.add ?_ r.bound)
    rw [knorm2_smulK]
    exact sm.bound.abs.mul_left (bound.trans (r.bound.add yn))
  have n := tight.force f hy (ht.weight hw.soft _) b
  have u := bound.trans_strict (r.add n)
  have lt := (sob_weaker hv.soft (Nat.le_add_right j j)).trans_strict u
  rw [vn] at lt
  exact lt.add n .rfl

private theorem interp_unit (f : Form T) (tight : Tight T)
    (double : ∀ z, Ceil z → sob (j+j) z ≲ₖ knorm2 z + sob (j+j) (cut (T z)))
    (hv : Ceil v) (vn : sob j v = 1)
    (vt : knorm2 v ≺ₖ 1) (rt : sob j (cut (T v)) ≺ₖ 1) :
    False := by
  -- Minimize the sum of the squares of the would-be RHS norms.
  let B := sobOp (j+j)
  let A : Op := fun w => w + T (cut (B (cut (T w))))
  have fa : Form A := .plus .identity (f.sandwich (.sandwich .project (form_sobOp _)))
  have val {z} (hz : Ceil z) :
      score A z = knorm2 z ^ 2 + sob j (cut (T z)) ^ 2 := by
    have t := f.soft hz.soft
    have c := cut_span t
    have y := ceil_sobOp c (j+j)
    change (kip2 z (z + T (cut _))).re = _
    rw [kip2_add_right, KC.add_re, ip_sq hz.soft, f.adj hz.soft (cut_span y.soft).soft]
    unfold cut
    rw [kip2_kProj _ t y.soft]
    exact congrArg (_ + ·) (score_sobOp c.soft j)
  obtain ⟨w, m⟩ := fa.minimize .all hv trivial vn
  have pos : 0 ≤ score A w := by rw [val m.span]; positivity
  have tiny : score A w ≺ₖ 1 := by
    refine (KBound.of_le pos (m.least hv trivial vn)).trans_strict ?_
    rw [val hv]
    have a := (vt.pow (by decide : (2:ℕ) ≠ 0)).add (rt.pow (by decide))
    rwa [one_pow] at a
  have eq := m.euler fa .all (form_sobOp (j+j)) (fun _ hz => score_sobOp hz.soft j)
    trivial trivial
  have eq' : w + cut (T (sobOp (j+j) (cut (T w)))) = score A w • sobOp (j+j) w := by
    have c := cut_span (f.soft m.span.soft)
    change cut (w + T (cut (sobOp (j+j) (cut (T w))))) = _ at eq
    rw [cut_add] at eq
    unfold cut at eq
    rwa [m.span.proj, (ceil_sobOp c _).proj, (ceil_sobOp m.span _).proj] at eq
  have k := interp_contra f tight m.span m.norm (double _ m.span) tiny eq'
  rw [val m.span] at tiny
  obtain ⟨l, r⟩ := (tiny_add_split (sq_nonneg _) (sq_nonneg _)).mp tiny
  have sm {x : K} : x ^ 2 ≺ₖ 1 → x ≺ₖ 1 := fun a h =>
    a (by simpa only [one_pow] using h.pow 2)
  exact k (sm l) (sm r)

theorem interp_ellipse (f : Form T) (tight : Tight T)
    (double : Elliptic (j+j) T) : Elliptic j T := by
  intro x v hx hv
  refine not_kstrict.mp fun no => ?_
  have pos := lt_of_le_of_ne (sob_nonneg j v) (Ne.symm no.nz)
  obtain ⟨a, b⟩ := (tiny_add_split (knorm2_nonneg _) (sob_nonneg ..)).mp no
  have key {y : K} (l : y ≺ₖ sob j v) : |(sob j v)⁻¹| * y ≺ₖ 1 := by
    rw [abs_of_pos (inv_pos.mpr pos), ← mul_kstrict_mul_iff_right pos.ne', mul_comm _ y,
      mul_assoc, inv_mul_cancel₀ pos.ne', mul_one, one_mul]
    exact l
  refine interp_unit (j := j) (f.shift x) (tight.shift hx) (fun _ hz => double hx hz)
    (hv.smulK (sob j v)⁻¹) ?_ ?_ ?_
  · rw [sob_smulK, abs_of_pos (inv_pos.mpr pos), inv_mul_cancel₀ pos.ne']
  · rw [knorm2_smulK]; exact key a
  · rw [(f.shift x).linear.map_real hv.soft, cut_real, sob_smulK]; exact key b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static
