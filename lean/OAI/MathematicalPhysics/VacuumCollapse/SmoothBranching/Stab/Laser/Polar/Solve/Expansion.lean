module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve.Kelvin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Corner
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.LeakagePlus

/-!
# Charts and solvers

Converts between smooth charts with a formal logarithm and the polar
series calculus. Finishes the ordinary Helmholtz solve (K3.3), using
the leakage lemma to put the entire solution into a single phase.

Also obtains the singular subtraction at the outer face (K4.2) in
ordinary smooth families. We normalize the equation so the spatial
principal part at the axis is the Laplacian. Then the spacetime
operator differs from this by terms losing at most *one* weight,
fitting exactly into `Asym.solve`.

For the forthcoming tame transfer, we package each solution as
chart input → chart output subject to an exact, homogeneous
relation on each leaf (fixed auxiliary parameter; see
`Task`, `Adequate`). The relation for nonzero frequencies accounts
for variable aperture: it says that **whenever** a width condition
holds on the input slice, a corresponding one holds for the
radiation and the entire correction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter _root_.Set Asymptotics
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {s : ℝ} {n m : ℤ}

  {d e : ℕ} {f g : Fn E}

abbrev CR := Cyl × ℝ

/-- Smooth family, polynomial in the last variable. -/
structure Poly (d : ℕ) (a : E × ℝ → F) : Prop where
  smooth : ContDiff ℝ ∞ a
  poly (y : E) : P1 d (fun t ↦ a (y,t))

namespace Poly

variable {a b : E × ℝ → F}

lemma mono (ha : Poly d a) (h : d ≤ e) : Poly e a :=
  ⟨ha.smooth, fun y ↦ (ha.poly y).mono h⟩

lemma add (ha : Poly d a) (hb : Poly d b) : Poly d (a+b) :=
  ⟨ha.smooth.add hb.smooth, fun y ↦ (ha.poly y).add (hb.poly y)⟩

lemma zero : Poly d (0 : E × ℝ → F) :=
  ⟨contDiff_const, fun _ ↦ P1.zero⟩

lemma smul (ha : Poly d a) (c : ℝ) : Poly d (c • a) :=
  ⟨ha.smooth.const_smul c, fun y ↦ (ha.poly y).const_smul c⟩

lemma monomial {a : E → F} (ca : ContDiff ℝ ∞ a) (d : ℕ) :
    Poly d (fun z : E × ℝ ↦ z.2 ^ d • a z.1) :=
  ⟨(contDiff_snd.pow _).smul (ca.comp contDiff_fst), fun y ↦ P1.monomial (d := d) le_rfl (a y)⟩

end Poly

/-- Canonical unit-ray representation. -/
def RayRep (n : ℤ) (f : Fn E) (a : CR → E) :=
  ∀ x, r x = 1 → ∀ s, 0 < s →
    f (sc s x) = s^n • a ((s,x),Real.log s)

def UnitChart (n : ℤ) (d : ℕ) (f : Fn E) :=
  ∃ a, Poly d a ∧ RayRep n f a

namespace UnitChart

lemma zero : UnitChart n d (0 : Fn E) :=
  ⟨0,.zero,fun _ _ _ _ ↦ (smul_zero _).symm⟩

lemma add (hf : UnitChart n d f) (hg : UnitChart n d g) :
    UnitChart n d (f+g) := by
  obtain ⟨a,pa,ha⟩ := hf
  obtain ⟨b,pb,hb⟩ := hg
  exact ⟨_,pa.add pb,fun x hx s hs ↦ by
    rw [Fn.add_apply, ha x hx s hs, hb x hx s hs, Pi.add_apply, smul_add]⟩

lemma mono (hf : UnitChart n d f) (h : d ≤ e) : UnitChart n e f :=
  hf.imp fun _ ha ↦ ⟨ha.1.mono h,ha.2⟩

lemma monomial (hf : Bl n f) (d : ℕ) : UnitChart n d (lp d f) := by
  obtain ⟨a,ca,ha⟩ := hf.unitChart
  refine ⟨_, .monomial (ca.comp (contDiff_snd.prodMk contDiff_fst)) d,
    fun x hx s hs ↦ ?_⟩
  dsimp
  rw [lp_apply, logR_apply, r_sc hs, hx, mul_one, smul_comm (s^n), ha x hx s hs,
    zpow_neg, smul_inv_smul₀ (zpow_ne_zero _ hs.ne')]

lemma of_series {Z} (hf : Series Z n e f) (h : e ≤ d+1) : UnitChart n d f := by
  induction e generalizing f with
  | zero => rw [series_zero.mp hf]; exact .zero
  | succ e ih =>
    obtain ⟨a,ha,hf⟩ := series_succ.mp hf
    rw [← sub_add_cancel f (lp e a)]
    exact (ih hf (by omega)).add ((monomial ha.bl e).mono (by omega))

end UnitChart

lemma Expand.unit (hf : Expand n d f) : UnitChart n d f :=
  .of_series hf le_rfl

/-- Physical-space version through radial infinity. -/
def TailRep (n : ℤ) (u : X → E) (a : CR → E) :=
  ∀ x, r x = 1 → ∀ s, 0 < s →
    u (sc s⁻¹ x) = s^n • a ((s,x),Real.log s)

structure TailChart (n : ℤ) (d : ℕ) (u : X → E) : Prop where
  smooth : ContDiff ℝ ∞ u
  rep : ∃ a, Poly d a ∧ TailRep n u a

variable {u : X → E}

lemma FlipRep.tail_iff (hu : FlipRep u f) {a : CR → E} :
    TailRep n u a ↔ RayRep n f a :=
  forall_congr' fun _ ↦ forall_congr' fun hx ↦ forall_congr' fun _ ↦
    forall_congr' fun hs ↦ by rw [hu.ray hx hs]

lemma FlipRep.tail (hu : FlipRep u f) (hf : Expand n d f) : TailChart n d u :=
  ⟨hu.smooth, hf.unit.imp fun _ ha ↦ ⟨ha.1,hu.tail_iff.mpr ha.2⟩⟩

lemma Output.tail (hu : Output d u) : TailChart 1 d u := by
  obtain ⟨_,hr,hf⟩ := hu
  exact hr.tail hf

lemma shift_poly {a : ℝ → E} (pa : P1 d a) (b : ℝ) :
    P1 d (fun l ↦ a (l + b)) := by
  simpa only [Nat.mul_one] using pa.comp (P1.id.add (P1.const b))

lemma TailChart.laurent {u : X → ℂ} (hu : TailChart 0 d u) (t : T) :
    Laurent (slice u t) := by
  obtain ⟨a,pa,ha⟩ := hu.rep
  let g := fun z : (ℝ × V 3) × ℝ ↦
    a ((z.1.1 * (rad z.1.2)⁻¹,t,dir z.1.2), z.2 + Real.log (rad z.1.2)⁻¹)
  refine ⟨cd_slice hu.smooth _, 0,d,1,zero_lt_one,g, fun s _ _ y hy _ ↦ ?_⟩
  have hr : 0 < rad y := (by norm_num : (0:ℝ)<1/2).trans hy
  have ho := rad_pos_iff.mp hr
  refine ⟨shift_poly (pa.poly (s * (rad y)⁻¹,t,dir y)) (Real.log (rad y)⁻¹),
    fun l ↦ ?_,fun hs ↦ ?_⟩
  · have ci : ContDiffAt ℝ ∞ (fun y ↦ (rad y)⁻¹) y :=
      (contDiffAt_rad ho).inv hr.ne'
    exact pa.smooth.contDiffAt.comp _ (((contDiffAt_fst.fst.mul
      (ci.comp ((s,y),l) contDiffAt_fst.snd)).prodMk
      (contDiffAt_const.prodMk ((contDiffAt_dir ho).comp ((s,y),l) contDiffAt_fst.snd))).prodMk
      (contDiffAt_snd.add ((ci.log (inv_pos.mpr hr).ne').comp ((s,y),l) contDiffAt_fst.snd)))
  · have h := ha (t,dir y) (rad_dir ho) _ (mul_pos hs (inv_pos.mpr hr))
    rw [sc, mul_inv, inv_inv, mul_smul, rad_smul_dir, zpow_zero, one_smul,
      Real.log_mul hs.ne' (inv_pos.mpr hr).ne'] at h
    rw [pow_zero, one_smul]
    exact h

lemma laurent_add {f g : V 3 → ℂ} (hf : Laurent f) (hg : Laurent g) : Laurent (f+g) := by
  obtain ⟨n,j,r,hr,a,ha⟩ := hf.far
  obtain ⟨m,k,s,hs,b,hb⟩ := hg.far
  refine ⟨hf.smooth.add hg.smooth, n+m,max j k,min r s,lt_min hr hs,
    fun z ↦ z.1.1 ^ m • a z + z.1.1 ^ n • b z,
    fun p hp hp' y hy hy' ↦ ?_⟩
  obtain ⟨pa,ca,ea⟩ := ha p hp (lt_min_iff.mp hp').1 y hy hy'
  obtain ⟨pb,cb,eb⟩ := hb p hp (lt_min_iff.mp hp').2 y hy hy'
  exact ⟨((pa.mono (le_max_left ..)).const_smul (p^m)).add
      ((pb.mono (le_max_right ..)).const_smul (p^n)),
    fun l ↦ ((contDiffAt_fst.fst.pow _).smul (ca l)).add
      ((contDiffAt_fst.fst.pow _).smul (cb l)),
    fun h ↦ by
      dsimp only
      rw [← ea h, ← eb h, smul_smul, smul_smul, pow_add, Pi.add_apply,
        smul_add, mul_comm (p^m)]⟩

section

variable {f g : V 3 → ℂ} {δ : ℝ} {φ : V 3 → ℝ} {k : ℤ}

lemma laurent_smul (hf : Laurent f) (c : ℝ) : Laurent (c • f) := by
  obtain ⟨n,j,r,hr,a,ha⟩ := hf.far
  refine ⟨hf.smooth.const_smul c, n,j,r,hr,c • a, fun p hp hp' y hy hy' ↦ ?_⟩
  obtain ⟨pa,ca,ea⟩ := ha p hp hp' y hy hy'
  exact ⟨pa.const_smul c, fun l ↦ (ca l).const_smul c,
    fun h ↦ by rw [Pi.smul_apply, Pi.smul_apply, ← ea h, smul_comm]⟩

lemma laurent_zero : Laurent 0 :=
  ⟨contDiff_const, 0,0,1,zero_lt_one,0,
    fun _ _ _ _ _ _ ↦ ⟨P1.zero,fun _ ↦ contDiffAt_const,fun _ ↦ smul_zero _⟩⟩

lemma rapidOff_smul (hf : RapidOff δ f) (c : ℝ) : RapidOff δ (c • f) :=
  fun y hy hy' n ↦ (hf y hy hy' n).const_smul_left c

lemma rapidOff_add (hf : RapidOff δ f) (hg : RapidOff δ g) : RapidOff δ (f+g) :=
  fun y hy hy' n ↦ (hf y hy hy' n).add (hg y hy hy' n)

lemma rapidOff_zero : RapidOff δ 0 :=
  fun _ _ _ _ ↦ isBigO_zero _ _

lemma band_smul [BandTheory] (hf : ModeBand δ k f) (c : ℝ) : ModeBand δ k (c • f) := by
  intro y
  simp only [Pi.smul_apply, mul_smul_comm]
  exact (hf y).const_mul _

lemma ready_smul [BandTheory] (hf : HelmReady φ k δ f) (c : ℝ) :
    HelmReady φ k δ (c • f) := by
  obtain ⟨hr,b,hb,rb,h⟩ := hf
  refine ⟨rapidOff_smul hr c, _, laurent_smul hb c, rapidOff_smul rb c, ?_⟩
  rw [ph_smul, ph_smul, helm_smul_eq, ← smul_add]
  exact band_smul h c

lemma ready_unscale [BandTheory] {c : ℝ} (hc : c ≠ 0) (hf : HelmReady φ k δ (c • f)) :
    HelmReady φ k δ f :=
  inv_smul_smul₀ hc f ▸ ready_smul hf c⁻¹

lemma ready_zero [BandTheory] (hd : 0 ≤ δ) : HelmReady φ k δ 0 := by
  refine ⟨rapidOff_zero, 0, laurent_zero, rapidOff_zero, ?_⟩
  rw [ph_zero, helm_zero_eq, add_zero]
  intro y
  simp only [Pi.zero_apply, mul_zero]
  exact (Band1.const _).mono hd

lemma cd_ph (cφ : ContDiff ℝ ∞ φ) (cf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (ph φ k f) :=
  ((contDiff_oscK _).comp cφ).mul cf

end

/-! ## Leakage and the Helmholtz solution -/

/-- Width trade for controlling angular leakage. -/
structure Trade (φ : V 3 → ℝ) (k : ℤ) (δ ε : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ ε
  control {f l : V 3 → ℂ} : Laurent f → RapidOff δ f → Outgoing k l →
    ModeBand δ k (helm k (ph φ k f + l)) →
      ∀ y, rad y = 1 → y 2 < 1 - ε →
        RightFlat (fun s ↦ l (s⁻¹ • y)) ∧ RightFlat (fun s ↦ ph φ (-k) l (s⁻¹ • y))

variable {φ : V 3 → ℝ} {k : ℤ} {δ ε : ℝ}

lemma trade [LeakagePlus] (hφ : BlendPhase φ) (hk : k ≠ 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → Trade φ k (δ*w) (ε*w) := by
  obtain ⟨c,⟨cp,cl⟩,h⟩ := LeakagePlus.control k hφ
  let r := min ε 1
  have p : 0 < r := lt_min hε zero_lt_one
  refine ⟨c*r,mul_pos cp p,fun w pw wl ↦ ?_⟩
  rw [mul_assoc]
  have pl := mul_pos p pw
  have le : r*w ≤ ε*w := mul_le_mul_of_nonneg_right (min_le_left ..) pw.le
  refine ⟨mul_pos cp pl,(mul_le_of_le_one_left pl.le cl).trans le,
    fun {f l} hf hr hl hb y hy h' ↦ ?_⟩
  have hh := (h _ pl ((mul_le_of_le_one_left pw.le (min_le_right ..)).trans wl) f l hf (fun _ ↦ hr) hl hb).2 hk
    y hy (h'.trans_le (sub_le_sub_left le 1))
  refine ⟨hh,?_⟩
  exact fun j ↦ (isBigO_of_le _ (fun _ ↦ by rw [ph, norm_mul, norm_oscK, one_mul])).trans
    (hh j)

/-- Relation for the transfer step, slice by slice. -/
structure Corrects (φ : V 3 → ℝ) (k : ℤ) (f v A : V 3 → ℂ) : Prop where
  eq : helm k (ph φ k v) = ph φ k f
  zero : f = 0 → v = 0
  limit (y : V 3) : rad y = 1 →
    Tendsto (fun s : ℝ ↦ s⁻¹ • v (s⁻¹ • y)) (𝓝[>] 0) (𝓝 (A y))
  width {δ ε : ℝ} : Trade φ k δ ε → HelmReady φ k δ f →
    RapidOff ε v ∧ ∀ y : V 3, rad y = 1 → y 2 < 1 - ε → A y = 0

lemma Corrects.smul [BandTheory] {f v A : V 3 → ℂ} (h : Corrects φ k f v A)
    {c : ℝ} (hc : c ≠ 0) :
    Corrects φ k (c • f) (c • v) (c • A) := by
  refine ⟨by rw [ph_smul, helm_smul_eq, h.eq, ph_smul],
    fun hz ↦ ?_, fun y hy ↦ ?_, fun hh hr ↦ ?_⟩
  · rw [h.zero, smul_zero]
    exact smul_right_injective (V 3 → ℂ) hc (hz.trans (smul_zero _).symm)
  · simp only [Pi.smul_apply]
    simpa only [smul_comm c] using (h.limit y hy).const_smul c
  · obtain ⟨hr',hz⟩ := h.width hh (ready_unscale hc hr)
    exact ⟨rapidOff_smul hr' c,fun y hy hy' ↦ by rw [Pi.smul_apply, hz y hy hy', smul_zero]⟩

namespace Tentative

variable {u v l : X → ℂ} {B : Cyl → ℂ} {t : T}

lemma flat (h : Tentative k φ d u v l B) (hφ : BlendPhase φ) (ht : Trade φ k δ ε)
    (hr : HelmReady φ k δ (slice u t)) (y : V 3) (hy : rad y = 1) (hy' : y 2 < 1 - ε) :
    RightFlat (fun s ↦ slice l t (s⁻¹ • y)) ∧
      RightFlat (fun s ↦ ph φ (-k) (slice l t) (s⁻¹ • y)) := by
  obtain ⟨_,rg,hg⟩ := h.parametrix
  have hv := (rg.tail (d := d+1) (n := 0) (Series.mono hg (by decide) Subset.rfl)).laurent t
  obtain ⟨hr,c,hc,rc,hb⟩ := hr
  refine ht.control (laurent_add hc hv) (rapidOff_add rc (h.rapid t _ hr))
    (h.tail.outgoing t) ?_ y hy hy'
  have cv : ContDiff ℝ ∞ (ph φ k (slice v t) + slice l t) :=
    (cd_ph hφ.smooth hv.smooth (k := k)).add ((h.tail.outgoing t).smooth)
  rw [ph_add, add_assoc, helm_add_eq (cd_ph hφ.smooth hc.smooth) cv, h.eq]
  exact hb

lemma corrects (h : Tentative k φ d u v l B) (hφ : BlendPhase φ)
    {A : V 3 → ℂ}
    (hlim : ∀ y, rad y = 1 →
      Tendsto (fun s : ℝ ↦ s⁻¹ • ph φ (-k) (slice l t) (s⁻¹ • y))
        (𝓝[>] 0) (𝓝 (A y))) :
    Corrects φ k (slice u t) (slice v t + ph φ (-k) (slice l t)) A := by
  refine ⟨by rw [ph_add, ph_cancel, h.eq], fun hz ↦ ?_, fun y hy ↦ ?_, fun ht hr ↦ ?_⟩
  · obtain ⟨zv,zl⟩ := h.silent t hz
    rw [zv, zl, ph_zero, add_zero]
  · obtain ⟨_,rg,hg⟩ := h.parametrix
    have hx : r (t,y) = 1 := hy
    have hsum := (Series.limit hg hx).add (hlim y hy)
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Pi.add_apply, smul_add, ← rg.ray hx hs]
    rfl
  · refine ⟨rapidOff_add ((h.rapid t _ hr.1).mono ht.le)
      (fun y hy hy' ↦ (h.flat hφ ht hr y hy (lt_of_abs_lt hy')).2),fun y hy hy' ↦ ?_⟩
    have hz := ((right_rate (h.flat hφ ht hr y hy hy').2 2).shift (-1)).limit (by decide)
    simp only [zpow_neg, zpow_one] at hz
    exact tendsto_nhds_unique (hlim y hy) hz

end Tentative

/-- Parametric inner correction, nonzero frequency. -/
theorem nonzero_solve [HelmKernel] [LeakagePlus] (hφ : BlendPhase φ) (hk : k ≠ 0) :
    ∃ δ, 0 < δ ∧ ∀ u : X → ℂ, Input d u →
      (∀ t, HelmReady φ k δ (slice u t)) →
        ∃ v A, TailChart 1 (d+1) v ∧ ContDiff ℝ ∞ A ∧
          ∀ t, Corrects φ k (slice u t) (slice v t) (slice A t) := by
  obtain ⟨p,ε,s,hc⟩ := caps k hφ
  obtain ⟨δ,_,ht⟩ := trade hφ hk hc.pos
  specialize ht 1 zero_lt_one le_rfl
  simp only [mul_one] at ht
  refine ⟨δ,ht.pos, fun u hu hr ↦ ?_⟩
  obtain ⟨v,l,B,h⟩ := hc.tentative hk hu (fun t ↦ (hr t).1.mono ht.le)
  have hz : ∀ x ∈ offNorth ε, r x = 1 → RightFlat (fun t ↦ l (sc t⁻¹ x)) := by
    intro x hx h1
    exact (h.flat hφ ht (hr x.1) x.2 h1 (by rw [← height_unit h1]; exact hx)).1
  obtain ⟨_,rb,hb,hlim⟩ := h.tail.rephase zoneNorth.cone hc.radius hc.north hc.bl hc.rep hz
  obtain ⟨_,rg,hg⟩ := h.parametrix
  refine ⟨_, fun x ↦ B (0,x), (rg.add rb).tail ?_,
    h.tail.chart.comp (contDiff_const.prodMk contDiff_id),
    fun t ↦ h.corrects hφ (fun y hy ↦ hlim (t,y) hy)⟩
  exact Expand.add (Series.mono hg (by decide) Subset.rfl) (hb.expand _)

/-! ## Canonical inputs and redundant outputs -/

namespace Poly

lemma comp {a : E × ℝ → F} (ha : Poly d a) {g : G → E} (cg : ContDiff ℝ ∞ g) :
    Poly d (fun z : G × ℝ ↦ a (g z.1,z.2)) :=
  ⟨ha.smooth.comp ((cg.comp contDiff_fst).prodMk contDiff_snd), fun y ↦ ha.poly (g y)⟩

lemma shift {a : E × ℝ → F} (ha : Poly d a) {g : G → E} {b : G → ℝ}
    (cg : ContDiff ℝ ∞ g) (cb : ContDiff ℝ ∞ b) :
    Poly d (fun z : G × ℝ ↦ a (g z.1,z.2 + b z.1)) :=
  ⟨ha.smooth.comp ((cg.comp contDiff_fst).prodMk
    (contDiff_snd.add (cb.comp contDiff_fst))),
    fun y ↦ shift_poly (ha.poly (g y)) (b y)⟩

lemma constant {b : E → F} (cb : ContDiff ℝ ∞ b) :
    Poly d (fun z : E × ℝ ↦ b z.1) :=
  ⟨cb.comp contDiff_fst, fun y ↦ P1.const (b y)⟩

lemma times {a : E × ℝ → F} (ha : Poly d a) {b : E → ℝ} (cb : ContDiff ℝ ∞ b) :
    Poly d (fun z : E × ℝ ↦ b z.1 • a z) :=
  ⟨(cb.comp contDiff_fst).smul ha.smooth,fun y ↦ (ha.poly y).const_smul (b y)⟩

end Poly

/-- Smooth positive replacement for a square root on nonnegative inputs.
Agrees for radii at least 1/4. -/
def pad (s : ℝ) := √(s + (1 - mask (16*s)))

lemma pad_arg (hs : 0 ≤ s) : 0 < s + (1 - mask (16*s)) := by
  rcases hs.eq_or_lt with h|h
  · rw [← h, mask_small] <;> norm_num
  · exact add_pos_of_pos_of_nonneg h (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma pad_pos (hs : 0 ≤ s) : 0 < pad s := Real.sqrt_pos_of_pos (pad_arg hs)

lemma pad_sq (hs : 1/4 ≤ s) : pad (s^2) = s := by
  have h : (0:ℝ) ≤ 1/4 := by norm_num
  have h' := pow_le_pow_left₀ h hs 2
  rw [pad, mask_large (by linarith only [h']), sub_self, add_zero, Real.sqrt_sq (h.trans hs)]

lemma cd_pad {g : E → ℝ} (cg : ContDiff ℝ ∞ g) (hg : ∀ y, 0 ≤ g y) :
    ContDiff ℝ ∞ (fun y ↦ pad (g y)) :=
  (cg.add (contDiff_const.sub (cd_mask.comp (contDiff_const.mul cg)))).sqrt
    fun y ↦ (pad_arg (hg y)).ne'

def radPad (x : X) := pad (r x ^ 2)
def angPad (x : X) := sc (radPad x)⁻¹ x

lemma radPad_pos (x : X) : 0 < radPad x := pad_pos (sq_nonneg _)

lemma cd_radPad : ContDiff ℝ ∞ radPad :=
  cd_pad (contDiff_sq_rad.comp contDiff_snd) fun _ ↦ sq_nonneg _

lemma cd_angPad : ContDiff ℝ ∞ angPad :=
  cd_sc.comp ((cd_radPad.inv fun x ↦ (radPad_pos x).ne').prodMk contDiff_id)

lemma pad_eq (hx : 1/2 < r x) :
    Off x ∧ radPad x = r x ∧ angPad x = ang x := by
  have h : radPad x = r x := pad_sq (by linarith only [hx])
  exact ⟨rad_pos_iff.mp (h ▸ radPad_pos x : 0 < r x),h,by rw [angPad,h,ang]⟩

lemma change_unit {a : CR → E} (pa : Poly d a) (b : X → ℝ)
    (cb : ContDiff ℝ ∞ b) (hb : ∀ x, 0 < b x) :
    Poly d (fun z : CR ↦
      a ((z.1.1 * b z.1.2,angPad z.1.2),z.2 + Real.log (b z.1.2))) :=
  pa.shift (g := fun y : Cyl ↦ (y.1 * b y.2,angPad y.2))
    (b := fun y : Cyl ↦ Real.log (b y.2))
    ((contDiff_fst.mul (cb.comp contDiff_snd)).prodMk (cd_angPad.comp contDiff_snd))
    ((cb.log fun x ↦ (hb x).ne').comp contDiff_snd)

lemma Expand.redundant (hf : Expand 0 d f) : ∃ a, Poly d a ∧
    ∀ s, 0 < s → ∀ x, 1/2 < r x → f (sc s x) = a ((s,x),Real.log s) := by
  obtain ⟨a,pa,ha⟩ := hf.unit
  refine ⟨_,change_unit pa _ cd_radPad radPad_pos,fun s hs x hx ↦ ?_⟩
  obtain ⟨ho,hr,hang⟩ := pad_eq hx
  have h := ha _ ho.unit _ (mul_pos hs ho.pos)
  rw [← sc_sc, sc_ang, zpow_zero, one_smul, Real.log_mul hs.ne' ho.pos.ne'] at h
  rw [hr, hang]
  exact h

lemma TailChart.redundant_ext (hu : TailChart 0 d u) : ∃ a, Poly d a ∧
    ∀ s, 0 < s → ∀ x, 1/2 < r x → u (sc s⁻¹ x) = a ((s,x),Real.log s) := by
  obtain ⟨a,pa,ha⟩ := hu.rep
  refine ⟨_,change_unit pa (fun x ↦ (radPad x)⁻¹)
    (cd_radPad.inv fun x ↦ (radPad_pos x).ne') (fun x ↦ inv_pos.mpr (radPad_pos x)),
    fun s hs x hx ↦ ?_⟩
  obtain ⟨ho,hr,hang⟩ := pad_eq hx
  have hi := inv_pos.mpr ho.pos
  have h := ha _ ho.unit _ (mul_pos hs hi)
  rw [mul_inv, inv_inv, ← sc_sc, sc_ang, zpow_zero, one_smul, Real.log_mul hs.ne' hi.ne'] at h
  rw [hr, hang]
  exact h

lemma TailChart.redundant_zero (hu : TailChart 0 d u) : ∃ a, Poly d a ∧
    ∀ s, 0 < s → ∀ x, 1/2 < max (r x) s → u (sc s⁻¹ x) = a ((s,x),Real.log s) := by
  obtain ⟨a,pa,ha⟩ := hu.redundant_ext
  let b := fun y : Cyl ↦ u (sc (pad (y.1^2))⁻¹ y.2)
  let m := fun y : Cyl ↦ mask (2*y.1)
  have cb : ContDiff ℝ ∞ b := hu.smooth.comp
    (cd_sc.comp (((cd_pad (contDiff_fst.pow 2) (fun _ ↦ sq_nonneg _)).inv
      (fun _ ↦ (pad_pos (sq_nonneg _)).ne')).prodMk contDiff_snd))
  have cm : ContDiff ℝ ∞ m := cd_mask.comp (contDiff_const.mul contDiff_fst)
  refine ⟨_, ((Poly.constant cb).times cm).add
    (pa.times (b := fun y ↦ 1 - m y) (contDiff_const.sub cm)),fun s hs x hx ↦ ?_⟩
  change u (sc s⁻¹ x) = mask (2*s) • u (sc (pad (s^2))⁻¹ x) +
    (1 - mask (2*s)) • a ((s,x),Real.log s)
  rcases lt_max_iff.mp hx with hx|hx
  · rw [← ha s hs x hx]
    rcases le_total (1/4) s with h|h
    · rw [pad_sq h, ← add_smul, add_sub_cancel, one_smul]
    · rw [mask_small (by linarith only [h]), zero_smul, sub_zero, one_smul, zero_add]
  · rw [mask_large (by linarith only [hx]), pad_sq (by linarith only [hx]),
      one_smul, sub_self, zero_smul, add_zero]

def size (x : X) := √(r x ^ 2 + 1)
def hyp (s : ℝ) := √(1 + s^2)

lemma size_pos (x : X) : 0 < size x := Real.sqrt_pos_of_pos (by positivity)
lemma hyp_pos (s : ℝ) : 0 < hyp s := Real.sqrt_pos_of_pos (by positivity)

lemma cd_size : ContDiff ℝ ∞ size :=
  ((contDiff_sq_rad.comp contDiff_snd).add contDiff_const).sqrt (fun _ ↦ by dsimp; positivity)

lemma cd_hyp : ContDiff ℝ ∞ hyp :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun _ ↦ by dsimp; positivity)

lemma size_ray (hs : 0 < s) (hx : r x = 1) :
    size (sc s⁻¹ x) = s⁻¹ * hyp s := by
  rw [size, r_sc (inv_pos.mpr hs), hx, mul_one, hyp,
    show s⁻¹ ^ 2 + 1 = s⁻¹ ^ 2 * (1 + s^2) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hs).le]

lemma TailChart.weight (hu : TailChart 1 d u) :
    TailChart 0 d (fun x ↦ size x • u x) := by
  obtain ⟨a,pa,ha⟩ := hu.rep
  refine ⟨cd_size.smul hu.smooth, _, pa.times (b := fun y ↦ hyp y.1) (cd_hyp.comp contDiff_fst),
    fun x hx s hs ↦ ?_⟩
  dsimp only
  rw [size_ray hs hx, ha x hx s hs, smul_smul, zpow_one, zpow_zero,
    one_smul, mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]

def farCast (a : CR → E) (x : X) : E :=
  let q := (size x)⁻¹
  q^3 • a ((q,sc q x),Real.log q)

lemma tailCast {a : CR → E} (pa : Poly d a) : TailChart 3 d (farCast a) := by
  let q := fun x ↦ (size x)⁻¹
  have hq (x) : 0 < q x := inv_pos.mpr (size_pos x)
  have cq : ContDiff ℝ ∞ q := cd_size.inv (fun x ↦ (size_pos x).ne')
  let b := fun z : Cyl ↦ (hyp z.1)⁻¹
  have cb : ContDiff ℝ ∞ b :=
    (cd_hyp.inv (fun s ↦ (hyp_pos s).ne')).comp contDiff_fst
  have hb (z) : 0 < b z := inv_pos.mpr (hyp_pos z.1)
  have cg : ContDiff ℝ ∞ (fun z : Cyl ↦ (z.1*b z, sc (b z) z.2)) :=
    (contDiff_fst.mul cb).prodMk (cd_sc.comp (cb.prodMk contDiff_snd))
  refine ⟨(cq.pow 3).smul (pa.smooth.comp
    ((cq.prodMk (cd_sc.comp (cq.prodMk contDiff_id))).prodMk
      (cq.log fun x ↦ (hq x).ne'))),
    _, (pa.shift cg (cb.log fun z ↦ (hb z).ne')).times (cb.pow 3),
    fun x hx s hs ↦ ?_⟩
  dsimp only [farCast,b]
  rw [size_ray hs hx, mul_inv, inv_inv, Real.log_mul hs.ne' (inv_ne_zero (hyp_pos _).ne'),
    sc_sc, mul_right_comm, mul_inv_cancel₀ hs.ne', one_mul, mul_pow, smul_smul,
    zpow_ofNat]

def axisCast (a : CR → E) (x : X) : E :=
  (r x ^ 2)⁻¹ • a ((r x, ang x), Real.log (r x))

lemma unitCast {a : CR → E} (pa : Poly d a) :
    ∃ f : Fn E, UnitChart (-2) d f ∧ ∀ x, Off x → f x = axisCast a x := by
  let f := field (axisCast a) fun x hx ↦
    ((hx.cdr.pow 2).inv (pow_ne_zero _ hx.pos.ne')).smul (pa.smooth.contDiffAt.comp x
      ((hx.cdr.prodMk hx.cdang).prodMk (hx.cdr.log hx.pos.ne')))
  have e : ∀ x, Off x → f x = axisCast a x := fun _ hx ↦ field_apply hx
  refine ⟨f, ⟨a,pa,fun x hx s hs ↦ ?_⟩, e⟩
  rw [e _ ((Off.of_unit hx).sc hs), axisCast, ang_sc hs, r_sc hs, ang, hx, inv_one,
    sc_one, mul_one, zpow_neg, zpow_ofNat]

lemma TailChart.push (hu : TailChart n d u) (B : E →L[ℝ] F) :
    TailChart n d (fun x ↦ B (u x)) := by
  obtain ⟨a,pa,ha⟩ := hu.rep
  exact ⟨B.contDiff.comp hu.smooth, fun z ↦ B (a z),
    ⟨B.contDiff.comp pa.smooth, fun y ↦ (pa.poly y).clm _⟩,fun x hx s hs ↦ by
      dsimp only
      rw [ha x hx s hs, map_smul]⟩

/-! ## Extraction of a supported series -/

lemma Poly.cd_coef {a : E × ℝ → F} (pa : Poly d a) (i : ℕ) :
    ContDiff ℝ ∞ (fun y ↦ P1.coef d (fun l ↦ a (y,l)) i) :=
  ContDiff.sum fun j _ ↦
    (pa.smooth.comp (contDiff_id.prodMk (contDiff_const (c := (j : ℝ))))).const_smul
      (P1.cw d j i)

lemma Series.sum {Z} {ι : Type*} {w : Finset ι} {a : ι → Fn E}
    (h : ∀ i ∈ w, Series Z n d (a i)) :
    Series Z n d (∑ i ∈ w, a i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Series.add) Series.zero h

lemma Poly.unique {a : ℝ × ℝ → E} (pa : Poly d a)
    (h : RightFlat (fun s ↦ a (s,Real.log s))) (l : ℝ) :
    RightFlat (fun s ↦ a (s,l)) := by
  have hj : LogJet (fun s ↦ a (s,Real.log s)) (fun s l ↦ a (s,l)) :=
    ⟨.rfl, ⟨d, .of_forall pa.poly⟩, fun _ ↦
      (pa.smooth.comp (contDiff_id.prodMk contDiff_const)).contDiffAt⟩
  exact (hj.slice h l).right

lemma UnitChart.asym [CompleteSpace E] (hf : UnitChart n d f) : Asym n d f := by
  intro Z hc hz
  obtain ⟨a,pa,ha⟩ := hf
  choose g hg eg using fun i ↦ mk_radial n (fun z _ ↦ (pa.cd_coef i).contDiffAt)
  have e : f = ∑ i ∈ Finset.range (d+1), lp i (g i) := by
    refine Fn.ext fun x hx ↦ ?_
    rw [← sc_ang x, ha _ hx.unit _ hx.pos, (pa.poly (r x,ang x)).eq_series, Finset.smul_sum,
      Fn.sum_apply, sc_ang]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [lp_apply, logR_apply, eg i _ hx, smul_comm]
  have hr i x (hx : x ∈ Z) (hx' : r x = 1) : RayFlat (g i) x := by
    have h : RightFlat (fun s ↦ a ((s,x),Real.log s)) := by
      intro j
      simp only [← zpow_natCast]
      refine (((hz x hx hx' (n+j)).shift (-n)).mono (by omega)).congr fun s hs ↦ ?_
      rw [ha _ hx' _ hs, zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ hs.ne')]
    have h' := Poly.unique (pa.comp (contDiff_id.prodMk (contDiff_const (c := x)))) h
    intro j
    have hi : Rate (j-n) (fun s ↦ P1.coef d (fun l ↦ a ((s,x),l)) i) :=
      IsBigO.fun_sum fun k _ ↦ (right_rate (h' k) _).const_smul_left (P1.cw d k i)
    refine ((hi.shift n).mono (by omega)).congr fun s hs ↦ ?_
    rw [eg i _ ((Off.of_unit hx').sc hs), r_sc hs, ang_sc hs,
      ang, hx', mul_one, inv_one, sc_one]
  choose b hb rb using fun i ↦ (hg i).strip fun x hx ho ↦
    rayFlat_unit ho (hr i _ (hc.ang ho hx) ho.unit)
  refine ⟨∑ i ∈ Finset.range (d+1), lp i (b i), .sum (fun i hi ↦
    (Series.monomial (hb i) i).longer (Finset.mem_range.mp hi)), ?_⟩
  rw [e, ← Finset.sum_sub_distrib]
  exact Rapid.sum fun i _ ↦ by rw [← map_sub]; exact (rb i).lp _

lemma TailChart.input [CompleteSpace E] (hu : TailChart 3 d u) : Input d u := by
  obtain ⟨a,pa,ha⟩ := hu.rep
  obtain ⟨_,rg⟩ := rep_of_smooth hu.smooth
  exact ⟨_,rg, UnitChart.asym ⟨a,pa,rg.tail_iff.mp ha⟩⟩

/-! ## Freezing the gluing parameter -/

variable {p : ℝ} {z : V 4}

def point (p : ℝ) (z : V 4) : X := ((p,z 0),sp z)
def zeta (x : X) : V 4 := tx x.1.2 x.2
abbrev leaf {E' : Type} (u : X → E') (p : ℝ) := fun z ↦ u (point p z)

lemma point_tx (p t : ℝ) (y : V 3) : point p (tx t y) = ((p,t),y) :=
  Prod.ext rfl (sp_tx t y)

lemma zeta_point (p : ℝ) (z : V 4) : zeta (point p z) = z := tx_sp z

lemma rz_point : r (point p z) = rz z := rfl
lemma off_point : Off (point p z) ↔ 0 < rz z := rad_pos_iff.symm

lemma point_sh (p s : ℝ) (z : V 4) : point p (sh s z) = sc s (point p z) :=
  point_tx ..

lemma vSec_leaf {E' : Type} (u : X → E') (p t : ℝ) :
    vSec (leaf u p) t = slice u (p,t) :=
  funext fun y ↦ congrArg u (point_tx p t y)

lemma cd_zeta : ContDiff ℝ ∞ zeta := contDiff_fst.snd.tx contDiff_snd

lemma cd_point : ContDiff ℝ ∞ (fun y : ℝ × V 4 ↦ point y.1 y.2) :=
  (contDiff_fst.prodMk (contDiff_pi.mp contDiff_snd 0)).prodMk contDiff_snd.sp

lemma cd_fixed (p : ℝ) : ContDiff ℝ ∞ (point p) :=
  cd_point.comp (contDiff_const.prodMk contDiff_id)

def e4 (i : Fin 4) : X := point 0 (Pi.single i 1)

lemma e4_time : e4 0 = ((0,1),0) := by
  rw [e4, ←tx_single_zero, point_tx]

lemma e4_spatial (i : Fin 3) : e4 i.succ = ei i := by
  rw [e4, ←tx_single_succ, point_tx]; rfl

lemma pd_point (i : Fin 4) : pd i (point p) z = e4 i := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) p z).prodMk
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  have h := h.prodMk (spCLM 3).hasFDerivAt
  have h := h.pd (i := i)
  exact h

lemma pd_leaf (hz : Off (point p z)) (i : Fin 4) (f : Fn E) :
    pd i (leaf f p) z = D (e4 i) f (point p z) := by
  rw [D_apply _ _ hz]
  exact (pd_comp (f.diff hz) ((cd_fixed p).differentiable (by decide) z)).trans
    (by rw [pd_point])

lemma hess_leaf (hz : Off (point p z)) (i j : Fin 4) (f : Fn E) :
    WJ.hess (leaf f p) z i j = D (e4 i) (D (e4 j) f) (point p z) := by
  have h : pd j (leaf f p) =ᶠ[𝓝 z] leaf (D (e4 j) f) p :=
    ((cd_fixed p).continuous.continuousAt.eventually hz.ev).mono fun _ hy ↦ pd_leaf hy _ _
  rw [← pd_leaf hz, WJ.hess, pd, pd, h.fderiv_eq]

/-! ## Variable coefficient operator -/

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

/-- A differential expression on the leaves operates regularly on fields. -/
def Law (Z : Set X) (n : ℤ) (a : Fn E → ℝ → V 4 → F) : Prop :=
  ∃ P : Op E F, Regular Z n P ∧
    ∀ f p z, Off (point p z) → P f (point p z) = a f p z

variable {Z : Set X}

namespace Law

variable {a b : Fn E → ℝ → V 4 → F}

lemma congr (ha : Law Z n a) (h : ∀ f p z, Off (point p z) → a f p z = b f p z) :
    Law Z n b := ha.imp fun _ hP ↦ ⟨hP.1, fun f p z hz ↦ (hP.2 f p z hz).trans (h f p z hz)⟩

lemma mono (ha : Law Z n a) (h : m ≤ n) : Law Z m a :=
  ha.imp fun _ hP ↦ ⟨hP.1.mono h,hP.2⟩

lemma zero : Law Z n (fun _ : Fn E ↦ fun _ _ ↦ (0 : F)) :=
  ⟨0,.zero,fun _ _ _ _ ↦ rfl⟩

lemma add (ha : Law Z n a) (hb : Law Z n b) :
    Law Z n (fun f p z ↦ a f p z + b f p z) := by
  obtain ⟨P,hP,eP⟩ := ha
  obtain ⟨Q,hQ,eQ⟩ := hb
  exact ⟨_,hP.add hQ,fun f p z hz ↦ congrArg₂ (· + ·) (eP f p z hz) (eQ f p z hz)⟩

lemma push (ha : Law Z n a) (C : F →L[ℝ] G) :
    Law Z n (fun f p z ↦ C (a f p z)) := by
  obtain ⟨P,hP,eP⟩ := ha
  have h := (Regular.push C).comp hP
  rw [zero_add] at h
  exact ⟨_,h,fun f p z hz ↦ congrArg C (eP f p z hz)⟩

lemma sub (ha : Law Z n a) (hb : Law Z n b) :
    Law Z n (fun f p z ↦ a f p z - b f p z) :=
  (ha.add (hb.push (-ContinuousLinearMap.id ℝ F))).congr fun _ _ _ _ ↦ (sub_eq_add_neg ..).symm

open ContinuousLinearMap in
lemma prod {b : Fn E → ℝ → V 4 → G} (ha : Law Z n a) (hb : Law Z n b) :
    Law Z n (fun f p z ↦ (a f p z,b f p z)) :=
  ((ha.push (inl ℝ F G)).add (hb.push (inr ℝ F G))).congr
    fun _ _ _ _ ↦ Prod.ext (add_zero _) (zero_add _)

lemma pi {ι : Type} [Fintype ι] {a : Fn E → ℝ → V 4 → ι → F}
    (h : ∀ i, Law Z n (fun f p z ↦ a f p z i)) : Law Z n a := by
  classical
  choose P hP eP using fun i ↦ (h i).push (ContinuousLinearMap.single ℝ (fun _ => F) i)
  refine ⟨∑ i, P i,.sum (fun i _ ↦ hP i),fun f p z hz ↦ ?_⟩
  simp only [LinearMap.sum_apply, Fn.sum_apply, eP _ f p z hz]
  exact Finset.univ_sum_single _

lemma multiply {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (ha : Law Z n a) (C : H →L[ℝ] F →L[ℝ] G)
    {c : ℝ → V 4 → H} (cc : ContDiff ℝ ∞ (Function.uncurry c)) (m : ℤ)
    (hm : m = 0 ∨ m = 1 ∧ ∀ p t, c p (tx t 0) = 0) :
    Law Z (m+n) (fun f p z ↦ C (c p z) (a f p z)) := by
  obtain ⟨P,hP,eP⟩ := ha
  have cd := cc.comp (contDiff_fst.fst.prodMk cd_zeta)
  simp only [Function.comp_def, Function.uncurry] at cd
  let g := field _ fun _ _ ↦ cd.contDiffAt
  have eg : ∀ x, Off x → g x = c x.1.1 (zeta x) := fun _ hx ↦ field_apply hx
  have cg : Cart g := ⟨_,cd,eg⟩
  have bg : Bl m g := by
    rcases hm with rfl | ⟨rfl,h⟩
    · exact cg.bl
    refine cg.bl.improve fun x hx ↦ ?_
    have d : ContDiff ℝ ∞ (fun s ↦ c x.1.1 (zeta (sc s x))) :=
      cd.comp (cd_sc.comp (contDiff_id.prodMk contDiff_const))
    have h0 : c x.1.1 (zeta (sc 0 x)) = 0 := by rw [sc,zero_smul,zeta]; exact h _ _
    have r : Rate 1 (fun s ↦ c x.1.1 (zeta (sc s x))) := by
      simpa only [h0, sub_zero, Rate, zpow_one] using
        ((d.differentiable (by decide) 0).isBigO_sub.mono nhdsWithin_le_nhds)
    exact r.congr fun _ hs ↦ (eg _ (hx.sc hs)).symm
  exact ⟨_,(Regular.bilin C cg bg).comp hP,fun f p z hz ↦ by
    rw [LinearMap.comp_apply,bilin_apply,eg _ hz,zeta_point,eP f p z hz]; rfl⟩

end Law

structure Safe (Z : Set X) : Prop where
  tube : Tube Z
  time : Tangent Z (e4 0)

namespace Safe

lemma dTime (h : Safe Z) : Regular Z 0 (D (E := E) (e4 0)) :=
  Regular.der (m := 0) (e4_time.symm ▸ Dir.param _) h.time

lemma der (h : Safe Z) (i : Fin 4) : Regular Z (-1) (D (E := E) (e4 i)) := by
  cases i using Fin.cases with
  | zero => exact h.dTime.mono (by decide)
  | succ i =>
    rw [e4_spatial]
    exact Regular.der (.spatial _) (h.tube.spatial _)

lemma first (h : Safe Z) : Law Z (-1) (fun f : Fn E ↦ fun p ↦ WJ.j1 (leaf f p)) :=
  Law.prod
    ⟨_,(Regular.push (ContinuousLinearMap.id ℝ E)).mono (by decide),fun _ _ _ _ ↦ rfl⟩
    (.pi (fun i ↦ ⟨_,h.der i, fun _ _ _ hz ↦ (pd_leaf hz i _).symm⟩))

lemma second (h : Safe Z) : Law Z (-2) (fun f : Fn E ↦ fun p ↦ WJ.hess (leaf f p)) :=
  .pi (fun i ↦ .pi (fun j ↦
    ⟨_,(h.der i).comp (h.der j),fun _ _ _ hz ↦ (hess_leaf hz i j _).symm⟩))

lemma secondTime (h : Safe Z) :
    Law Z (-1) (fun f : Fn E ↦ fun p z ↦ WJ.hess (leaf f p) z 0 0) :=
  ⟨_,(h.dTime.comp h.dTime).mono (by decide), fun _ _ _ hz ↦ (hess_leaf hz 0 0 _).symm⟩

end Safe

lemma eta_leaf (hz : Off (point p z)) (f : Fn E) :
    WJ.boxJet (eta 4) (WJ.hess (leaf f p) z) =
    -WJ.hess (leaf f p) z 0 0 + lap f (point p z) := by
  simp only [WJ.boxJet, eta, Matrix.diagonal_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_succ, lap_eq]
  simp [hess_leaf hz, e4_spatial]

variable {I : Type} [Fintype I]
local notation "Y" => I → ℝ

lemma resid_lesser (P : WJ.LC I ℝ) (j : WJ.Jet1 (Y)) (h : WJ.Hess (Y)) :
    P.resid (j,0) - WJ.boxJet (P.a + eta 4) h =
      P.resid (j,h) - WJ.boxJet (eta 4) h := by
  simp only [WJ.LC.resid, ← WJ.boxJetL_apply, map_zero, zero_add, map_add,
    add_apply]
  abel

section

structure Normal (P : ℝ → V 4 → WJ.LC I ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry P)
  axis (p t : ℝ) : (P p (tx t 0)).a = -eta 4

variable {P : ℝ → V 4 → WJ.LC I ℝ}

lemma Normal.lesser (hp : Normal P) (h : Safe Z) :
    Law Z (-1) (fun f p z ↦ (P p z).resid (WJ.j2 (leaf f p) z) - lap f (point p z)) := by
  have ca : ContDiff ℝ ∞ (Function.uncurry (fun p z ↦ (P p z).a + eta 4)) :=
    hp.smooth.fst.add contDiff_const
  have h₂ : Law Z (-1) (fun f : Fn (Y) ↦ fun p z ↦
      WJ.boxJet ((P p z).a + eta 4) (WJ.hess (leaf f p) z)) := by
    simp only [← WJ.boxJetL_apply]
    exact h.second.multiply (WJ.boxJetL (Y)) ca 1
      (Or.inr ⟨rfl,fun p t ↦ by rw [hp.axis,neg_add_cancel]⟩)
  have h₁ : Law Z (-1) (fun f : Fn (Y) ↦ fun p z ↦
      (P p z).resid (WJ.j1 (leaf f p) z,0)) := by
    simp only [← WJ.LC.residL_apply]
    exact (h.first.prod .zero).multiply (WJ.LC.residL I ℝ) hp.smooth 0 (Or.inl rfl)
  refine ((h₁.sub h₂).sub h.secondTime).congr fun f p z hz ↦ ?_
  rw [resid_lesser, eta_leaf hz, WJ.j2]
  rw [sub_sub, add_comm (-_), add_assoc, neg_add_cancel, add_zero]

lemma Normal.operator (hp : Normal P) (h : Safe Z) :
    ∃ A, Regular Z (-1) (A-lap) ∧ ∀ (f : Fn (Y)) p z, 0 < rz z →
      (P p z).resid (WJ.j2 (leaf f p) z) = A f (point p z) := by
  obtain ⟨Q,hQ,eQ⟩ := hp.lesser h
  exact ⟨Q+lap, by rwa [add_sub_cancel_right], fun f p z hz ↦ by
    rw [LinearMap.add_apply,Fn.add_apply,eQ f p z (off_point.mpr hz), sub_add_cancel]⟩

end

/-! ## Time-local outer solve -/

/-- The source vanishes as a punctured germ. -/
def Quiet (u : V 4 → E) (t : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (tx t 0), 0 < rz z → u z = 0

omit [NormedSpace ℝ E] in
lemma Quiet.ev {u : V 4 → E} {t : ℝ} (h : Quiet u t) :
    ∀ᶠ t' in 𝓝 t, Quiet u t' :=
  (continuous_id.tx continuous_const).continuousAt.eventually (eventually_eventually_nhds.mpr h)

def region (f : Fn E) : Set X := {x | Quiet (leaf f x.1.1) x.1.2}

lemma safe : Safe (region f) := by
  refine ⟨fun x hx _ ↦ hx, ?_⟩
  rw [e4_time]
  rintro ⟨⟨p,t⟩,y⟩ (hx : Quiet (leaf f p) t) -
  have ht : Tendsto (fun s ↦ t + s) (𝓝 0) (𝓝 t) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add t
  filter_upwards [ht.eventually hx.ev] with s hs
  change Quiet (leaf f (p+s•0)) (t+s•1)
  simpa using hs

lemma flat_region (x : X) (hx : x ∈ region f) (hu : r x = 1) : RayFlat f x := by
  obtain ⟨⟨p,t⟩,y⟩ := x
  have h : Tendsto (fun s : ℝ ↦ tx t (s • y)) (𝓝[>] 0) (𝓝 (tx t 0)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa using ((continuous_const (y := t)).tx
      (continuous_id.smul (continuous_const (y := y)))).tendsto (0 : ℝ)
  change Quiet (leaf f p) t at hx
  refine fun j ↦ IsBigO.of_bound 0 ?_
  filter_upwards [self_mem_nhdsWithin,h.eventually hx] with s (hs : 0<s) hz
  have ho := (Off.of_unit hu).sc hs
  specialize hz ((off_point (p := p)).mp (by rw [point_tx]; exact ho))
  rw [leaf, point_tx] at hz
  rw [sc, hz, norm_zero, zero_mul]

structure Repairs (P : V 4 → WJ.LC I ℝ) (f u w : V 4 → (Y)) : Prop where
  eq (z : V 4) : 0 < rz z → (P z).resid (WJ.j2 u z) = f z + w z
  quiet (z : V 4) : Quiet f (z 0) → u z = 0
  axis (z : V 4) : ¬ 0 < rz z → u z = 0

lemma jet_scale (u : V 4 → E) (c : ℝ) (z : V 4) :
    WJ.j2 (c • u) z = c • WJ.j2 u z := by
  refine Prod.ext (Prod.ext rfl (funext fun i ↦ pd_const_smul c)) (funext fun i ↦ funext fun j ↦ ?_)
  change pd i (pd j (c • u)) z = c • pd i (pd j u) z
  rw [show pd j (c • u) = c • pd j u from funext fun _ ↦ pd_const_smul c, pd_const_smul]

variable {P : V 4 → WJ.LC I ℝ} {f₁ f₂ v w : V 4 → I → ℝ}

lemma Repairs.scale (h : Repairs P f₁ v w) {c : ℝ} (hc : c ≠ 0) :
    Repairs P (c • f₁) (c • v) (c • w) := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_,fun z hz ↦ by rw [Pi.smul_apply, h.axis z hz, smul_zero]⟩
  · rw [jet_scale v c z, WJ.LC.resid_smul, h.eq z hz, smul_add]; rfl
  · rw [Pi.smul_apply, h.quiet, smul_zero]
    exact hz.mono fun y hy hy' ↦ (smul_eq_zero.mp (hy hy')).resolve_left hc

lemma Repairs.congr (h : Repairs P f₁ v w) (e : ∀ z, 0 < rz z → f₁ z = f₂ z) :
    Repairs P f₂ v w :=
  ⟨fun z hz ↦ by rw [← e z hz]; exact h.eq z hz,
   fun z hz ↦ h.quiet z (hz.mono fun q hq ho ↦ (e q ho).trans (hq ho)),h.axis⟩

/-- Ordinary family solve, normalized operator, source given in a global axis chart. -/
theorem outer [HelmKernel] {P : ℝ → V 4 → WJ.LC I ℝ} (hp : Normal P)
    {a : CR → (Y)} (pa : Poly d a) :
    ∃ v : Fn (Y), ∃ w : X → (Y),
      Expand 0 (d+1) v ∧ ContDiff ℝ ∞ w ∧
      ∀ p, Repairs (P p) (leaf (axisCast a) p) (leaf v p) (leaf w p) := by
  obtain ⟨f,hf,ef⟩ := unitCast pa
  obtain ⟨A,hA,eA⟩ := hp.operator (safe (f := f))
  obtain ⟨v,hv,hr,hz⟩ := hf.asym.solve safe.tube hA flat_region
  refine ⟨v,_,hv,hr.smooth,fun p ↦ Repairs.congr (f₁ := leaf f p)
    ⟨fun z ho ↦ ?_, fun z hq ↦ hz _ hq,fun _ h ↦ v.axis (mt off_point.mp h)⟩
    (fun _ h ↦ ef _ (off_point.mpr h))⟩
  rw [eA v p z ho]
  exact (add_sub_cancel _ _).symm

/-! ## Interface for the transfer -/

abbrev CC := (ℝ × V 4) × ℝ

/-- A homogeneous correction problem on a face. The source `load a` is
decoded from a canonical radial chart. `ready` expresses eligibility,
`rep u b` is the chart for the answer, and `result P f u w` states (with background
field P) the
goal, allowing an auxiliary smooth output `w` (regular remainder on the
outer face, radiation amplitude on inner). -/
structure Task (E J : Type) where
  load : (CC → E) → V 4 → E
  ready : (V 4 → E) → Prop
  rep : (V 4 → E) → (CC → E) → Prop
  result : (V 4 → J) → (V 4 → E) → (V 4 → E) → (V 4 → E) → Prop

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

structure Adequate (d : ℕ) (t : Task E J) : Prop where
  load (a : CC → E) (c : ℝ) : t.load (c • a) = c • t.load a
  ready {f : _} (c : ℝ) : t.ready f → t.ready (c • f)
  rep {u : _} {b : _} (c : ℝ) : t.rep u b → t.rep (c • u) (c • b)
  result {b : _} {f u w : _} {c : ℝ} :
    c ≠ 0 → t.result b f u w → t.result b (c • f) (c • u) (c • w)
  family (P : ℝ → V 4 → J) (cP : ContDiff ℝ ∞ (Function.uncurry P))
    (a : ℝ → CC → E) : ContDiff ℝ ∞ (Function.uncurry a) →
    (∀ p, Poly d (a p) ∧ t.ready (t.load (a p))) →
    ∃ b w, ContDiff ℝ ∞ (Function.uncurry b) ∧ ContDiff ℝ ∞ (Function.uncurry w) ∧
      ∀ p, Poly (d+1) (b p) ∧ ∃ u, t.rep u (b p) ∧
        t.result (P p) (t.load (a p)) u (w p)

def pack {E' : Type} (a : ℝ → CC → E') (z : CR) :=
  a z.1.2.1.1 ((z.1.1,zeta z.1.2),z.2)

def pages {E' : Type} (a : CR → E') (p : ℝ) (z : CC) :=
  a ((z.1.1,point p z.1.2),z.2)

lemma poly_pack {a : ℝ → CC → E} (ca : ContDiff ℝ ∞ (Function.uncurry a))
    (ha : ∀ p, Poly d (a p)) : Poly d (pack a) :=
  ⟨ca.comp (contDiff_fst.snd.fst.fst.prodMk
    ((contDiff_fst.fst.prodMk (cd_zeta.comp contDiff_fst.snd)).prodMk contDiff_snd)),
    fun y ↦ (ha y.2.1.1).poly (y.1,zeta y.2)⟩

lemma Poly.pages {a : CR → E} (ha : Poly d a) (p : ℝ) :
    Poly d (pages a p) :=
  ha.comp (contDiff_fst.prodMk ((cd_fixed p).comp contDiff_snd))

lemma Poly.cd_pages {a : CR → E} (ha : Poly d a) :
    ContDiff ℝ ∞ (Function.uncurry (Solve.pages a)) :=
  ha.smooth.comp ((contDiff_snd.fst.fst.prodMk
    (cd_point.comp (contDiff_fst.prodMk contDiff_snd.fst.snd))).prodMk contDiff_snd.snd)

def outerLoad (a : CC → E) (z : V 4) :=
  (rz z ^ 2)⁻¹ • a ((rz z, sh (rz z)⁻¹ z), Real.log (rz z))

def outerRep {E' : Type} (u : V 4 → E') (b : CC → E') : Prop :=
  ∀ s, 0 < s → ∀ z, 1/2 < rz z → u (sh s z) = b ((s,z),Real.log s)

def regulate (P : V 4 → WJ.LC I ℝ) (z : V 4) :=
  P z + ((-eta 4 - (P (tx (z 0) 0)).a,0) : WJ.LC I ℝ)

omit [Fintype I] in
lemma regulate_eq (ha : ∀ t, (P (tx t 0)).a = -eta 4) :
    regulate P = P := by
  funext z
  rw [regulate,ha,sub_self]
  exact add_zero _

lemma regulate_normal {P : ℝ → V 4 → WJ.LC I ℝ}
    (cp : ContDiff ℝ ∞ (Function.uncurry P)) : Normal (fun p ↦ regulate (P p)) := by
  refine ⟨cp.add ((contDiff_const.sub
    (cp.fst.comp (contDiff_fst.prodMk ((contDiff_pi.mp contDiff_snd 0).tx contDiff_const)))).prodMk
    contDiff_const), fun p t ↦ ?_⟩
  exact add_sub_cancel _ _

def outerTask : Task (Y) (WJ.LC I ℝ) :=
  ⟨outerLoad, fun _ ↦ True, outerRep, fun P ↦ Repairs (regulate P)⟩

theorem adequate_outer [HelmKernel] : Adequate d (outerTask (I := I)) where
  load a c := funext fun _ ↦ smul_comm _ c _
  ready _ _ := trivial
  rep c h s hs z hz := congrArg (c • ·) (h s hs z hz)
  result hc h := Repairs.scale h hc
  family P cp a ca ha := by
    obtain ⟨g,w,hg,cw,he⟩ := outer (regulate_normal cp) (poly_pack ca (fun p ↦ (ha p).1))
    obtain ⟨b,pb,hb⟩ := hg.redundant
    refine ⟨_, leaf w, pb.cd_pages, cw.comp cd_point,
      fun p ↦ ⟨pb.pages p,leaf g p,fun s hs z hz ↦ ?_, he p⟩⟩
    rw [leaf, point_sh]
    exact hb _ hs _ hz

def innerLoad (a : CC → E) (z : V 4) :=
  let q := (kap 1 z)⁻¹
  q^3 • a ((q,sh q z),Real.log q)

def innerRep (u : V 4 → E) (b : CC → E) : Prop :=
  ∀ s, 0 < s → ∀ z, 1/2 < max (rz z) s →
    kap 1 (sh s⁻¹ z) • u (sh s⁻¹ z) = b ((s,z),Real.log s)

lemma kap_point (p : ℝ) (z : V 4) : size (point p z) = kap 1 z := by
  rw [size, rz_point, kap, one_pow]

lemma inner_pack (a : ℝ → CC → E) (p : ℝ) :
    innerLoad (a p) = leaf (farCast (pack a)) p :=
  funext fun _ ↦ by rw [leaf,farCast,kap_point]; rfl

abbrev FaceReady (E' : Type) := (V 3 → E') → Prop
abbrev FaceGoal (E' : Type) := (V 3 → E') → (V 3 → E') → (V 3 → E') → Prop

def innerTask (R : FaceReady E) (S : FaceGoal E) : Task E ℝ where
  load := innerLoad
  ready f := ∀ t, R (vSec f t)
  rep := innerRep
  result _ f u w := ∀ t, S (vSec f t) (vSec u t) (vSec w t)

lemma inner_adequate {R : FaceReady E} {S : FaceGoal E}
    (hr : ∀ {f}, R f → ∀ c : ℝ, R (c • f))
    (hs : ∀ {f u w}, S f u w → ∀ {c : ℝ}, c ≠ 0 → S (c • f) (c • u) (c • w))
    (sol : ∀ f, TailChart 3 d f → (∀ t, R (slice f t)) →
      ∃ v w, TailChart 1 (d+1) v ∧ ContDiff ℝ ∞ w ∧
        ∀ t, S (slice f t) (slice v t) (slice w t)) :
    Adequate d (innerTask R S) where
  load a c := funext fun _ ↦ smul_comm _ c _
  ready c h t := hr (h t) c
  rep c h s hs z hz := (smul_comm _ c _).trans (congrArg (c • ·) (h s hs z hz))
  result hc h t := hs (h t) hc
  family _ _ a ca ha := by
    have hf := tailCast (poly_pack ca (fun p ↦ (ha p).1))
    have hr' : ∀ t, R (slice (farCast (pack a)) t) := by
      rintro ⟨p,t⟩
      rw [← vSec_leaf, ← inner_pack]
      exact (ha p).2 t
    obtain ⟨v,w,hv,cw,he⟩ := sol _ hf hr'
    obtain ⟨b,pb,hb⟩ := hv.weight.redundant_zero
    refine ⟨_,leaf w,pb.cd_pages,cw.comp cd_point,fun p ↦
      ⟨pb.pages p,leaf v p,fun s hs z hz ↦ ?_,fun t ↦ ?_⟩⟩
    · rw [leaf, ← kap_point p, point_sh]; exact hb _ hs _ hz
    · change S (vSec (innerLoad (a p)) t) _ _
      rw [inner_pack,vSec_leaf,vSec_leaf,vSec_leaf]
      exact he _

def meanGoal : FaceGoal ℝ := fun f u _ ↦ lap3 u = f ∧ (f = 0 → u = 0)

theorem adequate_mean [HelmKernel] :
    Adequate d (innerTask (fun _ ↦ True) meanGoal) := by
  refine inner_adequate (fun _ _ ↦ trivial) (fun {f u _} h c hc ↦ ?_) (fun f hf _ ↦ ?_)
  · refine ⟨by rw [lap_smul_eq, h.1],fun hz ↦ ?_⟩
    rw [h.2 ((smul_eq_zero.mp hz).resolve_left hc),smul_zero]
  · obtain ⟨v,hv,e,z⟩ := mean_real (hf.push Complex.ofRealCLM).input
    exact ⟨v,0,hv.tail,contDiff_const,fun t ↦ ⟨e t,z t⟩⟩

theorem adequate_helm [HelmKernel] [BandTheory] [LeakagePlus]
    (hφ : BlendPhase φ) (hk : k ≠ 0) :
    ∃ δ, 0 < δ ∧ Adequate d (innerTask (HelmReady φ k δ) (Corrects φ k)) := by
  obtain ⟨δ,hd,h⟩ := nonzero_solve (d := d) hφ hk
  exact ⟨δ,hd,inner_adequate ready_smul Corrects.smul (fun f hf ↦ h f hf.input)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Solve
