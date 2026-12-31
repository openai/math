module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]
  {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Frame Y]

/-- Wake for regularity upgrade. -/
def wakeT : Set 𝓡 := {z | ZRight ‖B‖ z}

theorem wakeT_near {z z'} (h : ZNear .narrow z z') (hz : z ∈ wakeT) :
    z' ∈ wakeT :=
  ZRight.near hz (by tfast) h

namespace Packet

variable {a : Tile X} {b : Tile Y}

/-- Packet class and derivative for a tier calculation. -/
structure Gauge (a : Tile X) where
  regular : Packet a → Prop
  d : Packet a → Packet a
  add {f g} : regular f → regular g → regular (f + g)
  neg {f} : regular f → regular (-f)
  mul [Panel a] {f g} : regular f → regular g → regular (f * g)
  inverse [Panel a] {f} : regular f → ‖f - 1‖ < 1 → regular (Ring.inverse f)
  step [Panel a] {f} : regular f → regular (d f)
  map_add (f g) : d (f + g) = d f + d g
  leibniz (f g) : d (f * g) = d f * g + f * d g

/-- Default calculation: macro class, axial derivatives. -/
abbrev axial : Gauge a where
  regular := Macro .narrow
  d := dz
  add := Macro.add
  neg := Macro.neg
  mul := Macro.mul
  inverse := Macro.inverse
  step := Macro.dz
  map_add := _root_.map_add dz
  leibniz := pd_mul _

/-- Regularity up to tier n with wake amplitude M. -/
structure Tier (n : ℕ) (f : Packet a) (M : ℝ) (u : Gauge a := axial) : Prop where
  nonneg : 0 ≤ M
  regular : u.regular f
  over (i : ℕ) (hi : i ≤ n) :
    Over (u.d^[i] f) (Column wakeT) (.const (‖sig‖ ^ i * M))

variable {f g : Packet a} {M N : ℝ} {n : ℕ}
variable {u : Gauge a}

namespace Tier

theorem mono (hf : Tier n f M u) (h : M ≤ N) : Tier n f N u :=
  ⟨hf.nonneg.trans h, hf.regular, fun i hi => (hf.over i hi).mono (Cost.const_le_const
    (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)))⟩

theorem weaken {k} (hf : Tier n f M u) (h : k ≤ n) : Tier k f M u :=
  ⟨hf.nonneg, hf.regular, fun i hi => hf.over i (hi.trans h)⟩

theorem prev (hf : Tier (n+1) f M u) : Tier n f M u := hf.weaken (Nat.le_succ _)

theorem bottom (hf : Tier n f M u) : Tier 0 f M u := hf.weaken (Nat.zero_le _)

theorem bound (hf : Tier n f M u) : Over f (Column wakeT) (.const M) := by
  simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hf.over 0 (Nat.zero_le _)

/-! ## Induction -/

theorem mk_zero (hp : 0 ≤ M) (hf : u.regular f) (ho : Over f (Column wakeT) (.const M)) :
    Tier 0 f M u := by
  refine ⟨hp, hf, ?_⟩
  rintro _ h
  obtain rfl := Nat.eq_zero_of_le_zero h
  rw [Function.iterate_zero_apply, pow_zero, one_mul]
  exact ho

theorem promote (hf : Tier 0 f M u) (hd : Tier n (u.d f) (‖sig‖ * M) u) :
    Tier (n+1) f M u := by
  refine ⟨hf.nonneg, hf.regular, ?_⟩
  rintro (_|k) hk
  · exact hf.over 0 le_rfl
  rw [pow_succ, mul_assoc]
  exact hd.over k (Nat.le_of_succ_le_succ hk)

section
variable [Panel a]

/-- Take a derivative at cost σ, spending one tier. -/
theorem spend (hf : Tier (n+1) f M u) : Tier n (u.d f) (‖sig‖ * M) u := by
  refine ⟨mul_nonneg (norm_nonneg _) hf.nonneg, u.step hf.regular, fun i hi => ?_⟩
  rw [← mul_assoc, ← pow_succ]
  exact hf.over (i+1) (Nat.succ_le_succ hi)

/-- To bound a commuting operation in every tier, it suffices to
bound it at the bottom. -/
theorem via (hf : Tier n f M u) {L : Packet a → Packet b} {c : ℝ} {v : Gauge b}
    (hc : ∀ f, L (u.d f) = v.d (L f))
    (hb : ∀ {f M}, Tier 0 f M u → Tier 0 (L f) (c * M) v) :
    Tier n (L f) (c * M) v := by
  induction n generalizing f M with
  | zero => exact hb hf
  | succ n ih =>
    apply (hb hf.bottom).promote
    rw [← hc, mul_left_comm]
    exact ih hf.spend

theorem via₁ (hf : Tier n f M u) {L : Packet a → Packet b} {v : Gauge b}
    (hc : ∀ f, L (u.d f) = v.d (L f))
    (hb : ∀ {f M}, Tier 0 f M u → Tier 0 (L f) M v) :
    Tier n (L f) M v := by
  rw [← one_mul M]
  exact hf.via hc (fun h => by rw [one_mul]; exact hb h)

/-! ## Algebra -/

omit [Panel a] in
private theorem add₀ (hf : Tier 0 f M u) (hg : Tier 0 g M u) : Tier 0 (f + g) M u :=
  mk_zero hf.nonneg (u.add hf.regular hg.regular) (hf.bound.add_same hg.bound)

theorem add_same (hf : Tier n f M u) (hg : Tier n g M u) : Tier n (f + g) M u := by
  induction n generalizing f g M with
  | zero => exact add₀ hf hg
  | succ n ih =>
    apply (add₀ hf.bottom hg.bottom).promote
    rw [u.map_add]
    exact ih hf.spend hg.spend

theorem neg (hf : Tier n f M u) : Tier n (-f) M u := by
  refine hf.via₁ (L := Neg.neg) (fun f => ?_)
    (fun h => mk_zero h.nonneg (u.neg h.regular) h.bound.neg)
  let d : Packet a →+ Packet a := AddMonoidHom.mk' u.d u.map_add
  exact (map_neg d f).symm

theorem sub_same (hf : Tier n f M u) (hg : Tier n g M u) : Tier n (f - g) M u := by
  rw [sub_eq_add_neg]
  exact hf.add_same hg.neg

private theorem mul₀ (hf : Tier 0 f M u) (hg : Tier 0 g N u) : Tier 0 (f*g) (M*N) u :=
  mk_zero (mul_nonneg hf.nonneg hg.nonneg) (u.mul hf.regular hg.regular)
    ((hf.bound.mul hg.bound).mono (Cost.const_product ..).le)

theorem mul (hf : Tier n f M u) (hg : Tier n g N u) : Tier n (f*g) (M*N) u := by
  induction n generalizing f g M N with
  | zero => exact mul₀ hf hg
  | succ n ih =>
    apply (mul₀ hf.bottom hg.bottom).promote
    rw [u.leibniz]
    apply add_same
    · rw [← mul_assoc]
      exact ih hf.spend hg.prev
    · rw [mul_left_comm]
      exact ih hf.prev hg.spend

theorem times (hf : Tier n f 1 u) (hg : Tier n g N u) : Tier n (f*g) N u :=
  (hf.mul hg).mono (one_mul _).le

theorem reciprocal (hf : Tier n f 1 u) (h : f * g = 1)
    (hg : u.regular g) (hb : ‖g‖ ≤ 1) : Tier n g 1 u := by
  have h₀ := mk_zero zero_le_one hg (.of_norm hb)
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply h₀.promote
    have e := u.leibniz 1 1
    rw [one_mul, one_mul, mul_one, left_eq_add] at e
    have d := u.leibniz g f
    rw [mul_comm g f, h, e] at d
    rw [← mul_one (u.d g), ← h, ← mul_assoc,
      eq_neg_of_add_eq_zero_left d.symm, neg_mul,
      mul_comm _ g]
    have t := ih hf.prev
    exact (t.times (t.times hf.spend)).neg

theorem inverse (hf : Tier n f 1 u) (h : ‖f - 1‖ < 1) : Tier n (Ring.inverse f) 1 u :=
  hf.reciprocal (Ring.mul_inverse_cancel _ (near_unit h)) (u.inverse hf.regular h)
    (norm_inverse_le h)

end

/-! ## Axial tiers -/

theorem «macro» (hf : Tier n f M) : Macro .narrow f := hf.regular

theorem mk₀ (hp : 0 ≤ M) (hf : Macro .narrow f) (ho : Over f (Column wakeT) (.const M)) :
    Tier 0 f M := mk_zero hp hf ho

variable [Panel a]

theorem closed (n : ℕ) (M : ℝ) : IsClosed {f : Packet a | Tier n f M} := by
  let H (f : Packet a) :=
    ∀ i : ℕ, i ≤ n → Over (dz^[i] f) (Column wakeT) (.const (‖sig‖ ^ i * M))
  have e : {f : Packet a | Tier n f M} = {_f | 0 ≤ M} ∩ {f | Macro .narrow f} ∩ {f | H f} :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.nonneg, h.macro⟩, h.over⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine (isClosed_const.inter isClosed_macro).inter ?_
  simp only [H, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (isClosed_over ..).preimage (dz.continuous.iterate i)

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → Packet a}
    (h : Tendsto u l (𝓝 f)) (hu : ∀ᶠ i in l, Tier n (u i) M) :
    Tier n f M :=
  (closed n M).mem_of_tendsto h hu

section

omit [Panel a]

theorem zero : Tier n (0 : Packet a) 0 := by
  refine ⟨le_rfl, Macro.zero, fun i _ => ?_⟩
  rw [Function.iterate_fixed (map_zero (dz (b := a))), mul_zero]
  exact Over.zero

theorem flat (hf : Tier 0 f M) (hd : dz f = 0) (n : ℕ) : Tier n f M := by
  cases n with
  | zero => exact hf
  | succ n =>
    apply hf.promote
    change Tier _ (dz _) _
    rw [hd]
    exact zero.mono (mul_nonneg (norm_nonneg _) hf.nonneg)

theorem one : Tier n (1 : Packet a) 1 := by
  apply flat (mk₀ zero_le_one Macro.one (.of_norm norm_one.le))
  exact pd_one _

end

theorem smul (hf : Tier n f M) (c : 𝓡) : Tier n (c • f) (‖c‖ * M) :=
  hf.via (L := (c • ·)) (fun _ => (map_smul (dz.restrictScalars 𝓡) _ _).symm)
    (fun h => mk₀ (mul_nonneg (norm_nonneg _) h.nonneg) (h.macro.smul c) (h.bound.smul c))

theorem csmul (hf : Tier n f M) (c : 𝓒) : Tier n (c • f) (‖c‖ * M) :=
  hf.via (L := (c • ·)) (fun _ => (map_smul _ _ _).symm)
    (fun h => mk₀ (mul_nonneg (norm_nonneg _) h.nonneg) (h.macro.csmul c) (h.bound.smul c))

theorem two : Tier n (2 : Packet a) 1 := by
  rw [show (2 : Packet a) = 1 + 1 from (one_add_one_eq_two).symm]
  exact one.add_same one

theorem pow (hf : Tier n f M) (k : ℕ) : Tier n (f^k) (M^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hf

theorem vert [Panel b] (hf : Tier n f M) {L : Packet a → Packet b}
    (hL : Vert L) : Tier n (L f) M := by
  refine hf.via₁ hL.dz fun h => mk₀ h.nonneg (hL.isMacro h.macro) fun y hy hw i => ?_
  exact hL.point _ hy fun x hx _ hz => h.bound x hx (show Frame.z x ∈ wakeT from hz ▸ hw) i

/-! ### Derivative costs -/

omit [Panel a] in
private theorem patch (hf : Tier n f M) {z} (hz : z ∈ wakeT) :
    WOver f 1 (ZPatch z) (.const M) :=
  WOver.one_iff.mpr (hf.bound.restrict fun _ hx => wakeT_near hx hz)

/-- The t cost is always σ. -/
theorem dt (hf : Tier n f M) : Tier n (dt f) (‖sig‖ * M) := by
  refine hf.via (fun _ => pd_comm _ _ _) fun h =>
    mk₀ (mul_nonneg (norm_nonneg _) h.nonneg) h.macro.dt fun x hx hw => ?_
  exact ((h.patch hw).dt_far h.macro hw.1).plain x hx (.refl ..)

/-- Here we save on order by not gaining a small factor. -/
theorem dz (hf : Tier n f M) : Tier n (dz f) M := by
  refine hf.via₁ (fun _ => rfl) fun {f M} h =>
    mk₀ h.nonneg h.macro.dz fun x hx hw => ?_
  have h' := ((h.patch hw).dz_rate_far h.macro hw.1
    ((zRate_le ..).trans (Width.zMax_le _))).plain x hx (ZNear.refl ..)
  rwa [show (1:ℝ) • Cost.const M = Cost.const (1 * M) from rfl, one_mul] at h'

end Tier

/-! ### The zero-label test

Only the zero label matters. Moreover we can recognize packets
of zero Tier price just from pointwise values.
-/

theorem Macro.wake_zero (hf : Macro .narrow f) {i : Label} (hi : i ≠ 0)
    {x} (hx : x ∈ a.dom) (hw : x ∈ Column wakeT) : f i x = 0 :=
  hf.core.outer hi hx hw.1

variable [Panel a]

theorem Macro.quiet (hf : Macro .narrow f) (h : Agree (Column wakeT) f 0) : Tier n f 0 := by
  have lo : Tier 0 f 0 := .mk₀ le_rfl hf fun x hx hw i => by
    rw [h i x hx hw]
    exact Over.zero (b := a) x hx hw i
  induction n with
  | zero => exact lo
  | succ _ ih => exact lo.promote (by rw [mul_zero]; exact ih.dz)

theorem Macro.muted (hf : Macro .narrow f) (h : f 0 = 0) : Tier n f 0 := by
  refine hf.quiet (fun i x hx hw => ?_)
  obtain rfl | hi := eq_or_ne i 0
  · rw [h]; rfl
  · exact hf.wake_zero hi hx hw

theorem da_free (hf : Macro .narrow f) : Tier n (da f) 0 :=
  hf.da.muted (da_apply_zero f (map_zero _))

namespace Tier

theorem recode (hf : Tier n f M) (hg : Macro .narrow g) (h : g 0 = f 0) : Tier n g M := by
  rw [← sub_add_cancel g f]
  exact (((hg.sub hf.macro).muted (by rw [Pack.sub_apply, h, sub_self])).mono
    hf.nonneg).add_same hf

theorem mean (hf : Tier n f M) : Tier n (mean f) M :=
  hf.recode hf.macro.mean ((mean_apply f _).trans (ite_eq_left (map_zero _)))

theorem gz (hf : Tier n f M) : Tier n (gz f) M :=
  hf.recode hf.macro.gz (by rw [gz_apply, ite_eq_left (map_zero _), Label.cr_zero, one_smul])

theorem reduce (hd : Tier n (Packet.dz f) M) (hf : Macro .narrow f) : Tier n (red f) M :=
  hd.recode hf.red (by
    rw [red_apply, ite_eq_left (map_zero _), Label.cr_zero, inv_one, one_smul]
    rfl)

theorem red (hf : Tier n f M) : Tier n (red f) M :=
  hf.dz.reduce hf.macro

end Tier
end Packet
end HarmonicTransfer

/-! ## Slow wake of the narrow solution -/

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] [Elastic]

/-- Coarse size for the wake thickness/geometry deviation. -/
abbrev tierSize := Real.exp (-0.54)

class ElasticTiers : Prop where
  response {m : Mom} (hm : m.Box false .narrow) {n} (ht : Tier (n + 1) m.n tierSize) :
    Tier n (Elastic.response false m.n) (‖sig‖ * tierSize)

variable [Vacuum] [Base] [GratingSpectrum] [Ride.Solver]

def State.totalMass (s : State) (b : Bank) : Ypk :=
  intQ ((s.kit b).m (s.run false b))

structure State.Slow (s : State) (n : ℕ) : Prop where
  diY : Tier n s.diY tierSize
  iF : Tier n s.iF tierSize
  mass (b) : Tier n (s.rows b).n tierSize
  dY (b) : Tier n (s.dY b) tierSize
  p (b) : Tier n (s.p b) (‖sig‖ * tierSize)
  area (b) : Tier n (2 * s.Y b - 1) ‖hM‖
  total (b) : Tier n (s.totalMass b) (Real.exp (-0.2))
  row_rate (b) : (s.rows b).n.YRate
  total_rate (b) : (s.totalMass b).YRate

class SlowLaw [DirectMap] : Prop where
  slow {s : State} (h : s.Core false .narrow) (hf : s.feed = 0) (n) : s.Slow n

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
