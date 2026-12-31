module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Harp.Synth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HarpODE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Hard solves and direct suppression

Direct oscillator ODE proof of preservation of the hard band in
the solve (ADS jbelt, F E12).

* Translate the centered ratio band into nonuniform widths in strip
  coordinates (`Oar.hoop`).
* This means key support and ray widths (`Bank.rows`). Key support
  is inherited in oscillator inversion by looking at Hermite
  coefficients, with gap or with one retained voice.
* `Coracle`: scalar inhomogeneous oscillator, one key at a time.
  The solution vanishes in the forbidden exterior by comparison;
  inside, it gains width on ratio discs straight from the ODE.
* `Oar.rule` puts these together; general mode machinery
  transfers this new information to actual and ideal tensor solves
  (`Fleet.laws`).

Also prove the direct-insertion test (`suppress`, ADS janchor)
using angular narrowness despite radial width.

Provides `HardTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
@[expose] public section

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

namespace Harp
open scoped KArith

variable {d m N C w : ℝ} {z : K}

/-- Cost of a radius, nonnegative. -/
def Heft (d : ℝ) (x : K) : Prop := ExactPrice (-d) (1 + |x|)

namespace Heft

theorem get (x : K) : ∃ d, Heft d x :=
  let ⟨r, hr⟩ := exists_exact (Roc.weight_low x).ne_zero
  ⟨-r, by simpa [Heft]⟩

theorem price (h : Heft d z) : Price (-d) z :=
  Roc.price_of_weight (ExactPrice.price h)

theorem le_iff (h : Heft d z) (hm : 0 ≤ m) : d ≤ m ↔ Price (-m) z :=
  ⟨fun t => h.price.mono (neg_le_neg t),
    fun t => neg_le_neg_iff.mp ((Roc.weight_price (neg_nonpos.mpr hm) t).le (ExactPrice.low h))⟩

theorem nonneg (h : Heft d z) : 0 ≤ d :=
  neg_nonpos.mp ((ExactPrice.price h).le (Roc.weight_low z))

theorem mul (h : Heft d z) {c : K} (hc : ExactPrice 0 c) : Heft d (c * z) := by
  obtain ⟨b, hb⟩ := get (c * z)
  have e : d = b := le_antisymm
    ((h.le_iff hb.nonneg).mpr (by zprice [hc, hb.price]))
    ((hb.le_iff h.nonneg).mpr (by zprice [hc, h.price]))
  exact e ▸ hb

end Heft

/-- Ratio-disc arc. -/
structure Loop (N d : ℝ) (x : K → K) : Prop extends Glide (N - d) x where
  heft {t} : t ∈ delta → Heft d (x t)

variable {x s : K → K}

theorem Loop.of (lo : 0 ≤ N) (a : Arc x) (h : Heft d z) (m : MapsTo x delta (disc (N - d) z)) :
    Loop N d x :=
  ⟨.of a m, fun {_} t =>
    Roc.same_weight h (.inr ((mem_disc.mp (m t)).mono (by karith [lo])))⟩

theorem Loop.const (h : Heft d z) : Loop N d (fun _ => z) :=
  ⟨.const z, fun _ => h⟩

theorem Loop.skim (g : Loop N d x) : Skim N d x :=
  ⟨g.toGlide, fun t => (g.heft t).price⟩

theorem Loop.mul (g : Loop N d x) {c} (h : Skim N 0 c) (u : ∀ t, ExactPrice 0 (c t)) :
    Loop N d (fun t => c t * x t) :=
  ⟨(h.pre g.skim).toGlide, fun t => (g.heft t).mul (u _)⟩

structure Weight (N C : ℝ) : Prop where
  lo : 0 ≤ C
  hi : C ≤ N

omit [Zoom] in
theorem Weight.top (w : Weight N C) : 0 ≤ N := w.lo.trans w.hi
omit [Zoom] in
theorem Weight.max (w : Weight N C) : 0 ≤ (N - C) / 2 := by karith [w.hi]

/-- Ratio band in slice or strip coordinates. -/
structure Hoop (N C : ℝ) (g : K × K → KC) : Prop where
  span : SpanX ((N - C) / 2) g
  arc {d : ℝ} {x s : K → K} : Loop N d x → Glide N s → Arc (fun t => g (x t, s t))

variable {g : K × K → KC}

theorem Hoop.mk' (a : Weight N C) (span : SpanX ((N - C) / 2) g)
    (h : ∀ ⦃d x s⦄, Loop N d x → Glide N s → d ≤ (N - C) / 2 →
      Arc (fun t => g (x t, s t))) : Hoop N C g := by
  refine ⟨span, fun gx gs => arc_if_live fun t ht ne =>
    h gx gs (((gx.heft ht).le_iff a.max).mpr (span _ ne))⟩

theorem Hoop.scale [ArcTheory] (h : Hoop N C g) {c : K → K} (u : Thread w c)
    (unit : ∀ t, ExactPrice 0 (c t)) (e : w ≤ N) :
    Hoop N C (fun v => g (c v.2 * v.1, v.2)) := by
  refine ⟨?_, fun gx gs => h.arc (gx.mul (u.skim gs e) (fun _ => unit _)) gs⟩
  intro ⟨x, t⟩ ne
  have r : Price _ (c t * x) := h.span _ ne
  change Price _ x
  zprice [r, unit t]

theorem Hoop.phase [ElemTheory] (h : Hoop N C g) (a : Weight N C)
    (b : K × K → K)
    (u : ∀ ⦃d x s⦄, Loop N d x → Glide N s → d ≤ (N - C) / 2 →
      Glide 0 (fun t => b (x t, s t))) :
    Hoop N C (fun v => KC.phase (b v) * g v) :=
  .mk' a (fun _ ne => h.span _ (right_ne_zero_of_mul ne)) fun _ _ _ gx gs e =>
    (u gx gs e).phase.mul (h.arc gx gs)

variable {p : Plane} {l : Label} {f : K4 → KC} {σ : K}

structure Oar (p : Plane) (w : ℝ) (l : Label) (N C : ℝ) : Prop extends Weight N C where
  plane : p.Valid w
  enough : w ≤ N
  charge : ExactPrice (-C) l.q

namespace Oar
variable (a : Oar p w l N C)
include a

theorem slice [ProfileTheory] (hf : Profile l f) :
    Hard p N l f ↔ Hoop N C (onSlice (p.centered l.pitch f)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro v ne
      have b : Price _ (l.q * v.1 ^ 2) := h.within (section4 v.1 v.2) ne
      zprice [a.charge, b]
    · intro d x s gx gs
      have b := h.hol (x 0) (s 0)
      rw [Roc.ratioDisc_eq (gx.heft zero_mem_delta), ← sub_eq_add_neg] at b
      exact b (gx.arc.pair gs.arc) fun _ ht => ⟨gx.toGlide.moves ht, gs.moves ht⟩
  · intro h
    refine ⟨hf, ?_, ?_⟩
    · intro X ne
      rw [(a.plane.fieldSite.flo_centered hf.flo l.pitch).from_section X, smul_eq_mul] at ne
      have b : Price _ (X 2) := h.span (X 2, X 3) (right_ne_zero_of_mul ne)
      zprice [a.charge, b]
    · intro x s
      obtain ⟨d, hd⟩ := Heft.get x
      rw [Roc.ratioDisc_eq hd, ← sub_eq_add_neg]
      exact fun _ b m => h.arc (.of a.toWeight.top b.fst hd fun _ ht => (m ht).1)
        (.of b.snd fun _ ht => (m ht).2)

variable [ArcTheory] [PlaneTheory] [TransferTheory] [FilterTheory]

theorem glide (gx : Loop N d x) (gs : Glide N s) (e : d ≤ (N - C) / 2) :
    Glide 0 (fun t => l.q * p.chirp (x t, s t)) := by
  have b := (thread_ρ a.plane).skim gs a.enough
  have b' := (thread_ρ' a.plane).skim gs a.enough
  exact ((b.mul₀ b').pre gx.skim.sq).half.toGlide.times a.charge.price (by karith [e])

theorem hoop [ProfileTheory] [ElemTheory] (hf : Profile l f) :
    Hard p N l f ↔ Hoop N C (tilted p l 0 l.pitch f) := by
  rw [a.slice hf, tilted_zero]
  have u (s) := (a.plane.bounds.ρ_unit s).exactPrice
  constructor
  · intro h
    exact (h.scale (thread_ρ a.plane) u a.enough).phase a.toWeight
      (fun v => -(l.q * p.chirp v)) fun _ _ _ gx gs e => (a.glide gx gs e).neg
  · intro h
    have b := h.phase a.toWeight (fun v => l.q * p.chirp v) (fun _ _ _ => a.glide)
    have inv (s) : ExactPrice 0 (p.ρ s)⁻¹ := by zprice [u s]
    refine (congrArg (Hoop N C) ?_).mp (b.scale (thread_inv a.plane) inv a.enough)
    funext ⟨x, s⟩
    simp only [Plane.strip, phase_pair _ _ _ (add_neg_cancel _),
      Plane.station, mul_inv_cancel_left₀ (a.plane.ρ_pos s).ne']
    simp [onSlice, Plane.centered]

end Oar

structure Row (N C : ℝ) (y : K → KC) : Prop where
  span {z : K} : y z ≠ 0 → Price (-((N - C) / 2)) z
  arc {d : ℝ} {x : K → K} : Loop N d x → Arc (fun t => y (x t))

theorem Row.hol {y} (h : Row N C y) (hz : Heft d z) (lo : 0 ≤ N) :
    Hol y (disc (N - d) z) :=
  fun _ b m => h.arc (.of lo b hz m)

namespace Bank

variable (B : Bank p w l σ f)
variable [PlaneTheory] [ModeTheory] [ArcTheory] [ElemTheory]

theorem rows [FourierTheory] [IntegrationTheory] (enough : w ≤ N) :
    Hoop N C (tilted p l 0 l.pitch f) ↔ B.Keys 0 N ∧ ∀ j, IntK j → Row N C (B.ray j) := by
  constructor
  · intro h
    refine ⟨B.to_keys enough ?_, fun j hj => ⟨?_, ?_⟩⟩
    · intro x
      obtain ⟨_, hx⟩ := Heft.get x
      exact glide_iff.mpr fun _ gs => h.arc (.const hx) gs
    · intro z ne
      by_contra t
      exact ne ((B.dark 0 z).mp (fun _ => by_contra fun e => t (h.span _ e)) j hj)
    · exact fun gx => B.tap_arc (b := 0) (fun _ => h.arc gx (.const _)) hj
  · rintro ⟨k, r⟩
    refine ⟨?_, fun gx gs => k.arc enough gs (fun j hj => (r j hj).arc gx)⟩
    intro v ne
    by_contra t
    exact ne ((B.dark 0 v.1).mpr (fun j hj => by_contra fun e => t ((r j hj).span e)) v.2)

end Bank

def pot (q b x : K) := q ^ 2 * x ^ 2 + b

structure Coracle (N C : ℝ) (q b c : K) (y f : K → KC) : Prop extends Weight N C where
  charge : ExactPrice (-C) q
  level : Price (-(N + C)) b
  reg : Reg y
  ode (x : K) :
    difZ (fun t => difZ y t 1) x 1 = pot q b x • y x + c • f x
  src : Row N C f
  lifts : Lifts f

namespace Coracle
variable {q b c : K} {y f : K → KC} (B : Coracle N C q b c y f)
include B

theorem barrier (e : (N - C) / 2 < d) (hz : ExactPrice (-d) z) {t} (ht : t ∈ Icc (z - 1) (z + 1)) :
    mon (-d / 2) ^ 2 ≤ pot q b t ∧ f t = 0 := by
  have lo := B.lo
  have pos := lt_of_le_of_lt B.toWeight.max e
  have p : Price 0 (t - z) := (Price.one (A := K)).of_abs_le (by
    rw [abs_one, abs_le]
    exact ⟨by karith [ht.1], by karith [ht.2]⟩)
  have u : ExactPrice (-d) t := by zprice [p, hz, pos]
  have r : 0 < q ^ 2 * t ^ 2 := mul_pos (sq_pos_of_ne_zero B.charge.ne_zero) (sq_pos_of_ne_zero u.ne_zero)
  constructor
  · unfold pot
    zprice +sign [u, B.charge, B.level, e, pos, lo, r]
  · exact by_contra (fun h => (not_lt_of_ge (B.src.span h |>.le u.low)) (neg_lt_neg e))

variable [ArcTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem span [ElemTheory] (ne : y z ≠ 0) : Price (-((N - C) / 2)) z := by
  by_contra e
  obtain ⟨d, hd⟩ : ∃ d, ExactPrice (-d) z := by
    obtain ⟨r, hr⟩ := exists_exact (show z ≠ 0 from fun u => e (u ▸ Price.zero))
    exact ⟨-r, by simpa⟩
  have big : (N - C) / 2 < d := by zprice [hd, e]
  apply ne
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp (fun L => ?_)
  have v := B.reg.difZ_dir 1
  refine forbidden zero_lt_one (mon_pos (-d / 2)) (by zprice [big, B.hi])
    ((B.reg.lifts.linear L).mono (subset_univ _)) ((v.lifts.linear L).mono (subset_univ _))
    (fun t _ => ((B.reg.holAt t).hasDifZ 1).linear L) ?_
    (fun _ ht => (B.barrier big hd ht).1)
  intro t ht
  have h := ((v.holAt t).hasDifZ 1).linear L
  rw [B.ode, (B.barrier big hd ht).2, smul_zero, add_zero, map_smul] at h
  exact h

variable [GenericTheory]

theorem hol (hz : Heft d z) (e : d ≤ (N - C) / 2) : Hol y (disc (N - d) z) := by
  have v := B.reg.difZ_dir 1
  refine hol_of_ode (V := pot q b) (f := fun t => c • f t)
    (B.reg.lifts.mono (subset_univ _)) (v.lifts.mono (subset_univ _))
    (fun _ _ => (B.reg.holAt _).hasDifZ 1) ?_
    (((LiftsOn.const _).mul (LiftsOn.id.pow 2)).add (.const _))
    (((Hol.const _).mul (Hol.id.pow 2)).add (.const _))
    ((LiftsOn.const c).smul (B.lifts.mono (subset_univ _)))
    ((Hol.const c).smul (B.src.hol hz B.toWeight.top)) ?_
  · intro t _
    rw [← B.ode]
    exact (v.holAt t).hasDifZ 1
  · intro t ht
    unfold pot
    zprice [hz.price, mem_disc.mp ht, e, B.toWeight.top, B.charge, B.level]

theorem row [ElemTheory] : Row N C y := by
  refine ⟨B.span, fun gx => arc_if_live fun t ht ne => ?_⟩
  exact (B.hol (gx.heft zero_mem_delta)
    (((gx.heft ht).le_iff B.toWeight.max).mpr (B.span ne))).arc gx.arc gx.toGlide.moves

end Coracle

/-- Any kernel resonance in the wide band has bounded level. -/
def Captive (p : Plane) (N R : ℝ) (l : Label) : Prop :=
  ∀ i : Voice, i.Valid l → Price (-R) i.level → p.Λ (l.note i) = 0 → Price (-N) i.level

theorem spin_price (spin : σ = 1 ∨ σ = -1) : Price 0 σ := by
  rcases spin with rfl|rfl <;> zprice []

namespace Oar
variable (a : Oar p w l N C)
include a
variable [PlaneTheory]

theorem detune {i : Voice} (h : Price (-N) i.level) (b : Price (-N) (p.Λ (l.note i))) :
    Price (-N) (p.tune (l.note i).lab i.spin) := by
  have e :
      p.tune (l.note i).lab i.spin =
      p.Λ (l.note i) - (|l.q| / l.q * p.Φ * (i.level + 1 / 2)) := by
    change i.key + p.c * l.b ^ 2 / l.q + i.spin * p.Ω =
      i.key - -(p.c * l.b ^ 2 / l.q + i.spin * p.Ω + |l.q| / l.q * p.Φ * (i.level + 1 / 2)) - _
    karith
  rw [e]
  zprice [a.charge, a.toWeight.top, a.plane.bounds.Φ.price, h, b]

theorem aligned {i : Voice} (spin : Price 0 i.spin) (h : Price (-N) i.level)
    (b : Price (-N) (p.Λ (l.note i))) : Bank.Aligned p l 0 i.key N := by
  have k : Price _ (i.key + p.c * l.b ^ 2 / l.q + i.spin * p.Ω) := a.detune h b
  rw [Bank.Aligned, zero_mul, add_zero]
  zprice [k, spin, a.plane.bounds.Ω.price, a.toWeight.top]

end Oar

namespace Bank
open scoped TensorRing.Gen

variable (B : Bank p w l σ f) (D : Bank p w l σ (p.osc l σ f))
variable [ModeTheory]

theorem c_osc {h j} (hi : IntK h) (hj : IntK j) :
    D.c h j = (2 * l.q * p.Λ (l.note (σ, h, l.ell + j))) • B.c h j :=
  (B.analysis_jump hj).coeff_osc hi

omit [ModeTheory] in
theorem freq_zero (j) : B.freq 0 j = p.tune (jump l j) σ := by simp [freq]

variable [PlaneTheory] (a : Oar p w l N C)
include a

theorem inherit_keys {R : ℝ} (fit : FitsWindow w R R l) (cap : Captive p N R l)
    (spin : σ = 1 ∨ σ = -1) (wide : Wide R l f) (k : D.Keys 0 N) :
    B.Keys 0 N := by
  intro j hj live
  obtain ⟨h, hi, ne⟩ := B.bwd hj live
  let i : Voice := (σ, h, l.ell + j)
  by_cases b : p.Λ (l.note i) = 0
  · have vi : i.Valid l := ⟨spin, hi, B.c_level hi hj ne, jump_int (l := l) hj⟩
    have s := ModeTheory.spectral B.plane
    have r := s.region B.charge B.profile fit.nonneg fit.geometry
      ((s.window_iff fit B.profile).mp wide)
    have u := (r.spin B.spin hi vi.twist ne).1
    rw [sub_zero] at u
    rw [freq_zero]
    exact a.detune (i := i) (cap i vi u b) (b ▸ Price.zero)
  · refine k hj (D.fwd hi hj ?_)
    rw [B.c_osc D hi hj]
    exact smul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero B.charge) b) ne

omit [ModeTheory] [PlaneTheory] a in
private theorem algebra {q t φ x : K} {y f z : KC} (hφ : φ ≠ 0)
    (e : f = φ • ((q ^ 2 * x ^ 2) • y - z) + (2 * q * t) • y) :
    z = pot q (φ⁻¹ * (2 * q * t)) x • y + (-φ⁻¹) • f := by
  rw [e]
  simp only [pot, KC.smul_def]
  push_cast
  have ne : (φ : KC) ≠ 0 := by exact_mod_cast hφ
  tensor_ring! [mul_inv_cancel₀ ne]

theorem coracle {j} (hj : IntK j) (k : Price (-N) (B.freq 0 j)) (src : Row N C (D.ray j)) :
    Coracle N C l.q (p.Φ⁻¹ * (2 * l.q * p.tune (jump l j) σ)) (-p.Φ⁻¹) (B.ray j) (D.ray j) := by
  have h := a.plane.bounds.Φ.exactPrice
  rw [freq_zero] at k
  refine ⟨a.toWeight, a.charge, ?_, (B.analysis_jump hj).radial_reg, ?_, src,
    (D.analysis_jump hj).radial_reg.lifts⟩
  · zprice [h, k, a.charge]
  · intro x
    exact algebra h.ne_zero ((B.analysis_jump hj).radial_osc x)

end Bank

section
variable [ModeTheory] [PlaneTheory] [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [IntegrationTheory] [GenericTheory]

namespace Oar
variable (a : Oar p w l N C)
include a

theorem rule [FourierTheory] {R} (fit : FitsWindow w R R l) (cap : Captive p N R l) :
    Mode.OscRule p R l (Hard p N l) := by
  intro σ spin f wide src
  have B : Bank p w l σ f := ⟨a.plane, fit.charge, spin_price spin, wide.toProfile⟩
  have D : Bank p w l σ (p.osc l σ f) := ⟨a.plane, fit.charge, B.spin, src.toProfile⟩
  rw [a.hoop D.profile, D.rows a.enough] at src
  rw [a.hoop B.profile, B.rows a.enough]
  have k := B.inherit_keys D a fit cap spin wide src.1
  refine ⟨k, fun j hj => ?_⟩
  by_cases live : B.ray j = 0
  · rw [live]
    exact ⟨fun ne => (ne rfl).elim, fun _ => .const _⟩
  exact (B.coracle D a hj (k hj live) (src.2 j hj)).row

theorem sector {i : Voice} (spin : Price 0 i.spin) (h : Price (-N) i.level)
    (b : Price (-N) (p.Λ (l.note i))) (hf : Profile l f)
    (s : p.Sector l i.level i.key 0 w f) : Hard p N l f := by
  have s' : p.Sector l i.level i.key 0 N f := by
    intro x k hi hp hj ne
    have t := s hi hp hj ne
    exact ⟨t.1, t.2.mono (neg_le_neg a.enough)⟩
  have B : Bank p w l 0 f := ⟨a.plane, a.charge.ne_zero, Price.zero, hf⟩
  have prog := (Bank.program_iff (B := B) (a.aligned spin h b)).mpr s'
  have q : B.Program 0 N (fun x => Price (-N) x) :=
    prog.mono fun _ t => by zprice [t, h, a.toWeight.top]
  have v := q.cap a.charge a.toWeight.top a.enough
  rw [a.hoop hf]
  exact .mk' a.toWeight v.1 fun _ _ _ gx gs e =>
    v.2.arc (gx.toGlide.mono (by karith [e])) gs

end Oar

end

/-! ### Hard solves at a stage -/

section
variable [Request] [Design] [Forecast]

namespace Fleet

variable {s : Stage}

omit [Zoom] in
theorem scale (t : Params) : t.fy t.b' ≤ t.bandN ∧ -t.bandN ≤ t.pinR := by
  eprice [t.weight_pos]

variable [ProfileTheory] (hs : s.Valid)
include hs

theorem oar (aud : s.Audible l) : ∃ C, Oar s.toPlane (s.fy s.b') l s.bandN C := by
  obtain ⟨c, h⟩ := exists_exact aud.low.ne_zero
  exact ⟨-c, ⟨neg_nonneg.mpr (h.price.le aud.low),
    neg_le.mp (aud.top.le h.low)⟩, hs.fieldStage.plane, (scale _).1, by simpa⟩

theorem fits (aud : s.Audible l) : FitsWindow (s.fy s.b') s.bandR s.bandR l := by
  obtain ⟨C, a⟩ := oar hs aud
  have lo := a.toWeight.top
  have n := hs.fieldStage.pitch
  have b := hs.fieldStage.broad
  refine ⟨a.enough.trans (by karith [lo, n, b]), by karith [lo, n, b], le_rfl, a.charge.ne_zero, ?_⟩
  have h := aud.pitch
  unfold Label.pitch at h
  zprice [a.charge, a.hi, h, lo, n, b]

theorem stable (aud : s.Audible l) : Mode.Stable (s.fy s.b') s.bandR l (s.hard l) where
  zero := Hard.zero
  add _ _ u v := Hard.add u v
  smul c _ _ u := Hard.const_smul u c
  closed _ h := hs.fieldHard.of_approx aud.top aud.low fun b =>
    let ⟨_, _, v, e⟩ := h b
    ⟨_, v, e⟩
  radial _ u := by
    simp only [KC.smul_def]
    exact hs.fieldStage.sleeve_mul aud Sleeve.x.ofK u
  angular g per _ _ u := hs.fieldStage.sleeve_mul aud ((Sleeve.angle g per).mono le_rfl (scale _).1) u
  deriv i _ _ u := hs.fieldStage.D aud u i

variable [ModeTheory] [PlaneTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [IntegrationTheory] [GenericTheory] [FourierTheory]

theorem pass (aud : s.Audible l) (cap : Captive s.toPlane s.bandN s.bandR l)
    {G : Rest} {Y loss} (wide : G.Pass l Y (Wide s.bandR l) loss)
    (inh : Mode.Inheritance s.toPlane G (s.fy s.b') s.bandR l Y) (slot : s.hard l Y) :
    G.Pass l Y (s.hard l) loss where
  slot := slot
  slot_light := wide.slot_light
  solves _ _ h := wide.solves (hs.fieldStage.wide aud h)
  price _ _ _ h := wide.price (hs.fieldStage.wide aud h)
  maps _ _ h sym z := by
    obtain ⟨C, a⟩ := oar hs aud
    exact Hard.matrix (inh (stable hs aud) (a.rule (fits hs aud) cap) slot.entry
      (hs.fieldStage.wide aud h) sym z h.entry)

theorem laws {t} (board : Mode.Board s t) : HardLaws s t where
  vacant aud _ lo hi gap :=
    let v := board.vacant aud lo hi gap
    pass hs aud (fun i vi u b => ((gap i vi u).ne_zero b).elim)
      v.pass v.inheritance Hard.zero
  pin_ne tuned := (board.playing tuned).pin_ne
  pinned {l i} voice tuned := by
    have aud : s.Audible l := ⟨tuned.audible.top, tuned.audible.low, tuned.audible.pitch⟩
    have v := board.retained voice tuned
    refine pass hs aud ?_ v.pass v.inheritance ?_
    · intro j vj u b
      by_cases e : j = i
      · rw [e]
        exact tuned.level
      exact ((v.gap j vj e u).ne_zero b).elim
    · obtain ⟨C, a⟩ := oar hs aud
      exact Hard.matrix fun m n => a.sector (i := i) (spin_price voice.spin) tuned.level
        (tuned.near.mono (scale _).2) (v.pass.slot.toProfile.entry m n) (v.pin_sector m n)

end Fleet

end

/-! ### Suppression in the quadratic insertion

In each quadratic term the two strip carriers cancel pointwise.
This remains true for jets: sector control is derivative-stable.
Even on moving base graphs the background coefficients have the
required angular width thanks to the prior Penrose scaling. -/

/-- Graph (base normal coordinate) at a fixed strip radius. -/
def graph (p : Plane) (y x s : K) := p.ρ s * x + y * p.ξ s

/-- A frame suitable for suppression. -/
structure Deck (p : Plane) (w R : ℝ) (y : K) : Prop where
  plane : p.Valid w
  pitch : Price (-R) y

namespace Deck
variable {R : ℝ} {y : K}

theorem section_station (p : Plane) (y : K) {A : Type} {f : K4 → A} (hf : Still f) (x s) :
    f (p.station y (x, s)) = f (section4 (graph p y x s) s) :=
  (hf.section_eq _).symm

variable (D : Deck p w R y)
include D

theorem uniform (x) : UniformZ w (graph p y x) :=
  ⟨(D.plane.ρ_reg.lifts.mul (.const x)).add ((LiftsOn.const _).mul D.plane.ξ_reg.lifts),
   fun s => ((D.plane.ρ_reg.hol s).mul (.const x)).add ((Hol.const _).mul (D.plane.ξ_reg.hol s))⟩

theorem periodic (x) : CircuitPeriodic (graph p y x) :=
  fun _ _ h => by rw [graph, D.plane.ρ_reg.periodic _ _ h, D.plane.ξ_reg.periodic _ _ h]; rfl

theorem along_periodic (hf : Still f) (x) : CircuitPeriodic (fun s => f (p.station y (x, s))) := by
  intro s k hk
  simp only [section_station p y hf, D.periodic _ _ _ hk]
  have e : section4 0 (k * (2 * K.pi)) = shift4 0 0 k := by simp [section4, shift4, mul_comm]
  simpa only [←e, ← section4_add, add_zero] using hf (section4 (graph p y x s) s) 0 0 k hk

variable [PlaneTheory]

theorem price {x} (hx : Price (-R) x) : Price (-R) (graph p y x) := by
  intro s
  unfold graph
  zprice [hx, D.pitch, (thread_ρ D.plane).price s, (thread_ξ D.plane).price s]

theorem sleeve_arc [ArcTheory] (hf : Sleeve (w - R) w f) {x} (hx : Price (-R) x) (gs : Glide w s) :
    Arc (fun t => f (p.station y (x, s t))) := by
  have gx : Glide (w - R) (fun t => graph p y x (s t)) :=
    ((((thread_ρ D.plane).skim gs le_rfl).pre (.const hx)).add
      ((Skim.const D.pitch).mul₀ ((thread_ξ D.plane).skim gs le_rfl))).toGlide
  simp only [section_station p y hf.still]
  have h := (hf.hol (graph p y x (s 0)) (s 0)).arc (gx.arc.pair gs.arc)
    (fun _ ht => ⟨gx.moves ht, gs.moves ht⟩)
  exact h

end Deck

variable {R : ℝ} {y : K}

/-- Test amplitude on station graphs. -/
structure Shell (p : Plane) (w R : ℝ) (y : K) (f : K4 → KC) : Prop where
  profile : Profile 0 f
  span {x s : K} : f (p.station y (x, s)) ≠ 0 → Price (-R) x
  arc {x : K} {s : K → K} : Price (-R) x → Glide w s → Arc (fun t => f (p.station y (x, s t)))

namespace Shell
open scoped ZoomCalc.ZRead

variable (D : Deck p w R y) (S : Shell p w R y f)
include D S

theorem coeff [PlaneTheory] [ArcTheory] {g : K4 → KC} (hg : Sleeve (w - R) w g) :
    Shell p w R y (fun X => f X * g X) :=
  ⟨by simpa only [add_zero] using S.profile.mul_flo hg.still.flo hg.reg,
    fun ne => S.span (left_ne_zero_of_mul ne),
    fun hx gs => (S.arc hx gs).mul (D.sleeve_arc hg hx gs)⟩

variable {H : MF} (i j : Fin 4)

def test (p : Plane) (y : K) (f : K4 → KC) (H : MF) (i j : Fin 4) (t x : K) :=
  let s := 2 * K.pi * t
  let X := p.station y (x, s)
  p.ρ s • f X * H X i j

theorem normal [IntegrationTheory] (reg : Reg H) (still : Still H) :
    pave (fun X => f X * H X i j) =
      ∫ᶻ t, (∫ᶻ x, test p y f H i j t x) ∂unitZ := by
  have h := S.profile.mul_flo (still.entry i j).flo (reg.entry i j)
  rw [add_zero] at h
  refine integralZ_congr fun t _ => (Chart.moment D.plane h y _).trans ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun x _ => ?_
  simp only [Plane.strip, show (0:Label).q = 0 from rfl, zero_mul, neg_zero, KC.phase_zero, one_mul,
    test, smul_mul_assoc]

omit D in
theorem detect {t x} (h : test p y f H i j t x ≠ 0) : Price (-R) x := by
  apply S.span (s := 2 * K.pi * t)
  exact fun e => h (by simp [test, e])

variable [PlaneTheory]

theorem angle (still : Still H) (ann : Annihilates H R w) (x) :
    (∫ᶻ t, test p y f H i j t x ∂unitZ) = 0 := by
  by_cases hx : Price (-R) x
  · let u s := p.ρ s • f (p.station y (x, s))
    have per : CircuitPeriodic u := by
      intro s k h
      simp only [u, D.plane.ρ_reg.periodic _ _ h,
        D.along_periodic S.profile.flo.still _ _ _ h]
    have w_u : UniformZ w u := by
      refine ⟨?_, glide_iff.mpr fun _ gs =>
        ((D.plane.ρ_reg.hol _).arc gs.arc gs.moves).smul (S.arc hx gs)⟩
      unfold u
      zread [S.profile.reg.lifts, Chart.lifts_station D.plane y, D.plane.ρ_reg.lifts]
    refine Eq.trans (integralZ_congr ?_)
      (ann _ u (D.periodic x) (D.uniform x) (D.price hx) per w_u i j)
    intro t _
    dsimp only [test, u]
    rw [Deck.section_station p y still]
  · exact (integralZ_congr (g := fun _ => 0) fun _ _ => by_contra fun e =>
      hx (S.detect i j e)).trans (integralZ_zero _)

theorem mute [GenericTheory] [IntegrationTheory] (reg : Reg H) (still : Still H)
    (ann : Annihilates H R w) : pave (fun X => f X * H X i j) = 0 := by
  rw [normal D S i j reg still, integralZ_swap]
  · simp_rw [angle D S i j still ann]
    exact integralZ_zero _
  · unfold Function.uncurry test
    zread [S.profile.reg.lifts, Chart.lifts_station D.plane y,
      D.plane.ρ_reg.lifts, (reg.entry i j).lifts]
  · obtain ⟨u, c, h⟩ := Chart.price_hull (-R)
    exact SupportFamilyZ.uncurry_of_compact
      ⟨u, c, subset_univ _, fun _ _ _ _ ne => h _ (S.detect i j ne)⟩ unitZ.compact_set

end Shell

structure Bow (p : Plane) (w N C R : ℝ) (l : Label) (h k : K) : Prop extends Weight N C where
  deck : Deck p w R l.pitch
  reach : (N - C) / 2 ≤ R
  charge : ExactPrice (-C) l.q
  level : Price (-N) h

namespace Bow
variable {h k : K} (B : Bow p w N C R l h k)

def Good (_ : Bow p w N C R l h k) (f : K4 → KC) : Prop :=
  Profile l f ∧ p.Sector l h k 0 w f

theorem deriv [ModeTheory] [ArcTheory] [TransferTheory] [FilterTheory]
    (u : B.Good f) (i) : B.Good (Cal.D i f) :=
  ⟨u.1.D i, ((ModeTheory.spectral B.deck.plane).region B.charge.ne_zero u.1
      (by show 0 ≤ (0:ℝ); exact le_rfl) le_rfl u.2).deriv i⟩

theorem bank (u : B.Good f) : Bank p w l 0 f :=
  ⟨B.deck.plane, B.charge.ne_zero, Price.zero, u.1⟩

variable [PlaneTheory]

include B in
theorem find : ∃ b, Bank.Aligned p l b k w := by
  exact ⟨-(k + p.c * l.b ^ 2 / l.q) / p.Φ, by
    rw [Bank.Aligned, div_mul_cancel₀ _ B.deck.plane.bounds.Φ.exactPrice.ne_zero]
    simp⟩

variable [ModeTheory] [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem packed (u : B.Good f) {b} (a : Bank.Aligned p l b k w) :
    Packed p l ((N - C) / 2) ((N + C) / 2) w b l.pitch f := by
  have q := (Bank.program_iff (B := B.bank u) a).mpr u.2
  have t : (B.bank u).Program b w (fun x => Price (-N) x) :=
    q.mono fun _ hx => by zprice [hx, B.level, B.toWeight.top]
  exact t.cap B.charge B.toWeight.top le_rfl

theorem pair {g} (u : B.Good f) (v : B.Good g) :
    Shell p w R l.pitch (fun X => f X * conj (g X)) := by
  obtain ⟨b, a⟩ := B.find
  have c := B.packed u a
  refine ⟨?_, ?_, ?_⟩
  · have r := u.1.mul v.1.conjKC
    rw [add_neg_cancel] at r
    exact r
  · intro x s ne
    refine (c.1 (x, s) ?_).mono (neg_le_neg B.reach)
    rw [← (B.bank u).rotor_apply]
    exact mul_ne_zero (KC.phase_ne_zero _) (left_ne_zero_of_mul ne)
  · intro x s _ gs
    have t := (B.packed v a).2.arc (.const x) gs
    have t' : Arc (fun t => conj (tilted p l b l.pitch g (x, s t))) :=
      t.linear (starLinearEquiv K).toLinearMap
    refine ((c.2.arc (.const x) gs).mul t').congr ?_
    intro t _
    beta_reduce
    rw [← (B.bank u).rotor_apply, ← (B.bank v).rotor_apply, map_mul,
      mul_mul_mul_comm]
    simp only [Bank.rotor, KC.conj_phase, ← KC.phase_add, add_neg_cancel,
      KC.phase_zero, one_mul]

variable [ProfileTheory] [TransferTheory] [FilterTheory]

include B in
theorem kill {G : Rest} (coat : G.Coat (w - R) w)
    {u H : MF} (prof : Profile l u) (sec : p.MatrixSector l h k 0 w u)
    (reg : Reg H) (still : Still H) (ann : Annihilates H R w) : G.trio u (bar u) H = 0 := by
  have jet (a) : B.Good (fun X => jet4 u X a) :=
    jet4_induction B.Good (fun i j => ⟨prof.entry i j, sec i j⟩) (fun t => B.deriv t) a
  simp only [Rest.trio, couple, EE.pair, Rest.expand_D2, Finset.mul_sum, pave_sum]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have sh := B.pair (jet a) (jet b)
  have sl := (Invoice.kernel_B a b i j).recipe.sleeve coat.field.base
  have sh' := Shell.coeff B.deck sh sl
  refine Eq.trans (congrArg pave ?_) (Shell.mute B.deck sh' i j reg still ann)
  funext X
  rw [jet4_bar (prof.reg.holAt _)]
  karith

end Bow

variable [Request] [Design] [Forecast]

omit [Zoom] in
private theorem pitch (t : Params) : t.pitchR ≤ t.fy ((1 - t.β) / 2) := by
  eprice [t.weight_pos]

variable [ModeTheory] [PlaneTheory] [ProfileTheory] [ArcTheory] [TransferTheory] [FilterTheory]
  [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem suppress {s : Stage} (hs : s.Valid) {G : Rest} (hg : s.Timber G)
    (hi : w ≤ s.fy s.b') (hp : s.toPlane.Valid w) (width : UniformZ w G.g)
    {H : MF} (reg : Reg H) (still : Still H) (ann : Annihilates H s.pitchR w)
    {n : Note} (tuned : s.Tuned n) : (s.keys G).direct H n = 0 := by
  have pilot : Pilot s.toPlane w (s.fy ((1 - s.β) / 2)) G := {hg with uniform := width}
  have a : ExactPrice (s.fy ((1 - s.β) / 2)) s.α := by unfold Params.α; zprice []
  have coat : (s.keys G).G.Coat (w - s.pitchR) w :=
    (hp.fieldTape.coat_pen pilot a).mono (sub_le_sub_left (pitch _) _) le_rfl
  obtain ⟨C, b⟩ := Fleet.oar hs tuned.audible
  have B : Bow s.toPlane w s.bandN C s.pitchR n.lab n.level n.key :=
    ⟨b.toWeight, ⟨hp, tuned.audible.pitch⟩,
      (show _ ≤ s.bandN by karith [b.lo, b.hi]).trans hs.fieldStage.pitch, b.charge, tuned.level⟩
  have voice : Voice.Valid n.lab n.2 :=
    ⟨tuned.valid.spin, tuned.valid.int, tuned.valid.nonneg,
      by change IntK (n.key - n.key); rw [sub_self]; exact .zero⟩
  have e := ModeTheory.ensemble hs
  exact B.kill coat ((e.keys hg).playing tuned).X_wide.toProfile
    ((e.thin hi hp pilot).retained voice tuned).X_sector reg still ann

end Harp

omit [Zoom] in
theorem hardTheory [ArcTheory] [ModeTheory] [IntegrationTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [ElemTheory] [PlaneTheory] [FourierTheory]
    [ProfileTheory] : HardTheory where
  actual hs _ hg := Harp.Fleet.laws hs ((ModeTheory.ensemble hs).keys hg)
  ideal hs _ := Harp.Fleet.laws hs (ModeTheory.ensemble hs).ideal
  direct_zero hs _ hg _ _ hi plane width _ reg still ann _ tuned :=
    Harp.suppress hs hg hi plane width reg still ann tuned

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.WF.hardTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
