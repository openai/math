module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Route

/-! # Reading at non-radial probes

ADS hgeo. One narrow primary beacon. We subtract the reading at the
radial probe of the same direction: the determinant logarithm cancels.
The optical slope lemma now picks two classical sides (or interpolated
sides). Thus up to first-order errors we can calculate both the value
and the full differential of this compensated reading by the classical
formula, away from the two graph loci of this beacon.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Pack Wave.Mem ZoomCalc

open scoped ComplexConjugate
open Light

variable [Zoom]

/-! ## The classical expression, in K -/

namespace Orbit

def u (t : K) (y n : Sky) := t - y ⬝ᵥ n
def k (r : K) (y n : Sky) := r • up - cross3 y n

def norm (a : K) (b : Sky) := (a^2 + b ⬝ᵥ b) / 2

def vec (a : K) (b n : Sky) :=
  ((a^2 - b ⬝ᵥ b) / 2) • n + (b ⬝ᵥ n) • b - a • cross3 b n

def B (t r : K) (y n : Sky) := norm (u t y n) (k r y n)
def D (t r : K) (y n : Sky) := vec (u t y n) (k r y n) n

def C (t r s : K) (y n : Sky) := (B t r y n + s * D t r y n 2) / 2

def J (t r s : K) (y n : Sky) :=
  let d := D t r y n
  let c := C t r s y n
  K.log c / 2 - (d ⬝ᵥ n - d 2 * n 2) / (4 * c)

/-! ### Modes calculation -/

def pol (m : Modes) := arr3 (2*(beat m).re) (2*(beat m).im) (defect m)

theorem quad (z : Sp) (v : Sky) :
    z ⬝ᵥ spSigma v z = 2 * v ⬝ᵥ pol (modes z) := by
  rw [spSigma, psigma_eq]
  sp_cut [dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, pol, beat, defect, arr3_0,
    arr3_1, arr3_2, modes_eq, KSpin.asReal, KSpin.asSpin, Matrix.mulVec, Fin.sum_univ_two,
    KSpin.mat2, Matrix.of_apply]
  karith

theorem point_pol {n : KS2} {z : Sp} (h : Point n z) :
    pol (modes z) = (2:K) • n.1 := by
  ext i
  have e := quad z (Pi.single i 1)
  rw [spSigma_quad, h.one, h.dir, single_dotProduct, single_dotProduct] at e
  rw [Pi.smul_apply, smul_eq_mul]
  karith [e]

def iσ (b : Sky) (m : Modes) : Modes :=
  (KC.mk 0 (b 2) * m.1 + KC.mk (b 1) (b 0) * m.2,
   KC.mk (-b 1) (b 0) * m.1 - KC.mk 0 (b 2) * m.2)

theorem modes_iσ (b : Sky) (z : Sp) :
    modes (spC KC.I (spSigma b z)) = iσ b (modes z) := by
  rw [spSigma, psigma_eq, spC, KSpin.asSpin_asReal]
  sp_cut [modes_eq, iσ, KSpin.asReal, KSpin.asSpin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, KSpin.mat2, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] <;> karith

def mix (a : K) (b : Sky) (m : Modes) : Modes :=
  (1/2:K) • (a • m + iσ b m)

theorem mix_total (a : K) (b : Sky) (m : Modes) :
    total (mix a b m) = norm a b * total m / 2 := by
  sp_cut [mix, iσ, total, norm, dotProduct, Fin.sum_univ_three]
  karith

theorem mix_pol (a : K) (b : Sky) (m : Modes) :
    pol (mix a b m) = vec a b ((1/2:K) • pol m) := by
  funext i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl
  all_goals
    sp_cut [mix, pol, iσ, beat, defect, vec, dotProduct, cross3, Fin.sum_univ_three,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, arr3_0, arr3_1, arr3_2]
    karith

def cue (t r : K) (y n : Sky) (z : Sp) := mix (u t y n) (k r y n) (modes z)

variable {n : KS2} {z : Sp} (h : Point n z)
include h

theorem cue_total (t r : K) (y : Sky) : total (cue t r y n.1 z) = B t r y n.1 := by
  rw [cue, mix_total, total_modes, h.one, B]; karith

theorem cue_pol (t r : K) (y : Sky) : pol (cue t r y n.1 z) = D t r y n.1 := by
  rw [cue, mix_pol, point_pol h, smul_smul,
    show (1/2:K)*2=1 by karith, one_smul]; rfl

theorem modes_quill (y : Sky) :
    modes (quill z y).2 = (1/2:K) • ((y ⬝ᵥ n.1) • modes z + iσ (cross3 y n.1) (modes z)) := by
  have e := spSigma_mul y n.1 z
  rw [show spSigma n.1 z = z by rw [← h.dir, spSigma_dir]] at e
  rw [quill, spBoost, e, modes_smul, modes_add, modes_smul, modes_iσ]

end Orbit

namespace Beacon

open Orbit

variable (p : Beacon)

def t (α : K) := α * p.τ
def radius (α : K) := α * p.β

def ping (α : K) (z : Sp) (y : Sky) (L : K) : Toss :=
  (L, (p.echo α (quill z y)).2)

def cap (α : K) (z : Sp) (y : Sky) := p.tw (target α (quill z y))

section
variable {n : KS2} {z : Sp} (h : Point n z)
include h

theorem cap_cue (α : K) (y : Sky) :
    (p.cap α z y).2 = bar (cue (p.t α) (p.radius α) y n.1 z) := by
  simp only [cap, tw, target, modes_quill h, modes_smul]
  rw [quill]
  sp_cut [cue, u, t, radius, color, bar, Orbit.mix, iσ, k, up, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, arr3_0, arr3_1, arr3_2] <;> karith

theorem cap_residual (α : K) (y : Sky) :
    p.residual (p.cap α z y) = bar (cue (p.t α) (-p.radius α) y n.1 z) := by
  rw [residual, p.cap_cue h]
  simp only [cap, tw, target, quill, modes_smul]
  sp_cut [cue, radius, bar, Orbit.mix, iσ, k, up, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, arr3_0, arr3_1, arr3_2] <;> karith

end

structure Sightline (α : K) (y n : Sky) : Prop where
  pos : 0 < α
  scale : Price 0 α
  price : Price 0 y
  low : Low 0 (Orbit.B (p.t α) (p.radius α) y n)
  flip : Low 0 (Orbit.B (p.t α) (-p.radius α) y n)

theorem low_bar {m : Modes} (h : Low 0 (total m)) : Low 0 (bar m) := by
  unfold total at h
  unfold bar
  zprice [h]

variable {p} {α : K} {n : KS2} {y : Sky} {z : Sp}

theorem Sightline.free (g : p.Sightline α y n.1) (hz : Point n z) :
    p.Free α (quill z y) := by
  refine ⟨g.scale,hz.price_quill g.price,hz.exact.low,?_,?_⟩
  · rw [← cap,p.cap_cue hz]
    exact low_bar (by rw [cue_total hz]; exact g.low)
  · rw [← cap,p.cap_residual hz]
    exact low_bar (by rw [cue_total hz]; exact g.flip)

/-! ### Classical side evaluation -/

def dr (m : Modes) := (KC.I * m.2, -KC.I * m.1)

theorem dr_total (m : Modes) (a : K) : total (a • dr m) = a^2 * total m := by
  sp_cut [total, dr]; karith

theorem bar_total (m : Modes) (a : K) : total (a • bar m) = a^2 * total m := by
  sp_cut [total, bar]; karith

theorem bar_defect (m : Modes) : defect (bar m) = pol m 2 := by
  sp_cut [defect, bar, pol, arr3_2]; karith

theorem dr_pulse (m v : Modes) (a : K) :
    pulse (a • dr m) (a • bar v) =
      -(a^2)^2/4 * (pol v ⬝ᵥ pol m - pol v 2 * pol m 2) := by
  sp_cut [pulse, pol, bar, dr, dotProduct, Fin.sum_univ_three, beat, arr3_0, arr3_1, arr3_2]
  karith

variable {ℓ L : K}

theorem ping_D :
    p.D (p.base (p.ping α z y L)) = p.c • dr (modes z) :=
  p.sound_center _

theorem ping_B (hz : Point n z) :
    p.B (p.base (p.ping α z y L)) =
      p.c • bar (cue (p.t α) (p.radius α) y n.1 z) := by
  rw [← p.cap_cue hz]
  exact p.sound_center _

namespace Valid
variable (h : p.Valid ℓ) (hz : Point n z)
include h hz

theorem ping_δ :
    p.δ (p.base (p.ping α z y L)) = p.f * Orbit.D (p.t α) (p.radius α) y n.1 2 := by
  rw [δ,ping_B hz, defect_smul,h.c_sq,bar_defect,cue_pol hz]

theorem ping_amp (s : K) :
    amp (p.B (p.base (p.ping α z y L))) (s * p.δ (p.base (p.ping α z y L))) =
      p.f * C (p.t α) (p.radius α) s y n.1 := by
  rw [amp,h.ping_δ hz,ping_B hz,bar_total,h.c_sq,cue_total hz,C]; karith

theorem ping_side {s : K} (ne : C (p.t α) (p.radius α) s y n.1 ≠ 0) :
    p.side s (p.base (p.ping α z y L)) =
      p.f * (L + K.log p.f/2 + J (p.t α) (p.radius α) s y n.1) := by
  have hf := h.pos.ne'
  simp only [side,face,mean,h.ping_amp hz]
  rw [ping_D,ping_B hz,dr_total,dr_pulse,cue_pol hz,point_pol hz,total_modes,
    hz.one,h.c_sq,K.log_mul hf ne,J,dotProduct_smul,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change _ * (L + _) + _ = _
  field_simp; karith

end Valid

variable {r : ℝ} {s : K}

theorem Safe.ne_amp [ArcTheory] {x w : Site} (h : p.Safe ℓ x)
    (hr : 0 < r) (ht : Tilt r s (p.δ x)) (hw : w ∈ disc 0 x) :
    amp (p.B w) (s * p.δ w) ≠ 0 := by
  have i := Roll.id h.price_pair
  have j := (((h.roll_B.comp i.fst).total).add i.snd).half
  have d : High 0 (s * p.δ w - |p.δ x|) :=
    (((Roll.const ht.price).mul h.roll_δ).near hw).sub_trans (ht.error.high hr)
  exact (j.low (y := (w,s*p.δ w)) (low_amp h.low) ((mem_disc.mp hw).pair d)).ne_zero

theorem Fair.ping_side [ArcTheory] {v : Toss} (h : p.Fair ℓ v)
    (hr : 0 < r) (ht : Tilt r s (p.δ (p.base v))) (hz : Point n z)
    (hy : High 0 (p.ping α z y L - v)) :
    p.side s (p.base (p.ping α z y L)) =
      p.f * (L + K.log p.f/2 + J (p.t α) (p.radius α) s y n.1) := by
  apply h.valid.ping_side hz
  have g : High 0 (p.base (p.ping α z y L) - p.base v) :=
    hy.pair (by simp only [base, sub_self]; exact .zero)
  have e := h.safe.ne_amp hr ht g
  rw [h.valid.ping_amp hz] at e
  exact right_ne_zero_of_mul e

end Beacon

/-! ## Exchange for the difference of readings -/

namespace Beacon

variable (p : Beacon)

def returnTrip (α : K) (z : Sp) : Toss :=
  p.ping 1 z 0 (K.log α)

def outTrip (α : K) (z : Sp) (y : Sky) : Toss :=
  p.ping α z y 0

def tripFee (α s a : K) (y n : Sky) :=
  Orbit.J (p.t 1) (p.radius 1) a 0 n - Orbit.J (p.t α) (p.radius α) s y n

def trip (ℓ : K) (U : Screen) (α : K) (z : Sp) (y : Sky) :=
  p.af ℓ U U 0 α (quill z y) - p.af ℓ U U 0 1 (quill z 0)

theorem reading_L (ℓ : K) (μ : Zond → KC) (u t s : K) (d a b : Form) :
    p.reading ℓ μ (u,d,a) - p.reading ℓ μ (t,d,a) =
    p.reading ℓ μ (u-t+s,d,b) - p.reading ℓ μ (s,d,b) := by
  simp only [reading, ← test_sub]
  apply test_congr
  intro W _
  simp only [patch, score, face, δ, D, B, mean]
  karith

end Beacon

variable {p : Beacon} {r : ℝ} {ℓ : K} {U : Screen}

namespace Run
open Beacon

variable {α : K} {z : Sp} {y : Sky} (h : Run r 0 ℓ p U U)

theorem exchange_trip [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen]
    (ha : 0 < α) (f : p.Free α (quill z y)) (g : p.Free 1 (quill z 0)) :
    h.Exchange (p.returnTrip α z) (p.outTrip α z y) (p.trip ℓ U α z y) := by
  have e := h.exchange_af .zero ha f
  have d := h.exchange_af .zero zero_lt_one g
  refine ⟨⟨h.valid,.pair (.log α) d.second.price.snd,d.second.clear⟩,e.second,
    fun {n μ} b => ?_⟩
  rw [Beacon.trip,e.eq b,d.eq b,sub_right_comm, ← sub_add]
  have k := p.reading_L ℓ μ (0+K.log α-1) (0+K.log 1-1) 0
    (det z) (det z) (p.cap 1 z 0)
  rw [show 0+K.log α-1-(0+K.log 1-1)+0 = K.log α by rw [K.log_one]; karith] at k
  exact congrArg (· - _) ((congrArg (· + p.reading ℓ μ (0, det z, p.cap 1 z 0)) k).trans
    (sub_add_cancel _ _))

/-- Leading term evaluated on chosen sides too. -/
theorem Exchange.leading_side [ArcTheory] [IntegrationTheory] [ElemTheory] [ShutterTheory]
    [KIPTheory]
    {h : Run r 0 ℓ p U U} {t u : Toss} {x : KC}
    (e : h.Exchange t u x) {a b : K}
    (ha : Tilt r a (p.δ (p.base t))) (hb : Tilt r b (p.δ (p.base u))) :
    Price r (x - (p.side a (p.base t) - p.side b (p.base u)) • kip2 U U) := by
  apply e.leading₀.sub_trans
  rw [Beacon.flat, Beacon.flat, ← sub_smul, ← sub_smul, sub_sub_sub_comm]
  have d {v : Toss} (f : p.Fair ℓ v) {s : K} (g : Tilt r s (p.δ (p.base v))) :
      Price r (p.score (p.base v) - p.side s (p.base v)) := by
    apply Price.sub_symm
    apply f.safe.roll_face.lip h.pitch.r_pos
    rw [Prod.mk_sub_mk, sub_self]
    exact .pair .zero g.error
  exact psr ((d e.first ha).sub (d e.second hb)) (h.ket.kip h.ket)

end Run

/-! ## Lifting moving needles -/

/-- Normalized coordinates (displacement scaled down, momentum). -/
abbrev Chart := Sky × Sky

def normal (x : Chart) : KS2 := KSph.toSph x.2

structure Level (x : Chart) : Prop where
  fst : Price 0 x.1
  snd : ExactPrice 0 x.2

namespace Level
variable {x : Chart} (h : Level x)
include h

theorem price : Price 0 x := h.fst.pair h.snd.price

theorem move {y : Chart} (g : High 0 (y-x)) : Level y := by
  suffices Level (x + (y-x)) by rwa [add_sub_cancel] at this
  exact ⟨h.fst.add g.fst.price,h.snd.add g.snd⟩

theorem roll [KGeom] : Roll x (fun y => (normal y).1) :=
  ⟨fun _ a m => a.snd.toSph (fun _ ht => (h.move (m ht)).snd),
   fun _ _ => sphere_price _⟩

end Level

namespace Drift

variable {x : K → Chart}

theorem of_arc {a : Chart} (h : Arc x)
    (d : Set.MapsTo x delta (disc r a)) : Drift r x :=
  ⟨h,fun ht => (mem_disc.mp (d ht)).sub_trans (mem_disc.mp (d zero_mem_delta)).sub_symm⟩

theorem fst (h : Drift r x) : Drift r (fun t => (x t).1) :=
  ⟨h.arc.fst,fun ht => (h.high ht).fst⟩

theorem lift [KGeom] [ArcTheory] (h : Drift r x) (g : Level (x 0)) (hr : 0 ≤ r) :
    ∃ z, Drift r z ∧ z 0 = apex (normal (x 0)) ∧ ∀ t ∈ delta, Point (normal (x t)) (z t) := by
  have n := h.post hr g.roll
  obtain ⟨u,a,e,d⟩ := lift_arc_dir (n := fun t => normal (x t)) n.arc
  have v t (ht : t ∈ delta) : Point (normal (x t)) ((2:K) • (u t).1) := by
    rw [← e t ht]; exact point_two _
  have p := v 0 zero_mem_delta
  obtain ⟨θ,b⟩ := exists_sp_phase (p.one.trans (Light.point (normal (x 0))).one.symm)
    (p.dir.trans (Light.point (normal (x 0))).dir.symm)
  refine ⟨fun t => KSpin.phase θ ((2:K) • (u t).1),
    ⟨(kOrth_phase θ).free.arc (.smul (.const _) a), fun {t} ht => ?_⟩, b,
    fun t ht => ⟨(erg_phase ..).trans (v t ht).one, (dir_phase ..).trans (v t ht).dir⟩⟩
  obtain ⟨s,hs,w⟩ := d r hr t (n.high ht)
  rw [← (kOrth_phase θ).free.sub, ← smul_sub]
  exact ⟨s,hs,(kOrth_phase θ).free.price (psl (.ofNat 2) w)⟩

theorem quill_walk [ArcTheory] {z : K → Sp} {y : K → Sky}
    (a : Drift r z) (b : Drift r y) (hr : 0 ≤ r)
    (m : Price 0 (z 0)) (n : Price 0 (y 0)) :
    Drift r (fun t => quill (z t) (y t)) := by
  apply (a.pair b).post (g := fun v => quill v.1 v.2) hr
  refine ⟨fun _ h _ => h.fst.pair (free_spBoost.arc h.snd h.fst),fun v g => ?_⟩
  have w := (Roll.id (m.pair n)).price v g
  exact w.fst.pair (by simpa only [add_zero] using free_spBoost.price w.snd w.fst)

theorem line (x : Chart) {d : Chart} (g : Price r d) :
    Drift r (fun t => x + t • d) := by
  refine ⟨.add (.const _) (.smul .id (.const _)), fun ht => ?_⟩
  rw [zero_smul, add_zero, add_sub_cancel_left]
  simpa only [zero_add] using (mem_delta.mp ht).smul_price g

end Drift

/-- Complex flat reading in chart. -/
def call (u v : Rad) (α : K) (x : Chart) : KC :=
  afOpt 0 u v (needle (normal x) (α⁻¹ • x.1))

/-- Flat reading with radial subtraction. -/
def net (u v : Rad) (α : K) (x : Chart) : KC :=
  call u v α x - call u v 1 (0,x.2)

section
variable [OpticTheory] {u v : Rad} {x : Chart} {z : Sp}

theorem call_eq (hu : SoftZ u) (hv : SoftZ v)
    (hz : Point (normal x) z) (α : K) :
    call u v α x = afOpt 0 u v (probe α (quill z x.1)) := by
  obtain ⟨θ,e⟩ := hz.phase (α⁻¹ • x.1)
  rw [call, ← e, afOpt_twPhase hu hv, quill, free_spBoost.smul_left]
  rfl

theorem net_eq_trip (hu : SoftZ (p.wave ℓ U))
    (hz : Point (normal x) z) (α : K) :
    net (p.wave ℓ U) (p.wave ℓ U) α x = p.trip ℓ U α z x.1 := by
  rw [net, call_eq hu hu hz, call_eq hu hu (x := (0,x.2)) hz]
  rfl

end

theorem Level.radial {x : Chart} (g : Level x) : Level (0,x.2) :=
  ⟨.zero,g.snd⟩

section

variable [KGeom] [OpticTheory] [ArcTheory] {u v : Rad} {x : Chart}

/-- Coarse regularity, even on non-free probes. -/
theorem hol_call (hu : SoftZ u) (hv : SoftZ v) (g : Level x) (α : K) :
    HolAt (call u v α) x := by
  obtain ⟨s,hs,hα,bu,bv⟩ : ∃ s : ℝ, 0 < s ∧ Price (-s) (α⁻¹) ∧ Band s u ∧ Band s v := by
    obtain ⟨a,h⟩ := exists_price α⁻¹
    obtain ⟨b,i⟩ := hu
    obtain ⟨c,j⟩ := hv
    obtain ⟨s,m⟩ := exists_gt (max (max 0 (-a)) (max b c))
    obtain ⟨⟨d,e⟩,f,k⟩ := show (0 < s ∧ -a < s) ∧ b < s ∧ c < s by simpa only [max_lt_iff] using m
    exact ⟨s,d,h.mono (neg_le.mp e.le),i.mono f.le f.le,j.mono k.le k.le⟩
  refine ⟨101*s,fun a h d => ?_⟩
  have r : 0 ≤ 101*s := by karith [hs]
  have l := g.move ((mem_disc.mp (d zero_mem_delta)).mono r)
  have w := Drift.of_arc h d
  obtain ⟨z,b,_,e⟩ := w.lift l r
  have p := e 0 zero_mem_delta
  have m := b.quill_walk w.fst r p.exact.price l.fst
  have q := p.price_quill l.fst
  refine (arc_afOpt_probe hs (fun _ _ => bu) (fun _ _ => bv) (.const _) (.const _)
    (.const 0) (Z := fun t => probe α (quill (z t) (a t).1))
    (m.arc.fst.pair (.smul (.const _) m.arc.snd))
    ((q.fst.mono (neg_nonpos.mpr hs.le)).pair (psr hα q.snd)) (p.exact.low.mono hs.le)
    (fun t ht => ?_)).congr fun t ht => (call_eq hu hv (e t ht) α).symm
  have v₁ := m.high ht
  simp only [probe, Prod.mk_sub_mk, ← smul_sub]
  exact ((v₁.mono (by karith [hs])).fst).pair ((hα.smul_high v₁.snd).mono (by karith))

theorem hol_net (hu : SoftZ u) (hv : SoftZ v) (g : Level x) (α : K) :
    HolAt (net u v α) x :=
  (hol_call hu hv g α).sub ((hol_call hu hv g.radial 1).comp (f := fun x : Chart => (0,x.2))
    (.pair (.const _) HolAt.id.snd))

end

/-! ## Value and derivative estimates in chart -/

namespace Beacon
variable (p : Beacon)

def read (ℓ : K) (U : Screen) (α : K) (x : Chart) :=
  net (p.wave ℓ U) (p.wave ℓ U) α x

def fee (α s a : K) (x : Chart) :=
  p.tripFee α s a x.1 (normal x).1

def credit (U : Screen) := (p.f • kip2 U U).re

structure Itinerary (r : ℝ) (ℓ : K) (U : Screen) (α : K) (x : Chart) (s a : K) : Prop where
  level : Level x
  pos : 0 < α
  fore : p.Free α (quill (apex (normal x)) x.1)
  back : p.Free 1 (quill (apex (normal x)) 0)
  start : p.Pick r ℓ U (p.outTrip α (apex (normal x)) x.1) s
  stop : p.Pick r ℓ U (p.returnTrip α (apex (normal x))) a

end Beacon

namespace Run
open Beacon

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [Jensen] [ElemTheory] [ShutterTheory]
  [OpticTheory] {α s a : K} {x : Chart}

omit [OpticTheory] [ShutterTheory] in
theorem itinerary [PhaseTheory] [RotateTheory] [LinChangeTheory] [KIPTheory]
    (h : Run r 0 ℓ p U U) (g : Level x)
    (f : p.Sightline α x.1 (normal x).1) (b : p.Sightline 1 0 (normal x).1) :
    ∃ s a, p.Itinerary r ℓ U α x s a := by
  have pt := Light.point (normal x)
  have e := h.exchange_trip f.pos (f.free pt) (b.free pt)
  obtain ⟨a,ha⟩ := e.first.pick h.pitch.r_pos h.ket
  obtain ⟨s,hs⟩ := e.second.pick h.pitch.r_pos h.ket
  exact ⟨_,_,g,f.pos,f.free pt,b.free pt,hs,ha⟩

theorem value [KIPTheory] (h : Run r 0 ℓ p U U) (hu : SoftZ (p.wave ℓ U))
    (g : p.Itinerary r ℓ U α x s a) :
    Price r ((p.read ℓ U α x).re - p.credit U * K.log α - p.credit U * p.fee α s a x) := by
  have e := h.exchange_trip g.pos g.fore g.back
  have d := e.leading_side g.stop.toTilt g.start.toTilt
  have pt := Light.point (normal x)
  have v := e.first.ping_side h.pitch.r_pos g.stop.toTilt pt
    (α:=1) (y:=0) (L:=K.log α) (by rw [returnTrip, sub_self]; exact .zero)
  have w := e.second.ping_side h.pitch.r_pos g.start.toTilt pt
    (α:=α) (y:=x.1) (L:=0) (by rw [outTrip, sub_self]; exact .zero)
  rw [returnTrip,outTrip,v,w] at d
  refine pvia d.re ?_
  rw [Beacon.read, net_eq_trip hu pt, KC.sub_re, KC.smul_re, credit, KC.smul_re, fee, tripFee]
  karith

variable [KGeom] [PhaseTheory]

theorem story (h : Run r 0 ℓ p U U) (hu : SoftZ (p.wave ℓ U))
    {w : K → Chart} (d : Drift r w)
    (g : p.Itinerary r ℓ U α (w 0) s a)
    {D : K} (hd : HasDifZ (fun t => p.fee α s a (w t)) 0 1 D) :
    Price (2*r) ((difZ (fun t => p.read ℓ U α (w t)) 0 1).re - p.credit U * D) := by
  have hr := h.pitch.r_pos
  obtain ⟨z,dz,e0,pt⟩ := d.lift g.level hr.le
  have f := g.fore
  have b := g.back
  have S := g.start
  have T := g.stop
  rw [← e0] at f b S T
  have m := dz.quill_walk d.fst hr.le f.price.fst g.level.fst
  have n := dz.quill_walk (.const 0) hr.le f.price.fst Price.zero
  have eq t (ht : t ∈ delta) : p.read ℓ U α (w t) = p.trip ℓ U α (z t) (w t).1 :=
    net_eq_trip hu (pt t ht) α
  let v t := p.outTrip α (z t) (w t).1
  let u t := p.returnTrip α (z t)
  have au : Drift r u :=
    n.post hr.le ((Roll.const (.log α)).pair
      ((Roll.const Price.one).echo h.valid (Roll.id b.price)).snd)
  have av : Drift r v :=
    m.post hr.le ((Roll.const f.scale).echo h.valid (Roll.id f.price))
  have ax : Arc (fun t => p.read ℓ U α (w t)) :=
    ((h.arc_af .zero g.pos m.waver f).sub
      (h.arc_af .zero zero_lt_one n.waver b)).congr fun t ht => (eq t ht).symm
  have E t (ht : t ∈ delta) : h.Exchange (u t) (v t) (p.read ℓ U α (w t)) := by
    rw [eq t ht]
    exact h.exchange_trip g.pos (f.move h.valid ((m.high ht).mono hr.le))
      (b.move h.valid ((n.high ht).mono hr.le))
  have grad := h.gradient ax au av E T S
  have e := E 0 zero_mem_delta
  have J : HasDifZ (fun t => p.side a (p.base (u t)) - p.side s (p.base (v t)))
      0 1 (p.f*D) := by
    have nd : HasDifZ (fun t => p.f * (p.fee α s a (w t) + K.log α)) 0 1 (p.f*D) := by
      simpa only [add_zero] using! (hd.add (.const (K.log α))).const_smul p.f
    apply nd.congr
    filter_upwards [disc_mem_nhdsZ 0] with t ht
    have ht : t ∈ delta := by simpa only [mem_delta, mem_disc, sub_zero] using ht
    simp only [u,v,returnTrip,outTrip]
    rw [e.first.ping_side hr T.toTilt (pt t ht), e.second.ping_side hr S.toTilt (pt t ht)]
    · rw [fee,tripFee]; karith
    · exact (av.high ht).mono hr.le
    · exact (au.high ht).mono hr.le
  rw [J.difZ] at grad
  refine pvia grad.re ?_
  rw [credit, KC.sub_re, KC.smul_re, KC.smul_re]
  karith

theorem slope (h : Run r 0 ℓ p U U) (hu : SoftZ (p.wave ℓ U))
    (g : p.Itinerary r ℓ U α x s a) {d : Chart} (hd : Price 0 d) {D : K}
    (hD : HasDifZ (p.fee α s a) x d D) :
    Price r ((difZ (p.read ℓ U α) x d).re - p.credit U * D) := by
  have hx : HolAt (p.read ℓ U α) x := hol_net hu hu g.level α
  have i := h.story hu (Drift.line x (psr h.pitch.price.price hd))
    (by rw [zero_smul, add_zero]; exact g) (hasDifZ_line_iff.mpr (hD.dir_smul ℓ))
  rw [difZ_line, ((hx.hasDifZ d).dir_smul ℓ).difZ, KC.smul_re, smul_eq_mul,
    mul_left_comm _ ℓ, ← mul_sub] at i
  have e := i.div h.pitch.price.low
  rwa [two_mul, add_sub_cancel_right, mul_div_cancel_left₀ _ h.pitch.pos.ne'] at e

end Run

/-! ## Cross terms -/

/-- Coordinates legitimate for the interference estimate. -/
structure Alarm (α : K) (x : Chart) : Prop extends Level x where
  pos : 0 < α
  scale : Price 0 α
  low : Low 0 (Beacon.target α (quill (apex (normal x)) x.1))

theorem Level.alarm {x : Chart} (g : Level x) : Alarm 1 x := by
  refine ⟨g,zero_lt_one,.one,?_⟩
  rw [Beacon.target,one_smul]
  exact fun h => (Light.point _).exact.low h.fst

theorem Beacon.Itinerary.alarm {α s a : K} {x : Chart} (v : p.Valid ℓ)
    (g : p.Itinerary r ℓ U α x s a) : Alarm α x := by
  refine ⟨g.level,g.pos,g.fore.scale,?_⟩
  intro e
  apply g.fore.center
  obtain ⟨_,hs,h⟩ := e
  exact ⟨_,hs,(v.tw h).snd⟩

namespace Run

variable [ShutterTheory] [OpticTheory] [KGeom] [ArcTheory]

variable {q : Beacon} {V : Screen} {α : K}
variable (h : Run r 0 ℓ p U U) (k : Run r 0 ℓ q V V)
  (hu : SoftZ (p.wave ℓ U)) (hv : SoftZ (q.wave ℓ V)) (gap : p.gap q)
include h k hu hv gap

theorem cross_call {w : K → Chart} (d : Drift (2*r) w) (g : Alarm α (w 0)) :
    let f t := call (p.wave ℓ U) (q.wave ℓ V) α (w t)
    Arc f ∧ ∀ t ∈ delta, Price (5*r/2) (f t) := by
  have hr : 0 ≤ 2*r := by karith [h.pitch.r_pos]
  obtain ⟨z,a,e,pt⟩ := d.lift g.toLevel hr
  have m := pt 0 zero_mem_delta
  let Z t := quill (z t) (w t).1
  have v : Drift (2*r) Z := a.quill_walk d.fst hr m.exact.price g.fst
  have l : Low 0 (Beacon.target α (Z 0)) := by simpa only [Z,e] using g.low
  have S : Sight α (Z 0) := ⟨g.pos,g.scale,m.price_quill g.fst,m.exact.low⟩
  have A := ShutterTheory.cross h.pitch h.valid k.valid h.ket k.ket gap Price.zero v.waver S l
  refine ⟨A.1.congr (fun t ht => (call_eq hu hv (pt t ht) α).symm), fun t ht => ?_⟩
  simp only [call_eq hu hv (pt t ht)]
  have ht' := (v.high ht).mono hr
  have i := Roll.id S.price
  have B := ShutterTheory.cross h.pitch h.valid k.valid h.ket k.ket gap Price.zero
    (Drift.const (Z t)).waver ⟨g.pos,g.scale,i.price _ ht',(pt t ht).exact.low⟩
    (((Roll.const g.scale).target i).low l ht')
  exact B.2

theorem cross_net {x : Chart} (g : Alarm α x) :
    let f := net (p.wave ℓ U) (q.wave ℓ V) α
    High 0 (f x) ∧ ∀ d : Chart, Price 0 d → High 0 (difZ f x d) := by
  intro f
  have stem {d : Chart} (pd : Price (2*r) d) :
      Price (5*r/2) (f x) ∧ Price (5*r/2) (difZ f x d) := by
    let w (t : K) := x + t • d
    have e : w 0 = x := by simp only [w,zero_smul,add_zero]
    have m : Drift (2*r) w := Drift.line x pd
    have m' : Drift (2*r) (fun t => ((0:Sky),(w t).2)) :=
      (Drift.const _).pair ⟨m.arc.snd,fun ht => (m.high ht).snd⟩
    obtain ⟨a,b⟩ := h.cross_call k hu hv gap m (e.symm ▸ g)
    obtain ⟨a',b'⟩ := h.cross_call k hu hv gap (α := 1) m' (by rw [e]; exact g.toLevel.radial.alarm)
    have af : Arc (fun t => f (w t)) := a.sub a'
    have bf : ∀ t ∈ delta, Price (5*r/2) (f (w t)) := fun _ t => (b _ t).sub (b' _ t)
    have i := af.price_difZ bf zero_mem_delta Price.one
    rw [add_zero,difZ_line] at i
    exact ⟨e ▸ bf 0 zero_mem_delta,i⟩
  have hr := h.pitch.r_pos
  refine ⟨(stem .zero).1.high (by karith [hr]),fun d hd => ?_⟩
  let j := mon (2*r)
  have hx : HolAt f x := hol_net hu hv g.toLevel α
  have i := (stem (d := j • d) (psr (.mon _) hd)).2
  rw [((hx.hasDifZ d).dir_smul j).difZ] at i
  have u := (ExactPrice.mon (2*r)).low.inv.smul i
  rw [inv_smul_smul₀ (mon_pos _).ne'] at u
  exact u.high (by karith [hr])

end Run

/-! ## Taking shadows of first derivatives -/

abbrev PhaseSpace := V 3 × V 3

structure Trend (x : Chart) (b : PhaseSpace) (f : Chart → K) (F : PhaseSpace → ℝ) : Prop where
  val : Shadows (f x) (F b)
  diff : DifferentiableAt ℝ F b
  test {d e} : Shadows d e →
    ∃ v, HasDifZ f x d v ∧ Shadows v (fderiv ℝ F b e)

variable {x : Chart} {b : PhaseSpace}

namespace Trend

variable {f g : Chart → K} {F G : PhaseSpace → ℝ}

theorem test_dif (h : Trend x b f F) {d e} (m : Shadows d e) :
    Shadows (difZ f x d) (fderiv ℝ F b e) := by
  obtain ⟨_,a,z⟩ := h.test m
  rwa [a.difZ]

theorem build (v : Shadows (f x) (F b)) {L : PhaseSpace →L[ℝ] ℝ}
    (h : HasFDerivAt F L b)
    (m : ∀ d e, Shadows d e → ∃ c, HasDifZ f x d c ∧ Shadows c (L e)) :
    Trend x b f F :=
  ⟨v,h.differentiableAt,fun k => by rw [h.fderiv]; exact m _ _ k⟩

theorem const {s : K} {S : ℝ} (h : Shadows s S) :
    Trend x b (fun _ => s) (fun _ => S) :=
  build h (hasFDerivAt_const ..) fun _ _ _ => ⟨_,.const _,.zero⟩

theorem add (h : Trend x b f F) (k : Trend x b g G) :
    Trend x b (fun y => f y + g y) (fun y => F y + G y) := by
  apply build (h.val.add k.val) (h.diff.hasFDerivAt.add k.diff.hasFDerivAt)
  intro d e m
  obtain ⟨_,a,u⟩ := h.test m
  obtain ⟨_,c,v⟩ := k.test m
  exact ⟨_,a.add c,u.add v⟩

theorem neg (h : Trend x b f F) : Trend x b (fun y => -f y) (fun y => -F y) :=
  build h.val.neg h.diff.hasFDerivAt.neg fun _ _ m =>
    let ⟨_,a,u⟩ := h.test m
    ⟨_,a.neg,u.neg⟩

theorem sub (h : Trend x b f F) (k : Trend x b g G) :
    Trend x b (fun y => f y - g y) (fun y => F y - G y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Trend x b f F) (k : Trend x b g G) :
    Trend x b (fun y => f y * g y) (fun y => F y * G y) := by
  apply build (h.val.mul k.val) (h.diff.hasFDerivAt.mul k.diff.hasFDerivAt)
  intro d e m
  obtain ⟨_,a,u⟩ := h.test m
  obtain ⟨_,c,v⟩ := k.test m
  refine ⟨_,a.mul c,?_⟩
  rw [add_comm,mul_comm _ (g x)]
  exact (h.val.mul v).add (k.val.mul u)

theorem inv (h : Trend x b f F) (ne : F b ≠ 0) :
    Trend x b (fun y => (f y)⁻¹) (fun y => (F y)⁻¹) := by
  apply build (h.val.inv ne) ((hasDerivAt_inv ne).comp_hasFDerivAt b h.diff.hasFDerivAt)
  intro d e m
  obtain ⟨_,a,u⟩ := h.test m
  refine ⟨_,a.inv (h.val.ne_zero ne),?_⟩
  rw [div_eq_mul_inv, neg_mul, mul_comm, ← neg_mul]
  exact ((h.val.pow 2).inv (pow_ne_zero _ ne)).neg.mul u

theorem div (h : Trend x b f F) (k : Trend x b g G) (ne : G b ≠ 0) :
    Trend x b (fun y => f y / g y) (fun y => F y / G y) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv ne)

theorem log [ElemTheory] (h : Trend x b f F) (ne : F b ≠ 0) :
    Trend x b (fun y => K.log (f y)) (fun y => Real.log (F y)) := by
  apply build (h.val.log ne) (h.diff.hasFDerivAt.log ne)
  intro d e m
  obtain ⟨_,a,u⟩ := h.test m
  refine ⟨_,a.log (h.val.ne_zero ne),?_⟩
  rw [div_eq_mul_inv, mul_comm]
  exact (h.val.inv ne).mul u

theorem sqrt [ElemTheory] (h : Trend x b f F) (pos : 0 < F b) :
    Trend x b (fun y => K.sqrt (f y)) (fun y => Real.sqrt (F y)) := by
  apply build h.val.sqrt (h.diff.hasFDerivAt.sqrt pos.ne')
  intro d e m
  obtain ⟨_,a,u⟩ := h.test m
  refine ⟨_,a.sqrt (h.val.pos pos),?_⟩
  rw [div_eq_mul_inv, mul_comm, one_div]
  exact (((Shadows.ofNat 2).mul h.val.sqrt).inv
    (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr pos).ne')).mul u

theorem half (h : Trend x b f F) :
    Trend x b (fun y => f y / 2) (fun y => F y / 2) :=
  h.div (const (.ofNat 2)) two_ne_zero

theorem sq (h : Trend x b f F) : Trend x b (fun y => f y ^ 2) (fun y => F y ^ 2) := by
  simp only [pow_two]; exact h.mul h

theorem sum {ι : Type*} {f : ι → Chart → K} {F : ι → PhaseSpace → ℝ}
    (s : Finset ι) (h : ∀ i, Trend x b (f i) (F i)) :
    Trend x b (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem congr (h : Trend x b f F) (e : f =ᶠ[nhdsZ x] g) : Trend x b g F := by
  refine ⟨?_,h.diff,fun m => ?_⟩
  · obtain ⟨_,g⟩ := e
    rw [← show _ = _ from g mem_disc_self]
    exact h.val
  obtain ⟨_,a,v⟩ := h.test m
  exact ⟨_,a.congr e,v⟩

end Trend

def Trio (x : Chart) (b : PhaseSpace) (y : Chart → Sky) (Y : PhaseSpace → V 3) : Prop :=
  ∀ i, Trend x b (fun z => y z i) (fun z => Y z i)

namespace Trio

theorem const {v : Sky} {V' : V 3} (h : Shadows v V') :
    Trio x b (fun _ => v) (fun _ => V') := fun i => .const (h.apply i)

theorem fst (h : Shadows x b) : Trio x b Prod.fst Prod.fst :=
  fun i => Trend.build (h.fst.apply i)
    (((ContinuousLinearMap.proj i : (V 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (V 3) (V 3))).hasFDerivAt)
    fun _ _ m => ⟨_, HasDifZ.id.fst.apply i, m.fst.apply i⟩

theorem snd (h : Shadows x b) : Trio x b Prod.snd Prod.snd :=
  fun i => Trend.build (h.snd.apply i)
    (((ContinuousLinearMap.proj i : (V 3) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (V 3) (V 3))).hasFDerivAt)
    fun _ _ m => ⟨_, HasDifZ.id.snd.apply i, m.snd.apply i⟩

variable {y z : Chart → Sky} {Y Z : PhaseSpace → V 3}
  (h : Trio x b y Y) (k : Trio x b z Z)
include h

theorem val : Shadows (y x) (Y b) := .pi fun i => (h i).val

theorem smul {f : Chart → K} {F : PhaseSpace → ℝ} (hf : Trend x b f F) :
    Trio x b (fun c => f c • y c) (fun c => F c • Y c) := fun i => hf.mul (h i)

include k

theorem add : Trio x b (fun c => y c + z c) (fun c => Y c + Z c) :=
  fun i => (h i).add (k i)

theorem sub : Trio x b (fun c => y c - z c) (fun c => Y c - Z c) :=
  fun i => (h i).sub (k i)

theorem dot : Trend x b (fun c => y c ⬝ᵥ z c) (fun c => Y c ⬝ᵥ Z c) :=
  Trend.sum Finset.univ (f := fun i c => y c i * z c i)
    (F := fun i c => Y c i * Z c i) fun i => (h i).mul (k i)

theorem cross :
    Trio x b (fun c => cross3 (y c) (z c)) (fun c => cross3 (Y c) (Z c)) := by
  intro i
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl
  all_goals
    simp only [cross3, arr3_0, arr3_1, arr3_2]
    exact ((h _).mul (k _)).sub ((h _).mul (k _))

end Trio

theorem shadow_rad {v : Sky} {V' : V 3} (h : Shadows v V') :
    Shadows (krad v) (rad V') := by
  rw [krad_def,rad]
  exact (Shadows.sum (s := Finset.univ) (f := fun i => v i * v i)
    (g := fun i => V' i * V' i) fun i _ => (h.apply i).mul (h.apply i)).sqrt

theorem shadow_single (i : Fin 3) : Shadows (Pi.single i 1 : Sky) (Pi.single i 1) := by
  apply Shadows.pi
  intro j
  by_cases e : j = i
  · rw [e,Pi.single_eq_same,Pi.single_eq_same]
    exact .one
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e]
    exact .zero

theorem shadow_up : Shadows up Route.ax := by
  have : up = Pi.single 2 1 := by
    funext i
    rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl <;> simp [up]
  rw [this]; exact shadow_single _

structure Landfall (x : Chart) (b : PhaseSpace) : Prop where
  shadow : Shadows x b
  unit : krad x.2 = 1

def direction (b : PhaseSpace) := (rad b.2)⁻¹ • b.2

namespace Landfall
variable (h : Landfall x b)
include h

theorem rad_eq : rad b.2 = 1 :=
  (shadow_rad h.shadow.snd).uniq (by rw [h.unit]; exact .one)

theorem dir_eq : direction b = b.2 := by rw [direction,h.rad_eq,inv_one,one_smul]

theorem level : Level x :=
  ⟨h.shadow.fst.limited.price,h.shadow.snd.limited.price,h.shadow.snd.low fun e =>
    one_ne_zero (by rw [← h.rad_eq,e,rad,zero_dotProduct,Real.sqrt_zero])⟩

theorem fst : Trio x b Prod.fst Prod.fst := .fst h.shadow

variable [ElemTheory]

theorem speed : Trend x b (fun y => krad y.2) (fun c => rad c.2) := by
  simp only [krad_def,rad]
  have v := Trio.snd h.shadow
  exact (v.dot v).sqrt (Real.sqrt_pos.mp (show 0 < rad b.2 from h.rad_eq.symm ▸ zero_lt_one))

theorem dir : Trio x b (fun y => (normal y).1) direction := by
  intro i
  apply ((Trio.snd h.shadow).smul (h.speed.inv (by rw [h.rad_eq]; exact one_ne_zero)) i).congr
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  rw [normal, KSph.val_toSph (h.level.move hy).snd.ne_zero]

theorem dir_shadow : Shadows (normal x).1 b.2 := by rw [← h.dir_eq]; exact h.dir.val

end Landfall

/-! ## Classical branch formula under shadows -/

namespace Trio

variable {t r s : K} {T R S : ℝ} {y n : Chart → Sky} {Y N : PhaseSpace → V 3}
  (hy : Trio x b y Y) (hn : Trio x b n N) (ht : Shadows t T) (hr : Shadows r R)

include hy hn

theorem u (ht : Shadows t T) :
    Trend x b (fun z => Orbit.u t (y z) (n z)) (fun z => Route.u T (Y z) (N z)) :=
  (Trend.const ht).sub (hy.dot hn)

theorem k (hr : Shadows r R) :
    Trio x b (fun z => Orbit.k r (y z) (n z)) (fun z => Route.k R (Y z) (N z)) :=
  ((const shadow_up).smul (.const hr)).sub (hy.cross hn)

include ht hr

theorem B : Trend x b (fun z => Orbit.B t r (y z) (n z)) (fun z => Route.B T R (Y z) (N z)) :=
  let v := hy.k hn hr
  ((hy.u hn ht).sq.add (v.dot v)).half

theorem D : Trio x b (fun z => Orbit.D t r (y z) (n z)) (fun z => Route.D T R (Y z) (N z)) :=
  let u := hy.u hn ht
  let v := hy.k hn hr
  ((hn.smul (u.sq.sub (v.dot v)).half).add (v.smul (v.dot hn))).sub ((v.cross hn).smul u)

theorem J [ElemTheory] (hs : Shadows s S) (pos : 0 < Route.B T R (Y b) (N b))
    (sign : Route.Sign S (Route.D T R (Y b) (N b) 2)) :
    Trend x b (fun z => Orbit.J t r s (y z) (n z)) (fun z => Route.J T R S (Y z) (N z)) := by
  have d := hy.D hn ht hr
  have c := ((hy.B hn ht hr).add ((Trend.const hs).mul (d 2))).half
  have ne := (div_pos (add_pos_of_pos_of_nonneg pos
    (sign.2.ge.trans' (abs_nonneg _))) zero_lt_two).ne'
  exact (c.log ne).half.sub (((d.dot hn).sub ((d 2).mul (hn 2))).div
    ((Trend.const (.ofNat 4)).mul c) (mul_ne_zero (by norm_num) ne))

end Trio

theorem Tilt.sign {f s z : K} {Z : ℝ} (h : Tilt r s (f*z)) (hr : 0 < r)
    (pf : 0 < f) (lf : Low 0 f) (v : Shadows z Z) :
    ∃ S, Shadows s S ∧ Route.Sign S Z := by
  obtain ⟨S,hS⟩ := Limited.of_abs_le (a:=s) Shadows.one.limited
    (by rw [abs_one]; exact h.bound)
  have i := h.error.div lf
  rw [abs_mul, abs_of_pos pf, mul_left_comm, ← mul_sub,
    mul_div_cancel_left₀ _ pf.ne', sub_zero] at i
  exact ⟨_,hS,hS.abs.le .one h.bound,
    sub_eq_zero.mp (((hS.mul v).sub v.abs).uniq (i.high hr).shadows)⟩

def Room (T R : ℝ) (Y N : V 3) :=
  0 < Route.B T R Y N ∧ 0 < Route.B T (-R) Y N

namespace Beacon
variable {α : K} {T R : ℝ} {y : Chart → Sky} {Y : PhaseSpace → V 3}
variable [ElemTheory] (h : Landfall x b)
  (hy : Trio x b y Y) (ht : Shadows (p.t α) T) (hr : Shadows (p.radius α) R)
  (room : Room T R (Y b) b.2)
include h hy ht hr room

theorem sightline (a : 0 < α) (d : Price 0 α) :
    p.Sightline α (y x) (normal x).1 := by
  rw [← h.dir_eq] at room
  exact ⟨a,d,hy.val.limited.price, (hy.B h.dir ht hr).val.low room.1.ne',
    (hy.B h.dir ht hr.neg).val.low room.2.ne'⟩

theorem sign {L s : K} (v : p.Valid ℓ) (pos : 0 < r)
    (k : Tilt r s (p.δ (p.base (p.ping α (apex (normal x)) (y x) L)))) :
    ∃ S, Route.Sign S (Route.D T R (Y b) b.2 2) ∧
      Trend x b
        (fun z => Orbit.J (p.t α) (p.radius α) s (y z) (normal z).1)
        (fun z => Route.J T R S (Y z) (direction z)) := by
  rw [← h.dir_eq] at room ⊢
  rw [v.ping_δ (Light.point _)] at k
  obtain ⟨S,hS,q⟩ := k.sign pos v.pos v.freq.low (hy.D h.dir ht hr 2).val
  exact ⟨S,q,hy.J h.dir ht hr hS room.1 q⟩

end Beacon

def toll (T R A S B : ℝ) (c : PhaseSpace) :=
  Route.J T R B 0 (direction c) - Route.J (A*T) (A*R) S c.1 (direction c)

def Active (T R A S B : ℝ) (c : PhaseSpace) :=
  Route.Sign S (Route.D (A*T) (A*R) c.1 c.2 2) ∧ Route.Sign B (Route.D T R 0 c.2 2)

namespace Run

variable [ArcTheory] [KGeom] [IntegrationTheory] [GenericTheory] [Jensen] [ElemTheory]
  [ShutterTheory] [OpticTheory] [PhaseTheory] [KIPTheory]

theorem shadow_score {α s a : K} {E : ℝ} {G : PhaseSpace → ℝ}
    (h : Run r 0 ℓ p U U) (hu : SoftZ (p.wave ℓ U))
    (g : p.Itinerary r ℓ U α x s a)
    (hm : Shadows (p.credit U) E)
    (k : Trend x b (p.fee α s a) G) :
    Trend x b (fun z => (p.read ℓ U α z).re - p.credit U * K.log α) (fun z => E * G z) := by
  apply Trend.build _ ((hasFDerivAt_const E b).mul k.diff.hasFDerivAt)
  · intro d e m
    have hx : HolAt (p.read ℓ U α) x := hol_net hu hu g.level α
    refine ⟨_,((hx.hasDifZ d).linear KC.reₗ).sub (.const _),?_⟩
    obtain ⟨v,a',w⟩ := k.test m
    have z := (h.slope hu g m.limited.price a').high h.pitch.r_pos
    have q := z.shadows.add (hm.mul w)
    rw [sub_add_cancel,zero_add] at q
    rw [sub_zero,smul_zero,add_zero]
    exact q
  · have q := ((h.value hu g).high h.pitch.r_pos).shadows.add (hm.mul k.val)
    rwa [sub_add_cancel,zero_add] at q

/-- One diagonal term, as needed in the blue-shift test. -/
theorem track [RotateTheory] [LinChangeTheory] {α : K} {A T R E : ℝ}
    (h : Run r 0 ℓ p U U) (hu : SoftZ (p.wave ℓ U)) (m : Landfall x b)
    (ha : 0 < α) (hs : Shadows α A) (ht : Shadows p.τ T) (hr : Shadows p.β R)
    (hm : Shadows (p.credit U) E)
    (f : Room (A*T) (A*R) b.1 b.2) (g : Room T R 0 b.2) :
    Alarm α x ∧ ∃ S B, Active T R A S B b ∧
      Trend x b (fun z => (p.read ℓ U α z).re - p.credit U * K.log α)
        (fun z => E * toll T R A S B z) := by
  have u : Shadows (p.t α) (A*T) := hs.mul ht
  have v : Shadows (p.radius α) (A*R) := hs.mul hr
  have u' : Shadows (p.t 1) T := by rw [Beacon.t, one_mul]; exact ht
  have v' : Shadows (p.radius 1) R := by rw [Beacon.radius, one_mul]; exact hr
  obtain ⟨s,a,i⟩ := h.itinerary m.level (Beacon.sightline m m.fst u v f ha hs.limited.price)
    (Beacon.sightline m (.const .zero) u' v' g zero_lt_one .one)
  obtain ⟨S,hS,d⟩ := Beacon.sign m m.fst u v f h.valid h.pitch.r_pos i.start.toTilt
  obtain ⟨B,hB,e⟩ := Beacon.sign m (.const .zero) u' v' g h.valid h.pitch.r_pos i.stop.toTilt
  exact ⟨i.alarm h.valid,S,B,⟨hS,hB⟩,h.shadow_score hu i hm (e.sub d)⟩

end Run

theorem Run.shadow_interference [ShutterTheory] [OpticTheory] [KGeom] [ArcTheory]
    {q : Beacon} {V : Screen} {α : K}
    (h : Run r 0 ℓ p U U) (k : Run r 0 ℓ q V V)
    (hu : SoftZ (p.wave ℓ U)) (hv : SoftZ (q.wave ℓ V)) (gap : p.gap q)
    (g : Alarm α x) {w : KC} (pw : Price 0 w) (b : PhaseSpace) :
    Trend x b (fun z => (w * net (p.wave ℓ U) (q.wave ℓ V) α z).re) (fun _ => 0) := by
  obtain ⟨i,j⟩ := h.cross_net k hu hv gap g
  have z {y} (m : High 0 y) : Shadows (w*y).re 0 := by
    obtain ⟨_,hs,n⟩ := m
    exact ((pml pw n).re.high hs).shadows
  refine Trend.build (z i) (hasFDerivAt_const ..) fun d e m => ?_
  refine ⟨_, (((HasDifZ.const w).mul ((hol_net hu hv g.toLevel α).hasDifZ d)).linear KC.reₗ), ?_⟩
  rw [zero_mul,zero_add]
  exact z (j d m.limited.price)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
