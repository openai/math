module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian.Hooks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Picture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.AFEdgeCLog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Edge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Ruling-difference Hessian

Reflecting proof, ADS hcell: cost of a longitudinal modulation after
transverse relaxation. We calculate directly by differentiating the
equilibrium and scalar rates. The formula exhibits symmetry; this will
later allow testing on individual Fourier modes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

section
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

def avg (f : Wire) : K := integralZ circleZ f

def nc (f : Wire) (φ : K) := f φ - avg f

def dot (f g : Wire) := ∫ᶻ φ, f φ*g φ ∂circleZ

theorem dot_comm (f g : Wire) : dot f g = dot g f :=
  integralZ_congr fun _ _ => mul_comm ..

theorem nc_avg (f : Wire) : avg (nc f) = 0 := by
  unfold nc avg; rw [integralZ_sub, circleZ_const, sub_self]

theorem dot_nc {f g : Wire} (k : avg f = 0) : dot f (nc g) = dot f g := by
  unfold avg at k
  simp [dot, nc, mul_sub, integralZ_sub, integralZ_mul_const, k]

theorem hit_aff (f g : Wire) (c a φ) :
    hitLog a (fun x => f x + c * g x) φ = hitLog a f φ + c * hitLog a g φ := by
  rw [hitLog, hitLog, hitLog, clog, clog, clog, ← integralZ_const_mul, ← integralZ_add]
  exact integralZ_congr fun _ _ => by simp only [smul_eq_mul]; karith

theorem thru_aff (f g : Wire) (c φ) :
    thruDelay (fun x => f x+c*g x) φ = thruDelay f φ + c*thruDelay g φ := by
  have h : hit (fun x => f x+c*g x) φ = hit f φ + c*hit g φ := by
    rw [hit, hit, hit, ← integralZ_const_mul, ← integralZ_add]
    exact integralZ_congr fun _ _ => by simp only [smul_eq_mul]; karith
  simp only [thruDelay, h, hit_aff, smul_eq_mul]; karith

section

private def curve (v : K) := v - K.sin v

private theorem curve_neg (v) : curve (-v) = -curve v := by
  unfold curve; rw [K.sin_neg]; karith

private theorem curve_tau (v) {k} (i : IntK k) :
    curve (v+2*K.pi*k) = curve v+2*K.pi*k := by
  unfold curve; rw [PeriodicAngle.sin v i]; karith

private def coal (v) := clogWeight v * heat (curve v)

private theorem coal_neg (v) : coal (-v) = coal v := by
  rw [coal, coal, curve_neg, heat_neg]
  simp only [clogWeight, K.cos_neg, K.sin_neg]
  rw [show (-v - -K.sin v) /2 = -((v-K.sin v)/2) by karith, K.sin_neg, mul_neg, abs_neg]

private theorem coal_per : PeriodicAngle coal := by
  intro v k i
  have e x : (2*K.sin (x/2))^2 = 2*heat x := by
    have t := K.cos_add (x/2) (x/2)
    rw [add_halves] at t
    unfold heat; karith [t, K.sin_sq_add_cos_sq (x/2)]
  have pe : PeriodicAngle heat := (PeriodicAngle.const _).sub PeriodicAngle.cos
  have a : |2*K.sin (curve (v+2*K.pi*k)/2)| = |2*K.sin (curve v /2)| :=
    by rw [← K.sqrt_sq_eq_abs, ← K.sqrt_sq_eq_abs (2*K.sin (curve v/2)), e, e, curve_tau v i, pe _ i]
  rw [coal, coal, curve_tau v i, pe _ i, clogWeight, clogWeight, PeriodicAngle.cos v i]
  unfold curve at a
  rw [a]

private theorem dot_hit (f g : Wire) :
    dot f (hitLog 0 g) =
    ∫ᶻ φ, ∫ᶻ v, coal v*f φ*g (φ-curve v) ∂circleZ ∂circleZ := by
  rw [dot]
  refine integralZ_congr fun φ _ => ?_
  rw [hitLog, clog, ← integralZ_const_mul]
  refine integralZ_congr fun v _ => ?_
  simp only [coal, clogWeight, curve, heat, zero_add, smul_eq_mul]
  karith

variable [CLogTheory] [GenericTheory] [IntegrationTheory]

private theorem hit_comm {f g : Wire} (h : Pitch f) (k : Pitch g) :
    dot f (hitLog 0 g) = dot g (hitLog 0 f) := by
  have c : Lifts curve := LiftsOn.id.sub LiftsOn.id.sin
  have z : Lifts coal := lifts_clogWeight.mul (c.post heat_lifts)
  calc
    _ = ∫ᶻ φ, ∫ᶻ v, coal v*f φ*g (φ+curve v) ∂circleZ ∂circleZ := by
      rw [dot_hit]
      refine integralZ_congr fun φ _ => ?_
      have per : PeriodicAngle (fun v => g (φ+curve v)) := by
        intro x i a
        dsimp; rw [curve_tau x a, ← add_assoc, k.periodic _ a]
      rw [← circleZ_neg ((coal_per.mul (.const (f φ))).mul per)
        ((z.mul (.const _)).mul (((LiftsOn.const φ).add c).post k.lifts))]
      exact integralZ_congr fun _ _ => by rw [coal_neg, curve_neg, sub_eq_add_neg]
    _ = _ := by
      rw [dot_hit]
      rw [integralZ_swap_finite (((LiftsOn.id.snd.post z).mul (LiftsOn.id.fst.post h.lifts)).mul
          ((LiftsOn.id.fst.add (LiftsOn.id.snd.post c)).post k.lifts))]
      conv_rhs => rw [integralZ_swap_finite (((LiftsOn.id.snd.post z).mul (LiftsOn.id.fst.post k.lifts)).mul
          ((LiftsOn.id.fst.sub (LiftsOn.id.snd.post c)).post h.lifts))]
      refine integralZ_congr fun v _ => ?_
      rw [← circleZ_translate (-curve v)
        (((PeriodicAngle.const (coal v)).mul h.periodic).mul (k.periodic.translate _))
        (((LiftsOn.const _).mul h.lifts).mul ((LiftsOn.id.add (.const _)).post k.lifts))]
      exact integralZ_congr fun _ _ => by rw [← sub_eq_add_neg, sub_add_cancel, mul_right_comm]

end

variable [Selection] [Limit] [Hart.Theory]

/-- Variations of finite rates. -/
def finiteV (p : Reel) χ i φ := difZ (fun t => p.finite (tune χ t) i φ) 0 1
def widthV (p : Reel) χ i φ := difZ (fun t => p.d (tune χ t) i φ) 0 1

def pin (p : Reel) χ (a : Node) :=
  finiteV p χ a.i a.φ /2 + widthV p χ a.i a.φ/4 + p.d 0 a.i a.φ * A χ a /8

def raw (p : Reel) χ φ :=
  ∑ i ∈ active false, mass p i * (i.σ * pin p χ ⟨i, φ⟩)

/-- Reduced longitudinal interaction Hessian (finite part), acting
between mean-free directions. -/
def chime (p : Reel) χ := nc (raw p χ)

variable {p : Reel} {χ η : Wire} {a : Node}

theorem chime_zero : avg (chime p χ) = 0 := nc_avg _

theorem chime_dot (k : Pitch η) :
    dot η (chime p χ) = rink p (fun a => A η a * pin p χ a) := by
  rw [chime, dot_nc k.zero, dot]
  simp only [raw, mul_sum, integralZ_sum, rink]
  refine sum_congr rfl fun i I => ?_
  rw [← integralZ_const_mul]
  exact integralZ_congr fun _ _ => by simp only [A]; karith

section
omit [Limit] [Hart.Theory]

theorem mass_all : ∑ i ∈ active false, mass p i = 2 := by
  simpa [mass, show (2:K) = 1+1 by norm_num] using frac_sum p (fun _ => 1)

theorem mass_diff : ∑ i ∈ active false, i.σ*mass p i = 0 :=
  (frac_sum p id).trans (add_neg_cancel _)

theorem mass_opp (i) : ∑ j ∈ acrossFrom i, mass p j = 1 := by
  have e : acrossFrom i = (active false).filter (·.side == !i.side) := by
    ext j
    simp only [acrossFrom, mem_filter, beq_iff_eq]
    cases j.side <;> cases i.side <;> simp
  rw [e]
  exact Selection.kit.total _ _

theorem diff_opp (i) : ∑ j ∈ acrossFrom i, j.σ*mass p j = -i.σ := by
  calc
    _ = ∑ j ∈ acrossFrom i, -i.σ * mass p j := sum_congr rfl fun j k => by
      have e : (Node.mk i 0).sees ⟨j, 0⟩ := k
      rw [show j.σ = -i.σ from e.sign]
    _ = _ := by rw [← mul_sum, mass_opp, mul_one]

def classic (p : Reel) x (a : Node) :=
  (∑ j ∈ acrossFrom a.i, hitLog 0 (p.strip x j) a.φ) - 1 -
  ∑ j ∈ active false, thruDelay (p.strip x j) a.φ

abbrev Level (p : Reel) := p.j = 0

end

namespace Level

variable (n : Level p)
include n

section
omit [Limit] [Hart.Theory]

theorem piece (i) : p.piece i = mass p i /2 := by rw [Reel.piece, part, mass, n]; karith

theorem strip (χ t i) : p.strip (tune χ t) i =
    fun x => p.strip 0 i x + ((i.σ * mass p i) * (t/2))*χ x := by
  funext x
  simp only [Reel.strip, tune_m, n.piece, A, Pi.zero_apply, Prod.fst_zero]
  karith

theorem classic_hit (χ t a) :
    classic p (tune χ t) a = classic p 0 a + t * ((-1/2) * a.i.σ * hitLog 0 χ a.φ) := by
  simp only [classic, n.strip, hit_aff, thru_aff, sum_add_distrib, ← sum_mul, diff_opp, mass_diff]
  karith

end

theorem core_hit (χ d a t) :
    p.core (tune χ t) a.i a.φ (p.U (tune χ t)) (p.U (tune χ t)) d =
      (1/2) * meter p χ d a (noteU p χ a t) t := by
  rw [core, meter, pull, mul_sum]
  refine sum_congr rfl fun j J => ?_
  rw [← integralZ_const_mul, ← integralZ_const_mul]
  refine integralZ_congr fun x _ => ?_
  simp only [Reel.strip, n.piece, tune_m, A, Tx, Node.opp, θ, sub_sub_cancel, heat, noteU, atN]
  karith

theorem finite_hit (χ a t) :
    p.finite (tune χ t) a.i a.φ =
      classic p 0 a + t * ((-1/2) * a.i.σ * hitLog 0 χ a.φ) -
        (1/2) * meter p χ [] a (noteU p χ a t) t := by
  rw [Reel.finite, n.core_hit χ [] a, ← n.classic_hit]; rfl

theorem d_hit (χ a t) :
    p.d (tune χ t) a.i a.φ = (1/4)*meter p χ [.s] a (noteU p χ a t) t := by
  rw [Reel.d, n.core_hit χ _ a]; karith

end Level

def throw (p : Reel) (a b : Node) :=
  (-1/4)*(L p [] a b - 1/4) + (1/64)*L p [.s, .s] a b

def rebound (p : Reel) (a b : Node) :=
  (3/32)*L p [.s] a b - (1/64)*L p [.s, .s] a b

/-- Direct action (without state relaxation). -/
def relay (p : Reel) χ (a b : Node) :=
  A χ b*throw p a b + A χ a*rebound p a b

def forward (p : Reel) χ (a b : Node) :=
  (-1/2)*D p [] a b (atN (chord p χ) a) - (1/8)*D p [.s] a b (atN (chord p χ) a)

def localFee (p : Reel) χ (a b : Node) :=
  relay p χ a b + (1/8) * D p [.s] a b (atN (chord p χ) a)

variable [Loom] [Stages] [GenericTheory] [IntegrationTheory] [QuadTheory] [KIPTheory]

namespace Stock

variable (h : Stock p)
include h

omit [IntegrationTheory] [KIPTheory] in
theorem throw_rev {a b} (e : a.sees b) : throw p a b = throw p b a := by
  rw [throw, throw, h.L_rev e [], h.L_ss e]; rfl

omit [IntegrationTheory] in
theorem throw_rotor : Rotor (throw p) :=
  ((Rotor.const _).mul ((h.L_rotor []).sub (.const _))).add
    ((Rotor.const _).mul (h.L_rotor [.s, .s]))

omit [IntegrationTheory] in
theorem rebound_rotor : Rotor (rebound p) :=
  ((Rotor.const _).mul (h.L_rotor [.s])).sub ((Rotor.const _).mul (h.L_rotor [.s, .s]))

theorem relay_symmetric (k : Pitch χ) (l : Pitch η) :
    toss p (fun a b => A η a*relay p χ a b) =
    toss p (fun a b => A χ a*relay p η a b) := by
  simp only [relay, mul_add, toss_add]
  congr 1
  · rw [← Rotor.flip (l.rotor.mul (k.rotor.swap.mul h.throw_rotor))]
    exact toss_congr fun _ _ e => by rw [h.throw_rev e.sees, mul_left_comm]
  · exact toss_congr fun _ _ _ => mul_left_comm ..

end Stock

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

namespace Stock

variable (h : Stock p) (n : Level p) (k : Pitch χ)
include h k

omit [ElemTheory] in
theorem forward_rotor : Rotor (forward p χ) :=
  ((Rotor.const _).mul (h.D_rotor (h.tug k).wave [])).sub
    ((Rotor.const _).mul (h.D_rotor (h.tug k).wave [.s]))

include n

theorem pull_pin (i : a.OK) :
    pin p χ a =
      (-1/4)*a.i.σ*hitLog 0 χ a.φ +
      pull p a (fun b =>
        (-1/4)*hitFee p χ [] a b +
        (1/16)*hitFee p χ [.s] a b +
        (A χ a/32)*L p [.s] a b) := by
  have d0 := n.d_hit χ a 0
  rw [tune0, noteU0, meter0] at d0
  simp only [pin, d0, finiteV, widthV, n.finite_hit χ a, n.d_hit χ a, pull_add, pull_mul]
  rw [(((HasDifZ.const (classic p 0 a)).add
      (HasDifZ.id.mul (.const ((-1/2)*a.i.σ*hitLog 0 χ a.φ)))).sub
      ((HasDifZ.const (1/2:K)).mul (h.self_d k i []))).difZ,
    ((HasDifZ.const (1/4:K)).mul (h.self_d k i [.s])).difZ]
  unfold L
  karith

theorem local_pin (i : a.OK) :
    pin p χ a =
      (-1/4)*a.i.σ*hitLog 0 χ a.φ +
      pull p a (fun b => localFee p χ a b + forward p χ b a) := by
  rw [h.pull_pin n k i]
  congr 1
  have t := h.tug k
  rw [← add_zero (pull p a (fun b => localFee p χ a b + forward p χ b a)),
    ← mul_zero (-1/2:K), ← h.pull_zero (t.soft a i) (t.tangent a i),
    ← pull_mul, ← pull_add]
  refine pull_congr fun b j => ?_
  simp only [hitFee, List.map, TrapD.swap, h.L_ts, h.L_t, h.D_t (t.tangent b j.ok),
    localFee, forward, relay, throw, rebound]
  karith

variable (l : Pitch η)
include l

theorem local_dot :
    dot η (chime p χ) =
    (-1/2)*dot η (hitLog 0 χ) +
    toss p (fun a b => A η a * localFee p χ a b) +
    toss p (fun a b => A η b * forward p χ a b) := by
  have e : rink p (fun a => A η a * ((-1/4)*a.i.σ*hitLog 0 χ a.φ)) =
      (-1/2)*dot η (hitLog 0 χ) := by
    calc
      _ = ∑ i ∈ active false, mass p i * ((-1/4)*dot η (hitLog 0 χ)) := by
        rw [dot, ← integralZ_const_mul, rink]
        refine sum_congr rfl fun i _ => congrArg (_ * ·) (integralZ_congr fun _ _ => ?_)
        simp only [A]
        unfold Species.σ; split <;> karith
      _ = _ := by rw [← sum_mul, mass_all]; karith
  rw [chime_dot l, ← e, ← Rotor.flip (l.rotor.swap.mul (h.forward_rotor k)),
    toss, toss, ← rink_add, ← rink_add]
  refine rink_congr fun a i => ?_
  rw [h.local_pin n k i, pull_add, pull_mul, pull_mul]
  karith

/-- The Hessian of the transversely reduced interaction along the
ruling-difference direction, in the finite part. The last term is
the Schur complement correction. -/
theorem strike :
    dot η (chime p χ) =
    (-1/2)*dot η (hitLog 0 χ) +
    toss p (fun a b => A η a * relay p χ a b) +
    (1/2) * costForm p (chord p η) (chord p χ) := by
  rw [h.local_dot n k l, ← h.resonance l (h.tug k), echo,
    add_assoc, add_assoc ((-1/2)*_) (toss _ (fun a b => A η a * relay p χ a b)),
    ← toss_mul, ← toss_add, ← toss_add]
  exact congrArg (_ + ·) (toss_congr fun a b _ => by rw [localFee, forward, knock]; karith)

theorem symmetric [CLogTheory] : dot η (chime p χ) = dot χ (chime p η) := by
  rw [h.strike n k l, h.strike n l k, hit_comm l k, h.relay_symmetric k l,
    h.cost_symm (h.tug l) (h.tug k)]

end Stock

end

/-! ### Shifts and families -/

section
open ZoomCalc Ultra Hart Reel Pack Finset

variable [Request] [Design] [Block]
  {χ : Wire}

theorem Pitch.shift [IntegrationTheory] (k : Pitch χ) (t) : Pitch (slide χ t) := by
  refine ⟨⟨((LiftsOn.id.add (.const t)).post k.lifts), k.periodic.translate _, ?_, ?_⟩,
    (circleZ_translate t k.periodic k.lifts).trans k.zero,
    fun _ => k.bounded _⟩
  · intro ψ; rw [slide, add_right_comm, k.half]; rfl
  · obtain ⟨L, h⟩ := k.lip
    exact ⟨L, fun x y => by simpa [slide] using h (x+t) (y+t)⟩

theorem tune_slide (χ t u) : tune (slide χ t) u = Modulation.shift (tune χ u) t := rfl

structure Strain {X R : Type} [Reps X R] (S : Set X) (F : X → Wire) : Prop where
  pitch : ∀ x ∈ S, Pitch (F x)
  joint : LiftsOn (Function.uncurry F) (S ×ˢ Set.univ)

variable {X R : Type} [Reps X R] {S : Set X} {F : X → Wire}

theorem Pitch.strain (k : Pitch χ) : Strain S (fun _ => χ) :=
  ⟨fun _ _ => k, LiftsOn.id.snd.post k.lifts⟩

theorem Strain.tune_joint (k : Strain S F) (i) :
    LiftsOn (fun x : (X × K) × K => tune (F x.1.1) x.1.2 i x.2)
      ((S ×ˢ delta) ×ˢ Set.univ) := by
  have l : LiftsOn (fun x : (X × K) × K => i.σ * F x.1.1 x.2) ((S ×ˢ delta) ×ˢ Set.univ) :=
    (LiftsOn.const _).mul (k.joint.comp (LiftsOn.id.fst.fst.pair LiftsOn.id.snd)
      (fun _ a => ⟨a.1.1, trivial⟩))
  exact LiftsOn.id.fst.snd.smul (l.pair (l.div (.const 2) (by intros; norm_num)))

private theorem joint_flip {g : X → K → K → K}
    (l : LiftsOn (fun x : (X × K) × K => g x.1.1 x.1.2 x.2)
      ((S ×ˢ delta) ×ˢ Set.univ)) :
    LiftsOn (Function.uncurry (fun (x : X × K) t => g x.1 t x.2))
      ((S ×ˢ Set.univ) ×ˢ delta) := by
  exact l.comp
    (show LiftsOn (fun x : (X × K) × K => ((x.1.1, x.2), x.1.2)) _ from
       ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).pair LiftsOn.id.fst.snd))
    (fun _ a => ⟨⟨a.1.1, a.2⟩, trivial⟩)

variable [Selection] [Limit] [Hart.Theory] [Loom] [Stages] [GenericTheory]
  {p : Reel}

namespace Stock
variable (h : Stock p)
include h

theorem finite_flat (i φ) : p.finite 0 i φ = p.finite 0 i 0 := by
  have := ((Stages.rates h valid0).finite_shift φ i 0).symm
  rw [zero_add] at this; exact this

theorem d_flat (i φ) : p.d 0 i φ = p.d 0 i 0 := by
  have := ((Stages.rates h valid0).d_shift φ i 0).symm
  rw [zero_add] at this; exact this

variable [ArcTheory]

theorem finiteV_shift (k : Pitch χ) (t i φ) :
    finiteV p (slide χ t) i φ = finiteV p χ i (φ+t) :=
  difZ_congr (near_delta.mono fun _ a => (Stages.rates h (k.valid a)).finite_shift t i φ) _

theorem widthV_shift (k : Pitch χ) (t i φ) :
    widthV p (slide χ t) i φ = widthV p χ i (φ+t) :=
  difZ_congr (near_delta.mono fun _ a => (Stages.rates h (k.valid a)).d_shift t i φ) _

theorem raw_shift (k : Pitch χ) (t) :
    raw p (slide χ t) = slide (raw p χ) t := by
  funext x
  simp only [raw, slide, pin, h.d_flat, h.finiteV_shift k, h.widthV_shift k, A]

theorem raw_per (k : Pitch χ) : PeriodicAngle (raw p χ) := by
  intro x n a
  have t := congrFun (h.raw_shift k (2*K.pi*n)) x
  rw [show slide χ (2*K.pi*n) = χ from funext fun x => k.periodic x a] at t
  exact t.symm

theorem chime_per (k : Pitch χ) : PeriodicAngle (chime p χ) :=
  (h.raw_per k).sub (.const _)

theorem chime_half (k : Pitch χ) (x) :
    chime p χ (x+K.pi) = chime p χ x := by
  have t := congrFun (h.raw_shift k K.pi) x
  rw [show slide χ K.pi = χ from funext k.half, slide] at t
  rw [chime, nc, ← t]
  rfl

theorem joint' (k : Strain S F) :
    RatesJoint (fun _ => p) (fun x => tune (F x.1) x.2) (S ×ˢ delta) :=
  Stages.rates_joint (.const _) k.tune_joint (fun _ _ => h)
    (fun _ a => (k.pitch _ a.1).valid a.2)

variable [TransferTheory] [FilterTheory]

theorem finiteV_joint (k : Strain S F) (i) :
    LiftsOn (fun x : X × K => finiteV p (F x.1) i x.2) (S ×ˢ Set.univ) := by
  unfold finiteV
  refine lift_der ?_ ?_
  · exact joint_flip (g := fun x t => p.finite (tune (F x) t) i) ((h.joint' k).finite i)
  · exact fun x a => ((h.fog (k.pitch x.1 a.1) 0).finite i x.2).arc

theorem widthV_joint (k : Strain S F) (i) :
    LiftsOn (fun x : X × K => widthV p (F x.1) i x.2) (S ×ˢ Set.univ) := by
  unfold widthV
  refine lift_der ?_ ?_
  · exact joint_flip (g := fun x t => p.d (tune (F x) t) i) ((h.joint' k).d i)
  · exact fun x a => ((h.fog (k.pitch x.1 a.1) 0).d i x.2).arc

theorem raw_joint (k : Strain S F) :
    LiftsOn (fun x : X × K => raw p (F x.1) x.2) (S ×ˢ Set.univ) := by
  simp only [raw, pin, A, h.d_flat]
  refine LiftsOn.sum (fun i _ => (LiftsOn.const _).mul ((LiftsOn.const _).mul ?_))
  exact (((h.finiteV_joint k i).div (.const 2) (by intros; norm_num)).add
    ((h.widthV_joint k i).div (.const 4) (by intros; norm_num))).add
      (((LiftsOn.const _).mul ((LiftsOn.const _).mul k.joint)).div
        (.const 8) (by intros; norm_num))

theorem raw_lifts (k : Pitch χ) : Lifts (raw p χ) := by
  have m (g : Wire) (l : LiftsOn (fun x : K × K => g x.2) (Set.univ ×ˢ Set.univ)) :
      Lifts g :=
    l.comp ((LiftsOn.const 0).pair LiftsOn.id) (fun _ _ => ⟨trivial, trivial⟩)
  exact m (raw p χ) (h.raw_joint (S := (Set.univ : Set K)) (F := fun _ => χ) k.strain)

theorem chime_lifts (k : Pitch χ) : Lifts (chime p χ) :=
  (h.raw_lifts k).sub (.const _)

variable [IntegrationTheory]

theorem chime_joint (k : Strain S F) :
    LiftsOn (fun x : X × K => chime p (F x.1) x.2) (S ×ˢ Set.univ) := by
  have m : LiftsOn (fun x => avg (raw p (F x))) S :=
    LiftsOn.integralZ_finite ((h.raw_joint k).mono
      (Set.prod_mono Set.Subset.rfl (Set.subset_univ _)))
  exact (h.raw_joint k).sub (m.comp LiftsOn.id.fst (fun _ a => a.1))

theorem chime_shift (k : Pitch χ) (t) :
    chime p (slide χ t) = slide (chime p χ) t := by
  funext φ
  rw [chime, h.raw_shift k, nc]
  have e : avg (slide (raw p χ) t) = _ :=
    circleZ_translate t (h.raw_per k) (h.raw_lifts k)
  rw [e]; rfl

end Stock
end

/-!
## Diagonalization

Reflecting proof, ADS hcell. Shift covariance and symmetry imply the
ruling Hessian acts by a real Fourier multiplier on π-periodic
mean-free functions.
-/

open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]
  {χ η : Wire} {r : K}

private theorem ofK_avg (f : Wire) :
    KC.ofK (integralZ circleZ f) = ∫ᶻ x, (f x : KC) ∂circleZ :=
  map_integralZ _ f (Algebra.linearMap K KC)

theorem hat_zero : hat χ 0 = (avg χ : KC) := by
  rw [hat, modeZ_at_zero, avg, ofK_avg]

theorem hat_corr [GenericTheory] [IntegrationTheory]
    (l : Lifts χ) (m : Lifts η) (p : PeriodicAngle η) (i : IntK r) :
    hat (fun t => dot χ (slide η t)) r = conj (hat χ r) * hat η r := by
  simp only [hat, dot, slide, modeZ, smul_eq_mul]
  conv_lhs => simp only [ofK_avg, KC.ofK_mul, ← integralZ_const_mul_c]
  rw [integralZ_swap_finite
    ((((LiftsOn.const _).mul LiftsOn.id.fst).neg.phase).mul
      ((LiftsOn.id.snd.post l).ofK.mul ((LiftsOn.id.snd.add LiftsOn.id.fst).post m).ofK)),
    conj_integralZ, ← integralZ_mul_const_c]
  refine integralZ_congr fun x _ => ?_
  have e := modeZ_translate (p.post _) m.ofK x i
  simp only [modeZ, smul_eq_mul] at e
  rw [map_mul, KC.conj_phase, neg_neg, KC.conj_ofK, mul_comm (KC.phase (r*x)),
      mul_assoc, ← e, ← integralZ_const_mul_c]
  exact integralZ_congr fun t _ => by rw [add_comm, mul_left_comm]

def bar (r x : K) := K.cos (r*x)

theorem re_hat : (hat χ r).re = dot (bar r) χ := by
  simp [hat, modeZ, re_integralZ, dot, bar, KC.phase_re, K.cos_neg]

structure Bar (r : K) : Prop where
  int : IntK r
  half : KC.phase (r*K.pi) = 1
  ne : r ≠ 0

theorem bar_phase (r x : K) :
    (2:KC) * (bar r x : KC) = KC.phase (r*x) + KC.phase (-r*x) := by
  rw [neg_mul, ← KC.conj_phase]
  ext <;> simp [bar, KC.phase_re]; karith

theorem bar_lifts : Lifts (bar r) := ((LiftsOn.const r).mul .id).cos

theorem abs_bar (x : K) : |bar r x| ≤ 1 := K.abs_cos_le_one _

namespace Bar
open scoped ZoomCalc.KGrow
variable (j : Bar r)
include j

theorem two : 2 ≤ |r| := by
  by_contra! l
  have v : r = 1 ∨ r = -1 := by
    rw [abs_lt] at l
    have two : IntK 2 := by rw [show (2:K) = 1+1 by norm_num]; exact IntK.one.add .one
    rcases lt_or_gt_of_ne j.ne with h|h
    · right; karith [j.int.add_one_le .zero h, two.neg.add_one_le j.int l.1]
    · left; karith [IntK.zero.add_one_le j.int h, j.int.add_one_le two l.2]
  have := j.half
  rcases v with rfl|rfl <;> norm_num [← KC.conj_phase, KC.phase_pi] at this

theorem periodic : PeriodicAngle (bar r) := by
  intro x n i
  simp only [bar, mul_add, show r*(2*K.pi*n) = 2*K.pi*(r*n) by karith]
  exact PeriodicAngle.cos _ (j.int.mul i)

theorem cos_half (x) : bar r (x+K.pi) = bar r x := by
  rw [bar, bar, mul_add, ← KC.phase_re, KC.phase_add, j.half, mul_one, KC.phase_re]

variable [IntegrationTheory]

theorem hats {k} (i : IntK k) :
    (2:KC) * hat (bar r) k =
      (if k = r then 1 else 0) + (if k = -r then 1 else 0) := by
  rw [hat, ← modeZ_phase j.int i, ← modeZ_phase j.int.neg i]
  simp only [modeZ, smul_eq_mul, ← integralZ_add, ← integralZ_const_mul_c]
  exact integralZ_congr fun _ _ => by rw [mul_left_comm, bar_phase, mul_add]

theorem avg_zero : avg (bar r) = 0 := by
  have z := j.hats IntK.zero
  simpa [hat_zero, j.ne.symm, j.ne] using z

theorem hat_two : (2:KC)*hat (bar r) r = 1 := by
  rw [j.hats j.int, ite_eq_left rfl, ite_eq_right (show r ≠ -r from fun e => j.ne (neg_eq_self.mp e.symm)), add_zero]

theorem sq : dot (bar r) (bar r) = 1/2 := by
  have := congrArg KC.re j.hat_two
  simp [re_hat] at this
  karith [this]

theorem pitch : Pitch (bar r) := by
  refine ⟨⟨bar_lifts, j.periodic, j.cos_half, ?_⟩, j.avg_zero, fun x => ?_⟩
  · exact ⟨|r|, fun _ _ => by rw [← abs_mul, mul_sub]; exact K.abs_cos_sub_cos_le ..⟩
  · have := abs_bar (r := r) x
    kgrow [this]

end Bar

variable [IntegrationTheory]

theorem hat_off (l : Lifts χ) (p : PeriodicAngle χ)
    (a : avg χ = 0) (h : ∀ x, χ (x+K.pi) = χ x)
    (i : IntK r) (j : ¬Bar r) :
    hat χ r = 0 := by
  by_cases e : r = 0
  · rw [e, hat_zero, a, KC.ofK_zero]
  have z := modeZ_translate (p.post _) l.ofK K.pi i
  simp only [h] at z
  by_contra n
  exact j ⟨i, mul_right_cancel₀ n (z.symm.trans (one_mul _).symm), e⟩

/-- Eigenvalue of the classical circular hit-log kernel. -/
def tooth (r : K) := 1/(2*|r| *(r^2-1))

omit [IntegrationTheory] in
theorem Bar.hit [CLogTheory] (j : Bar r) (ψ) :
    hitLog 0 (bar r) ψ = tooth r * bar r ψ := by
  have e := congrArg KC.re (hitLog_mode j.int 0 ψ)
  rw [coefHitLog_zero j.two, ← tooth] at e
  simpa [hitLog, clog, re_integralZ, bar, KC.phase_re] using e

theorem Bar.dot_hit [CLogTheory] (j : Bar r) :
    dot (bar r) (hitLog 0 (bar r)) = tooth r / 2 := by
  rw [div_eq_mul_one_div, ← j.sq, dot, dot, ← integralZ_const_mul]
  exact integralZ_congr fun _ _ => by rw [j.hit, mul_left_comm]

variable [Selection] [Limit] [Hart.Theory]

/-- Multiplier of the reduced interaction (on active frequencies). -/
def notch (p : Reel) r := 2 * dot (bar r) (chime p (bar r))

variable [Loom] [Stages] [GenericTheory] [QuadTheory] [KIPTheory]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [CLogTheory]

namespace Stock
variable {p : Reel} (h : Stock p) (n : Level p)
include h n

theorem reciprocal (k : Pitch χ) (l : Pitch η) (i : IntK r) :
    conj (hat η r) * hat (chime p χ) r = conj (hat (chime p η) r)*hat χ r := by
  rw [← hat_corr l.lifts (h.chime_lifts k) (h.chime_per k) i,
      ← hat_corr (h.chime_lifts l) k.lifts k.periodic i]
  have e t : dot η (slide (chime p χ) t) = dot (chime p η) (slide χ t) := by
    rw [← h.chime_shift k, h.symmetric n (k.shift t) l, dot_comm]
  simp only [e]

theorem bar_test (j : Bar r) (k : Pitch χ) :
    hat (chime p χ) r = conj (hat (chime p (bar r)) r)*(2*hat χ r) := by
  rw [mul_left_comm, ← h.reciprocal n k j.pitch j.int, ← mul_assoc]
  have t := congrArg conj j.hat_two
  rw [map_mul, map_ofNat, map_one] at t
  rw [t, one_mul]

theorem real_bar (j : Bar r) :
    hat (chime p (bar r)) r = KC.ofK (dot (bar r) (chime p (bar r))) := by
  have t := congrArg KC.im (h.bar_test n j j.pitch)
  rw [j.hat_two, mul_one, KC.conj_im] at t
  exact KC.ext (by rw [re_hat, KC.ofK_re]) (by rw [KC.ofK_im]; exact neg_eq_self.mp t.symm)

/-- Fourier diagonalization on mean-free half-periodic directions. -/
theorem multiplier (k : Pitch χ) (i : IntK r) :
    hat (chime p χ) r = notch p r • hat χ r := by
  by_cases j : Bar r
  · rw [h.bar_test n j k, h.real_bar n j, KC.conj_ofK, KC.smul_def, notch,
      KC.ofK_mul, KC.ofK_ofNat, mul_assoc, mul_left_comm]
  rw [hat_off (h.chime_lifts k) (h.chime_per k) chime_zero (h.chime_half k) i j,
      hat_off k.lifts k.periodic k.zero k.half i j, smul_zero]

theorem edge [FourierTheory] (k : Pitch χ) (e : Edge χ) : Edge (chime p χ) := by
  obtain ⟨w, g⟩ := e.grid
  have a : ∀ x, Hol (fun z => (chime p χ z : KC)) (disc (-w) x) := by
    refine (hol_iff_modeZ (h.chime_lifts k).ofK ((h.chime_per k).post _)).mpr ?_
    intro i I z
    rw [neg_neg]
    refine g i (cartInt_k.mpr I) (fun b => z ?_)
    change hat (chime p χ) i = _
    rw [h.multiplier n k I, b, smul_zero]
  refine ⟨⟨-w, (h.chime_lifts k).restrict _, fun x _ _ t u => ?_⟩, h.chime_per k⟩
  simpa only [KC.ofK_re] using (a x t u).re

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian
