module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Pair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Oriented pairs

Reflecting proof, ADS hcell. At uniform longitude we prepare algebra for
calculating the longitudinal Hessian after transverse relaxation. We
use both orientations of each interaction, and the *real* part of the
inner product in differentiating oscillator potentials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open ZoomCalc Ultra Hart Reel Pack Finset
open scoped ComplexConjugate

set_option genSizeOf false
set_option genInjectivity false

variable [Request] [Design] [Block]

structure Node where
  i : Species
  φ : K

abbrev Node.OK (a : Node) := a.i ∈ active false

def Node.sees (a b : Node) : Prop := b.i ∈ acrossFrom a.i

def Node.opp (a : Node) (j : Species) (t : K) : Node := ⟨j, a.φ-t⟩

variable {a b : Node}

theorem Node.sees.ok (e : a.sees b) : b.OK := (mem_filter.mp e).1
theorem Node.sees.ne (e : a.sees b) : b.i.side ≠ a.i.side := (mem_filter.mp e).2

theorem Node.sees.sign (e : a.sees b) : b.i.σ = -a.i.σ := by
  have := e.ne
  unfold Species.σ
  revert this; cases b.i.side <;> cases a.i.side <;> simp

structure Link (a b : Node) : Prop where
  ok : a.OK
  sees : a.sees b

theorem Link.symm (e : Link a b) : Link b a :=
  ⟨e.sees.ok, mem_filter.mpr ⟨e.ok, Ne.symm e.sees.ne⟩⟩

def θ (a b : Node) : K := a.i.σ * (a.φ-b.φ)/2

theorem flip (e : a.sees b) : θ a b = θ b a := by unfold θ; rw [e.sign]; karith

def heat (t : K) : K := 1 - K.cos t

theorem heat_neg (t : K) : heat (-t) = heat t := by rw [heat, K.cos_neg]; rfl

theorem heat_lifts : Lifts heat := (LiftsOn.const _).sub LiftsOn.id.cos

theorem heat_small (t) : heat t ≲ₖ 1 := by unfold heat; kgrow [K.abs_cos_le_one t]

abbrev atN (w : States) (a : Node) := w a.i a.φ

theorem kr_symm (u v : Orbital) : (kip2 u v).re = (kip2 v u).re := by
  rw [← KC.conj_re, kip2_conj_symm]

theorem ortho {u v : Orbital} (e : kip2 u v = 0) : kip2 v u = 0 := by
  rw [← kip2_conj_symm, e, map_zero]

theorem makeWave {w : States} (c : Covered false 0 w)
    (cen : ∀ a : Node, a.OK → Centered a.i (atN w a))
    (per : ∀ i ∈ active false, PeriodicAngle (w i))
    (half : ∀ i ∈ active false, ∀ φ, w i (φ+K.pi) = w i φ) : ActiveWave false 0 w := by
  refine ⟨fun i a => ?_, fun _ a => c.band a, per, ?_⟩
  · simpa using (c i a).lifts
  intro i a φ y
  have e := (cen ⟨i, φ⟩ a y).2
  simp only [atN] at e
  rw [half i a, e, smul_smul, ← sq, parity_sq, one_smul]

theorem int_sgn (i : Species) : IntK i.σ := by
  unfold Species.σ; split
  · exact IntK.one.neg
  · exact IntK.one

theorem clear_wave {X R : Type} [Reps X R] {i : Species} {φ : X → K} {v : States}
    (q : ActiveWave false 0 v) (bi : i ∈ active false) (f : Lifts φ) :
    Clear 0 (fun x => v i (φ x)) :=
  (q.covered i bi).comp f (fun _ _ => trivial)

variable [Selection]

def mass (p : Reel) (i : Species) := Selection.frac p.z i

def rink (p : Reel) (F : Node → K) : K :=
  ∑ i ∈ active false, mass p i * ∫ᶻ φ, F ⟨i, φ⟩ ∂circleZ

def pull (p : Reel) (a : Node) (F : Node → K) : K :=
  ∑ j ∈ acrossFrom a.i, mass p j * ∫ᶻ t, heat t * F (a.opp j t) ∂circleZ

def toss (p : Reel) (F : Node → Node → K) := rink p (fun a => pull p a (F a))

variable {p : Reel}

theorem rink_congr {F G} (e : ∀ a : Node, a.OK → F a = G a) : rink p F = rink p G :=
  sum_congr rfl fun _ i => congrArg (_ * ·) (integralZ_congr (fun _ _ => e _ i))

theorem pull_congr {F G} (e : ∀ b, a.sees b → F b = G b) : pull p a F = pull p a G :=
  sum_congr rfl fun i j => congrArg (_ * ·) (integralZ_congr (fun t _ =>
    congrArg (_ * ·) (e (a.opp i t) j)))

theorem toss_congr {F G} (e : ∀ a b, Link a b → F a b = G a b) : toss p F = toss p G :=
  rink_congr fun _ i => pull_congr fun _ j => e _ _ ⟨i, j⟩

theorem rink_add (F G : Node → K) :
    rink p (fun b => F b + G b) = rink p F + rink p G := by
  simp only [rink, mul_add, integralZ_add, sum_add_distrib]

theorem rink_sub (F G : Node → K) :
    rink p (fun b => F b - G b) = rink p F - rink p G := by
  simp only [rink, mul_sub, integralZ_sub, sum_sub_distrib]

theorem rink_mul (c : K) (F : Node → K) :
    rink p (fun b => c * F b) = c * rink p F := by
  rw [rink, rink, mul_sum]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [mul_left_comm c, ← integralZ_const_mul _ c]

theorem pull_add (F G : Node → K) :
    pull p a (fun b => F b + G b) = pull p a F + pull p a G := by
  simp only [pull, mul_add, integralZ_add, sum_add_distrib]

theorem pull_sub (F G : Node → K) :
    pull p a (fun b => F b - G b) = pull p a F - pull p a G := by
  simp only [pull, mul_sub, integralZ_sub, sum_sub_distrib]

theorem pull_mul (c : K) (F : Node → K) :
    pull p a (fun b => c * F b) = c * pull p a F := by
  rw [pull, pull, mul_sum]
  refine sum_congr rfl (fun _ _ => ?_)
  rw [mul_left_comm c, ← integralZ_const_mul _ c]
  exact congrArg (_ * ·) (integralZ_congr (fun _ _ => mul_left_comm ..))

theorem toss_add (F G : Node → Node → K) :
    toss p (fun a b => F a b + G a b) = toss p F + toss p G := by
  simp only [toss, pull_add, rink_add]

theorem toss_sub (F G : Node → Node → K) :
    toss p (fun a b => F a b - G a b) = toss p F - toss p G := by
  simp only [toss, pull_sub, rink_sub]

theorem toss_mul (c : K) (F : Node → Node → K) :
    toss p (fun a b => c * F a b) = c * toss p F := by
  simp only [toss, pull_mul, rink_mul]

section
omit [Selection]

structure Rotor (F : Node → Node → K) : Prop where
  lifts {i j} : i ∈ active false → j ∈ active false →
    Lifts (fun x : K×K => F ⟨i, x.1⟩ ⟨j, x.2⟩)
  left {i b} : i ∈ active false → b.OK → PeriodicAngle (fun x => F ⟨i, x⟩ b)
  right {a j} : a.OK → j ∈ active false → PeriodicAngle (fun y => F a ⟨j, y⟩)

variable {F G : Node → Node → K}

theorem Rotor.swap (h : Rotor F) : Rotor (fun b a => F a b) :=
  ⟨fun i j => (LiftsOn.id.snd.pair LiftsOn.id.fst).post (h.lifts j i),
    fun i j => h.right j i, fun i j => h.left j i⟩

theorem Rotor.spot (c : Species → Species → K) : Rotor (fun a b => c a.i b.i) :=
  ⟨fun _ _ => by dsimp; exact .const _, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
theorem Rotor.const (c : K) : Rotor (fun _ _ => c) := spot (fun _ _ => c)

theorem Rotor.add (h : Rotor F) (k : Rotor G) : Rotor (fun a b => F a b + G a b) :=
  ⟨fun i j => (h.lifts i j).add (k.lifts i j), fun i j => (h.left i j).add (k.left i j),
    fun i j => (h.right i j).add (k.right i j)⟩

theorem Rotor.sub (h : Rotor F) (k : Rotor G) : Rotor (fun a b => F a b - G a b) :=
  ⟨fun i j => (h.lifts i j).sub (k.lifts i j), fun i j => (h.left i j).sub (k.left i j),
    fun i j => (h.right i j).sub (k.right i j)⟩

theorem Rotor.mul (h : Rotor F) (k : Rotor G) : Rotor (fun a b => F a b * G a b) :=
  ⟨fun i j => (h.lifts i j).mul (k.lifts i j), fun i j => (h.left i j).mul (k.left i j),
    fun i j => (h.right i j).mul (k.right i j)⟩

theorem circ_rev [IntegrationTheory] {f : K → K} (p : PeriodicAngle f) (l : Lifts f) (t) :
    ∫ᶻ x, f (t-x) ∂circleZ = integralZ circleZ f := by
  simp only [sub_eq_add_neg]
  exact (circleZ_neg (f := fun x => f (t+x))
    (fun _ _ i => by dsimp; rw [← add_assoc, p _ i])
    (((LiftsOn.const t).add .id).post l)).trans (circleZ_translate' t p l)

end

section
variable [IntegrationTheory]

private theorem feed (a : Node) (A : a.OK) {F} (h : Rotor F) :
    pull p a (F a) = ∑ j ∈ acrossFrom a.i, mass p j *
      ∫ᶻ ψ, heat (a.φ-ψ) * F a ⟨j, ψ⟩ ∂circleZ := by
  refine sum_congr rfl fun j jb => congrArg (_ * ·) ?_
  have J := (mem_filter.mp jb).1
  have P : PeriodicAngle (fun ψ => heat (a.φ-ψ)) := by
    intro x k K
    dsimp
    rw [show a.φ - (x+2*ZoomCalc.K.pi * k) = (a.φ-x)+2*ZoomCalc.K.pi * (-k) by karith]
    exact ((PeriodicAngle.const 1).sub PeriodicAngle.cos) _ K.neg
  rw [← circ_rev (P.mul (h.right A J)) ((((LiftsOn.const _).sub .id).post heat_lifts).mul
    (((LiftsOn.const a.φ).pair .id).post (h.lifts A J))) a.φ]
  simp only [sub_sub_cancel]
  rfl

private theorem feast {F} (h : Rotor F) :
    toss p F = ∑ i ∈ active false, ∑ j ∈ acrossFrom i, mass p i * (mass p j *
      ∫ᶻ φ, ∫ᶻ ψ, heat (φ-ψ) * F ⟨i, φ⟩ ⟨j, ψ⟩ ∂circleZ ∂circleZ) := by
  rw [toss, rink]
  refine sum_congr rfl fun i I => ?_
  simp only [fun φ => feed (p := p) ⟨i, φ⟩ I h, integralZ_sum, mul_sum, integralZ_const_mul]

theorem Rotor.flip [GenericTheory] {F} (h : Rotor F) :
    toss p (fun b a => F a b) = toss p F := by
  rw [feast h.swap, feast h]
  refine (sum_comm' (s' := acrossFrom) (t' := active false) ?_).trans ?_
  · intro i j
    simp only [acrossFrom, mem_filter, ne_comm (a := j.side)]
    tauto
  refine sum_congr rfl fun i I => sum_congr rfl fun j J => ?_
  rw [mul_left_comm]
  congr 2
  rw [integralZ_swap_finite]
  · exact integralZ_congr fun φ _ => integralZ_congr fun ψ _ => by rw [← neg_sub φ ψ, heat_neg]
  · exact ((((LiftsOn.id.fst.sub LiftsOn.id.snd).post heat_lifts).mul
      (h.swap.lifts (mem_filter.mp J).1 I))).restrict _
end

def width (p : Reel) (i : Species) := (p.pair 0).width i 0

def T (p : Reel) (d : List TrapD) (a b : Node) (w v u z : Orbital) :=
  (kip2 z (logTrapβ d (width p a.i) (width p b.i) (θ a b) w v u)).re

abbrev Stock (p : Reel) := Good p

theorem Stock.mass_pos {i} (h : Stock p) (a : i ∈ active false) : 0 < mass p i :=
  Selection.plain.frac_pos h.z_small a

variable [Limit] [Hart.Theory]

def state (p : Reel) (a : Node) := p.U 0 a.i a.φ

def D (p : Reel) d (a b : Node) :=
  T p d a b (state p b) (state p b) (state p a)

def L (p : Reel) d (a b : Node) :=
  D p d a b (state p a)

def E (p : Reel) d (a b : Node) (v z : Orbital) :=
  T p d a b v (state p b) (state p a) z + T p d a b (state p b) v (state p a) z

structure Tug (p : Reel) (v : States) : Prop where
  wave : ActiveWave false 0 v
  tangent (a : Node) : a.OK → kip2 (state p a) (atN v a) = 0
  centered (a : Node) : a.OK → Centered a.i (atN v a)

theorem Tug.soft {v} (h : Tug p v) (a : Node) (i : a.OK) :
    SoftZ (atN v a) := h.wave.covered.soft i _

variable [Loom] [Stages]

theorem m0 (p : Reel) (i φ) : (p.pair 0).m i φ = mass p i := by rw [Stages.pair_zero]; rfl
theorem w0 (p : Reel) (i φ) : (p.pair 0).width i φ = width p i := by
  rw [width, Stages.pair_zero]; rfl

namespace Stock
variable (h : Stock p)
include h

theorem state_flat (i φ) : p.U 0 i φ = p.U 0 i 0 :=
  h.uniform.choose_spec.const i φ

theorem w_pos (i) : 0 < width p i :=
  h.sound0.width_pos (present_false i) _

theorem wn (i) : width p i ≠ 0 := (h.w_pos i).ne'

variable [GenericTheory]

theorem ok : BranchOK false (p.pair 0) (p.U 0) := h.branch valid0

theorem state_tame (a) : SchwartzCap Budget.base 1 (state p a) :=
  h.ok.tame _ (present_false _) _

theorem soft (a) : SoftZ (state p a) := ⟨_, (h.state_tame a).band⟩
theorem unit (a) : kip2 (state p a) (state p a) = 1 :=
  (h.ok.station _ (present_false _) _).1

theorem wave : ActiveWave false 0 (p.U 0) := by
  refine makeWave ?_ (fun _ _ => h.ok.centered _ (present_false _) _)
    (fun _ _ => h.ok.periodic _ (present_false _)) (fun _ _ => h.ok.half _ (present_false _))
  exact fun i _ => ⟨(h.ok.lifts i (present_false i)).restrict _,
    fun φ _ => (h.state_tame ⟨i, φ⟩).band⟩

variable [QuadTheory] {w v u z : Orbital}

omit [GenericTheory] in
theorem adj (d) (s : SoftZ w) (t : SoftZ v) (r : SoftZ u) (l : SoftZ z) :
    T p d a b w v u z = T p d a b v w z u := by
  rw [T, T, kip2_logTrapβ_adj s t r (h.wn _) (h.wn _) l, kr_symm]

omit [GenericTheory] in
theorem reverse (d) (e : a.sees b) (s : SoftZ w) (t : SoftZ v)
    (r : SoftZ u) (l : SoftZ z) :
    T p d a b w v u z = T p (d.map TrapD.swap) b a u z w v := by
  rw [T, T, kip2_logTrapβ_swap s t r (h.wn _) (h.wn _) l, flip e]

theorem L_rev (e : a.sees b) (d) :
    L p d a b = L p (d.map TrapD.swap) b a :=
  h.reverse d e (h.soft _) (h.soft _) (h.soft _) (h.soft _)

theorem charge (e : a.sees b) (d) (r : SoftZ v) :
    E p d a b v (state p a) = 2 * D p (d.map TrapD.swap) b a v := by
  rw [E, h.adj _ r (h.soft _) (h.soft _) (h.soft _), ← two_mul,
    h.reverse d e (h.soft _) r (h.soft _) (h.soft _)]
  rfl

theorem D_scale (d z) :
    D p (.t::d) a b z =
      (if d = [] then (kip2 (state p a) z).re else 0) - D p (.s::d) a b z := by
  simp only [D, T]
  rw [logTrapβ_s (h.soft _) (h.soft _) (h.soft _) (h.wn _) (h.wn _),
      h.unit, one_smul, kip2_sub_right]
  split <;> simp [kr_symm z (state p a)]

theorem D_t (l : kip2 (state p a) z = 0) :
    D p [.t] a b z = - D p [.s] a b z := by rw [h.D_scale]; simp [l]

theorem L_t : L p [.t] a b = 1 - L p [.s] a b := by
  simp [L, h.D_scale, h.unit]

theorem L_ts : L p [.t, .s] a b = -L p [.s, .s] a b := by
  simp [L, h.D_scale]

theorem L_ss (e : a.sees b) : L p [.s, .s] a b = L p [.s, .s] b a := by
  rw [← neg_inj, ← h.L_ts, ← h.L_ts, h.L_rev e]
  simp only [L, D, T, List.map, TrapD.swap]
  rw [logTrapβ_perm (h.soft _) (h.soft _) (h.soft _) (h.wn _) (h.wn _)
      (List.Perm.swap .t .s [])]

variable [KIPTheory]

omit [GenericTheory] in
/-- Joint lifts of polarized interactions. The target may be satellite-width. -/
theorem T_lifts {X R : Type} [Reps X R] {i j : Species} (bj : j ∈ active false)
    {φ ψ : X → K} (f : Lifts φ) (g : Lifts ψ)
    {w v u z : X → Orbital}
    (s : Clear 0 w) (t : Clear 0 v) (r : Clear 0 u) (l : Clear 0 z) (d) :
    Lifts (fun x => T p d ⟨i, φ x⟩ ⟨j, ψ x⟩ (w x) (v x) (u x) (z x)) := by
  refine (l.ip (Pairing.clear_trap_cross s t r (.const (width p i)) (.const (width p j))
    (((LiftsOn.const i.σ).mul (f.sub g)).div (.const 2) (fun _ _ => by norm_num)) le_rfl le_rfl (fun _ _ => h.wn _)
    (fun _ _ => h.wn _) (fun _ _ => ?_) d)).re
  exact (h.sound0.width_price (present_false i) 0).div (h.sound0.width_exact bj 0).low

omit [QuadTheory] [KIPTheory] in
theorem clear_state {X R : Type} [Reps X R] (i) {φ : X → K} (f : Lifts φ) :
    Clear 0 (fun x => state p ⟨i, φ x⟩) := by
  exact ⟨((LiftsOn.id.fst.post f).pair LiftsOn.id.snd).post
    (h.ok.lifts _ (present_false _)), fun _ _ => (h.state_tame _).band⟩

theorem D_rotor {z : States} (k : ActiveWave false 0 z) (d) :
    Rotor (fun a b => D p d a b (atN z a)) := by
  constructor
  · exact fun i j => h.T_lifts j LiftsOn.id.fst LiftsOn.id.snd
      (h.clear_state _ LiftsOn.id.snd) (h.clear_state _ LiftsOn.id.snd)
      (h.clear_state _ LiftsOn.id.fst) (clear_wave k i LiftsOn.id.fst) _
  · intro i b I _ x n hn
    have t : θ ⟨i, x+2*K.pi*n⟩ b = θ ⟨i, x⟩ b + K.pi * (i.σ*n) := by
      simp only [θ]; karith
    simp only [D, T, t, state, atN]
    rw [h.wave.periodic i I x hn, k.periodic i I x hn]
    congr 2
    exact periodic_logTrapβ
      (h.soft b) (h.soft b) (h.soft ⟨i, x⟩) (h.wn _) (h.wn _) _ _ ((int_sgn i).mul hn)
  · intro a j _ J x n hn
    have t : θ a ⟨j, x+2*K.pi*n⟩ = θ a ⟨j, x⟩ + K.pi * (a.i.σ*(-n)) := by
      simp only [θ]; karith
    simp only [D, T, t, state]
    rw [h.wave.periodic j J x hn]
    congr 2
    exact periodic_logTrapβ (h.soft ⟨j, x⟩) (h.soft ⟨j, x⟩) (h.soft a)
      (h.wn _) (h.wn _) _ _ ((int_sgn _).mul hn.neg)

theorem L_rotor (d) : Rotor (L p d) := h.D_rotor h.wave d

end Stock

def debt (p : Reel) (a : Node) := (p.pair 0).cost false (p.U 0) a.i a.φ
def rent (p : Reel) (a : Node) := (p.pair 0).op false (p.U 0) a.i a.φ
def toll (p : Reel) (a : Node) := (p.pair 0).diagonal false (p.U 0) a.i a.φ
def tax (p : Reel) (v : States) (a : Node) :=
  (p.pair 0).exchange false (p.U 0) v a.i a.φ

def test (p : Reel) (v : States) (a : Node) (z : Orbital) : K :=
  (kip2 z (toll p a (atN v a))).re + (kip2 z (tax p v a)).re

/-- The transverse quadratic form. -/
def costForm (p : Reel) (v w : States) :=
  rink p (fun a => test p v a (atN w a))

theorem rink_orig (p : Reel) (F) :
    rink p F = ∑ i ∈ active false, ∫ᶻ φ, (p.pair 0).m i φ * F ⟨i, φ⟩ ∂circleZ := by
  simp only [rink, m0, integralZ_const_mul]

/-- Kernel tested at arbitrary modulated widths. Ket then bra at the source,
then ket and bra at the target. -/
def Tx (p : Reel) (x : Modulation) (d) (a b : Node) (w v u z) :=
  (kip2 z (logTrapβ d ((p.pair x).width a.i a.φ) ((p.pair x).width b.i b.φ)
    (θ a b) w v u)).re

theorem T0 (p d) : Tx p 0 d = T p d := by unfold Tx; simp only [w0]; rfl

variable [QuadTheory] [IntegrationTheory] [GenericTheory] [KIPTheory]

namespace Stock

variable (h : Stock p) {v w : States} {u z : Orbital}
include h

theorem cost_symm (v0 : Tug p v) (w0 : Tug p w) :
    costForm p v w = costForm p w v := by
  simp only [costForm, test, rink_add]
  congr 1
  · exact rink_congr (fun a I => by
      rw [toll, h.sound0.adj_diagonal (present_false _) h.wave.covered
        (v0.soft a I) (w0.soft a I), kr_symm])
  · rw [rink_orig, rink_orig]
    exact h.sound0.adj_exchange le_rfl h.wave v0.wave w0.wave

theorem pot {x : Modulation} (k : x.Valid)
    (hw : Covered false 0 w) (hv : Covered false 0 v) (hu : SoftZ u) (hz : SoftZ z) :
    (kip2 z ((p.pair x).potential false w v a.i.side
      ((p.pair x).width a.i a.φ) a.φ u)).re =
    pull p a (fun b => (1 + (x b.i b.φ).1) * Tx p x [] a b (atN w b) (atN v b) u z) := by
  rw [Pairing.potential, kip2_sum_right, KC.re_sum, pull]
  refine sum_congr rfl fun j J => ?_
  have j0 := (mem_filter.mp J).1
  have s := h.sound k
  rw [s.kip_fromOne j0 (hw j j0) (hv j j0) hu hz.lifts
    (s.width_pos (present_false _) _).ne', re_integralZ, ← integralZ_const_mul]
  refine integralZ_congr fun t _ => ?_
  have e : a.sees (a.opp j t) := J
  have sg : j.σ = -a.i.σ := e.sign
  rw [Pairing.ray, kip2_real_right, KC.smul_re, sg]
  simp only [Tx, θ, Node.opp, atN, sub_sub_cancel, neg_neg, heat, mass, Reel.pair]
  karith

theorem pot0
    (hw : Covered false 0 w) (hv : Covered false 0 v) (hu : SoftZ u) (hz : SoftZ z) :
    (kip2 z ((p.pair 0).potential false w v a.i.side
      ((p.pair 0).width a.i a.φ) a.φ u)).re =
    pull p a (fun b => T p [] a b (atN w b) (atN v b) u z) := by
  rw [h.pot valid0 hw hv hu hz]; simp [T0]

omit [QuadTheory] [IntegrationTheory] [KIPTheory] in
theorem fixed (a) : rent p a (state p a) = debt p a • state p a :=
  (h.ok.station _ (present_false _) _).2

theorem rent_eq (hu : SoftZ u) (hz : SoftZ z) :
    (kip2 z (rent p a u)).re =
      pull p a (fun b => T p [] a b (state p b) (state p b) u z) :=
  h.pot0 h.wave.covered h.wave.covered hu hz

theorem pull_zero (hz : SoftZ z) (k : kip2 (state p a) z = 0) :
    pull p a (fun b => D p [] a b z) = 0 := by
  unfold D
  rw [← h.rent_eq (h.soft _) hz, h.fixed, kip2_real_right, ortho k]
  simp

theorem tax_eq (g : Tug p v) (hz : SoftZ z) :
    (kip2 z (tax p v a)).re = pull p a (fun b => E p [] a b (atN v b) z) := by
  rw [tax, Pairing.exchange, kip2_add_right, KC.add_re]
  exact ((congrArg₂ (· + ·)
    (h.pot0 (a := a) g.wave.covered h.wave.covered (h.soft a) hz)
    (h.pot0 h.wave.covered g.wave.covered (h.soft a) hz)).trans (pull_add ..).symm)

end Stock

/-- We use square-root transverse cost itself as norm, on centered perturbations. -/
def costRoot (p : Reel) v := K.sqrt (costForm p v v)

def length (v : States) (i : Species) : K → K := fun φ => knorm2 (v i φ)

def rms (v : States) (i : Species) := span (length v i)

variable {i : Species} {v : States}

omit [Loom] [Stages] [QuadTheory] [IntegrationTheory] [GenericTheory] in
theorem Tug.length_lifts (k : Tug p v) (a : i ∈ active false) : Lifts (length v i) :=
  (k.wave.covered i a).norm

namespace Stock

variable (h : Stock p)
include h

theorem toll_lifts (k : Tug p v) (a : i ∈ active false) :
    Lifts (fun φ => (kip2 (v i φ) (toll p ⟨i, φ⟩ (v i φ))).re) := by
  have t := k.wave.covered i a
  exact (t.ip (h.sound0.joint.diagonal (fun _ _ => h.sound0) (present_false i) le_rfl
    h.wave.covered.const t (h.wave.covered i a) LiftsOn.id)).re

theorem gap (k : Tug p v) (a : i ∈ active false) :
    ∃ c : K, 0 < c ∧ c ≐ₖ 1 ∧
      (i = .broad → c = 0.49 - K.sqrt slipRoot) ∧
      mass p i * c * depth i ^ 2 * rms v i ^ 2 ≤ costForm p v v := by
  obtain ⟨x, pos, b⟩ := Hart.Theory.laws.uniform
  have un : UniformOK (p.pair 0) (p.U 0) (K.real x) := by
    rw [U, Stages.pair_zero]
    exact (b _ (Stages.tuned h) _ h.tune).2
  let s := K.sqrt slipRoot
  let c (j : Species) : K := if j = .broad then 0.49 else K.real x
  have C j : 0 < c j-s ∧ c j-s ≐ₖ 1 := by
    have t : s ≺ₖ 1 := by unfold s; kgrow [slipRoot_tiny]
    have xp : 0 < K.real x := by simpa using (K.real_strictMono pos)
    unfold c; split <;> constructor
    all_goals try rw [sub_pos]
    all_goals kgrow [t, xp]
  have w : ActiveWave false 1 v := { k.wave with
    band := fun i I φ => (k.wave.band i I φ).mono zero_le_one zero_le_one }
  have ex := un.gap.exchange w (fun j I φ => ⟨k.centered ⟨j, φ⟩ I, k.tangent ⟨j, φ⟩ I⟩)
  refine ⟨_, (C i).1, (C i).2, fun e => by simp [e, c, s], ?_⟩
  let M (j : Species) := mass p j * depth j ^ 2 * rms v j ^ 2
  let cross := rink p (fun a => (kip2 (atN v a) (tax p v a)).re)
  have em : |cross| ≤ s * ∑ j ∈ active false, M j := by
    rw [show cross = _ from rink_orig p _]
    refine ex.trans_eq (congrArg (_ * ·) (sum_congr rfl fun j J => ?_))
    simp only [m0, integralZ_const_mul, M, rms, span_sq (k.length_lifts J), length]

  have diag : ∑ j ∈ active false, c j * M j ≤
      rink p (fun n => (kip2 (atN v n) (toll p n (atN v n))).re) := by
    rw [rink]
    refine sum_le_sum fun j J => ?_
    unfold M
    rw [mul_assoc (mass p j), mul_left_comm (c j)]
    apply mul_le_mul_of_nonneg_left _ (h.mass_pos J).le
    rw [← mul_assoc, rms, span_sq (k.length_lifts J), ← integralZ_const_mul]
    exact integralZ_mono (((LiftsOn.const _).mul
      ((k.length_lifts J).pow _)).restrict _).integrableZ
      ((h.toll_lifts k J).restrict _).integrableZ
      (fun φ _ => un.gap.diagonal J (k.centered ⟨j, φ⟩ J)
        (w.band j J φ) (k.tangent ⟨j, φ⟩ J))
  calc
    _ = (c i - s) * M i := by unfold M; karith
    _ ≤ ∑ j ∈ active false, (c j-s)*M j :=
      single_le_sum (fun j J => mul_nonneg (C j).1.le (mul_nonneg
        (mul_nonneg (h.mass_pos J).le (sq_nonneg _)) (sq_nonneg _))) a
    _ ≤ costForm p v v := by
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, costForm, test, rink_add]
      rw [sub_eq_add_neg]
      exact add_le_add diag (abs_le.mp em).1

theorem cost_nonneg (k : Tug p v) : 0 ≤ costForm p v v := by
  have a := broad_active false
  obtain ⟨_, c, _, _, g⟩ := h.gap k a
  exact le_trans (mul_nonneg (mul_nonneg (mul_nonneg (h.mass_pos a).le c.le)
    (sq_nonneg _)) (sq_nonneg _)) g

theorem cost_sq (k : Tug p v) : costRoot p v ^ 2 = costForm p v v :=
  K.sq_sqrt (h.cost_nonneg k)

theorem rms_bound (k : Tug p v) (a : i ∈ active false) :
    K.sqrt (mass p i) * depth i * rms v i ≲ₖ costRoot p v := by
  obtain ⟨c, pos, size, _, g⟩ := h.gap k a
  rw [← h.cost_sq k] at g
  have nn : 0 ≤ mass p i * c * depth i ^ 2 * rms v i ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (h.mass_pos a).le pos.le) (sq_nonneg _)) (sq_nonneg _)
  kgrow [nn, g, size, h.mass_pos a]

end Stock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Hessian
