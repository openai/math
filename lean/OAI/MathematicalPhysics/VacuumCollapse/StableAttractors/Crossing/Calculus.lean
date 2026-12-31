module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Growth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rough
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.S
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportCurve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCrossingPseudolocal

/-!
# Two leading orders in the full-line calculus, and conormality

All symbols here are time families, with estimates of order zero in
time (unless specified); all spatial and frequency estimates uniform
on the whole line. The leading terms use finite-depth representatives
(`TailRep`) and are only read at nonzero frequency.

* `Lead` and `Two`: one and two leading orders; we can preserve
  strong derivatives in the lower-order error. Composition yields
  the matrix principal product and Weyl subprincipal formula
  (bracket term `bit`).
* `quant`: regularization of the low-frequency extension of a `PSym`,
  through depth 300, with one time derivative.
* `modUp`: tall matrix of module symbols, `commErr`: crucial order-zero
  error when forming the next system. Its computation amounts to
  cancellation by the ideal equation; we choose any suitable sign
  generator for the next system (not an exact tensor lift).
* `Lab.twice`: through two module operations, solutions stay in H⁻¹.
* `Level.cut`: if a principal symbol vanishes on the radial set,
  application to such data gains one order. `Twice.improve`: gain two
  for principal vanishing to second order there and subprincipal
  vanishing there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive Wave.FastMat

open PDO

abbrev Mat (ι κ : Type) := Matrix ι κ ℂ
abbrev Glyph (ι κ : Type) := Signet (Mat ι κ)

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℝ} {k l : ℕ}
    {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- Plan symbol of order `n` with `k` strong phase derivatives. -/
def Order (k : ℕ) (n : ℝ) (a : Signet E) : Prop :=
  TailStrong k n a

/-- Representative of a rough symbol `p` through depth `k`. -/
abbrev Ticket (k : ℕ) (n : ℝ) (p a : Signet E) :=
  TailRep k n p a

/-- Symbol `a` of order `n` with principal term `p`:
a representative plus a lower-order remainder. Both `a` and
the remainder have `k` strong derivatives. We use `k+10`
representative depth because, with the bridge gap `0.1`,
ten levels are enough to see one order down (`Lead.drop`). -/
def Lead (k : ℕ) (n : ℝ) (p a : Signet E) : Prop :=
  ∃ b, Ticket (k+10) n p b ∧ Order k (n-1) (a-b)

/-- Two leading terms, preserving one strong derivative.
The first representative goes ten levels deeper to see another order. -/
def Two (n : ℝ) (p s a : Signet E) : Prop :=
  ∃ b, Ticket 21 n p b ∧ Lead 1 (n-1) s (a-b)

section
variable {a b p q s t : Signet E}

def image (L : E →L[ℝ] F) (p : Signet E) : Signet F := fun u z => L (p u z)

lemma image_sub (L : E →L[ℝ] F) (a b : Signet E) :
    image L (a-b) = image L a - image L b :=
  funext fun _ => funext fun _ => map_sub _ _ _

namespace Ticket

lemma down (ha : Ticket k n p a) (h : l ≤ k) : Ticket l n p a := by
  obtain ⟨_, r, e⟩ := ha; exact ⟨_, r.lower h, e⟩

lemma order (ha : Ticket k n p a) (h : l ≤ k) : Order l n a :=
  (ha.down h).strong

lemma congr (ha : Ticket k n p a)
    (he : ∀ t, ∀ z : Phase 3, z.2 ≠ 0 → p t z = q t z) : Ticket k n q a := by
  obtain ⟨_, r, R, h⟩ := ha
  refine ⟨_, r, max R 0, fun t z hz => ?_⟩
  obtain ⟨hz, h0⟩ := max_lt_iff.mp hz
  exact (h t z hz).trans (he t z (fun h => by simp [Ray.freq, h] at h0))

lemma zero : Ticket k n (0 : Signet E) 0 :=
  ⟨0, Bridge.TRep.zero, 0, fun _ _ _ => rfl⟩

lemma sub (ha : Ticket k n p a) (hb : Ticket k n q b) :
    Ticket k n (p-q) (a-b) := by
  obtain ⟨_, r, R, h⟩ := ha
  obtain ⟨_, s, S, g⟩ := hb
  exact ⟨_, r.sub s, max R S, fun t z hz =>
    congrArg₂ _ (h t z ((le_max_left ..).trans_lt hz)) (g t z ((le_max_right ..).trans_lt hz))⟩

lemma map (ha : Ticket k n p a) (L : E →L[ℝ] F) :
    Ticket k n (image L p) (image L a) := by
  obtain ⟨_, r, R, h⟩ := ha
  exact ⟨_, r.map L, R, fun t z hz => congrArg _ (h t z hz)⟩

lemma add (ha : Ticket k n p a) (hb : Ticket k n q b) :
    Ticket k n (p+q) (a+b) := by
  simpa using ha.sub (zero.sub hb)

lemma sum {ι : Type} (J : Finset ι) {a p : ι → Signet E}
    (ha : ∀ i, Ticket k n (p i) (a i)) :
    Ticket k n (∑ i ∈ J, p i) (∑ i ∈ J, a i) :=
  Finset.sum_hom_rel zero fun i _ _ => (ha i).add

end Ticket

namespace Order

lemma high (ha : Order k n a) : plan.TStrong fullClock 1 0 k n 1 a := ha

lemma lower (ha : Order k n a) (h : l ≤ k) : Order l n a :=
  ha.high.lower (by exact_mod_cast h)

lemma ts (ha : Order k n a) : plan.TS fullClock 0 n 1 a := ha.high.ts

lemma slice (ha : Order k n a) (u : ℝ) : plan.S n 1 (a u) :=
  ha.ts.eval u (Ev.all (mem_univ _))

lemma zero : Order k n (0 : Signet E) := Plan.TStrong.zero

lemma raise (ha : Order k n a) (h : n ≤ m) : Order k m a := ha.high.order h

lemma add (ha : Order k n a) (hb : Order k n b) : Order k n (a+b) :=
  ha.high.add hb.high

lemma sub (ha : Order k n a) (hb : Order k n b) : Order k n (a-b) :=
  ha.high.sub hb.high

lemma map (ha : Order k n a) (L : E →L[ℝ] F) :
    Order k n (image L a) := ha.high.map L

lemma lead (ha : Order k (n-1) a) : Lead k n 0 a :=
  ⟨_, Ticket.zero, by rw [sub_zero]; exact ha⟩

end Order

lemma Ticket.lead (ha : Ticket k n p a) (h : l+10 ≤ k) : Lead l n p a :=
  ⟨_, ha.down h, by rw [sub_self]; exact Order.zero⟩

lemma Ticket.two (ha : Ticket k n p a) (h : 21 ≤ k) : Two n p 0 a :=
  ⟨_, ha.down h, by rw [sub_self]; exact Order.zero.lead⟩

namespace Lead

lemma order (ha : Lead k n p a) : Order k n a := by
  obtain ⟨_, r, h⟩ := ha
  simpa using (h.raise (sub_le_self n zero_le_one)).add (r.order (by omega))

lemma weak (ha : Lead k n p a) : Lead 0 n p a := by
  obtain ⟨_, r, h⟩ := ha
  exact ⟨_, r.down (by omega), h.lower (Nat.zero_le _)⟩

lemma sub (ha : Lead k n p a) (hb : Lead k n q b) :
    Lead k n (p-q) (a-b) := by
  obtain ⟨_, r, h⟩ := ha
  obtain ⟨_, v, g⟩ := hb
  refine ⟨_, r.sub v, ?_⟩
  rw [sub_sub_sub_comm]
  exact h.sub g

lemma zero : Lead k n 0 (0 : Signet E) :=
  Ticket.zero.lead le_rfl

lemma add (ha : Lead k n p a) (hb : Lead k n q b) :
    Lead k n (p+q) (a+b) := by
  simpa using ha.sub (zero.sub hb)

lemma map (ha : Lead k n p a) (L : E →L[ℝ] F) :
    Lead k n (image L p) (image L a) := by
  obtain ⟨_, r, h⟩ := ha
  refine ⟨_, r.map L, ?_⟩
  rw [← image_sub]
  exact h.map L

lemma drop (ha : Lead k n p a)
    (he : ∀ t, ∀ z : Phase 3, z.2 ≠ 0 → p t z = 0) : Order k (n-1) a := by
  obtain ⟨b, r, h⟩ := ha
  have g : Order k (n-1) b := by
    unfold Order
    convert (r.congr (q := 0) he).vanish k (by omega) using 1
    push_cast; ring
  simpa using h.add g

end Lead

namespace Two

lemma lead (ha : Two n p s a) : Lead 1 n p a := by
  obtain ⟨_, r, h⟩ := ha
  exact ⟨_, r.down (by decide), h.order⟩

lemma order (ha : Two n p s a) : Order 1 n a := ha.lead.order

lemma sub (ha : Two n p s a) (hb : Two n q t b) :
    Two n (p-q) (s-t) (a-b) := by
  obtain ⟨_, r, h⟩ := ha
  obtain ⟨_, v, g⟩ := hb
  refine ⟨_, r.sub v, ?_⟩
  rw [sub_sub_sub_comm]
  exact h.sub g

lemma drop (ha : Two n p s a)
    (he : ∀ t, ∀ z : Phase 3, z.2 ≠ 0 → p t z = 0) : Lead 1 (n-1) s a := by
  obtain ⟨b, r, h⟩ := ha
  have g : Order 1 (n-1-1) b := by
    unfold Order
    convert (r.congr (q := 0) he).vanish 1 (by decide) using 1
    push_cast; ring
  simpa using h.add g.lead

end Two
end

/-! ## Composition -/

/-- Exact Weyl symbol for composition. -/
def cat (a : Glyph ι κ) (b : Glyph κ ρ) : Glyph ι ρ :=
  fun t => compM (1/2) (a t) (b t)

def mm (a : Glyph ι κ) (b : Glyph κ ρ) : Glyph ι ρ :=
  fun t z => a t z * b t z

def horiz (i : Fin 3) (a : Signet E) : Signet E := fun t => dx i (a t)
def vert (i : Fin 3) (a : Signet E) : Signet E := fun t => dv i (a t)

def bit (a : Glyph ι κ) (b : Glyph κ ρ) : Glyph ι ρ :=
  (-Complex.I / 2) •
    ((∑ i, mm (vert i a) (horiz i b)) - ∑ i, mm (horiz i a) (vert i b))

section
variable {a p s : Glyph ι κ} {b q t : Glyph κ ρ}

omit [Fintype ι] [Fintype ρ] in
lemma zero_mm : mm (0 : Glyph ι κ) b = 0 := by funext t z; simp [mm]

omit [Fintype ι] [Fintype ρ] in
lemma mm_zero : mm a (0 : Glyph κ ρ) = 0 := by funext t z; simp [mm]

lemma bit_eq (u : ℝ) : bit a b u = compTerm (1/2) 1 (a u) (b u) := by
  funext z
  simp only [bit, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, mm, vert, horiz,
    compTerm, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  push_cast; module

lemma Ticket.mm (ha : Ticket k n p a) (hb : Ticket k m q b) :
    Ticket k (n+m) (mm p q) (mm a b) := by
  obtain ⟨c, r, R, h⟩ := ha
  obtain ⟨d, u, S, g⟩ := hb
  refine ⟨Crossing.mm c d, ?_, max R S, fun t z hz => ?_⟩
  · simpa only [one_mul] using! r.mat_mul u
  · obtain ⟨l, r⟩ := max_lt_iff.mp hz
    unfold Crossing.mm; rw [h t z l, g t z r]

lemma Ticket.horiz (ha : Ticket (k+1) n p a) (i) :
    Ticket k n (horiz i p) (horiz i a) := ha.dx i

lemma Ticket.vert (ha : Ticket (k+1) n p a) (i) :
    Ticket k (n-1) (vert i p) (vert i a) := ha.dv i

lemma Ticket.bit (ha : Ticket (k+1) n p a) (hb : Ticket (k+1) m q b) :
    Ticket k (n+m-1) (bit p q) (bit a b) := by
  unfold Crossing.bit
  refine Ticket.map ?_ ((-Complex.I/2) • ContinuousLinearMap.id ℝ (Mat ι ρ))
  apply Ticket.sub <;> apply Ticket.sum <;> intro i
  · rw [show n+m-1 = n-1+m by ring]
    exact (ha.vert i).mm (hb.horiz i)
  · rw [add_sub_assoc]
    exact (ha.horiz i).mm (hb.vert i)

lemma Order.cat (ha : Order k n a) (hb : Order k m b) : Order k (n+m) (cat a b) := by
  simpa only [one_mul] using! ha.high.compM hb.high (1/2)

lemma Order.rem (ha : Order k n a) (hb : Order k m b) (h : l+1 ≤ k) :
    Order l (n+m-1) (Crossing.cat a b - mm a b) := by
  simpa only [one_pow, one_mul] using!
    ha.high.compSub hb.high (1/2) (r' := l) (by exact_mod_cast h)

lemma Ticket.rem₂ (ha : Ticket 21 n p a) (hb : Ticket 21 m q b) :
    Lead 1 (n+m-1) (Crossing.bit p q) (cat a b - Crossing.mm a b) := by
  refine ⟨_, ((ha.down (show 11+1 ≤ 21 by decide)).bit (hb.down (by decide))), ?_⟩
  have e : cat a b - Crossing.mm a b - Crossing.bit a b =
      fun u => compRemM (1/2) 2 (a u) (b u) := by
    funext u
    rw [Pi.sub_apply, bit_eq, compRemM_succ, compRemM_succ, compRemM_zero, compTerm]
    rfl
  rw [e, sub_sub, one_add_one_eq_two]
  simpa only [one_pow, one_mul, Nat.cast_ofNat] using!
    ha.strong.compRemM hb.strong (1/2) 2 (r' := 1) (by norm_num)

/-- Remainder in linearizing composition, once the two principal
representatives `p,q` have been selected. -/
private lemma split (ha : Order k n a) (hb : Order k m b)
    (hp : Order k n p) (hq : Order k m q) :
    cat a b - mm p q =
      cat (a-p) b + cat p (b-q) + (cat p q - mm p q) := by
  rw [← add_sub_assoc]
  congr 1
  funext u
  have h := Ev.const_iff.mp (((ha.sub hp).slice u).add_compM (hp.slice u) (hb.slice u) (1/2))
  have g := Ev.const_iff.mp ((hp.slice u).compM_add ((hb.sub hq).slice u) (hq.slice u) (1/2))
  simp only [Pi.add_apply, Pi.sub_apply, cat, sub_add_cancel] at *
  rw [h, g, add_assoc]

lemma Lead.cat (ha : Lead k n p a) (hb : Lead k m q b) :
    Lead k (n+m) (mm p q) (cat a b) := by
  have ha' := ha.order
  have hb' := hb.order
  obtain ⟨a', hp, hr⟩ := ha
  obtain ⟨b', hq, hs⟩ := hb
  have hp' : Order k n a' := hp.order (by omega)
  refine ⟨_, hp.mm hq, ?_⟩
  rw [split ha' hb' hp' (hq.order (by omega))]
  refine Order.add (Order.add ?_ ?_) ((hp.order le_rfl).rem (hq.order le_rfl) (by omega))
  · rw [show n+m-1 = n-1+m by ring]
    exact hr.cat hb'
  · rw [add_sub_assoc]
    exact hp'.cat hs

/-- Weyl product formula: the two linear subprincipal terms and the bracket. -/
lemma Two.cat (ha : Two n p s a) (hb : Two m q t b) :
    Two (n+m) (mm p q) (mm s q + mm p t + bit p q) (cat a b) := by
  have ha' := ha.order
  have hb' := hb.lead
  obtain ⟨_, hp, hr⟩ := ha
  obtain ⟨_, hq, hs⟩ := hb
  have hp' := hp.lead (l := 1) (by decide)
  refine ⟨_, hp.mm hq, ?_⟩
  rw [split ha' hb'.order hp'.order (hq.order (by decide))]
  refine Lead.add (Lead.add ?_ ?_) (hp.rem₂ hq)
  · rw [show n+m-1 = n-1+m by ring]
    exact hr.cat hb'
  · rw [add_sub_assoc]
    exact hp'.cat hs

end

/-! ## Quantization, with one time derivative -/

section

variable {p b a : Signet E}

/-- A high-depth ticket with one time derivative.
`p` is read at nonzero frequency, `b` is a low-frequency extension,
`a` is the regularized version. -/
structure Stamp (n : ℝ) (p b a : Signet E) : Prop where
  rep : bridge.TRep fullClock 1 300 n 1 b a
  eq (t) (z : Phase 3) : 2 < Ray.freq z → b t z = p t z

namespace Stamp

lemma ticket (ha : Stamp n p b a) : Ticket 300 n p a :=
  ⟨_, ha.rep.lower_time zero_le_one, 2, ha.eq⟩

lemma two (ha : Stamp n p b a) : Two n p 0 a := ha.ticket.two (by decide)

lemma lead (ha : Stamp n p b a) : Lead 1 n p a := ha.two.lead

lemma order (ha : Stamp n p b a) : Order 1 n a := ha.lead.order

lemma map (ha : Stamp n p b a) (L : E →L[ℝ] F) :
    Stamp n (image L p) (image L b) (image L a) :=
  ⟨ha.rep.map L, fun _ _ hz => congrArg _ (ha.eq _ _ hz)⟩

lemma time (ha : Stamp n p b a) : Ticket 300 n (dt p) (dt a) := by
  refine ⟨dt b, ?_, 2, fun t z hz => ?_⟩
  · simpa [fullClock, clock] using ha.rep.dt (q' := 0) (by simp)
  · exact congrArg (deriv · t) (funext fun u => ha.eq u z hz)

end Stamp

def truncate (p : Signet E) : Signet E := fun t => cosCut (p t)

def polish (b : Signet E) : Signet E :=
  fun t => regularize 300 bridge.sharp (@bridge 3).gap 1 (b t)

/-- Quantization of a homogeneous symbol. -/
def quant (p : Signet E) := polish (truncate p)

lemma quant_periodic {k : ℕ∞} {L : ℝ} (hp : PSym L k n p) :
    Function.Periodic (quant p) L :=
  fun t => by simp only [quant, polish, truncate, hp.time t]

lemma PSym.quant {L : ℝ} [CompleteSpace E] (hp : PSym L 301 n p) (hL : 0 < L) :
    Stamp n p (truncate p) (quant p) := by
  refine ⟨?_, fun t z hz => ?_⟩
  · exact Bridge.trep_regularize
      ((hp.lower (by norm_num)).tc.cut_periodic (n := 1) (k := 300) hL hp.time)
  · exact cosCut_of_high _ hz.le

end

namespace PSym
variable {L : ℝ} {d : ℕ∞} {p : Signet E} {a : Glyph ι κ} {b : Glyph κ ρ}

lemma zero : PSym L d n (0 : Signet E) :=
  of_tc TCos.zero (fun _ => rfl)

lemma sum {σ : Type} (J : Finset σ) {f : σ → Signet E} (hf : ∀ i, PSym L d n (f i)) :
    PSym L d n (∑ i ∈ J, f i) :=
  Finset.sum_induction f _ (fun _ _ => add) zero fun i _ => hf i

lemma map (hp : PSym L d n p) (B : E →L[ℝ] F) : PSym L d n (image B p) :=
  hp.clm B

lemma mm (ha : PSym L d n a) (hb : PSym L d m b) : PSym L d (n+m) (mm a b) :=
  of_tc (ha.tc.mm hb.tc) fun t => by unfold Crossing.mm; rw [ha.time t, hb.time t]

lemma horiz (hp : PSym L (d+1) n p) (i) : PSym L d n (horiz i p) :=
  of_tc (hp.tc.pd_x i) fun t => congrArg (dx i) (hp.time t)
lemma vert (hp : PSym L (d+1) n p) (i) : PSym L d (n-1) (vert i p) :=
  of_tc (hp.tc.pd_freq i) fun t => congrArg (dv i) (hp.time t)

lemma bit (ha : PSym L (d+1) n a) (hb : PSym L (d+1) m b) :
    PSym L d (n+m-1) (bit a b) := by
  unfold Crossing.bit
  refine PSym.map ?_ ((-Complex.I/2) • ContinuousLinearMap.id ℝ (Mat ι ρ))
  apply PSym.sub <;> apply PSym.sum <;> intro i
  · rw [show n+m-1 = n-1+m by ring]
    exact (ha.vert i).mm (hb.horiz i)
  · rw [add_sub_assoc]
    exact (ha.horiz i).mm (hb.vert i)

end PSym

/-! ## Action -/

abbrev Vec := V 3
abbrev Scl := H 3

def act (a : Glyph ι κ) (t : ℝ) : Vec κ → Vec ι :=
  opM (1/2) (a t)

def hit (a : Glyph ι κ) (u : ℝ → Vec κ) : ℝ → Vec ι :=
  fun t => act a t (u t)

variable {a b p : Glyph ι κ} {u v : Vec κ} {j i : ℝ}

namespace Order

lemma bound (ha : Order k n a) (t j : ℝ) :
    ∃ C, (Scl κ).Op j (Scl ι) (j-n) (act a t) C := by
  simpa only [Ev.const_iff] using! opM_std_bound (ha.slice t) (1/2) j

lemma has (ha : Order k n a) (t : ℝ) (hu : (Scl κ).Has j u) :
    (Scl ι).Has (j-n) (act a t u) :=
  (ha.bound t j).choose_spec.has hu

lemma act_add (ha : Order k n a) (t : ℝ) (hu : (Scl κ).Has j u) (hv : (Scl κ).Has i v) :
    act a t (u + v) = act a t u + act a t v :=
  (ha.bound t (min j i)).choose_spec.add (hu.lower (min_le_left ..)) (hv.lower (min_le_right ..))

lemma act_sub (ha : Order k n a) (t : ℝ) (hu : (Scl κ).Has j u) (hv : (Scl κ).Has i v) :
    act a t (u - v) = act a t u - act a t v :=
  (ha.bound t (min j i)).choose_spec.sub (hu.lower (min_le_left ..)) (hv.lower (min_le_right ..))

private lemma ev (hu : (Scl κ).Has j u) :
    Ev (((Torus.torR 3 (@plan 3).R).pi κ).Has j u) := by
  apply Ev.all
  intro
  rw [show (@plan 3).R = 1 from rfl, Torus.torR_one]
  exact hu

lemma add_act (ha : Order k n a) (hb : Order l m b) (t : ℝ) (hu : (Scl κ).Has j u) :
    act (a+b) t u = act a t u + act b t u :=
  Ev.const_iff.mp ((ha.slice t).opM_add_left (hb.slice t) (1/2) (ev hu))

lemma sub_act (ha : Order k n a) (hb : Order l m b) (t : ℝ) (hu : (Scl κ).Has j u) :
    act (a-b) t u = act a t u - act b t u :=
  Ev.const_iff.mp ((ha.slice t).opM_sub_left (hb.slice t) (1/2) (ev hu))

lemma cat_act {b : Glyph κ ρ} {u : Vec ρ}
    (ha : Order k n a) (hb : Order l m b) (t : ℝ) (hu : (Scl ρ).Has j u) :
    act (Crossing.cat a b) t u = act a t (act b t u) :=
  Ev.const_iff.mp ((ha.slice t).opM_compM (hb.slice t) (1/2) (ev hu))

end Order

def ct : Mat ι κ →L[ℝ] Mat κ ι :=
  LinearMap.toContinuousLinearMap (Matrix.conjTransposeLinearEquiv ι κ ℝ ℂ).toLinearMap

lemma image_ct (t) (z) : image ct a t z = (a t z).conjTranspose := rfl

lemma Order.pair {v : Vec ι} (ha : Order k n a) (t : ℝ)
    (hv : (Scl ι).Has i v) (hu : (Scl κ).Has j u) (h : n ≤ j+i) :
    (Scl ι).pair v (act a t u) = (Scl κ).pair (act (image ct a) t v) u := by
  apply Ev.const_iff.mp
  refine ((ha.slice t).opM_pair (1/2) (ev hu) (ev hv) h).mono fun e => ?_
  rw [show (@plan 3).R = 1 from rfl, Torus.torR_one, show (1:ℝ)-1/2 = 1/2 by norm_num] at e
  exact e

variable {y y' : ℝ → Vec κ} {I : Set ℝ}

lemma Order.curve (ha : Order k n a) (hy : (Scl κ).ContOn j y I) :
    (Scl ι).ContOn (j-n) (hit a y) I :=
  Ev.const_iff.mp (ha.ts.opM_contOn (1/2) (Ev.all fun _ => mem_univ _) (Ev.all hy))

lemma Stamp.der (ha : Stamp n p b a) (hI : I.OrdConnected) (hd : Der I y y')
    (hy : (Scl κ).ContOn j y I) (hy' : (Scl κ).ContOn i y' I) :
    Der I (hit a y) (hit (dt a) y + hit a y') :=
  Ev.const_iff.mp (ha.rep.smooth.opM_der le_rfl (1/2) (Ev.all fun _ => mem_univ _)
    (Ev.all hI) (Ev.all hd) (Ev.all hy) (Ev.all hy'))

end

/-! ## Bracket with diagonal -/

def dia (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℂ) : ℝ →L[ℝ] Mat ι ι :=
  (c • Complex.ofRealCLM).smulRight 1

def spin (ι : Type) [Fintype ι] [DecidableEq ι] (p : Signet ℝ) : Glyph ι ι :=
  image (dia ι (-Complex.I)) p

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

open Ray (hamil)
section

variable {t : ℝ} {z : Phase 3} {p : Signet ℝ}

private lemma ham_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Phase 3 → ℝ) (a : Signet E) :
    fderiv ℝ (a t) z (hamil p z) =
      (∑ i, dv i p z • dx i (a t) z) - ∑ i, dx i p z • dv i (a t) z := by
  rw [fderiv_eq_sum (a t) z, Fintype.sum_sum_type]
  simp [hamil, dx, dv, sub_eq_add_neg]

lemma bit_expand (a : Glyph ι κ) (b : Glyph κ ρ) :
    bit a b t z = (-Complex.I/2) • ((∑ i, dv i (a t) z * dx i (b t) z) -
      ∑ i, dx i (a t) z * dv i (b t) z) := by
  simp [bit, mm, horiz, vert, Finset.sum_apply]

lemma image_dia [DecidableEq ι] (c : ℂ) :
    image (dia ι c) p t z = (c * (p t z : ℂ)) • 1 := rfl

lemma pd_spin [DecidableEq ι] (hp : DifferentiableAt ℝ (p t) z) (i : Letter 3) :
    pd i (spin ι p t) z = (-Complex.I * Complex.ofReal (pd i (p t) z)) • 1 :=
  pd_clm i (dia ι (-Complex.I)) hp

lemma bit_spin [DecidableEq ι] [DecidableEq κ]
    (hp : DifferentiableAt ℝ (p t) z) (a : Glyph ι κ) :
    bit a (spin κ p) t z - bit (spin ι p) a t z =
      fderiv ℝ (a t) z (hamil (p t) z) := by
  refine Eq.trans ?_ (ham_eq (p t) a).symm
  rw [bit_expand, bit_expand]
  simp only [dv, dx, pd_spin hp, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, mul_smul, Complex.coe_smul, ← Finset.smul_sum, ← smul_sub]
  rw [← mul_smul, show (-Complex.I / 2) * (-Complex.I) = -1/2 by
    linear_combination Complex.I_mul_I / 2]
  module

end

/-! ## Generators and rectangular module calculus -/

namespace Lab

variable (m : Lab) (e : Bool)

lemma p_ok : PSym m.L 1000 1 (m.p e) :=
  PSym.of_tc ((m.p_tc e).lower (by decide)) (m.p_add e)

variable [DecidableEq ι]

lemma spin_ok : PSym m.L 1000 1 (spin ι (m.p e)) :=
  (m.p_ok e).map _

lemma Safe.gen_two {m : Lab} {e : Bool} {F : Flow 3 ι} {d} (h : m.Safe e F d)
    {Q} (hg : Generator F Q) :
    Two 1 (spin ι (m.p e)) F.b Q := by
  obtain ⟨p, b, hp, hb, r⟩ := hg
  rw [h.p] at hp
  refine ⟨spin ι p, Ticket.map (Ticket.down hp (by decide)) _, b, ?_, ?_⟩
  · rw [sub_self]
    exact Ticket.down hb (by decide)
  · rw [sub_self, zero_sub]
    exact r.lower (by norm_num)

lemma Safe.gen_exists {m : Lab} {e : Bool} {F : Flow 3 ι} {d} (h : m.Safe e F d) :
    ∃ Q, Generator F Q := by
  refine ⟨spin ι (quant F.p) + quant F.b, quant F.p, quant F.b, ?_, ?_, ?_⟩
  · rw [h.p]
    exact (((m.p_ok e).lower (by decide)).quant m.pos).ticket.down (by decide)
  · exact ((h.regB.lower (by decide)).quant m.pos).ticket.down (by decide)
  · change TailStrong 3 (-1) (_ - spin ι (quant F.p) - quant F.b)
    rw [add_sub_cancel_left, sub_self]
    exact Plan.TStrong.zero

end Lab

open Lab (Gen)

abbrev More (ι : Type) := Gen × ι

/-- Module column. -/
def tall (ι : Type) [Fintype ι] [DecidableEq ι] : (Gen → ℝ) →L[ℝ] Mat (More ι) ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i j => if i.2 = j then (v i.1 : ℂ) else (0 : ℂ)
      map_add' := by intros; ext i j; by_cases h : i.2 = j <;> simp [h]
      map_smul' := by intros; ext i j; by_cases h : i.2 = j <;> simp [h] }

/-- Turn module coefficients into a row/block matrix. -/
def wide : (Gen → Mat κ ι) →L[ℝ] Mat κ (More ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i j => v j.1 i j.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

/-- Copy an operator for each module generator. -/
def many : Mat κ ι →L[ℝ] Mat (More κ) (More ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.of fun i j => if i.1 = j.1 then A i.2 j.2 else 0
      map_add' := by intros; ext i j; by_cases h : i.1 = j.1 <;> simp [h]
      map_smul' := by intros; ext; simp }

lemma wide_apply (A : Gen → Mat κ ι) (i j) : wide A i j = A j.1 i j.2 := rfl
lemma many_apply (A : Mat κ ι) (i j) :
    many A i j = if i.1 = j.1 then A i.2 j.2 else 0 := rfl

section

variable [DecidableEq ι] (v : Gen → ℝ)

lemma tall_apply (i j) : tall ι v i j = if i.2 = j then (v i.1 : ℂ) else (0 : ℂ) := rfl

omit [Fintype κ] in
lemma times_tall (A : Mat κ (More ι)) (i j) :
    (A * tall ι v) i j = ∑ l, A i (l, j) * v l := by
  simp [Matrix.mul_apply, tall_apply, Fintype.sum_prod_type]

lemma wide_tall (A : Gen → Mat κ ι) :
    wide A * tall ι v = ∑ l, v l • A l := by
  ext
  simp [times_tall, wide_apply, Matrix.sum_apply, mul_comm]

lemma tall_slide [DecidableEq κ] (A : Mat κ ι) :
    tall κ v * A = many A * tall ι v := by
  ext ⟨l, i⟩ j
  rw [times_tall, Matrix.mul_apply]
  simp [tall_apply, many_apply, mul_comm]

lemma tall_slide' (A : Mat ι ι) :
    tall ι v * A = right ι A * tall ι v := by
  suffices many A = right ι A by rw [tall_slide, this]
  ext
  simp [many_apply, right_def, block, Matrix.one_apply]

end

namespace Lab

variable (m : Lab) (e : Bool) [DecidableEq ι]

def atoms : Signet (Gen → ℝ) :=
  fun t z j => m.atom e j t z

/-- Tall rectangular system. -/
def atomsUp (ι : Type) [Fintype ι] [DecidableEq ι] : Glyph (More ι) ι :=
  image (tall ι) (m.atoms e)

lemma atoms_ok : PSym m.L 3000 1 (m.atoms e) :=
  PSym.pi (m.atom_ok e)

lemma atomsUp_ok : PSym m.L 3000 1 (m.atomsUp e ι) :=
  (m.atoms_ok e).map (tall ι)

lemma atomsUp_fderiv (t) {z : Phase 3} (hz : z.2 ≠ 0) (q) :
    fderiv ℝ (m.atomsUp e ι t) z q =
      tall ι (fun j => fderiv ℝ (m.atom e j t) z q) := by
  have d j := ((m.atom_ok e j).slice t hz).diff (by decide)
  exact DFunLike.congr_fun ((tall ι).hasFDerivAt.comp z
    (hasFDerivAt_pi.mpr (fun j => (d j).hasFDerivAt))).fderiv q

/-- Though composition sees a bracket at subprincipal order,
it will vanish on the radial set by involutivity of the ideal. -/
lemma atoms_bit {p : Glyph κ (More ι)} (hp : PSym m.L 1 0 p) (hv : m.Vanishes e p) :
    m.Vanishes e (bit p (m.atomsUp e ι)) := by
  intro t x hx
  let z := m.Z e t x
  have hz : z.2 ≠ 0 := m.Z_ne e t hx
  have du (i : Letter 3) :
      pd i (m.atomsUp e ι t) z = tall ι (fun j => pd i (m.atom e j t) z) :=
    m.atomsUp_fderiv e t hz _
  rw [bit_expand]
  suffices (∑ i, dv i (p t) z * dx i (m.atomsUp e ι t) z) =
      ∑ i, dx i (p t) z * dv i (m.atomsUp e ι t) z by rw [this, sub_self, smul_zero]
  ext k j
  simp only [Matrix.sum_apply, dx, dv, du, times_tall]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  have h := m.bracket_V e t hv hx ((hp.slice t hz).diff le_rfl) l
  rw [ham_eq _ p, sub_eq_zero] at h
  simpa [Matrix.sum_apply, dx, dv, mul_comm] using congrFun (congrFun h.symm k) (l, j)

lemma atoms_force (t) {z : Phase 3} (hz : z.2 ≠ 0) :
    dt (m.atomsUp e ι) t z +
      fderiv ℝ (m.atomsUp e ι t) z (hamil (m.p e t) z) =
      left ι (m.connect e t z) * m.atomsUp e ι t z := by
  have h₁ : dt (m.atomsUp e ι) t z = tall ι (fun j => dt (m.atom e j) t z) := by
    have ht : HasDerivAt (fun u => m.atoms e u z) (fun j => dt (m.atom e j) t z) t := by
      refine hasDerivAt_pi.mpr fun j => ?_
      have h := ((m.atom_ok e j).reg t hz).diff (by decide)
      exact (h.comp t (differentiableAt_id.prodMk (differentiableAt_const z))).hasDerivAt
    exact ((tall ι).hasFDerivAt.comp_hasDerivAt t ht).deriv
  rw [h₁, m.atomsUp_fderiv e t hz, ← map_add,
    show m.atomsUp e ι t z = tall ι (m.atoms e t z) from rfl]
  ext ⟨l, i⟩ j
  simp only [times_tall, left_def, tall_apply, Pi.add_apply]
  unfold dt
  rw [← m.force_eq e t l hz]
  by_cases hi : i = j <;> simp [hi, block, Matrix.one_apply, m.connect_eq e l t hz, atoms]

/-- Weyl module operations. -/
def modUp (ι : Type) [Fintype ι] [DecidableEq ι] : Glyph (More ι) ι :=
  image (tall ι) (quant (m.atoms e))

lemma mod_stamp :
    Stamp 1 (m.atomsUp e ι) (image (tall ι) (truncate (m.atoms e))) (m.modUp e ι) :=
  (((m.atoms_ok e).lower (by decide)).quant m.pos).map _

lemma mod_order : Order 1 1 (m.modUp e ι) :=
  (m.mod_stamp e).order

lemma mod_period : Function.Periodic (m.modUp e ι) m.L := by
  intro t
  funext z
  unfold modUp image
  rw [quant_periodic (m.atoms_ok e) t]

def commErr (Q : Glyph ι ι) (Q' : Glyph (More ι) (More ι)) : Glyph (More ι) ι :=
  dt (m.modUp e ι) + (cat (m.modUp e ι) Q - cat Q' (m.modUp e ι))

/-- Leading cancellations in the module system. -/
lemma Safe.err {m : Lab} {e : Bool} {F : Flow 3 ι} {d} (h : m.Safe e F d)
    {Q Q'} (hg : Generator F Q) (hg' : Generator (m.plus e F) Q') :
    Order 1 0 (m.commErr e Q Q') := by
  have h₂ := (((m.mod_stamp e).two.cat (h.gen_two hg)).sub
    ((h.plus.gen_two hg').cat (m.mod_stamp e).two)).drop (by
      intro t z _
      simp [mm, spin, image_dia])
  rw [add_sub_cancel_right] at h₂
  have h₁ := (m.mod_stamp (ι := ι) e).time.lead (l := 1) (by decide)
  rw [show (0:ℝ)=1-1 by norm_num]
  refine (h₁.add h₂).drop ?_
  intro t z hz
  have hp := (m.p_slice e t hz).diff (by decide)
  simp only [Lab.plus, Pi.add_apply, Pi.sub_apply, mm, Pi.zero_apply, Matrix.zero_mul, zero_add,
    Matrix.add_mul, Matrix.mul_zero, add_zero]
  have s : m.atomsUp e ι t z * F.b t z = right ι (F.b t z) * m.atomsUp e ι t z :=
    tall_slide' _ _
  rw [s, ← m.atoms_force e t hz, ← bit_spin hp (m.atomsUp e ι)]
  abel

/-! ## Two-step conormality -/

abbrev span := Icc 0 m.L
lemma start : 0 ∈ m.span := left_mem_Icc.mpr m.pos.le
lemma finish : m.L ∈ m.span := right_mem_Icc.mpr m.pos.le

abbrev raise (y : ℝ → Vec ι) : ℝ → Vec (More ι) :=
  hit (m.modUp e ι) y

/-- Continuous in H⁻¹ through one module operation. -/
structure Level (y : ℝ → Vec ι) : Prop where
  low : (Scl ι).ContOn (-1) y m.span
  high : (Scl (More ι)).ContOn (-1) (m.raise e y) m.span

/-- Through two. -/
structure Twice (y : ℝ → Vec ι) : Prop extends m.Level e y where
  next : m.Level e (m.raise e y)

structure System (F : Flow 3 ι) (Q : Glyph ι ι) (j : ℝ) (y f : ℝ → Vec ι) : Prop where
  gen : Generator F Q
  low : (Scl ι).ContOn (-1) y m.span
  eqn : Eqn m.span Q y f
  jump : (Scl ι).Has j (y m.L - y 0)
  out : Exterior (ball 1) j y m.span

lemma level_of_zero {y : ℝ → Vec ι} (h : (Scl ι).ContOn 0 y m.span) : m.Level e y :=
  ⟨h.lower (by norm_num), by simpa using! (m.mod_order e).curve h⟩

variable {m e} {y f : ℝ → Vec ι}

lemma Level.add (hy : m.Level e y) (hf : m.Level e f) : m.Level e (y+f) :=
  ⟨hy.low.add hf.low, (hy.high.add hf.high).congr fun t ht =>
    (m.mod_order e).act_add t (hy.low.has ht) (hf.low.has ht)⟩

private lemma Level.split (hy : m.Level e y)
    {k : ℕ} {a : Glyph κ ι} {b : Glyph κ (More ι)} {i j l : ℝ}
    (ha : Order k i a) (hb : Order 1 j b)
    (hr : (Scl κ).ContOn l (hit (a - cat b (m.modUp e ι)) y) m.span)
    (hs : (Scl κ).ContOn l (hit b (m.raise e y)) m.span) :
    (Scl κ).ContOn l (hit a y) m.span := by
  refine (hr.add hs).congr fun t ht => ?_
  have u := hy.low.has ht
  have hA := m.mod_order (ι := ι) e
  simp only [hit]
  rw [ha.sub_act (hb.cat hA) t u, hb.cat_act hA t u]
  exact (sub_add_cancel ..).symm

/-- Move a module operation through an order-zero operator with one
strong derivative; needed when the error itself enters the next system. -/
lemma Level.op [DecidableEq κ] (hy : m.Level e y) {r : Glyph κ ι} (hr : Order 1 0 r) :
    m.Level e (hit r y) := by
  refine ⟨by simpa using hr.curve hy.low, ?_⟩
  let A := m.modUp e ι
  let B := m.modUp e κ
  let s := image many r
  have hA : Order 1 1 A := (m.mod_stamp e).order
  have hB : Order 1 1 B := (m.mod_stamp e).order
  have hs : Order 1 0 s := hr.map many
  have err : Order 0 0 (cat B r - cat s A) := by
    have e₁ := hB.rem hr (l := 0) le_rfl
    have e₂ := hs.rem hA (l := 0) le_rfl
    norm_num at e₁ e₂
    have ec : mm B r = mm s A := funext fun _ => funext fun _ => tall_slide _ _
    rw [ec] at e₁
    simpa using e₁.sub e₂
  have h := hy.split (hB.cat hr) hs (err.curve hy.low) (hs.curve hy.high)
  rw [sub_zero] at h
  exact h.congr (fun t ht => (hB.cat_act hr t (hy.low.has ht)).symm)

variable {F : Flow 3 ι} {d j : ℝ} {Q : Glyph ι ι}

/-- The new system for module derivatives: source from the old source
and a zero-order error. Although initially only H⁻², the new unknown
inherits H⁻¹ by `Safe.upgrade`. -/
lemma System.step (h : m.System F Q j y f) (hf : m.Level e f)
    (hs : m.Safe e F d) (hd : d+0.01 < 0) (hj : 0 ≤ j)
    {Q'} (g : Generator (m.plus e F) Q') :
    m.System (m.plus e F) Q' (j-1) (m.raise e y)
      (m.raise e f + hit (m.commErr e Q Q') y) := by
  let A := m.modUp e ι
  let r := m.commErr e Q Q'
  have hp := (hs.gen_two h.gen).order
  have hp' := (hs.plus.gen_two g).order
  have hA : Order 1 1 A := m.mod_order e
  have ht : Order 1 1 (dt A) := (m.mod_stamp e).time.order (by decide)
  have hr : Order 1 0 r := hs.err h.gen g
  have src : (Scl (More ι)).ContOn (-1) (m.raise e f + hit r y) m.span :=
    hf.high.add (by simpa using hr.curve h.low)
  have jump : (Scl (More ι)).Has (j-1) (m.raise e y m.L - m.raise e y 0) := by
    have h₁ := hA.has 0 h.jump
    rw [hA.act_sub 0 (h.low.has m.finish) (h.low.has m.start)] at h₁
    have e : act A m.L = act A 0 := by
      have : A m.L = A 0 := by simpa using (m.mod_period (ι := ι) e 0)
      unfold act; rw [this]
    change (Scl _).Has _ (act A _ _ - _)
    rw [e]; exact h₁
  have out : Exterior (ball 1) (j-1) (m.raise e y) m.span :=
    h.out.op isOpen_univ (subset_univ _) hA.ts h.low
  have eqn : Eqn m.span Q' (m.raise e y) (m.raise e f + hit r y) := by
    have hy := (hp.curve h.low).add (hf.low.lower (by norm_num))
    have hz : Der m.span y (hit Q y + f) := h.eqn
    refine ((m.mod_stamp e).der ordConnected_Icc hz h.low hy).congr (fun _ _ => rfl) ?_
    intro t ht'
    have u := h.low.has ht'
    change act (dt A) t (y t) + act A t (act Q t (y t) + f t) =
      act Q' t (act A t (y t)) + (act A t (f t) +
        act (dt A + (cat A Q - cat Q' A)) t (y t))
    have b := hA.cat hp
    have c := hp'.cat hA
    rw [ht.add_act (b.sub c) t u, b.sub_act c t u, hA.cat_act hp t u, hp'.cat_act hA t u,
      hA.act_add t (hp.has t u) (hf.low.has ht')]
    abel
  refine ⟨g, hs.plus.upgrade hd g ?_ eqn src (jump.lower (by linarith only [hj]))
    (fun χ a b => (out χ a b).lower (by linarith only [hj])), eqn, jump, out⟩
  exact (hA.curve h.low).lower (by norm_num)

lemma System.twice (h : m.System F Q 1 y f) (hf : (Scl ι).ContOn 1 f m.span)
    (hs : m.Safe e F d) (hd : d+0.02 < 0) :
    m.Twice e y := by
  obtain ⟨_, g⟩ := hs.plus.gen_exists
  obtain ⟨_, g'⟩ := hs.plus.plus.gen_exists
  have h₂ := h.step (m.level_of_zero e (hf.lower zero_le_one)) hs
    (by linarith only [hd]) zero_le_one g
  have hy : m.Level e y := ⟨h.low, h₂.low⟩
  refine ⟨hy, h₂.low, (h₂.step ?_ hs.plus (by linarith only [hd]) (by norm_num) g').low⟩
  refine Level.add (m.level_of_zero e ?_) (hy.op (hs.err h.gen g))
  simpa using! (m.mod_order e).curve hf

lemma twice {y : ℝ → FVec} (hy : Sol m.T e y) : m.Twice e y := by
  obtain ⟨h, hj, ho, Q, f, g, hf, eqn⟩ := hy
  exact System.twice (Q := Q) ⟨g, h, eqn, hj, ho⟩ hf (m.safe_adj e) (by norm_num)

/-! ## Consequences by division -/

lemma factor {k : ℕ∞} {p : Glyph κ ι} (hp : PSym m.L (k+1) j p) (hk : k ≤ 3000)
    (hv : m.Vanishes e p) :
    ∃ b : Glyph κ (More ι), PSym m.L k (j-1) b ∧
      (∀ t, ∀ z : Phase 3, z.2 ≠ 0 → p t z = b t z * m.atomsUp e ι t z) ∧
      (m.Flat e p → m.Vanishes e b) := by
  obtain ⟨c, hc, h, _, hf⟩ := m.divide e hp hk hv
  refine ⟨_, (PSym.pi hc).map wide, fun t z hz => ?_, fun hd t x hx => ?_⟩
  · exact (h t z hz).symm.trans (wide_tall (m.atoms e t z) _).symm
  · exact (congrArg wide (show (fun i => c i t (m.Z e t x)) = 0 from
      funext fun i => hf hd i t x hx)).trans (map_zero _)

variable {a p s : Glyph κ ι}

/-- Gain one derivative by factoring the principal symbol. -/
lemma Level.cut {k : ℕ} (hy : m.Level e y) (ha : Lead k j p a) (hp : PSym m.L 302 j p)
    (hv : m.Vanishes e p) :
    (Scl κ).ContOn (-j) (hit a y) m.span := by
  obtain ⟨_, hb, eq, _⟩ := factor (k := 301) hp (by decide) hv
  have h := (hb.quant m.pos).lead
  have hA := (m.mod_stamp (ι := ι) e).lead
  have hc := h.cat hA
  rw [sub_add_cancel] at hc
  have he := (ha.weak.sub hc.weak).drop (fun t z hz => sub_eq_zero.mpr (eq t z hz))
  rw [show -j = -1-(j-1) by ring]
  exact hy.split ha.order h.order (he.curve hy.low) (h.order.curve hy.high)

/-- Gain two derivatives. Factor the principal symbol as above.
The coefficient vanishes on the radial set, so we can gain again on
its action. The bracket contribution vanishes there too, so on the
remainder we also gain again. -/
lemma Twice.improve (hy : m.Twice e y) (ha : Two 1 p s a)
    (hp : PSym m.L 304 1 p) (hs : PSym m.L 302 0 s)
    (hf : m.Flat e p) (hv : m.Vanishes e p) (hw : m.Vanishes e s) :
    (Scl κ).ContOn 0 (hit a y) m.span := by
  obtain ⟨b, hb, eq, hf'⟩ := factor (k := 303) hp (by decide) hv
  rw [sub_self] at hb
  have h := ((hb.lower (by decide)).quant m.pos).two
  have hA := (m.mod_stamp (ι := ι) e).two
  have hc := h.cat hA
  simp only [mm_zero, zero_mm, zero_add] at hc
  have he := (ha.sub hc).drop (fun t z hz => sub_eq_zero.mpr (eq t z hz))
  rw [sub_self] at he
  have hbV := hf' hf
  have hbS : PSym m.L 302 0 (bit b (m.atomsUp e ι)) := by
    simpa using hb.bit (d := 302) ((m.atomsUp_ok e).lower (by decide))
  have he' := hy.toLevel.cut he (hs.sub hbS) (fun t x hx => sub_eq_zero.mpr
    ((hw t x hx).trans (m.atoms_bit e (hb.lower (by decide)) hbV t x hx).symm))
  rw [← neg_zero]
  exact hy.toLevel.split ha.order h.order he' (hy.next.cut h.lead (hb.lower (by decide)) hbV)

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
