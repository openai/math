module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Model
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.TransmitBasic
import OAI.MathematicalPhysics.NewtonianGravity.Est
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Filter Symp Transmit
open scoped ContDiff Topology

variable {a b : Mode} {n N : ℕ} [NeZero n] [NeZero N]

/-- One cycle in either direction. -/
def Dyn.lap (D : Dyn n) (rev : Bool) : P4 ≃ P4 := D.walk rev 0 n

omit [NeZero n] in
theorem Dyn.lap_false (D : Dyn n) : D.lap false = D.full := rfl

omit [NeZero n] in
theorem Dyn.lap_true (D : Dyn n) : D.lap true = D.full.symm := D.full_rev.symm

/-- Acceptable coefficients (for sync, mirror or free mode).
The weights are allowed to depart from 1 even at the sync stage,
to accommodate perturbations when arranging the transmission factors. -/
structure Admissible (a : Mode) (D : Dyn n) : Prop where
  good : D.Good
  zero : D.b = 0
  positive (ha : a ≠ .free) (i) : 0 < D.t i
  same (ha : a = .mirror) (i) : D.A i = D.A 0

theorem admissible_near_base (ha : a ≠ .stagger) (A : ℝ) :
    ∀ᶠ p in 𝓝 (base n A), Admissible a (a.dyn p) := by
  have e : ∀ᶠ p in 𝓝 (base n A), ∀ i, 0 < (a.dyn p).t i :=
    eventually_all.mpr fun i =>
      ((a.coeff_base A).t i).continuousAt.eventually_const_lt (by simp)
  exact e.mono fun p hp =>
    ⟨fun i => (hp i).ne', ite_eq_right ha, fun _ => hp,
      fun h i => by simp only [Mode.dyn, ite_eq_left h]⟩

theorem Admissible.coeff {D : Dyn n} (ha : Admissible a D) :
    Coeff (fun t => { D with t }) D.t :=
  ⟨ha.good, fun _ => contDiffAt_const, fun i =>
    (ContinuousLinearMap.proj i : (ZMod n → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt,
    contDiffAt_const, contDiffAt_const⟩

private theorem Admissible.eventually {D : Dyn n} (ha : Admissible a D) :
    ∀ᶠ t in 𝓝 D.t, Admissible a { D with t } := by
  have ep : ∀ᶠ t in 𝓝 D.t, a ≠ .free → ∀ i, 0 < t i := by
    by_cases h : a ≠ .free
    · exact (eventually_all.mpr fun i =>
        (ha.coeff.t i).continuousAt.eventually_const_lt (ha.positive h i)).mono fun _ ht _ => ht
    · exact .of_forall fun _ hh => (h hh).elim
  exact (ep.and ha.coeff.eventually).mono fun _ ht => ⟨ht.2.good, ha.zero, ht.1, ha.same⟩

open Drive

/-- Fixed data for implementing one arrow. -/
structure Setup (a : Mode) (n : ℕ) (b : Mode) (N : ℕ) [NeZero n] [NeZero N]
    extends Contacts a n b N where
  D : Dyn N
  via : ZMod N → Connector (Par n) Q
  offset : ZMod N → ℤ
  factor : ZMod N → ℝ

namespace Setup

variable (X : Setup a n b N)

/-- Factor from the dwell offsets. -/
def extra (i : ZMod N) := (X.S.r ^ 2) ^ X.offset i

/-- Setup ready to approximate its target `D`, the possibly tweaked
cycle: the connector `via i` and `offset i` together give
the desired link weight for each i. -/
structure Sound : Prop where
  arrow : Arrow a n b N
  contact : X.toContacts.Good
  transmit : TransmissionAt X.S
  admissible : Admissible b X.D
  loop (i) : X.Loop (X.via i) (X.factor i)
  weight (i) :
    X.extra i * X.a i false * X.factor i * X.a (i+1) true = X.g * X.D.t i

/-- Given admissible coefficients in the targeted mode of an arrow of the
cascade, we can tweak the weights arbitrarily little such that there is
a setup for approximating the resulting cycle. -/
theorem arrange (T : Transmission) (I : DriveSpec) (har : Arrow a n b N)
    {D : Dyn N} (ha : Admissible b D) :
    ∃ᶠ t in 𝓝 D.t, ∃ X : Setup a n b N, X.D = { D with t } ∧ X.Sound := by
  obtain ⟨Y, hy⟩ := I har
  let s i := {t | ∃ L f, ∃ k : ℤ, Y.Loop L f ∧
    (Y.S.r ^ 2) ^ k * Y.a i false * f * Y.a (i+1) true = Y.g * t}
  have dense (i) (t : ℝ) (ht : t ≠ 0) (hp : b ≠ .free → 0 < t) :
      t ∈ closure (s i) := by
    let c := Y.a i false * Y.a (i+1) true / Y.g
    have hc : 0 < c := div_pos (mul_pos_of_neg_of_neg (hy.a_neg ..) (hy.a_neg ..)) hy.g_pos
    have maps : Set.MapsTo (c * ·) Y.factors (s i) := by
      rintro _ ⟨L, f, k, hl, rfl⟩
      exact ⟨L, f, k, hl, by unfold c; est [hy.g_pos]⟩
    rw [← mul_div_cancel₀ t hc.ne']
    exact maps.closure (continuous_const.mul continuous_id)
      (hy.dense (div_ne_zero ht hc.ne') fun h => div_pos (hp h) hc)
  have hc : D.t ∈ closure (Set.univ.pi s) := by
    rw [closure_pi_set]
    exact fun i _ => dense i _ (ha.good i) (fun h => ha.positive h i)
  refine ((mem_closure_iff_frequently.mp hc).and_eventually ha.eventually).mono ?_
  rintro t ⟨ht, ha⟩
  choose L f k hl hw using fun i => ht i trivial
  exact ⟨⟨Y, { D with t }, L, k, f⟩, rfl, har, hy, T.forSaddle hy.valid, ha, hl, hw⟩

/-! ## Dwell times -/

def dwell (i : ZMod N) (m : ℕ) := ((m : ℤ) + X.offset i).toNat

/-- Number of old laps for one link. -/
def len (rev : Bool) (i : ZMod N) (m : ℕ) := 2 * X.dwell (edge rev i) m

/-- Scale for positions in this arrow. -/
def r (m : ℕ) := (X.S.r ^ m)^2

private theorem dwell_cast (i) :
    ∀ᶠ m in atTop, (X.dwell i m : ℤ) = (m : ℤ) + X.offset i :=
  (eventually_ge_atTop (-X.offset i).toNat).mono fun m hm =>
    Int.toNat_of_nonneg (by omega)

private theorem dwell_tends (i) : Tendsto (X.dwell i) atTop atTop := by
  refine tendsto_atTop.mpr fun k =>
    ((X.dwell_cast i).and (eventually_ge_atTop (k-X.offset i).toNat)).mono ?_
  rintro m ⟨he, hm⟩
  omega

theorem len_pos (rev i) : ∀ᶠ m in atTop, 0 < X.len rev i m :=
  ((X.dwell_tends _).eventually (eventually_gt_atTop 0)).mono fun _ =>
    Nat.mul_pos (by decide : 0 < 2)

private theorem dwell_pow (i) {c : ℝ} (h : c ≠ 0) :
    ∀ᶠ m in atTop, c ^ (X.dwell i m) = c ^ m * c ^ X.offset i := by
  refine (X.dwell_cast i).mono fun m he => ?_
  rw [← zpow_natCast, he, zpow_add₀ h, zpow_natCast]

private theorem cast_pow_tends {c : ℝ} (hp : 0 < c) (hl : c < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) * c^m) atTop (𝓝 0) := by
  simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hp.le hl

private theorem dwell_decay (i) {c : ℝ} (hp : 0 < c) (hl : c < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) * c ^ (X.dwell i m)) atTop (𝓝 0) := by
  have h := (cast_pow_tends hp hl).mul_const (c ^ X.offset i)
  rw [zero_mul] at h
  refine h.congr' ((X.dwell_pow i hp.ne').mono fun m hm => ?_)
  simp only [hm, mul_assoc]

private theorem dwell_slow (i) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hs : Tendsto (fun m : ℕ => (m : ℝ) * f m) atTop (𝓝 0)) :
    Tendsto (fun m => (X.dwell i m : ℝ) * f m) atTop (𝓝 0) := by
  have h := hs.add (hf.const_mul (X.offset i : ℝ))
  rw [mul_zero, add_zero] at h
  refine h.congr' ((X.dwell_cast i).mono fun m hm => ?_)
  have he : (X.dwell i m : ℝ) = m + X.offset i := by exact_mod_cast hm
  simp only [he, add_mul]

namespace Sound
variable {X : Setup a n b N} (h : X.Sound)
include h

theorem rho_pos : 0 < X.S.r := h.contact.valid.pos

theorem rho_lt : X.S.r < 1 := h.contact.valid.lt

theorem rho_tends : Tendsto (fun m : ℕ => X.S.r ^ m) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h.rho_pos.le h.rho_lt

theorem r_pos (m) : 0 < X.r m := pow_pos (pow_pos h.rho_pos m) 2

theorem r_tends : Tendsto X.r atTop (𝓝 0) := by
  unfold r
  simpa only [zero_pow (by decide : 2 ≠ 0)] using h.rho_tends.pow 2

theorem r_decay : Tendsto (fun m : ℕ => (m : ℝ) * X.r m) atTop (𝓝 0) := by
  simpa only [r, sq, mul_assoc, mul_zero] using
    (cast_pow_tends h.rho_pos h.rho_lt).mul h.rho_tends

private theorem r_ratio (i) :
    ∀ᶠ m in atTop, X.S.r^(2 * X.dwell i m) = X.r m * X.extra i := by
  refine (X.dwell_pow i (pow_pos h.rho_pos 2).ne').mono fun m hm => ?_
  rw [pow_mul, hm, r, ← pow_mul, Nat.mul_comm 2 m, pow_mul]
  rfl

end Sound

/-! ## Heads -/

omit [NeZero n] [NeZero N] in
@[elab_as_elim]
theorem ends {P : Bool → ZMod N → Prop} (fwd : ∀ i, P false i)
    (bwd : ∀ i, P true (i+1)) (rev i) : P rev i := by
  cases rev with
  | false => exact fwd i
  | true => simpa only [sub_add_cancel] using bwd (i-1)

/-- Link raw momenta (forward order, physical signs). -/
def pair (i : ZMod N) (m : ℕ) :=
  double X.S (X.station i false) (X.via i) (X.station (i+1) true) (X.dwell i m)

/-- The head of an oriented link: required momentum at the starting end
with a sign (negative for backward). -/
def head (rev : Bool) (i : ZMod N) (m : ℕ) (p : Par n) (x y : Q) : Q :=
  if rev then -(X.pair (i-1) m p (y, x)).2 else (X.pair i m p (x, y)).1

theorem head_fwd (i m p x y) :
    X.head false i m p x y = (X.pair i m p (x, y)).1 := rfl

theorem head_bwd (i m p x y) :
    X.head true (i+1) m p x y = -(X.pair i m p (y, x)).2 := by
  simp only [head, ite_true, add_sub_cancel_right]

/-- The limiting head. -/
def headLim (rev : Bool) (i : ZMod N) (p : Par n) (x : Q) : Q :=
  side rev (X.v i rev p x)

/-- Contact chart. -/
def enter (i : ZMod N) (p : Par n) := (a.dyn p).enter (X.phase i)

end Setup

/-! ### Rates for smooth convergence -/

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth convergence with rate o(1/m). -/
structure Rapid (x : E) (f : ℕ → E → F) (g : E → F) : Prop where
  conv : CConv ω atTop x f g
  rate : CConv ω atTop x (fun (m : ℕ) y => (m : ℝ) • (f m y - g y)) (fun _ => 0)

namespace Rapid

variable {x : E} {f f' : ℕ → E → F} {g g' : E → F}

theorem congr (h : Rapid x f g)
    (hf : ∀ᶠ z in atTop ×ˢ 𝓝 x, f' z.1 z.2 = f z.1 z.2)
    (hg : g' =ᶠ[𝓝 x] g) : Rapid x f' g' := by
  refine ⟨h.conv.congr hf hg, h.rate.congr ?_ .rfl⟩
  refine (hf.and (tendsto_snd.eventually hg)).mono fun z hz => ?_
  simp only [hz.1, hz.2]

theorem fixed (h : ContDiffAt ℝ ω g x) : Rapid x (fun _ => g) g :=
  ⟨cConv_fixed (h.eventually (by simp)), by simp only [sub_self, smul_zero]; exact cConv_zero⟩

theorem prod {p : ℕ → E → G} {q : E → G} (h : Rapid x f g) (h' : Rapid x p q) :
    Rapid x (fun m y => (f m y, p m y)) (fun y => (g y, q y)) :=
  ⟨h.conv.prodMk h'.conv, (h.rate.prodMk h'.rate : _)⟩

theorem pi {J : Type} [Fintype J] {f : ℕ → E → J → F} {g : E → J → F}
    (h : ∀ j, Rapid x (fun m y => f m y j) (fun y => g y j)) :
    Rapid x f g :=
  ⟨.pi fun j => (h j).conv, .pi fun j => (h j).rate⟩

theorem clm (h : Rapid x f g) (L : F →L[ℝ] G) :
    Rapid x (fun m y => L (f m y)) (fun y => L (g y)) :=
  ⟨h.conv.clm L, by simpa only [map_zero, map_smul, map_sub] using h.rate.clm L⟩

theorem neg (h : Rapid x f g) :
    Rapid x (fun m y => -f m y) (fun y => -g y) :=
  h.clm (-(ContinuousLinearMap.id ℝ F))

theorem add (h : Rapid x f g) (h' : Rapid x f' g') :
    Rapid x (fun m y => f m y + f' m y) (fun y => g y + g' y) :=
  (h.prod h').clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem pre [FiniteDimensional ℝ G] {z : G} {p : G → E}
    (h : Rapid (p z) f g) (hp : ContDiffAt ℝ ω p z) :
    Rapid z (fun m y => f m (p y)) (fun y => g (p y)) :=
  have a := (fixed hp).conv
  ⟨(a.post h.conv : _), (a.post h.rate : _)⟩

theorem diffs (h : Rapid x f g) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2 :=
  h.conv.eventually_contDiffAt.mono fun _ hz => hz.differentiableAt (by simp)

theorem diff (h : Rapid x f g) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
  (h.conv.contDiffAt.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by simp)

protected theorem fderiv (h : Rapid x f g) :
    Rapid x (fun m => fderiv ℝ (f m)) (fderiv ℝ g) := by
  refine ⟨h.conv.fderiv le_top, (h.rate.fderiv le_top).congr ?_ ?_⟩
  · filter_upwards [h.diffs, tendsto_snd.eventually h.diff] with z hf hg
    rw [← fderiv_sub hf hg]
    exact (fderiv_const_smul (hf.sub hg) (z.1 : ℝ)).symm
  · rw [fderiv_fun_const]; exact .rfl

theorem right {x : E × F} {f : ℕ → E × F → G} {g : E × F → G}
    (h : Rapid x f g) :
    Rapid x (fun m y => fderiv ℝ (fun z => f m (y.1, z)) y.2)
      (fun y => fderiv ℝ (fun z => g (y.1, z)) y.2) :=
  (h.fderiv.clm ((ContinuousLinearMap.inr ℝ E F).precomp G)).congr
    (h.diffs.mono fun _ hz => partial_right hz)
    (h.diff.mono fun _ hz => partial_right hz)

private theorem of_faster [FiniteDimensional ℝ E] {r : ℕ → ℝ}
    (hr : ∀ m, r m ≠ 0)
    (ht : Tendsto (fun m : ℕ => (m : ℝ) * r m) atTop (𝓝 0))
    (hc : CConv ω atTop x f g)
    (hd : CConv ω atTop x (fun m y => (r m)⁻¹ • (f m y - g y)) (fun _ => 0)) :
    Rapid x f g := by
  refine ⟨hc, ((cConv_const ht).smul hd).congr (.of_forall fun z => ?_) ?_⟩
  · simp only [smul_smul, mul_inv_cancel_right₀ (hr _)]
  · exact .of_forall fun _ => (zero_smul ℝ _).symm

end Rapid

end

/-! ### Asymptotics for routed links -/

namespace Setup

def joint (X : Setup a n b N) := (X.S.p0, X.q, X.q)

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

private theorem route (i) :
    DoubleInfo X.S (X.station i false) X.q (X.via i) (X.station (i+1) true) X.q :=
  h.transmit.via (h.contact.branch ..) (h.loop i).transverse (h.contact.branch ..)

private theorem rapid_pair (i) :
    Rapid X.joint (fun m z => X.pair i m z.1 z.2)
      (fun z => (X.v i false z.1 z.2.1, X.v (i+1) true z.1 z.2.2)) := by
  obtain ⟨c, hc, hc'⟩ := exists_between h.rho_lt
  have hp := h.rho_pos.trans hc
  exact Rapid.of_faster (fun _ => pow_ne_zero _ hp.ne') (X.dwell_decay i hp hc')
    ((h.route i).conv.reindex (X.dwell_tends i))
    (((h.route i).rate hc hc').reindex (X.dwell_tends i))

theorem rapid_head (rev i) :
    Rapid X.joint (fun m z => X.head rev i m z.1 z.2.1 z.2.2)
      (fun z => X.headLim rev i z.1 z.2.1) := by
  induction rev, i using ends with
  | fwd i => exact (h.rapid_pair i).clm (.fst ..)
  | bwd i =>
    simp only [head_bwd]
    exact (Rapid.pre (z := X.joint) (p := fun z => (z.1, z.2.2, z.2.1))
      ((h.rapid_pair i).clm (.snd ..)).neg
      (contDiffAt_fst.prodMk (contDiffAt_snd.snd.prodMk contDiffAt_snd.fst)) : _)

end Sound
end Setup

omit [NeZero n] in
theorem lap_back {D : Dyn n} {k} {z w : P4}
    (h : D.full^[k] z = w) : (D.lap true)^[k] w = z := by
  rw [D.lap_true, ← h]
  exact (Function.LeftInverse.iterate D.full.left_inv k) z

namespace Setup

variable (X : Setup a n b N)

/-- Trajectory for a routed link. -/
def Traj (rev : Bool) (i : ZMod N) (m : ℕ) (p : Par n) (x y : Q) : Prop :=
  ((a.dyn p).lap rev)^[X.len rev i m] (X.enter i p (x, side rev (X.head rev i m p x y))) =
    X.enter (i + sign rev 1) p (y, side (!rev) (X.head (!rev) (i + sign rev 1) m p y x))

private theorem joint_flip :
    Tendsto (Prod.map id (fun z => (z.1, z.2.2, z.2.1)))
      ((atTop : Filter ℕ) ×ˢ 𝓝 X.joint) (atTop ×ˢ 𝓝 X.joint) :=
  tendsto_id.prodMap
    (continuous_fst.prodMk (continuous_snd.snd.prodMk continuous_snd.fst)).continuousAt

/-- Map between contacts, forward. -/
private def transport (i) (m) (p) :=
  (X.enter (i+1) p).symm ∘ (a.dyn p).full^[X.len false i m] ∘ X.enter i p

private theorem transport_zip (i m) {p : Par n} (hz : p.2 = 0) (z w) :
    X.transport i m p (zip z w) = zip (X.transport i m p z) (X.transport i m p w) := by
  have hb : (a.dyn p).b = 0 := by simp only [Mode.dyn, hz, ite_self]
  have hc : (a.dyn p).c = 0 := by simp only [Mode.dyn, hz, ite_self]
  simp only [transport, Function.comp_apply, Dyn.full, ← Dyn.walk_mul, enter, Dyn.enter,
    Dyn.symm_walk, Dyn.walk_zip _ _ _ hb hc]

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

private theorem gen (i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint,
      Generates (X.transport i z.1 z.2.1) (X.pair i z.1 z.2.1) z.2.2 := by
  have he := ((X.dwell_tends i).prodMap tendsto_id).eventually (h.route i).gen
  simp only [passage, h.contact.f_eq] at he
  exact he

theorem traj (rev i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint, X.Traj rev i z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  induction rev, i using ends with
  | fwd i =>
    refine (h.gen i).mono fun z hz => ?_
    simp only [Traj, sign_false, Nat.cast_one, Bool.not_false, head_fwd, head_bwd, side_true,
      neg_neg]
    exact (X.enter _ _).symm_apply_eq.mp hz.spans
  | bwd i =>
    refine (X.joint_flip.eventually (h.gen i)).mono fun z hz => ?_
    simp only [Traj, len, edge_true, add_sub_cancel_right, sign_true, Nat.cast_one,
      add_neg_cancel_right, Bool.not_true, head_fwd, head_bwd, side_true, neg_neg]
    exact lap_back ((X.enter _ _).symm_apply_eq.mp hz.spans)

end Sound
end Setup

/-! ### The pure derivatives -/

def e₂ : Q := !₂[0, 1]

/-- Properties of the momentum as one position varies with the other frozen. -/
structure PinGood (c : ℝ) (f : Q → Q) (x : Q) : Prop where
  diff : DifferentiableAt ℝ f x
  sym : adj (fderiv ℝ f x) = fderiv ℝ f x
  off (hc : c = 0) : fderiv ℝ f x e₂ 0 = 0

namespace PinGood

variable {c : ℝ} {x : Q} {f g : Q → Q}

theorem add (h : PinGood c f x) (h' : PinGood c g x) :
    PinGood c (fun y => f y + g y) x := by
  refine ⟨h.diff.add h'.diff, ?_, fun hc => ?_⟩
  · rw [fderiv_fun_add h.diff h'.diff, adj_add, h.sym, h'.sym]
  · simp only [fderiv_fun_add h.diff h'.diff, add_apply, PiLp.add_apply,
      h.off hc, h'.off hc, add_zero]

theorem neg (h : PinGood c f x) : PinGood c (fun y => -f y) x := by
  refine ⟨h.diff.neg, ?_, fun hc => ?_⟩
  · rw [fderiv_fun_neg, adj_neg, h.sym]
  · simp only [fderiv_fun_neg, neg_apply, PiLp.neg_apply, h.off hc, neg_zero]

theorem smul (h : PinGood c f x) (s : ℝ) : PinGood c (fun y => s • f y) x := by
  refine ⟨h.diff.const_smul s, ?_, fun hc => ?_⟩
  · rw [fderiv_fun_const_smul h.diff, adj_smul, h.sym]
  · simp only [fderiv_fun_const_smul h.diff, smul_apply, PiLp.smul_apply,
      h.off hc, smul_zero]

end PinGood

private def proj₀ : Op Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, 0]
      map_add' := fun _ _ => ext₂ rfl (add_zero 0).symm
      map_smul' := fun s _ => ext₂ rfl (mul_zero s).symm }

private theorem off_zero (A : Op Q) (h : ∀ u, A (proj₀ u) = proj₀ (A u)) :
    A e₂ 0 = 0 :=
  have he : proj₀ e₂ = 0 := ext₂ rfl rfl
  have hz : proj₀ (A e₂) = 0 := by rw [← h, he, map_zero]
  congrArg (fun x : Q => x 0) hz

private theorem pin_good {c : ℝ} {f g : P4 → P4} {x : P4}
    (h : Generates f g x)
    (hz : c = 0 → ∀ z w, f (zip z w) = zip (f z) (f w)) :
    PinGood c (fun q => (g (q, x.2)).1) x.1 ∧
    PinGood c (fun q => (g (x.1, q)).2) x.2 := by
  have commute (hc : c = 0) :
      Function.Commute (dv f (x.1, (g x).1)) (Prod.map proj₀ proj₀) := by
    have eq (u v : Q) : v + proj₀ (u-v) = zipQ u v :=
      ext₂ (add_sub_cancel (v 0) (u 0)) (add_zero _)
    have e (z w : P4) : w + (proj₀.prodMap proj₀) (z-w) = zip z w :=
      Prod.ext (eq ..) (eq ..)
    exact comm_dv_of_zip (proj₀.prodMap proj₀) (h.differentiable _) fun z w => by
      rw [e, e, hz hc]
  constructor
  · refine ⟨?_, h.left, fun hc =>
      off_zero _ (h.left_comm proj₀ (map_zero _) (commute hc))⟩
    exact (h.diff.comp _ (differentiableAt_id.prodMk (differentiableAt_const x.2))).fst
  · refine ⟨?_, h.right, fun hc =>
      off_zero _ (h.right_comm proj₀ (map_zero _) (commute hc))⟩
    exact (h.diff.comp _ ((differentiableAt_const x.1).prodMk differentiableAt_id)).snd

namespace Setup

variable (X : Setup a n b N)

theorem Sound.head_good {X : Setup a n b N} (h : X.Sound) (rev i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint, PinGood z.2.1.2
      (fun x => X.head rev i z.1 z.2.1 x z.2.2.2) z.2.2.1 := by
  induction rev, i using ends with
  | fwd i => exact (h.gen i).mono fun z hz => (pin_good hz (X.transport_zip _ _)).1
  | bwd i =>
    refine (X.joint_flip.eventually (h.gen i)).mono fun z hz => ?_
    simp only [head_bwd]
    exact (pin_good hz (X.transport_zip _ _)).2.neg

/-! ### The mixed derivative -/

/-- Forward limit of the cross derivative divided by `g r`. -/
def forward (i : ZMod N) (z : P4) : Op Q :=
  (X.extra i / X.g) •
    (adj (ampD X.S false (X.station i false) X.S.p0 z.1)).comp
      ((beta X.S (X.via i)).comp (ampD X.S true (X.station (i+1) true) X.S.p0 z.2))

def mixed (rev : Bool) (i : ZMod N) (z : P4) : Op Q :=
  if rev then adj (X.forward (i-1) z.swap) else X.forward i z

namespace Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

theorem mixed_center (rev i) : X.mixed rev i (X.q, X.q) = X.D.t (edge rev i) • 1 := by
  have fw (i) : X.forward i (X.q, X.q) = X.D.t i • 1 := by
    simp only [forward, h.contact.amp_slope, adj_smul, adj_one, (h.loop i).factor]
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
      smul_smul]
    exact congrArg (· • z) (by est [h.weight i, h.contact.g_pos])
  cases rev
  · exact fw i
  · change adj (X.forward _ (X.q, X.q)) = _
    rw [fw, adj_smul, adj_one, edge_true]

variable {p : ℕ → Par n} (hp : Tendsto p atTop (𝓝 X.S.p0))
  (hs : Tendsto (fun m : ℕ => (m : ℝ) * ‖p m - X.S.p0‖) atTop (𝓝 0))
include hp hs

private theorem forward_conv (i) :
    CConv ω atTop (X.q, X.q)
      (fun m z => (X.g * X.r m)⁻¹ • cross (X.pair i m (p m)) z) (X.forward i) := by
  have hr : Tendsto (fun m => ‖p m - X.S.p0‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hp.sub_const X.S.p0).norm
  have hm := (h.route i).mixed h.contact.block (X.dwell_tends i) hp (X.dwell_slow i hr hs)
  have hc := (cConv_const (tendsto_const_nhds (x := X.extra i / X.g))).smul hm
  refine hc.congr ?_ (.of_forall fun _ => rfl)
  refine (tendsto_fst.eventually (h.r_ratio i)).mono ?_
  rintro ⟨m, z⟩ he
  rw [smul_smul]
  have hv : 0 < X.S.r ^ (2 * X.dwell i m) := pow_pos h.rho_pos _
  have eq : (X.g * X.r m)⁻¹ =
      (X.extra i / X.g) * (X.S.r ^ (2 * X.dwell i m))⁻¹ := by
    est [hv, he, h.contact.g_pos, h.r_pos m]
  exact congrArg (· • cross (X.pair i m (p m)) z) eq

/-- Smooth convergence of the mixed derivative after scaling. -/
theorem mixed_conv (rev i) :
    CConv ω atTop (X.q, X.q)
      (fun m z => (X.g * X.r m)⁻¹ • fderiv ℝ (X.head rev i m (p m) z.1) z.2)
      (X.mixed rev i) := by
  induction rev, i using ends with
  | fwd i => exact h.forward_conv hp hs i
  | bwd i =>
    have c := ((cConv_id (x := (X.q, X.q))).snd.prodMk cConv_id.fst).post (h.forward_conv hp hs i)
    refine (c.clm adjL).congr ?_ ?_
    · have ht : Tendsto (fun z => (z.1, p z.1, z.2.2, z.2.1))
          (atTop ×ˢ 𝓝 (X.q, X.q)) (atTop ×ˢ 𝓝 X.joint) :=
        tendsto_fst.prodMk ((hp.comp tendsto_fst).prodMk_nhds
          (tendsto_snd.snd_nhds.prodMk_nhds tendsto_snd.fst_nhds))
      refine (ht.eventually (h.gen i)).mono ?_
      rintro ⟨m, z⟩ hg
      simp only [show X.head true (i+1) m (p m) z.1 =
        fun y => -(X.pair i m (p m) (y, z.1)).2 from funext fun _ => X.head_bwd ..,
        adjL_apply, adj_smul, fderiv_fun_neg]
      exact congrArg (_ • ·) ((neg_eq_iff_eq_neg).mpr hg.mixed)
    · exact .of_forall fun z => by simp only [mixed, ite_true, add_sub_cancel_right]; rfl

end Sound
end Setup

/-! ## Symmetries of routed links

Away from the initial staggered stage, interchange always commutes.
For the first two arrows we have the corresponding *reversal*. In
particular we get both symmetries on the second arrow. These will
be used in the tuning equations.
-/

theorem swap_cont : Continuous swap := swapL.continuous

namespace Setup.Sound

variable {X : Setup a n b N} (h : X.Sound)
include h

private theorem comm (ha : a ≠ .stagger) (i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint,
      X.pair i z.1 z.2.1 (swapPhase z.2.2) = swapPhase (X.pair i z.1 z.2.1 z.2.2) := by
  let R : Mirror (Par n) Q := ⟨fun _ => swapPhase, swap, swap⟩
  have hb (p : Par n) : (a.dyn p).b = 0 := ite_eq_right ha
  have act : Acts X.S false R := by
    refine ⟨?_, ?_, swap_cont, swap_cont⟩
    · exact (swapPhase_isChart.contDiff (k := 1)).continuous.comp continuous_snd
        |>.continuousAt
    · rw [h.contact.f_eq]
      exact .of_forall fun p z => ((a.dyn p).full_swap (hb p) z).symm
  have station (i rev) :
      Mirrors X.S R rev rev (X.station i rev) X.q (X.station i rev) := by
    have he : R.pos X.q = X.q := h.contact.center
    refine ⟨h.contact.branch .., he.symm ▸ ?_, ?_, ?_⟩
    · exact h.contact.branch ..
    · exact .of_forall fun p z => ((a.dyn p).enter_swap _ (hb p) z).symm
    · rw [he]
      exact h.contact.momentum ..
  have loop : MirrorsConnector X.S R (X.via i) (X.via i) := by
    have hl := h.loop i
    refine ⟨hl.transverse, hl.transverse, ?_, hl.center, hl.momentum⟩
    rw [hl.chart]
    exact .of_forall fun _ _ => rfl
  have he := h.transmit.double_comm act (station i false) loop (station (i+1) true)
  exact (((X.dwell_tends i).prodMap tendsto_id).eventually he : _)

theorem head_comm (ha : a ≠ .stagger) (rev i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint,
      X.head rev i z.1 z.2.1 (swap z.2.2.1) (swap z.2.2.2) =
        swap (X.head rev i z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  induction rev, i using ends with
  | fwd i => exact (h.comm ha i).mono fun _ he => congrArg Prod.fst he
  | bwd i =>
    refine (X.joint_flip.eventually (h.comm ha i)).mono fun _ he => ?_
    rw [head_bwd, head_bwd, swap_neg]
    exact congrArg Neg.neg (congrArg Prod.snd he)

omit h [NeZero n] [NeZero N] in
private theorem first_arrows (ha : Arrow a n b N) (hb : b ≠ .free) : n = 1 := by
  cases ha <;> first | rfl | exact (hb rfl).elim

private theorem reverse (hb : b ≠ .free) (i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint,
      X.pair i z.1 z.2.1 (swap z.2.2.2, swap z.2.2.1) =
      let w := X.pair i z.1 z.2.1 z.2.2
      (-swap w.2, -swap w.1) := by
  obtain rfl := first_arrows h.arrow hb
  let R : Mirror (Par 1) Q := ⟨fun _ => revPhase, swap, fun p => -swap p⟩
  have act : Acts X.S true R := by
    refine ⟨?_, ?_, swap_cont, swap_cont.neg⟩
    · exact (revPhase_isChart.contDiff (k := 1)).continuous.comp continuous_snd
        |>.continuousAt
    · rw [h.contact.f_eq]
      exact .of_forall fun p => (a.dyn p).full_reversible
  have hz : R.mom 0 = 0 := by
    change -swapL 0 = 0
    rw [map_zero, neg_zero]
  have station (i rev j rev') :
      Mirrors X.S R rev rev' (X.station i rev) X.q (X.station j rev') := by
    have he : R.pos X.q = X.q := h.contact.center
    refine ⟨h.contact.branch .., he.symm ▸ ?_, ?_, ?_⟩
    · exact h.contact.branch ..
    · have zero (i) : X.phase i = 0 := Subsingleton.elim ..
      simp only [Contacts.station, zero, Dyn.enter_zero]
      exact .of_forall fun _ _ => rfl
    · simp only [Contacts.station, he, h.contact.symmetric hb, hz]
  have loop : MirrorsConnector X.S R (X.via i) (X.via i) := by
    have hl := h.loop i
    refine ⟨hl.transverse, hl.transverse, ?_, hl.center, ?_⟩
    · rw [hl.chart]
      exact .of_forall fun _ _ => rfl
    · rw [hl.symmetric hb, hz]
  have he := h.transmit.double_rev act (station i _ (i+1) _) loop (station (i+1) _ i _)
  exact (((X.dwell_tends i).prodMap tendsto_id).eventually he : _)

theorem head_reverse (hb : b ≠ .free) (rev i) :
    ∀ᶠ z in atTop ×ˢ 𝓝 X.joint,
      X.head rev i z.1 z.2.1 (swap z.2.2.1) (swap z.2.2.2) =
        swap (X.head (!rev) (i + sign rev 1) z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  induction rev, i using ends with
  | fwd i =>
    refine (X.joint_flip.eventually (h.reverse hb i)).mono fun _ he => ?_
    simp only [sign_false, Nat.cast_one, Bool.not_false, head_bwd, swap_neg]
    exact congrArg Prod.fst he
  | bwd i =>
    refine (h.reverse hb i).mono fun _ he => ?_
    simp only [sign_true, Nat.cast_one, add_neg_cancel_right, Bool.not_true, head_bwd]
    exact neg_eq_iff_eq_neg.mpr (congrArg Prod.snd he)

end Setup.Sound

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
