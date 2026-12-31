module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light.Play
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.PrismEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery.Develop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Solder.Solder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Stage.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Polar.Reef.Loom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps

/-!
# Synchronizing PRS WKB expansions

See PRS IV.D, in particular "Introducing a port of zero strength".
We give a direct all-orders variant of this step suited to a path
built using gain interpolation in discrete geometries (the
"theaters"); no continuous blend is needed.

In particular the result at an endpoint
of a change-over needs to agree (up to negligible errors) with the one
used on the other side. Here, out of a completed expansion in one
theater (one vertex), we make an expansion with the same effect in
another theater that plays together two distinct families
(Solder handles a key part: adapting the exterior expansion).
The theater gains new slots: passive at this parameter, but even these
have to be solved across their foci so the new track can be used
just like any other one.

* `Letter` reads phase corrections (see below).
* At a passive slot, the exterior mean fields already give solutions
  on the slot; we use `Loom` to complete the phases. Active slots can just
  inherit from the old theater, exactly. We get a phase letter at each slot.
* `Fuse.relight` solves for an exterior phase, respecting these letters
  and staying quiet on the old aperture.
* `carry` gives the iteration, with `Sync` through all orders.
* `Compare.close` shows the two evaluations, at corresponding high-enough
  stages of expansion, agree to every order. It takes care of the small change
  to the wavelength between the theaters.

## Phase letters

At the interface of the interior and exterior constructions the
prescribed phase increments are normally produced in response to
a defect read from overlap fields. Here we extract such increments from
*solutions*, in order to complete the exterior phase when synchronizing
already-constructed expansions. In particular this allows passive slots:
the exterior expansion gives an interior mean field; the interior solution
gives the outgoing (and incoming!) phase increment that we must use.

A `Letter` specifies agreement on the overlap fields after a log-polynomial
increment of the phase. Its coefficient solves exactly the transport
equation required by the exterior construction (`Letter.phase`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Ultra Stab Stab.Laser
open Filter WJ Stab.Laser.GlobalK Stab.Laser.Ray Stab.Laser.Polar Stab.Laser.Polar.Reef
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
open EAlg Stab.Laser.Polar.Shop

/-- Increment only the phase. -/
def correct (q : Inlet) (n : ℕ) (Y : ℝ → View) (ψ : ℝ → Phases) (b : ℝ) : View :=
  ((Y b).1, (fun x => (Y b).2.1 x + b ^ n * ψ (Real.log b) (Games.leg q x) x), (Y b).2.2)

/-- The phase correction needed by a tentative exterior expansion `Y`
in order to see exactly an interior story `H`. -/
structure Letter (h : Harbor) (T : ℝ) (n : ℕ) (H : Hy Story)
    (Y : Hist View) (ψ : Hy (ℝ → Phases)) : Prop where
  seen : Games.Seen h T (fun b => Through.view h.q (H b)) (correct h.q n Y ψ)
  poly : ∃ d, Ev (P1 d ψ)
  tame (ℓ : ℝ) (s : Half) : Games.TameOn h.ω.sub (h.q.overlap T ∩ h.q.lane s 12) (ψ ℓ s)
  odd : Odd n → Ev (ψ = 0)

namespace Letter

section
variable {h : Harbor} {T : ℝ} {n : ℕ} {H : Hy Story} {Y : Hist View}
  {ψ : Hy (ℝ → Phases)}

lemma correct_zero (q : Inlet) (n) (Y : ℝ → View) : correct q n Y 0 = Y := by
  funext b
  simp [correct]

lemma zero (e : Games.Seen h T (fun b => Through.view h.q (H b)) Y) :
    Letter h T n H Y 0 :=
  ⟨e.trans (.of_ev (.of_forall fun _ => by rw [correct_zero])),
   ⟨0, .of_forall .zero⟩, fun _ _ _ _ => .zero, fun _ => .of_forall rfl⟩

lemma congr (m : Letter h T n H Y ψ)
    {H' : Hy Story} {Y' : Hist View} {ψ' : Hy (ℝ → Phases)}
    (e : Ev (H = H')) (y : Ev (Y = Y')) (p : Ev (ψ = ψ')) : Letter h T n H' Y' ψ' where
  seen := by
    filter_upwards [m.seen, e, y, p] with _ a e y p; rw [← e, ← y, ← p]; exact a
  poly := m.poly.imp fun _ a => (p.and a).mono fun ⟨p, a⟩ => p ▸ a
  tame ℓ s x hx := (m.tame ℓ s x hx).congr (p.mono fun p => by
    change ψ' ℓ s =ᶠ[𝓝 x] ψ ℓ s; rw [p])
  odd n := (p.and (m.odd n)).mono fun ⟨p, a⟩ => p ▸ a

end

/-! ## Eikonal coefficient -/

abbrev PJ := Ten ℝ × V 4

variable {T : ℝ} {n : ℕ}

/-- Read off the correction by comparing phase jets `V` (interior),
`W` (tentative exterior). -/
lemma read {q : Inlet} {Y : ℝ → View} {ψ : ℝ → PhaseFn} {x : V 4} {s : Half}
    (hx : x ∈ q.aperture T) (hb : Reduced.Good (q.c.base x)) (hn : 1 ≤ n)
    (V W : ℝ → PJ)
    (hw : ∀ b, Games.phaseDefect q .nonlinear 0 (Y b) x = GlobalK.eik (W b))
    (v : Weak 1 (fun b => V b - (q.c.base x, grad (q.c.φ s) x)))
    (r : Weak (n+1) (fun b => GlobalK.eik (V b)))
    (a : Trace n (fun b => V b - W b) (fun ℓ => (0, grad (ψ ℓ) x)))
    (ℓ : ℝ) :
    q.c.D (q.c.φ s) (ψ ℓ) x + q.c.h (q.c.φ s) 0 x =
      -(Games.reading q T .nonlinear 0 n 0 Y ℓ).2.1 x := by
  let v₀ : PJ := (q.c.base x, grad (q.c.φ s) x)
  have w : Weak 1 (fun b => W b - v₀) :=
    (v.sub (a.weak.mono hn)).congr' fun b => sub_sub_sub_cancel_left ..
  have l : Trace n (fun b => Games.phaseDefect q .nonlinear ((0 : ℝ → View) b) (Y b) x)
      (fun ℓ => - dEik v₀ (0, grad (ψ ℓ) x)) := by
    have k := a.comp_sub (eik_cd hb) v w
    exact k.neg.of_sub (r.congr' fun b => by rw [Pi.zero_apply, hw, sub_neg_eq_add, add_sub_cancel])
  rw [Games.reading_phase hx l, neg_neg]
  dsimp only [v₀]
  rw [dEik_formula hb, Cove.D, LC.vec, neg_dotProduct, neg_neg]
  rfl

section

lemma grad_add {u v : PhaseFn} {x : V 4} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    grad (u + v) x = grad u x + grad v x :=
  congrArg Prod.fst (jCov_add (hu.of_le (by decide)) (hv.of_le (by decide)))

lemma grad_smul (a : ℝ) (u : PhaseFn) x : grad (a • u) x = a • grad u x :=
  congrArg Prod.fst (jCov_smul a u x)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F}

lemma fst (h : Weak n f) : Weak n (fun b => (f b).1) := h.clm (.fst ..)

lemma snd (h : Weak n f) : Weak n (fun b => (f b).2) := h.clm (.snd ..)

end

section
variable {c : Cove} {z : V 4} {H : Story}
  (g : c.Shell T) (hz : punct T z) (s : Half)
include g hz

lemma smooth : ContDiffAt ℝ ∞ (c.φ s) (c.chart z) :=
  g.core.star.φ_cd s (g.dia hz.1) (rad_pos_iff.mp hz.2)

/-- The interior phase jet tends to the reference jet with order one. -/
lemma drift (t : c.Turnout T H) (d : Cove.Drop T 1 H) :
    Weak 1 (fun b => c.ping z s (H b) - (c.base (c.chart z), grad (c.φ s) (c.chart z))) := by
  have a := fst (d.plates t.folded g hz s 0)
  have u : Weak 1 (fun b => c.dPing z s (H b)) :=
    (fst (fst (fst a))).prodMk (fst (snd a))
  refine u.congr ?_
  filter_upwards [t.smooth _ hz] with b h
  rw [Cove.ping, grad_add (smooth g hz s) (h.fork s)]
  exact (add_sub_cancel_left
    (c.base (c.chart z), grad (c.φ s) (c.chart z)) (c.dPing z s (H b))).symm

lemma success (e : Reef.Order T n (c.residual H)) :
    Weak n (fun b => GlobalK.eik (c.ping z s (H b))) := by
  refine ((e .ext).eik s z hz).congr ?_
  filter_upwards [Cove.sail_on hz] with b q
  change c.eik b (H b) s z = _
  unfold Cove.eik
  dsimp only
  rw [grad_congr (g.core.branch_germ (g.dia hz.1) q.1 q.2 _ _)]
  rfl

end

/-- Compare jets by germ agreement on the lane. -/
lemma jets {q : Inlet} (g : q.Core) (hs : q.c.Shell T)
    {z : V 4} (hz : punct T z) {s : Half}
    (hx : q.c.chart z ∈ q.overlap T ∩ q.lane s 10)
    {u : State} {b : ℝ} {Y : ℝ → View} {ψ : ℝ → Phases}
    (hu : q.c.Smooth b z u) (hp : ContDiffAt ℝ ∞ (ψ (Real.log b) s) (q.c.chart z))
    (h : Games.Face q T (Through.view q u) (correct q n Y ψ b)) :
    q.c.ping z s u - Key.phaseJet (Games.full q s (Y b)) (q.c.chart z) =
      b ^ n • (0, grad (ψ (Real.log b) s) (q.c.chart z)) := by
  let x := q.c.chart z
  let p := ψ (Real.log b) s
  let v := q.c.φ s + q.c.fork s u
  have e : q.c.φ s + (Y b).2.1 =ᶠ[𝓝 x] v + (-(b ^ n)) • p := by
    filter_upwards [((g.overlap_open hs.top.le).inter (g.lane_open s 10)).mem_nhds hx]
      with y hy
    have l := h.phase (show y ∈ q.aperture T from ⟨hy.1, s, hy.2⟩)
    change q.c.fork (Games.leg q y) u y = _ + _ * ψ (Real.log b) (Games.leg q y) y at l
    rw [Games.leg_eq g hy.2] at l
    change q.c.φ s y + _ = (_ + q.c.fork s u y) + _ * p y
    rw [l, add_assoc, add_assoc, neg_mul, add_neg_cancel, add_zero]
  refine Prod.ext ?_ ?_
  · have m : q.c.slow u x = (Y b).1 x := h.mean hx.1
    change (q.c.base x + q.c.slow u x) - (q.c.base x + (Y b).1 x) = b ^ n • 0
    rw [m, sub_self, smul_zero]
  · have hv : ContDiffAt ℝ ∞ v x := (smooth hs hz s).add (hu.fork s)
    change grad v x - grad (q.c.φ s + (Y b).2.1) x = b ^ n • grad p x
    rw [grad_congr e, grad_add hv, grad_smul, neg_smul, ← sub_eq_add_neg, sub_sub_cancel]
    exact hp.const_smul (-(b ^ n))

lemma single {q : Inlet} (g : q.Core) (hs : q.c.Shell T) (hn : 1 ≤ n)
    {H : Story} {Y : ℝ → View} {ψ : ℝ → Phases}
    {x : V 4} {s : Half} (hx : x ∈ q.overlap T ∩ q.lane s 10)
    (h : ∀ᶠ b in 𝓝[≠] (0:ℝ), Games.Face q T (Through.view q (H b)) (correct q n Y ψ b))
    (t : q.c.Turnout T H) (d : Cove.Drop T 1 H)
    (r : Reef.Order T (n+1) (q.c.residual H))
    {k : ℕ} (p : P1 k ψ) (c : ∀ ℓ, ContDiffAt ℝ ∞ (ψ ℓ s) x) (ℓ : ℝ) :
    q.c.D (q.c.φ s) (ψ ℓ s) x + q.c.h (q.c.φ s) 0 x =
      -(Games.reading q T .nonlinear 0 n 0 Y ℓ).2.1 x := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, punct T z ∧ q.c.chart z = x := by
    obtain ⟨_, l, _⟩ := hx.2
    exact ⟨_, g.punct l hs.top.le hx.1.1, g.right_inv l.mem⟩
  refine read (q := q) (x := q.c.chart z) (s := s) (ψ := fun ℓ => ψ ℓ s)
    ⟨hx.1, s, hx.2⟩ (g.base_good (hs.zone hz.1)) hn
    (fun b => q.c.ping z s (H b)) (fun b => Key.phaseJet (Games.full q s (Y b)) (q.c.chart z))
    ?_ (drift hs hz s t d) (success hs hz s r) ?_ ℓ
  · intro b; rw [Games.phaseDefect, ite_eq_left rfl, Games.leg_eq g hx.2]
  · have pg : P1 k (fun l => grad (ψ l s) (q.c.chart z)) := by
      have pf : P1 k (fun l => fderiv ℝ (ψ l s) (q.c.chart z)) :=
        .fderiv_at (.of_forall fun y => (p.apply s).apply y) fun l => (c l).differentiableAt (by simp)
      exact P1.pi fun i => pf.clm (.apply ℝ ℝ (Pi.single i 1))
    refine (Trace.monomial (c := fun l => ((0 : Ten ℝ), grad (ψ l s) (q.c.chart z)))
      n (P1.zero.prodMk pg)).congr ?_
    filter_upwards [h, t.smooth _ hz] with b h a using (jets g hs hz hx a (c _) h).symm

theorem phase {h : Harbor} {H : Hy Story} {Y : Hist View} {ψ : Hy (ℝ → Phases)}
    (m : Letter h T n H Y ψ)
    (g : h.Core) (t : h.Range T) {A : Hy DomeAmp} (r : h.pier.Built T (n+1) A H)
    (ℓ : ℝ) (s : Half) :
    Games.PhaseAt h T (Games.radar h T .nonlinear 0 n 0 Y ℓ) s 0 (ψ ℓ s) := by
  have hall : h.pier.Hall T := ⟨g.pier, t⟩
  have hn : 1 ≤ n := Nat.le_of_succ_le_succ r.row
  refine ⟨m.tame ℓ s, ?_⟩
  obtain ⟨k, pk⟩ := m.poly
  have c : Ev (∀ i : Fin (k+1), ∀ x ∈ h.q.overlap T ∩ h.q.lane s 12,
      ContDiffAt ℝ ∞ (ψ i.val s) x) :=
    eventually_all.mpr fun i => (m.tame i.val s).smooth
  filter_upwards [g.core, hall.shell, m.seen, h.ω.a_pos, r.fit.reg.turnout hall,
      r.fit.drop, r.progress, pk, c] with _ g hsh hseen hp tt d j pk c x hx
  refine single g hsh hn hx ((eventually_smallB hp).mono hseen) tt d j.order pk (fun l => ?_) ℓ
  rw [(pk.apply s).interp l, show ∀ (f : ℕ → PhaseFn) (u : Finset ℕ),
    ∑ i ∈ u, f i = (fun x => ∑ i ∈ u, f i x) from fun _ _ => funext fun _ => Finset.sum_apply ..]
  apply ContDiffAt.sum
  intro i hi
  exact (c ⟨i, Finset.mem_range.mp hi⟩ x ⟨hx.1, h.q.lane_mono s (by norm_num) hx.2⟩).const_smul
    (P1.pw k i l)

end Letter

/-! ## Advancing at a passive focus -/

/-- Passive synchronization: in addition to seeing each other on the overlap
(a separate assertion) we synchronize the means all the way through the
center. This makes sense for exterior fields whose *old arena* included a
neighborhood of the whole passive focus. -/
structure Still (h : Harbor) (T : ℝ) (n : ℕ) (H : Hy Story) (Y : Hist View) : Prop where
  dry : h.pier.Dry T n H
  binds : Ev (∀ b, (H b).1 = (Y b).1 ∘ h.q.c.chart)

namespace Still

variable {h : Harbor} {d T : ℝ} {n : ℕ} {H K : Hy Story} {X Y : Hist View}

lemma congr (s : Still h T n H X) (eh : Ev (H = K)) (e : Ev (∀ b, (X b).1 = (Y b).1)) :
    Still h T n K Y where
  dry := s.dry.congr eh
  binds := by
    filter_upwards [s.binds, eh, e] with _ a eh e b
    rw [← eh, a b, e b]

lemma points (s : Still h T n H X) (g : h.Core) (t : h.Range T) :
    Ev (∀ b, Set.EqOn (Through.view h.q (H b)).1 (X b).1 (h.q.c.diamond T) ∧
      (Through.view h.q (H b)).2.2 = 0) := by
  filter_upwards [s.binds, s.dry.quiet, g.core, g.top t] with _ a z g e b
  constructor
  · intro x hx
    change (H b).1 _ = _
    rw [a b, Function.comp_apply, g.right_inv (h.q.c.diamond_mono e.le hx)]
  · change h.q.c.waveE (H b).2.2 = _
    rw [z b]; rfl

lemma built (s : Still h T n H X) {A : Hy DomeAmp} (a : Ev (A = 0)) :
    h.pier.Built T n A H :=
  s.dry.built.transfer (.refl _) le_rfl (a.mono Eq.symm) (by simp) (by simp) (.of_forall rfl)

/-- Overlap lanes stay well away from the axis. -/
lemma far (g : h.Core) (t : h.Range T) {w : ℝ} {x : Hy (V 4)}
    (hx : Ev (x ∈ h.q.overlap T ∧ ∃ s, x ∈ h.q.lane s w)) :
    Ev (punct T (h.q.c.toChart x)) ∧ Away (rz (h.q.c.toChart x)) ∧ 1 ≲ rz (h.q.c.toChart x) := by
  have l : 0 < h.L/2 := half_pos g.L_pos
  have e : Ev (punct T (h.q.c.toChart x) ∧ h.L/2 < rz (h.q.c.toChart x)) := by
    filter_upwards [g.core, g.top t, g.pier.eqL, hx] with _ g a b hx
    obtain ⟨hx, _, _, p, _⟩ := hx
    rw [← show h.q.c.L = h.L from b]
    exact ⟨g.punct p a.le hx.1, g.overlap_radius a.le hx p⟩
  refine ⟨e.mono And.left, fun n => ?_, ?_⟩
  · obtain ⟨_, ⟨⟨_, a⟩, b⟩⟩ := (e.and (n.mem (Iio_mem_nhds l))).exists_point
    exact a.not_gt b
  · ugrow [l, e.mono And.right]

/-- Tameness of an axis-regular phase on the lane. -/
lemma tame (g : h.Core) (t : h.Range T) {p : Hy PhaseFn}
    (a : Axis h.ω.sub T p) (s : Half) :
    Games.TameOn h.ω.sub (h.q.overlap T ∩ h.q.lane s 12) (p ∘ h.q.c.toChart) := by
  intro x hx
  obtain ⟨hz, _, l⟩ := far g t (hx.mono fun e => ⟨e.1, s, e.2⟩)
  exact ((g.pier.toChart (hx.mono fun e => h.q.c.diamond_mono t.2.le e.1.1)).mono_budget
    h.ω.sub.base_le).comp_left (a.tame hz (h.ω.sub.of_bound l))

/-- Phase agreements away from the axis give phase agreement on the aperture. -/
lemma heard (g : h.Core) (t : h.Range T) (a : h.pier.Seen T H K) :
    Ev (∀ x ∈ h.q.aperture T, ∀ b, SmallB h.ω.a b →
      (Through.view h.q (H b)).2.1 x = (Through.view h.q (K b)).2.1 x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨hz, n, _⟩ := far g t hx
  filter_upwards [a.phase _ (hz.mono And.left) n, h.pier.a_ok] with _ e h₁ b hb
  exact e b ⟨hb.1, hb.2.trans ((le_abs_self _).trans h₁.2)⟩ _

/-- Change the mean seen at a passive focus from X to Y. -/
def delta (q : Inlet) (X Y : ℝ → View) (b : ℝ) : MeanFn :=
  ((Y b).1 - (X b).1) ∘ q.c.chart

/-- The change from X to Y is a mean update; both waves are supposed
to be zero on the overlap here (we only assert this on Y). -/
structure Blank (h : Harbor) (T : ℝ) (X Y : Hist View) : Prop where
  phase : Ev (∀ b, SmallB h.ω.a b → Set.EqOn (X b).2.1 (Y b).2.1 (h.q.aperture T))
  quiet : Ev (∀ b, SmallB h.ω.a b → Set.EqOn (Y b).2.2 0 (Prod.fst ⁻¹' h.q.overlap T))

theorem launch (g : h.Core) (t : h.Range T) (b : Blank h T 0 Y) (e : Ev (∀ a, (Y a).1 = 0)) :
    Still h T 2 0 Y ∧ Games.Seen h T (fun _ => Through.view h.q 0) Y := by
  refine ⟨⟨.zero ⟨g.pier, t⟩ le_rfl, e.mono fun e a => by rw [e a]; rfl⟩, ?_⟩
  filter_upwards [e, b.phase, b.quiet] with _ e p q a ha
  exact ⟨fun _ _ => by rw [e a]; rfl, p a ha, (q a ha).symm⟩

def returnAddress (q : Inlet) (m : Amendment) (ℓ : ℝ) : Phases :=
  fun s => m.ψ ℓ s ∘ q.c.toChart

theorem letter (g : h.Core) (t : h.Range T) (s : Still h d n H X)
    (e : Games.Seen h T (fun b => Through.view h.q (H b)) X)
    (l : Blank h T X Y)
    {m : Hy Amendment} (a : h.pier.Amends T n H (delta h.q X Y) m) :
    Still h T (n+1) (H + m.D) Y ∧
      Letter h T n (H + m.D) Y (returnAddress h.q m) := by
  have s' : Still h T (n+1) (H + m.D) Y := by
    refine ⟨a.dry, ?_⟩
    filter_upwards [s.binds, a.mean] with _ e f b
    change (H b).1 + (m.D b).1 = _
    rw [e b, f b]
    exact add_sub_cancel ..
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · filter_upwards [s'.points g t, heard g t a.seen, l.phase, l.quiet, e]
      with _ f he hp q e b hb
    refine ⟨(f b).1.mono Set.sdiff_subset, ?_, ?_⟩
    · intro x hx
      change (Through.view h.q (H b)).2.1 x + (Through.view h.q (m.D b)).2.1 x = _
      rw [he x hx b hb, (e b hb).phase hx, hp b hb hx]
      rfl
    · intro z hz
      rw [(f b).2]
      exact (q b hb hz).symm
  · exact a.poly.imp fun _ p => p.mono fun p => P1.pi fun s => P1.pi fun _ => (p.apply s).apply _
  · exact fun ℓ s => tame g t (a.phase ℓ s) s
  · intro hn
    filter_upwards [a.odd hn] with _ e
    unfold returnAddress
    rw [e]
    rfl

/-- Advance the passive synchronization along any regular mean update Y
solving to the next order (through the whole diamond as a passive ordinary
point). Give an amendment m, hence an interior update H + m.D and its
phase letter. -/
theorem advance [Spindle] [Loom]
    (g : h.Core) (rd : h.Range d) (t : h.Range T) (lt : T < d)
    (s : Still h d n H X) (e : Games.Seen h d (fun b => Through.view h.q (H b)) X)
    (l : Blank h T X Y) (p : Pier.Tweak h.ω (dia d) n (delta h.q X Y))
    (w : Ev (h.q.c.meanTarget d (n+1) (fun b => (Y b).1 ∘ h.q.c.chart))) :
    let m : Hy Amendment := Spindle.amend h.pier.bed d T n H (delta h.q X Y)
    h.pier.Shift T n m.D ∧ Still h T (n+1) (H + m.D) Y ∧
      Letter h T n (H + m.D) Y (returnAddress h.q m) := by
  intro m
  have a : h.pier.Amends T n H (delta h.q X Y) m := by
    refine Loom.passive ⟨⟨g.pier, rd⟩, t, lt⟩ s.dry p ?_
    filter_upwards [w, s.binds] with _ w e
    rwa [show (fun b => (H b).1 + delta h.q X Y b) = (fun b => (Y b).1 ∘ h.q.c.chart) from
      funext fun b => by rw [e b]; exact add_sub_cancel ..]
  exact ⟨a.shift, letter g t s (e.restrict lt.le) l a⟩

end Still

/-! ## Applying passive amendments in a rebase -/

open Cyl Optic Solder

/-- Radius on which to play. -/
abbrev Room := Games.Range Way.L

lemma pod_le : 15 * Way.L ≤ Way.maxT := by norm_num [Way.L, Way.maxT]

lemma Room.le {d : ℝ} (r : Room d) : d ≤ Way.maxT := r.2.le.trans pod_le

lemma Position.here_pod {s : Site} {i : UnitID} (P : Position s) (hi : s.has i)
    {d : ℝ} (r : Room d) {x} (hx : x ∈ (s.inlet i).c.diamond d) :
    s.way.here i x ∈ pod s i :=
  s.diamond_mono i r.2.le (P.zoom_diamond hi r.le hx)

/-- Setup for rebasing. -/
structure Bridge (w a : Theater) (b : Bool) : Prop where
  new : Studio w
  old : Studio a
  inh : w.Inherits a b
  layout : Ev (Layout w.site a.site b)
  twin : Ev (∀ i, a.site.has i → Twin a.site i w.site i 0)

/-- And at a passive slot. -/
structure Stop (w a : Theater) (b : Bool) (i : Hy UnitID) : Prop extends Bridge w a b where
  has : Ev (w.site.has i)
  passive : Ev (¬a.site.has i)

variable {w a : Theater} {b : Bool} {i : Hy UnitID}
  {d T : ℝ} {n : ℕ} {x x' y u : Hist Film}

lemma Bridge.active (h : Bridge w a b) (hi : Ev (w.site.has i)) (hb : Ev (i.sib = b)) :
    Ev (a.site.has i) := by
  filter_upwards [hi, hb, h.inh.height] with _ hi hb e
  rw [Site.has, hb, ← e, ← hb]
  exact hi

/-- The zoom at one packet over the entire history. -/
def zoom (s : Site) (i : UnitID) (f : ℝ → Film) : ℝ → View :=
  s.eView i ∘ f

lemma Position.project {s : Site} {i : UnitID} (P : Position s) (hi : s.has i)
    {x} (hx : x ∈ (s.inlet i).c.diamond Way.maxT)
    {E : Type} (f : Bool → V 4 → E) :
    Optic.project f (s.way.here i x) = f i.origin (s.way.blow i x) := by
  have h := P.zoom_diamond hi le_rfl hx
  rw [Optic.project, chart_eq ((P.diamond_zone hi le_rfl h).mpr rfl), Way.here, getAt_putAt]

lemma unchart {s : Site} {i : UnitID} (g : (s.inlet i).Core)
    {x} (hx : x ∈ (s.inlet i).c.diamond Way.maxT)
    (u : ℝ → Film) (b : ℝ) :
    (s.inlet i).c.base + ((zoom s i u b).1 ∘ (s.inlet i).c.chart) ∘ (s.inlet i).c.toChart
      =ᶠ[𝓝 x] s.way.fullU i (u b).g := by
  filter_upwards [(g.diamond_open le_rfl).mem_nhds hx] with y hy
  rw [Pi.add_apply, Function.comp_apply, Function.comp_apply, g.right_inv hy]; rfl

namespace Stop

variable (p : Stop w a b i)
include p

lemma core : (w.venue.harbor i).Core := p.new.core p.has

/-- The exterior mean through the center solves to the required formal order. -/
lemma target (r : Room d) (c : Coat w a b n y x x' u) :
    Ev ((w.site.inlet i).c.meanTarget d (n+1)
      (fun t => (zoom w.site i u t).1 ∘ (w.site.inlet i).c.chart)) := by
  filter_upwards [p.new.pos, p.has, p.passive, c.passive, p.core.core]
    with _ P hi hp step g z hz
  let v := (w.site.inlet i).c.chart z
  have hv : v ∈ (w.site.inlet i).c.diamond d := ⟨_, hz, rfl⟩
  have h := (w.site.inlet i).c.diamond_mono r.le hv
  obtain ⟨_, a₁, a₂, a₃⟩ := step i hi hp _ (P.here_pod hi r hv)
  simp only [P.project hi h] at a₂ a₃
  refine (a₃.clm (w.site.way.span i ^ 2 • mv (w.site.way.link i v))).congr ?_
  filter_upwards [a₂] with t ht
  rw [j2_congr (unchart g h u t)]
  exact ((P.laws hi h).resid (a₁ t) ht).symm

/-- Lift an exterior mean increment to local coordinates. -/
def inner (s : Site) (i : UnitID) : Fabric →ₗ[ℝ] MeanFn where
  toFun f := s.way.liftU i f ∘ (s.inlet i).c.chart
  map_add' _ _ := by funext z; simp [Matrix.mulVec_add, Way.liftU]
  map_smul' _ _ := by funext z; simp [Matrix.mulVec_smul, Way.liftU]

section

variable [FieldAPI]

lemma lift_tame (r : Room d) {f : Hy Fabric}
    (hf : ∀ x : Hy (V 4), Ev (x ∈ pod w.site i) → CJ w.scale.sub 1 f x)
    (z : Hy (V 4)) (hz : Ev (z ∈ dia d)) :
    SmoothJetAt w.scale.sub 1 (inner w.site i f) z := by
  have hall : (quay w i).Hall d := ⟨p.core.pier, r⟩
  let v : Hy (V 4) := (w.site.inlet i).c.chart z
  have hv : Ev (v ∈ (w.site.inlet i).c.diamond d) := hz.mono fun hz => ⟨_, hz, rfl⟩
  have hv' : Ev (‖v‖ < 1) := by
    filter_upwards [p.new.pos, p.has, hv] with _ P hi hv using
      P.zoom_small hi ((w.site.inlet i).c.diamond_mono r.le hv)
  have ra : Ev (rad (sp (w.site.way.blow i v)) ≤ 0.14) := by
    filter_upwards [p.new.pos, p.has, hv'] with _ P hi h
    exact (le_of_lt (P.good.tile_field hi ((P.good.blow_mem_tile_iff hi _).mpr h.le)
      : _ < (0.138 : ℝ))).trans (by norm_num)
  have d0 : Ev (w.site.way.here i v ∈ pod w.site i) := by
    filter_upwards [p.new.pos, p.has, hv] with _ P hi hv using P.here_pod hi r hv
  have fare := p.new.online.climate.rig.fare p.has
  have b₁ := (fare.blow (.of_le (.of_forall (norm_nonneg _))
    (hv'.mono fun h => h.le))).mono_budget w.level_le_sub
  have cen := b₁.sub (.const b₁.val)
  simp only [sub_sub_sub_cancel_right] at cen
  have b₂ := JAt.comp_centered (f := w.site.way.blow i) ((cj_put ra).mp (hf _ d0)) cen
  have b₃ := JAt.bilinear mv (((p.new.seat p.has).link hv').mono_budget w.level_le_sub) b₂
  simp only [one_mul] at b₃
  exact ((hall.chart_jet hz).mono_budget w.scale.sub.base_le).comp_left b₃

lemma lift_tail (r : Room d) {f : Hist Fabric} (h : Tail w n @f) :
    Pier.Tweak w.scale (dia d) n (fun b => inner w.site i (f b)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact .zero
  | mon hm he hp hf =>
    simp only [map_smul, smul_smul]
    refine .term hm he hp (p.lift_tame r fun x hx => ?_)
    simpa only [pow_zero] using hf.2 x (hx.mono (fun hx => w.site.diamond_X _ _ hx)) 0
  | add _ _ j k =>
    simp only [Pi.add_apply, map_add]
    exact j.add k
  | congr _ e j => exact j.congr (e.mono fun e => by rw [e])

lemma lift_shift (r : Room d) {f : Hist (Duo Film)} (h : Shift a .run n @f) :
    Pier.Tweak w.scale (dia d) n (fun b => inner w.site i (f b false).g) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact .zero
  | @mono m _ _ _ hm hp h =>
    simp only [Pi.smul_apply, map_smul, smul_smul]
    rcases Nat.even_or_odd m with he | ho
    · refine .term hm he hp (p.lift_tame r fun x hx => ?_)
      rw [p.inh.sub]
      have e : Ev (x ∈ a.site.exterior) := by
        filter_upwards [p.layout, p.has, p.passive, hx] with _ l hi he hx using
          (l.passive hi he hx).1
      simpa only [Ask.z, run_weight] using h.g.jets false x e
    · refine Pier.Tweak.zero.congr ?_
      filter_upwards [h.odd ho] with _ e
      rw [e false]
      funext t
      simp [Film.wave]
  | add _ _ j k =>
    simp only [Pi.add_apply, map_add]
    exact j.add k
  | congr _ e j => exact j.congr (e.mono fun e => by dsimp only; rw [e])

lemma tweak_delta (r : Room d) (c : Coat w a b n y x x' u) (l : Change a n (x' - x)) :
    Pier.Tweak w.scale (dia d) n
      (Still.delta (w.site.inlet i) (zoom w.site i y) (zoom w.site i u)) := by
  refine ((p.lift_tail r c.adjust).add (p.lift_shift r l)).congr (.of_forall ?_)
  intro _
  funext t
  rw [Pi.add_apply]
  change _ + inner w.site i ((x' t).g - (x t).g) =
    inner w.site i (u t).g - inner w.site i (y t).g
  rw [← map_add, sub_add_cancel, map_sub]

end

lemma quiet (r : Room d) (l : Linked w a y x) :
    Ev (∀ t, Set.EqOn (zoom w.site i y t).2.2 0
      (Prod.fst ⁻¹' (w.site.inlet i).overlap d)) := by
  filter_upwards [l.wave, l.silent, p.layout, p.has, p.passive, p.new.pos] with _ wv z la hi hp P t
  rintro ⟨v, θ⟩ hv
  change v ∈ (w.site.inlet i).overlap d at hv
  obtain ⟨h, h'⟩ := la.passive hi hp (P.here_pod hi r hv.1)
  change w.site.way.link i v *ᵥ (y t).v (w.site.way.here i v, θ) = 0
  rw [wv, z _ _ h h', Matrix.mulVec_zero]

lemma blank (r : Room d) (c : Coat w a b n y x x' u) :
    Still.Blank (w.venue.harbor i) d (zoom w.site i y) (zoom w.site i u) where
  phase := by
    filter_upwards [c.passive, p.has, p.passive, p.new.pos] with _ z hi hp P t _ v hv
    exact ((z i hi hp _ (P.here_pod hi r hv.1.1)).1 t).symm
  quiet := (p.quiet r c.toLinked).mono fun h t _ => h t

end Stop

/-! ## All slots -/

open Games (Gain)

abbrev Crew := Hy (UnitID → Story)
abbrev Mail := Hy (UnitID → ℝ → Phases)
abbrev spark (s : Site) (b : Bool) (i : UnitID) : DomeAmp :=
  (s.lamp i).flame (s.inlet i) (Gain.tip b)

abbrev Seen (w : Theater) (i : Hy UnitID) (T : ℝ) (H : Hy Story) (x : Hist Film) :=
  Games.Seen (w.venue.harbor i) T
    (fun t => Through.view (w.site.inlet i) (H t)) (zoom w.site i x)

def Rank (w : Theater) (b : Bool) (T : ℝ) (n : ℕ) (S : Crew) : Prop :=
  ∀ i : Hy UnitID, Ev (w.site.home i) →
    (quay w i).Built T n (spark w.site b i) (S i)

def Move (w : Theater) (T : ℝ) (n : ℕ) (S : Crew) : Prop :=
  ∀ i : Hy UnitID, Ev (w.site.home i) → (quay w i).Shift T n (S i)

def Lines (w : Theater) (T : ℝ) (S : Crew) (x : Hist Film) : Prop :=
  ∀ i : Hy UnitID, Ev (w.site.home i) → Seen w i T (S i) x

/-- In addition to rank and exact agreement with the exterior, we place
two extra demands: synchronization with the old slots, and stillness
through the cores of passive slots. -/
structure Stations (w a : Theater) (T : ℝ) (n : ℕ) (S R : Crew) (y : Hist Film) : Prop where
  active {i : Hy UnitID} : Ev (w.site.home i) → Ev (a.site.has i) →
    Ev (S i = R (i.reduce a.site.ticks))
  passive {i : Hy UnitID} : Ev (w.site.home i) → Ev (¬a.site.has i) →
    Still (w.venue.harbor i) T n (S i) (zoom w.site i y)

structure Post (w a : Theater) (T : ℝ) (n : ℕ) (S : Crew) (y : Hist Film) (m : Mail) : Prop where
  letter {i : Hy UnitID} : Ev (w.site.home i) →
    Letter (w.venue.harbor i) T n (S i) (zoom w.site i y) (m i)
  active {i : Hy UnitID} : Ev (w.site.home i) → Ev (a.site.has i) → Ev (m i = 0)

variable {S R R' : Crew}

lemma Stations.keep (h : Stations w a T n S R u)
    (e : Ev (∀ t, (y t).g = (u t).g)) : Stations w a T n S R y where
  active := h.active
  passive {i} hi hp := (h.passive hi hp).congr (.of_forall rfl)
    (e.mono fun e t => congrArg (w.site.way.liftU i) (e t).symm)

/-- Zero seed at a passive packet. -/
lemma Stop.zero (p : Stop w a b i) : Ev (spark w.site b i = 0) := by
  have nb := ev_not.mpr fun h => (ev_not.mp p.passive) (p.toBridge.active p.has h)
  filter_upwards [nb] with _ h
  simp [spark, Through.Lamp.flame, Through.Lamp.strength, Site.lamp, Gain.tip, h]

/-- A home packet in the new theater with an active old one. -/
structure Joint (w a : Theater) (b : Bool) (i : Hy UnitID) : Prop extends Bridge w a b where
  home : Ev (w.site.home i)
  has : Ev (a.site.has i)

lemma Twin.diamond {s t : Site} {i : UnitID}
    (e : Twin t i s i 0) (P : Position s) (Q : Position t) (hs : s.has i) (ht : t.has i) :
    pod s i = pod t i := by
  unfold pod
  rw [← P.zoom_image hs pod_le, ← Q.zoom_image ht pod_le, e.inlet]
  simp only [funext e.here, dy_zero]

namespace Joint
variable (p : Joint w a b i)
include p

lemma old_home : Ev (a.site.home (i.reduce a.site.ticks)) :=
  p.old.home p.has

lemma old_eq :
    Ev (a.site.inlet (i.reduce a.site.ticks) = w.site.inlet i ∧
      a.site.lamp (i.reduce a.site.ticks) = w.site.lamp i) := by
  filter_upwards [p.old.pos, p.twin, p.has] with _ Q e hi
  have f := Q.twin_reduce hi
  rw [(e _ hi).inlet, (e _ hi).lamp, f.inlet, f.lamp]
  exact ⟨rfl, rfl⟩

lemma transfer : (quay a (i.reduce a.site.ticks)).Transfer (quay w i) where
  same := p.old_eq.mono fun h => congrArg Inlet.c h.1
  spread := .of_ev_eq (p.old_eq.mono fun h => congrArg Inlet.spread h.1)
  cost := p.inh.sub.symm
  a := p.inh.a_le

lemma rank {H : Hy Story} (h : Rank a b T n R) (e : Ev (H = R (i.reduce a.site.ticks))) :
    (quay w i).Built T n (spark w.site b i) H :=
  (h _ p.old_home).transfer p.transfer le_rfl
    (p.old_eq.mono fun h => by unfold spark; rw [h.1, h.2])
    (by simp) (by simp) (e.mono Eq.symm)

lemma move {H : Hy Story} (h : Move a T n R) (e : Ev (H = R (i.reduce a.site.ticks))) :
    (quay w i).Shift T n H :=
  ((h _ p.old_home).transfer p.transfer).congr (e.mono Eq.symm)

lemma seen {H : Hy Story} (r : Room T) (k : Change a 1 x) (l : Linked w a y x)
    (m : Lines a T R x) (e : Ev (H = R (i.reduce a.site.ticks))) :
    Seen w i T H y := by
  have c : Ev (∀ t, Copies a.site (x t)) := copies_shift p.old k
  filter_upwards [p.old.pos, p.new.pos, p.twin, p.home, p.has, p.inh.a_le, c, m _ p.old_home, e,
    l.active, l.phase, l.wave] with _ Q P j home hi le c m e mean phase wave t ht
  rw [e]
  have s := Q.align hi r.le (c t) (m t ⟨ht.1, ht.2.trans le⟩)
  have v := j i hi
  refine v.align Q hi r.le s (fun z hz => ?_) (fun z hz => ?_) (fun z _ θ => ?_) <;> rw [dy_zero]
  · refine (mean t i hi ?_).symm
    rw [v.diamond P Q home.1 hi]
    exact a.site.diamond_mono i r.2.le hz.2
  · exact (phase t hz.1).symm
  · rw [wave]

end Joint

lemma Bridge.split (p : Bridge w a b) (hi : Ev (w.site.home i)) :
    Joint w a b i ∨ Stop w a b i := by
  by_cases h : Ev (a.site.has i)
  · exact .inl ⟨p, hi, h⟩
  · exact .inr ⟨p, hi.mono And.left, ev_not.mpr h⟩

lemma Stations.rank (s : Stations w a T n S R y) (p : Bridge w a b)
    (h : Rank a b T n R) : Rank w b T n S := by
  intro i hi
  rcases p.split hi with j|f
  · exact j.rank h (s.active hi j.has)
  · exact (s.passive hi f.passive).built f.zero

/-- Assemble all packets by copying old active slots and prescribing
the stories (or other fields) at passive slots. -/
lemma allocate {M : Type} (a : Theater) (old new : Hy (UnitID → M)) :
    ∃ s : Hy (UnitID → M),
      (∀ i : Hy UnitID, Ev (a.site.has i) → Ev (s i = old (i.reduce a.site.ticks))) ∧
      (∀ i : Hy UnitID, Ev (¬a.site.has i) → Ev (s i = new i)) := by
  classical
  exact ⟨fun i => if a.site.has i then old (i.reduce a.site.ticks) else new i,
    fun _ h => h.mono (fun h => ite_eq_left h), fun _ h => h.mono (fun h => ite_eq_right h)⟩

lemma Stop.start (f : Stop w a b i) (r : Room T)
    (l : Linked w a y x) (h : Right w b 2 y)
    {H : Hy Story} (e : Ev (H = 0)) :
    Still (w.venue.harbor i) T 2 H (zoom w.site i y) ∧ Seen w i T H y := by
  have v : Ev (∀ t,
      (zoom w.site i y t).1 = 0 ∧ (zoom w.site i y t).2.1 = 0) := by
    filter_upwards [h.two rfl rfl] with _ eq t
    have et : y t = kick _ t false := congrFun (congrFun eq t) false
    constructor <;> funext z <;>
      simp [zoom, Site.eView_apply, et, kick, Film.wave, Way.liftPhi, Way.liftU]
  have blank : Still.Blank (w.venue.harbor i) T 0 (zoom w.site i y) :=
    ⟨v.mono (fun h t _ z _ => congrFun (h t).2.symm z),
      (f.quiet r l).mono (fun h t _ => h t)⟩
  obtain ⟨s, a⟩ := Still.launch f.core r blank (v.mono fun h t => (h t).1)
  refine ⟨s.congr (e.mono Eq.symm) (.of_forall fun _ => rfl), ?_⟩
  filter_upwards [e, a] with _ e a
  rw [e]
  exact a

lemma Bridge.start (p : Bridge w a b) (r : Room T)
    (orank : Rank a b T 2 R) (oline : Lines a T R x)
    (mx : Move a T 1 R) (k : Change a 1 x)
    (l : Linked w a y x) (h : Right w b 2 y) :
    ∃ S : Crew, Stations w a T 2 S R y ∧ Rank w b T 2 S ∧ Lines w T S y ∧ Move w T 1 S := by
  obtain ⟨S, old, new⟩ := allocate a R 0
  have s : Stations w a T 2 S R y :=
    ⟨fun _ => old _, fun hi hp =>
      (Stop.start ⟨p, hi.mono And.left, hp⟩ r l h (new _ hp)).1⟩
  refine ⟨S, s, s.rank p orank, (fun i hi => ?_), fun i hi => ?_⟩ <;> rcases p.split hi with j|f
  · exact j.seen r k l oline (old i j.has)
  · exact (f.start r l h (new i f.passive)).2
  · exact j.move mx (old i j.has)
  · exact Pier.Shift.zero.congr ((new i f.passive).mono Eq.symm)

variable [Spindle]

def cards (s : Site) (d T : ℝ) (n : ℕ) (S : UnitID → Story) (y u : ℝ → Film)
    (i : UnitID) : Amendment :=
  Spindle.amend ⟨(s.inlet i).c, s.K, (s.inlet i).spread⟩ d T n (S i)
    (Still.delta (s.inlet i) (zoom s i y) (zoom s i u))

variable [Loom] [FieldAPI]

/-- Update the packet stories. This is applied after a tentative
exterior update from Solder, but *before* the final exterior phase
update. Correspondingly the output only asserts rank plus a phase card
compatible with the new stories (whereas on entry we already had
compatibility on all fields). -/
lemma Bridge.post (p : Bridge w a b) (r : Room d) (t : Room T) (lt : T < d)
    (s : Stations w a d n S R y) (lines : Lines w d S y)
    (orank : Rank a b T (n+1) R') (oline : Lines a T R' x') (k : Change a 1 x')
    (mx : Move a T n (R' - R)) (l : Change a n (x' - x))
    (c : Coat w a b n y x x' u) :
    ∃ (S' : Crew) (m : Mail), Stations w a T (n+1) S' R' u ∧ Rank w b T (n+1) S' ∧
      Move w T n (S' - S) ∧ Post w a T n S' u m := by
  let j : Hy (UnitID → Amendment) := cards w.site d T n S y u
  obtain ⟨S', active, passive⟩ := allocate a R' (fun i => S i + (j i).D)
  obtain ⟨m, quiet, send⟩ := allocate a 0
    (fun i => Still.returnAddress (w.site.inlet i) (j i))
  have step (i : Hy UnitID) (hi : Ev (w.site.home i)) (hp : Ev (¬a.site.has i)) :
      (quay w i).Shift T n (S' i - S i) ∧
      Still (w.venue.harbor i) T (n+1) (S' i) (zoom w.site i u) ∧
      Letter (w.venue.harbor i) T n (S' i) (zoom w.site i u) (m i) := by
    let f : Stop w a b i := ⟨p, hi.mono And.left, hp⟩
    obtain ⟨g, h, g'⟩ := Still.advance f.core r t lt (s.passive hi hp) (lines i hi)
      (f.blank t c) (f.tweak_delta r c l) (f.target r c)
    have e := (passive i hp).mono Eq.symm
    exact ⟨g.congr ((passive i hp).mono fun e => by rw [e, add_sub_cancel_left]; rfl),
      h.congr e (.of_forall fun _ => rfl), g'.congr e (.of_forall rfl) ((send i hp).mono Eq.symm)⟩
  have s' : Stations w a T (n+1) S' R' u :=
    ⟨fun _ => active _, fun hi hp => (step _ hi hp).2.1⟩
  refine ⟨S', m, s', s'.rank p orank, (fun i hi => ?_), (fun {i} hi => ?_), fun _ => quiet _⟩ <;>
    rcases p.split hi with v|f
  · apply v.move mx
    filter_upwards [s.active hi v.has, active i v.has] with _ e e'
    rw [Pi.sub_apply, e, e']
    rfl
  · exact (step i hi f.passive).1
  · exact (Letter.zero (v.seen t k c.toLinked oline (active i v.has))).congr
      (.of_forall rfl) (.of_forall rfl) ((quiet i v.has).mono Eq.symm)
  · exact (step i hi f.passive).2.2

end

open Cyl Optic
open Solder
open Games (Gain)
open Control.Stage (Book)

/-! ## Exterior phase update -/

variable {w a : Theater} {b : Bool} {T : ℝ} {n : ℕ}
  {S : Crew} {m : Mail} {u : Hist Film}

lemma tip_limit (b : Bool) : Limited (Gain.tip b) := Bound.const _

def alarm (w : Theater) (n : ℕ) (u : Hist Film) : Hy (ℝ → Duo View) := source w .run n 0 (twice u)

def bill (w : Theater) (n : ℕ) (u : Hist Film) (ℓ : ℝ) : Hy (Duo PhaseFn) :=
  fun j => (alarm w n u ℓ j).2.1

def cardsAt (m : Mail) (ℓ : ℝ) (s : Half) : Hy (Games.Multi UnitID PhaseFn) :=
  fun q => m q.1 ℓ s

lemma screen_eq (q : Games.HSlot UnitID) (ℓ : ℝ) :
    @screen w .run T n 0 (fun [UIdx] => twice u) ℓ q =
      @Games.radar (w.venue.harbor q.idx) T .nonlinear 0 n 0
        (fun [UIdx] => zoom w.site q.idx u) ℓ := by
  unfold screen
  simp only [Pi.zero_apply, map_zero]
  rfl

lemma Post.inbox (p : Bridge w a b) (t : Room T)
    (post : Post w a T n S u m) (r : Rank w b T (n+1) S)
    (ℓ : ℝ) (l : Legible w .run T (alarm w n u ℓ) (screen w .run T n 0 (twice u) ℓ))
    (s : Half) : Light.Inbox w .run T (bill w n u ℓ) s (cardsAt m ℓ s) := by
  intro q h
  have hi : Ev (w.site.home q.idx) := h
  have e := (post.letter hi).phase (p.new.core (hi.mono And.left)) t (r q.idx hi) ℓ s
  refine ⟨e.regular, ?_⟩
  have g := l q h
  rw [screen_eq] at g
  filter_upwards [g, e.eqn] with _ g e z hz
  exact (e z hz).trans (congrArg Neg.neg (g.phase ⟨hz.1, s, hz.2⟩))

lemma quiet_iff {s t : Site} (l : Layout s t b) (f : Duo PhaseFn) :
    Light.Quiet s b f ↔ ∀ i, Set.EqOn (f i) 0 t.aperture := by
  constructor
  · intro h j z hz
    obtain ⟨hz, c, y, i, k, k', rfl, hb⟩ := l.owned.mp hz
    exact h _ _ _ _ k' hz hb _
  · exact fun h c y i k k' hz hb j => h j (l.owned.mpr ⟨hz, c, y, i, k, k', rfl, hb⟩)

lemma combine (q : Inlet) (ψ : Shop.Phases) (z : V 4) :
    Games.combine q (ψ .back) (ψ .out) z = ψ (Games.leg q z) z := by
  unfold Games.combine
  cases Games.leg q z <;> rfl

structure Fix (w a : Theater) (T : ℝ) (n : ℕ) (u : Hist Film) (m : Mail)
    (ℓ : ℝ) (p : Hy PhaseFn) : Prop where
  phase : Phase w .run (fun _ => p)
  solve : Ev (∀ i, ∀ z ∈ w.site.aperture, w.site.D p z = -(bill w n u ℓ i z))
  edge (i : Hy UnitID) : Ev (w.site.home i) →
    Ev (∀ z ∈ (w.site.inlet i).aperture T,
      w.site.way.liftPhi i p z = m i ℓ (Games.leg (w.site.inlet i) z) z)
  quiet : Ev (Set.EqOn p 0 a.site.aperture)

/-- At row n after the tentative exterior update and slot updates.
`mute` gives eikonal to the next order on the old aperture. -/
structure Fuse (w a : Theater) (b : Bool) (T : ℝ) (n : ℕ) (S : Crew) (u : Hist Film)
    (m : Mail) : Prop where
  p : Bridge w a b
  t : Room T
  row : 2 ≤ n
  form : Optic.Form w .run (w.site.lantern (Gain.tip b)) 0 (twice u)
  acc : Accuracy w .run n n 0 (twice u)
  mute : Solder.eik w n a.site.aperture u
  rank : Rank w b T (n+1) S
  post : Post w a T n S u m

namespace Fuse
variable (f : Fuse w a b T n S u m)
include f

lemma proper : Proper w .run (Gain.tip b) :=
  ⟨f.p.new.online, tip_limit b, by simp⟩

lemma layers [LayerAPI] : LayerFacts w .run 0 (twice u) := LayerAPI.facts f.proper f.form

/-- Solve for one log-coefficient sample: letter mail supplies slot
phases compatible with the radar; through Layer legibility and the
Light phase player this gives a coefficient on the exterior. The
quiet property means we keep the phase on the old aperture. -/
lemma fix [LayerAPI] [Light.API] (ℓ : ℝ) :
    ∃ p : Hy PhaseFn, Fix w a T n u m ℓ p := by
  have inbox := Post.inbox f.p f.t f.post f.rank ℓ (f.layers.legible f.acc f.t ℓ)
  obtain ⟨mk, h⟩ := Light.API.player
  let v : Hy (Duo PhaseFn) := (mk w.site Ask.run.cue Ask.run.z).phase (bill w n u ℓ)
    (cardsAt m ℓ .back) (cardsAt m ℓ .out)
  have ans : Light.PhaseReply w .run T (bill w n u ℓ)
      (cardsAt m ℓ .back) (cardsAt m ℓ .out) v :=
    (h w .run _ f.proper).phase f.t (f.layers.style n ℓ).phase
      (fun _ => inbox _) (by intro h; cases h) (inbox _)
  refine ⟨v false, ans.phase.copy false, ?_, fun i hi => ?_, ?_⟩
  · exact ans.solve.mono fun e _ => e false
  · filter_upwards [ans.edge ⟨i, false⟩ hi] with _ e z hz
    exact (e hz).trans (combine _ (m i ℓ) z)
  · have q : Ev (Light.Quiet w.site b v) := by
      apply ans.quiet b (by decide)
      · filter_upwards [f.p.layout, f.mute] with _ l h
        exact (quiet_iff l _).mpr fun i _ hz => h ℓ i _ hz
      intro q h hb
      have hi : Ev (w.site.home q.idx) := h
      filter_upwards [f.post.active hi (f.p.active (hi.mono And.left) hb)] with _ e z _
      refine (combine _ (m q.idx ℓ) z).trans ?_
      rw [e]; rfl
    filter_upwards [f.p.layout, q] with _ l q using (quiet_iff l _).mp q false

/-- A uniform degree suffices for all mail polynomials, so we
can match them all using standard sample points. -/
lemma degree [LayerAPI] :
    ∃ d, Ev (P1 d (alarm w n u)) ∧ Ev (∀ i, w.site.home i → P1 d (m i)) := by
  obtain ⟨d, h⟩ := f.layers.poly n
  obtain ⟨k, hk⟩ : ∃ k, Ev (∀ i, w.site.home i → P1 k (m i)) := by
    refine uniformize _ (.of_forall fun _ _ _ le e h => (e h).mono le) ?_
    intro i
    by_cases hi : Ev (w.site.home i)
    · exact (f.post.letter hi).poly.imp fun _ h => h.mono fun h _ => h
    · exact ⟨0, (ev_not.mpr hi).mono fun h hi => (h hi).elim⟩
  exact ⟨max d k, h.mono (fun h => h.mono (le_max_left ..)),
    hk.mono fun h i hi => (h i hi).mono (le_max_right ..)⟩

end Fuse

/-! ## Interpolating corrections -/

variable {d : ℕ}

def scroll (n : ℕ) (p : Fin (d+1) → PhaseFn) (t : ℝ) : PhaseFn :=
  t ^ n • pmix p (Real.log t)

def write (n : ℕ) (u : ℝ → Film) (p : Fin (d+1) → PhaseFn) (t : ℝ) : Film :=
  u t + tweak (scroll n p t)

lemma twice_write (n : ℕ) (u : ℝ → Film) (p : Fin (d+1) → PhaseFn) :
    twice (write n u p) = twice u + sweep n (fun j _ => tweak (p j)) := by
  let ink (t : ℝ) : PhaseFn →ₗ[ℝ] Film :=
    { toFun := fun p => tweak (t ^ n • p)
      map_add' := by intros; apply Film.ext <;> simp [tweak, smul_add]
      map_smul' := by
        intro c p
        apply Film.ext <;> simp [tweak]
        exact smul_comm .. }
  funext t i
  change u t + ink t (pmix p (Real.log t)) = u t + pmix (M := Duo Film) _ _ i
  rw [map_pmix, pmix_apply]
  congr 2
  funext j
  change tweak (t ^ n • p j) = t ^ n • tweak (p j)
  apply Film.ext <;> simp [tweak]

lemma on_edge (s : Site) (i : UnitID) (T : ℝ) (n : ℕ) (u : ℝ → Film)
    (m : ℝ → Shop.Phases) (p : Fin (d+1) → PhaseFn)
    (edge : ∀ j : Fin (d+1), ∀ z ∈ (s.inlet i).aperture T,
      s.way.liftPhi i (p j) z = m j.val (Games.leg (s.inlet i) z) z)
    (poly : P1 d m) (t : ℝ) :
    Games.Face (s.inlet i) T
      (correct (s.inlet i) n (zoom s i u) m t) (zoom s i (write n u p) t) := by
  simp only [zoom, correct, Function.comp_apply, write, Site.eView_apply]
  simp only [map_add, tweak, Film.p_mk, Film.v_mk, Film.g_mk, add_zero]
  refine ⟨fun _ _ => rfl, fun z hz => ?_, fun _ _ => rfl⟩
  let h := Games.leg (s.inlet i) z
  simp only [Way.liftPhi, scroll, Pi.add_apply, Pi.smul_apply]
  rw [pmix_apply, show (fun j => p j (s.way.here i z)) = (fun j => m j.val h z)
    from funext fun j => edge j z hz, pmix_eq ((poly.apply h).apply z)]
  rfl

lemma row_write (ev : Even n) {p : Hy PhaseFn} (h : Phase w .run (fun _ => p)) :
    Row w .run n (fun _ => tweak p) :=
  ⟨⟨Sound.zero, h, Tape.zero, Tape.zero, fun _ => .zero,
      (by intro h; cases h), (by intro h; cases h), fun _ => .of_forall fun _ => rfl⟩,
    Wave.zero, fun ho => ((Nat.not_even_iff_odd.mpr ho) ev).elim,
    fun _ => .of_forall fun _ => rfl⟩

structure Finished (w a : Theater) (T : ℝ) (n : ℕ) (S : Crew) (u y : Hist Film) : Prop where
  change : Change w n (y-u)
  quiet : Ev (∀ t, ∃ p, y t = u t + tweak p ∧ Set.EqOn p 0 a.site.aperture)
  eik : Solder.eik w n w.site.aperture y
  lines : Lines w T S y

lemma Finished.mean {y : Hist Film} (f : Finished w a T n S u y) :
    Ev (∀ t, (y t).g = (u t).g) := by
  filter_upwards [f.quiet] with _ h t
  obtain ⟨_, e, _⟩ := h t
  simp [e, tweak]

lemma write_quiet (n : ℕ) (u : ℝ → Film) (p : Fin (d+1) → PhaseFn) {s : Site}
    (q : ∀ j, Set.EqOn (p j) 0 s.aperture) (t : ℝ) :
    ∃ v, write n u p t = u t + tweak v ∧ Set.EqOn v 0 s.aperture := by
  refine ⟨_, rfl, fun z hz => ?_⟩
  rw [scroll, Pi.smul_apply, pmix_apply, show (fun j => p j z) = (fun _ => 0)
    from funext fun j => q j hz, pmix_const, smul_zero]
  rfl

lemma Fuse.odd [LayerAPI] (f : Fuse w a b T n S u m) (odd : Odd n) :
    Finished w a T n S u u where
  change := Shift.zero.congr (.of_forall (by intro; dsimp only; rw [sub_self]; rfl))
  quiet := .of_forall fun _ => ⟨0, (add_zero _).symm, fun _ _ => rfl⟩
  eik := (f.layers.odd odd).mono fun h l i _ _ => congrFun (h l i).2 _
  lines i hi := by
    have h := f.post.letter hi
    filter_upwards [h.seen, h.odd odd] with _ e z
    rw [z, Letter.correct_zero] at e
    exact e

/-- Finalize phase at one row: respect slot overlaps, cancel
the remaining eikonal coefficient on the new aperture, maintain
the old aperture phase. -/
lemma Fuse.relight [LayerAPI] [Light.API] [Splice] (f : Fuse w a b T n S u m) :
    ∃ y : Hist Film, Finished w a T n S u y := by
  rcases Nat.even_or_odd n with ev | odd
  case inr => exact ⟨_, f.odd odd⟩
  obtain ⟨d, h₁, h₂⟩ := f.degree
  choose p hp using fun j : Fin (d+1) => f.fix j.val
  let y : Hist Film := write n u (fun j => p j)
  have eq : Ev (twice y = twice u + sweep n (fun j _ => tweak (p j))) :=
    .of_forall (twice_write ..)
  have ch : Shift w .run n (twice y - twice u) :=
    (Shift.sweep fun j => row_write ev (hp j).phase).congr
      (eq.mono fun e => by rw [e, add_sub_cancel_left])
  refine ⟨y, ch, ?_, ?_, fun i hi => ?_⟩
  · have q : Ev (∀ j, Set.EqOn (p j) 0 a.site.aperture) :=
      eventually_all.mpr fun j => (hp j).quiet
    exact q.mono fun h => write_quiet _ _ _ h
  · exact Splice.phase (fun j _ _ => p j) f.p.new.online f.form ch
      (one_le_two.trans f.row) h₁ (fun j => (hp j).phase) (fun j => (hp j).solve) eq
  · have e := eventually_all.mpr fun j => (hp j).edge i hi
    filter_upwards [(f.post.letter hi).seen, e, h₂, hi] with _ v e h hi t ht
    exact (v t ht).trans (on_edge _ _ _ _ _ _ _ e (h i hi) _)

/-! ## Coupled iteration -/

/-- Through-focus histories and exterior history as one snapshot history. -/
abbrev Log := Hist Book

def crew (z : ℝ → Book) (i : UnitID) : Shop.Story := fun t => (z t).1 i
def film (z : ℝ → Book) : ℝ → Film := fun t => (z t).2
def bindLog (S : UnitID → Shop.Story) (x : ℝ → Film) (t : ℝ) : Book :=
  (fun i => S i t, x t)

abbrev Good (w : Theater) (T : ℝ) (n : ℕ) (d : Hy Gain) (x : Log) :=
  (Stage.node w).Good T n .a d x

abbrev Delta (w : Theater) (T : ℝ) (n : ℕ) (x : Log) :=
  (Stage.node w).Shift T n x

abbrev Track (w : Theater) (T : ℝ) (d : Hy Gain) (q : ℕ → Log) :=
  (Stage.slate w).Track T d q

/-- What we need of the old track for rebasing. -/
structure Restrained (a : Theater) (b : Bool) (T : ℝ) (x : ℕ → Log) : Prop where
  track : Track a T (Gain.tip b) x
  muffled (n : ℕ) : 3 ≤ n → Rim.Muffled a n (film (x n) a.scale.a)

variable {z : Log} {x : ℕ → Log} {d₀ : ℝ}

lemma Good.mono {g : Hy Gain} (h : Good w T n g z) (le : d₀ ≤ T) : Good w d₀ n g z :=
  ⟨fun i hi => Pier.Run.mono (h.inside i hi) le, h.outside,
    fun i hi => Games.Seen.restrict (h.agrees i hi) le⟩

lemma Good.change (h : Good w T n (Gain.tip b) z) : Change w 1 (film z) :=
  (Ready.form h.outside).u_shift

lemma Delta.mono (h : Delta w T n z) (le : d₀ ≤ T) : Delta w d₀ n z :=
  ⟨fun i hi => Pier.Shift.mono (h.inside i hi) le, h.outside⟩

lemma Stations.mono {R : Crew} (h : Stations w a T n S R u)
    (le : d₀ ≤ T) : Stations w a d₀ n S R u where
  active := h.active
  passive hi hp := ⟨(h.passive hi hp).dry.mono le, (h.passive hi hp).binds⟩

lemma Track.start {g : Hy Gain} (h : Track a T g x) : Delta a T 1 (x 2) := by
  have e : (fun [UIdx] => x (1+1) - x 1 : Log) = @x 2 := by
    funext _
    rw [h.one, sub_zero]
  exact e ▸ (h.shift 1 le_rfl)

/-- Coupling retained through all orders. -/
structure Sync (w a : Theater) (T : ℝ) (n : ℕ) (y x : Log) : Prop where
  slots : Stations w a T n (crew y) (crew x) (film y)
  linked : Linked w a (film y) (film x)

namespace Saga

abbrev Policy := ℕ → Hist Film → Hist Film → Prop

/-- Invariant at the entrance to row n. -/
structure Lock (w a : Theater) (b : Bool) (ok : Policy) (d : ℝ) (n : ℕ) (y x : Log) : Prop where
  record : Good w d n (Gain.tip b) y
  slots : Stations w a d n (crew y) (crew x) (film y)
  coupled : ok n (film y) (film x)

variable {ok : Policy} (p : Bridge w a b) (q : Pact w a b ok) (h : Restrained a b T x)

include p q h

lemma launch [Optic.API] (r : Room T) :
    ∃ y : Log, Lock w a b ok T 2 y (x 2) ∧ Delta w T 1 y := by
  let y : Hist Film := fun t => kick (w.site.lantern (Gain.tip b)) t false
  have k : Right w b 2 y ∧ Change w 1 y := Optic.API.kick p.new.online (tip_limit b)
  have v := h.track.good 2 le_rfl
  have j := q.start k.1 v.outside
  obtain ⟨S, s, i, l, m⟩ := p.start (R := crew (x 2)) r v.inside v.agrees
    h.track.start.inside (Good.change v) (q.linked j) k.1
  exact ⟨bindLog S y, ⟨⟨i, k.1, l⟩, s, j⟩, m, k.2⟩

variable [Spindle] [Loom] [FieldAPI] [LayerAPI] [Splice] [Light.API]

lemma step {U : ℝ} (t : Games.Tighten Way.L d₀ U) (le : U ≤ T)
    (hn : 2 ≤ n) {y : Log} (s : Lock w a b ok d₀ n y (x n)) :
    ∃ z : Log, Lock w a b ok U (n+1) z (x (n+1)) ∧ Delta w U n (z-y) := by
  have e := h.track.good n hn
  have e' := Good.mono (h.track.good _ (Nat.le_succ_of_le hn)) le
  have mx := Delta.mono (h.track.shift _ (one_le_two.trans hn)) le
  obtain ⟨v, c, g⟩ := q.advance hn s.coupled s.record.outside e.outside e'.outside mx.outside
    (h.muffled (n+1) (by omega))
  obtain ⟨S, m, r, k, M, j⟩ := p.post (R' := crew (x (n+1))) t.large t.small t.lt s.slots
    s.record.agrees e'.inside e'.agrees e'.change mx.inside mx.outside c
  have f : Fuse w a b U n S v m :=
    ⟨p, t.small, hn, c.form, c.accuracy, c.owned, k, j⟩
  obtain ⟨z, d⟩ := f.relight
  obtain ⟨j', z'⟩ := g z d.change d.quiet d.eik
  have dz : Change w n (z - film y) :=
    (d.change.add c.shift).congr
      (.of_forall (funext fun t => funext fun _ => sub_add_sub_cancel ..))
  exact ⟨bindLog S z, ⟨⟨k, z', d.lines⟩, r.keep d.mean, j'⟩, M, dz⟩

end Saga

lemma chain {α : Type*} (P : ℕ → α → Prop) (R : ℕ → α → α → Prop)
    (init : α) (start : ∃ a, P 2 a ∧ R 1 init a)
    (step : ∀ n, 2 ≤ n → ∀ a, P n a → ∃ b, P (n+1) b ∧ R n a b) :
    ∃ f : ℕ → α, f 1 = init ∧ (∀ n, 2 ≤ n → P n (f n)) ∧
      ∀ n, 1 ≤ n → R n (f n) (f (n+1)) := by
  choose g h r using step
  let seq (n : ℕ) : {a : α // P (n+2) a} :=
    Nat.rec ⟨_, start.choose_spec.1⟩ (fun k a => ⟨_, h (k+2) (by omega) a.1 a.2⟩) n
  let f : ℕ → α
    | 0 | 1 => init
    | n+2 => (seq n).1
  refine ⟨f, rfl, fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (seq k).2
  · obtain ⟨_|n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    · exact start.choose_spec.2
    · exact r (n+2) (by omega) _ (seq n).2

section
variable [Spindle] [Loom] [FieldAPI] [LayerAPI] [Splice] [Light.API] [Optic.API]
variable {U : ℝ}

theorem with_pact (p : Bridge w a b) {ok : Saga.Policy} (q : Pact w a b ok)
    (t : Games.Tighten Way.L T U) (h : Restrained a b T x) :
    ∃ y : ℕ → Log, Track w U (Gain.tip b) y ∧
      ∀ n, 2 ≤ n → Sync w a U n (y n) (x n) := by
  let P (n : ℕ) (z : Log) :=
    ∃ d, Games.Tighten Way.L d U ∧ d ≤ T ∧ Saga.Lock w a b ok d n z (x n)
  let R (n : ℕ) (y z : Log) := Delta w U n (z-y)
  have start : ∃ z : Log, P 2 z ∧ R 1 0 z := by
    obtain ⟨z, l, m⟩ := Saga.launch p q h t.large
    refine ⟨z, ⟨T, t, le_rfl, l⟩, ?_⟩
    simpa only [R, sub_zero] using m.mono t.lt.le
  have step n (hn : 2 ≤ n) (y : Log) (hy : P n y) : ∃ z : Log, P (n+1) z ∧ R n y z := by
    obtain ⟨d, v, le, l⟩ := hy
    have r := v.left.lt.le.trans le
    obtain ⟨z, l', m⟩ := Saga.step p q h v.left r hn l
    exact ⟨z, ⟨_, v.right, r, l'⟩, m.mono v.right.lt.le⟩
  obtain ⟨y, one, hy, m⟩ := chain P R _ start step
  refine ⟨y, ⟨fun [i : UIdx] => congrFun one i, fun n hn => ?_, m⟩, fun n hn => ?_⟩ <;>
    obtain ⟨_, v, _, l⟩ := hy _ hn
  · exact l.record.mono v.lt.le
  · exact ⟨l.slots.mono v.lt.le, q.linked l.coupled⟩

/-- Carry a track at an endpoint into the interpolating theater. -/
theorem carry [Stage.Setup] [Bank.SpotAPI] [Solder.API]
    (new : Studio w) (old : Studio a) (e : w.Inherits a b)
    (t : Games.Tighten Way.L T U) (h : Restrained a b T x) :
    Bridge w a b ∧ ∃ y : ℕ → Log, Track w U (Gain.tip b) y ∧
      ∀ n, 2 ≤ n → Sync w a U n (y n) (x n) := by
  obtain ⟨ok, q⟩ := Solder.API.pact new.online old.online e
  have p : Bridge w a b := by
    refine ⟨new, old, e, q.layout, ?_⟩
    filter_upwards [Stage.Setup.copy new.online old.online e, e.reused new.online old.online]
      with _ copy r i hi
    exact ⟨(copy i hi).1, (copy i hi).2, fun _ => by rw [dy_zero, r.here hi],
      fun h => r.link hi h.le⟩
  exact ⟨p, with_pact p q t h⟩
end

/-! ## Comparing the evaluations -/

variable {z₀ : Hy (V 4)} {Γ : Hy WaveFn}

lemma Clear.rotate (p : w.Inherits a b) {f : Hy Film} (c : Clear w Γ f)
    (hx : Ev (z₀ ∈ w.site.exterior)) :
    let P : Hy ℝ := w.site.carrier z₀ + f.p z₀
    ‖w.scale.K⁻¹ • f.v (z₀, w.scale.K * P) -
      a.scale.K⁻¹ • f.v (z₀, a.scale.K * P)‖ ≺[w.scale.poly] 1 := by
  intro P
  have hp : ‖P‖ ≲[w.scale.poly] 1 := (c.phase hx).value.mono w.scale.sub_le
  have k : a.scale.K ≐[w.scale.poly] 1 := p.poly.symm ▸ a.scale.K_poly
  have e : w.scale.K - a.scale.K ≺[w.scale.poly] 1 := p.close
  apply Budget.StrictBound.norm_gap_trans (g := w.scale.K⁻¹ • f.v (z₀, a.scale.K * P))
  · simp only [← smul_sub, norm_smul]
    refine Budget.Bound.trans_strict (.mul .rfl ((c.lip hx ..).mono w.scale.sub_le)) ?_
    simp only [← sub_mul]
    ugrow [e, hp, w.scale.a_poly, w.scale.K_poly]
  · simp only [← sub_smul, norm_smul]
    have ie : Ev (w.scale.K⁻¹ - a.scale.K⁻¹ =
        -(w.scale.K - a.scale.K) / (w.scale.K * a.scale.K)) := by
      filter_upwards [w.scale.K_pos, a.scale.K_pos] with _ h g
      field_simp
      ring
    ugrow [ie, e, k, w.scale.a_poly, w.scale.K_poly,
      (c.wave hx (a.scale.K * P)).value.mono w.scale.sub_le]

lemma Studio.open_ext (g : Studio w) : Ev (IsOpen w.site.exterior) :=
  g.pos.mono fun p => p.open_exterior

abbrev torch (w : Theater) (b : Bool) : Hy WaveFn :=
  w.site.lantern (Gain.tip b)

/-- Reduced metric of a history. -/
abbrev picture (w : Theater) (j : Log) : Hy Fabric :=
  image w.site (j w.scale.a)

variable {j k : Log}

lemma Sync.mono (h : Sync w a T n j k) (le : d₀ ≤ T) : Sync w a d₀ n j k :=
  ⟨h.slots.mono le, h.linked⟩

/-- Synchronized histories ready for evaluation. -/
structure Compare (w a : Theater) (b : Bool) (n : ℕ) (j k : Log) : Prop extends Bridge w a b where
  sync : Sync w a reach n j k
  record : Good a reach n (Gain.tip b) k
  target : Capture w (torch w b) (j w.scale.a)
  source : Capture a (torch a b) (k a.scale.a)

namespace Compare
variable (c : Compare w a b n j k)
include c

lemma retime [EvalAPI] (hx : Ev (z₀ ∈ a.site.exterior)) :
    ‖cam a.site (film k w.scale.a) z₀ - picture a k z₀‖ ≺[w.scale.poly] 1 := by
  have h : a.scale.a - w.scale.a ≺[a.scale.poly] 1 := by
    rw [← c.inh.poly]
    have e : Ev (a.scale.a - w.scale.a = -(w.scale.a - a.scale.a)) := .of_forall (neg_sub ..).symm
    ugrow [c.inh.a_near, e]
  rw [c.inh.poly]
  refine Gate.savings fun l => Budget.Bound.norm_gap_symm ?_
  refine .trans (.norm_ev_eq ?_) (c.source.toClear.stable (v := film k w.scale.a) hx
    (EvalAPI.eval_subst c.record.change h l c.old.open_ext))
  exact hx.mono fun hx => by rw [picture, image_exterior _ hx]

lemma mean (hx : Ev (z₀ ≠ 0)) :
    ‖(film j w.scale.a).g z₀ - (film k w.scale.a).g z₀‖ ≺[w.scale.poly] 1 :=
  Gate.savings fun l => (Tail.eval c.sync.linked.tail |>.2 z₀ hx l).value

lemma exterior [EvalAPI] (hx : Ev (z₀ ≠ 0)) (hz : Ev (z₀ ∈ w.site.exterior)) :
    ‖picture w j z₀ - picture a k z₀‖ ≺[w.scale.poly] 1 := by
  have he := (c.layout.and hz).mono fun ⟨l, hz⟩ => l.ext hz
  refine Budget.StrictBound.norm_gap_trans ?_ (c.retime he)
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_)
    ((c.mean hx).norm_add (c.target.toClear.rotate c.inh hz))
  filter_upwards [hz, he, c.layout, c.sync.linked.silent, c.sync.linked.wave, c.sync.linked.phase]
    with _ hz he l s v p
  rw [picture, image_exterior _ hz]
  change cam _ (film j _) _ - _ = _ + (_ - a.site.K⁻¹ • (film j _).v (_, a.site.K *
    (_ + (film j _).p z₀)))
  rw [cam, cam, add_sub_add_comm]
  refine congrArg _ (congrArg _ ?_)
  rw [v w.scale.a]
  by_cases h : z₀ ∈ a.site.aperture
  · rw [l.carrier h, p _ h]; rfl
  · rw [s _ z₀ he h, s _ z₀ he h]

end Compare

/-- Value at a packet, in Cartesian coordinates. -/
lemma Developed.here {s : Site} {u : Book} (d : Developed s u) (p : Position s)
    {i : UnitID} (hi : s.has i) {z} (hz : z ∈ (s.inlet i).c.diamond reach) :
    image s u (s.way.here i z) =
      (s.way.link i z)⁻¹ *ᵥ inset s i (copy s u i) z := by
  rw [← p.film_here hi]
  exact ((p.film_lift hi hz).mpr (d.zoom hi hz)).symm

lemma Developed.still {s : Site} {u : Book} (d : Developed s u) (p : Position s)
    {i : UnitID} (hi : s.home i) {z} (hz : z ∈ (s.inlet i).c.diamond reach)
    (m : (Through.view (s.inlet i) (u.1 i)).1 z = s.way.liftU i u.2.g z)
    (q : (u.1 i).2.2 = 0) :
    image s u (s.way.here i z) = u.2.g (s.way.here i z) := by
  rw [d.here p hi.1 hz, copy_home hi, ← p.film_here hi.1]
  refine (p.film_lift hi.1 hz).mpr (Eq.trans ?_ m)
  rw [inset, Pi.sub_apply, Cove.cam, Cove.wave, q, Pi.zero_apply, smul_zero, add_zero, Cove.media,
    add_sub_cancel_left]
  rfl

abbrev Dia (w : Theater) (i : Hy UnitID) (z : Hy (V 4)) : Prop :=
  Ev (z ∈ (w.site.inlet i).c.diamond reach)

namespace Compare
variable (c : Compare w a b n j k) {i : Hy UnitID} (hi : Ev (w.site.home i))
  (hz : Dia w i z₀)
include c hi hz

lemma passive [EvalAPI] (hp : Ev (¬a.site.has i)) :
    ‖picture w j (w.site.way.here i z₀) - picture a k (w.site.way.here i z₀)‖ ≺[w.scale.poly] 1 := by
  have he : Ev (w.site.way.here i z₀ ∈ a.site.exterior \ a.site.aperture) := by
    filter_upwards [c.new.pos, hi, hz, c.layout, hp] with _ p hi hz l hp
    exact l.passive hi.1 hp (p.here_pod hi.1 reach_range hz)
  refine Budget.StrictBound.norm_gap_trans ?_ (c.retime (he.mono And.left))
  have core := c.new.core (hi.mono And.left)
  have s := c.sync.slots.passive hi hp
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_)
    (c.mean (.of_forall (putAt_ne i.origin (w.site.way.blow i z₀))))
  filter_upwards [he, c.new.pos, hi, hz, c.target.developed, s.points core reach_range, s.dry.quiet,
    c.sync.linked.silent] with _ he p hi hz d m q silent
  rw [picture, d.still p hi hz ((m _).1 hz) (q _), cam, silent _ _ he.1 he.2, smul_zero, add_zero]
  rfl

lemma active [Spindle] [Loom] (ha : Ev (a.site.has i)) :
    ‖picture w j (w.site.way.here i z₀) - picture a k (w.site.way.here i z₀)‖ ≺[w.scale.poly] 1 := by
  have ok : Ev (bOK a.scale.a w.scale.a) := by
    have e : Ev (w.scale.a ≤ 1) := by ugrow [w.scale.a_sub]
    filter_upwards [e, c.inh.a_le, w.scale.a_pos] with _ e h p
    exact ⟨p.ne', by rw [abs_of_pos p]; exact le_min h e⟩
  have joint : Joint w a b i := ⟨c.toBridge, hi, ha⟩
  have near : w.scale.a - a.scale.a ≺[a.scale.poly] 1 := c.inh.poly ▸ c.inh.a_near
  have big : Ev (‖z₀‖ < 1) := by
    filter_upwards [c.new.pos, hi, hz] with _ p hi hz
    exact p.zoom_small hi.1 ((w.site.inlet i).c.diamond_mono reach_le hz)
  have d : Dia a (i.reduce a.site.ticks) z₀ := by
    filter_upwards [joint.old_eq, hz] with _ e hz; rwa [e.1]
  have h := c.record.inside _ joint.old_home
  have v := Loom.nearby (c.old.hall (joint.old_home.mono And.left))
    h.fit.reg ok near z₀ d 0
  rw [c.inh.poly]
  have s := ((c.old.seat ha).linkInv big).val.mono (a.level_le_sub.trans a.scale.sub_le)
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_)
    (Budget.Bound.trans_strict (mv_bound s .rfl) v)
  filter_upwards [c.new.pos, c.old.pos, c.target.developed, c.source.developed, hi, hz, big,
    c.twin, ha, c.sync.slots.active hi ha, c.old.echo_inlet ha]
    with _ p q g h hi hz big e ha u f
  have t := e i ha
  have y : (j w.scale.a).1 i = crew k (i.reduce a.site.ticks) w.scale.a := congrFun u _
  rw [picture, picture, g.here p hi.1 hz, t.here, dy_zero, t.link big,
    h.here q ha (by rwa [← t.inlet]), ← Matrix.mulVec_sub, copy_home hi, y,
    inset, inset, t.inlet, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, ← f]
  rfl

lemma here [EvalAPI] [Spindle] [Loom] :
    ‖picture w j (w.site.way.here i z₀) - picture a k (w.site.way.here i z₀)‖ ≺[w.scale.poly] 1 := by
  by_cases h : Ev (a.site.has i)
  · exact c.active hi hz h
  · exact c.passive hi hz (ev_not.mpr h)

end Compare

lemma Position.enter {s : Site} (p : Position s) {x : V 4} (hx : x ≠ 0) :
    x ∈ s.exterior ∨ ∃ i z, s.home i ∧ z ∈ (s.inlet i).c.diamond reach ∧
      ∃ m : ℤ, s.way.here i z = dy (m * s.ticks) x := by
  rcases p.cover hx with h|⟨i, hi, h⟩
  · exact .inl h
  have hx := p.diamond_reduce hi reach_le (s.diamond_mono i reach_range.1 h)
  rw [← p.zoom_image (p.reduce_home hi).1 reach_le, ← neg_mul] at hx
  obtain ⟨z, hz, e⟩ := hx
  exact .inr ⟨_, z, p.reduce_home hi, hz, _, e⟩

lemma Compare.fuzzy [EvalAPI] [Spindle] [Loom] (c : Compare w a b n j k)
    (hx : Ev (z₀ ≠ 0)) :
    ‖picture w j z₀ - picture a k z₀‖ ≺[w.scale.poly] 1 := by
  rcases ev_or.mp ((c.new.pos.and hx).mono fun ⟨p, hx⟩ => p.enter hx) with h|h
  · exact c.exterior hx h
  obtain ⟨i, e⟩ := ev_exists.mp h
  obtain ⟨z, e⟩ := ev_exists.mp e
  obtain ⟨hi, e⟩ := ev_and.mp e
  obtain ⟨hz, e⟩ := ev_and.mp e
  refine Budget.Bound.trans_strict (.norm_ev_eq ?_) (c.here hi hz)
  filter_upwards [e, c.target.developed, c.source.developed, c.inh.ticks] with _ e g h t
  obtain ⟨m, u⟩ := e
  rw [u, picture, picture, g.echo.int_mul, (h.echo.of_dvd t).int_mul]

theorem Compare.close [EvalAPI] [Spindle] [Loom] [Bank.API] [Through.Kinetics]
    [Forward.Radii] [FieldAPI]
    (c : Compare w a b n j k) (m : ℕ) :
    Gate.Close w.scale m (photo w.site (j w.scale.a)) (photo a.site (k a.scale.a)) :=
  (c.target.printing c.new).inherits (c.source.printing c.old) c.inh fun _ hx =>
    Gate.slow (c.fuzzy hx) _

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rest.Gallery
