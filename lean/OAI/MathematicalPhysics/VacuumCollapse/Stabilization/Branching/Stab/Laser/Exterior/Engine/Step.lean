module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine.Foundation
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine

/-!
# Exterior engine: steps

Defect evolution up to and including order n. The raw inputs and those considered
under corrections are represented in common linear charts with smooth readouts,
making it possible to reason by secants there. The shifted contribution from the
pinned session can be computed even about a generic history: for this we use
comparison with the same correction about the background kick alone.

Scene: obtain eligible defect coefficients; use hits to produce actions, preserving
this under log-interpolation. Thus we meet the matching game session demands.
Then the saturation prerequisites including mixing on nonlinear parameter grids;
proof of `Engine.API`.

Fourth-order award for the pinned job: this works because we also
propagate that the shift is invisible in the slow screen; in flash
mode, track the awarded term through all steps by only earning it
once, at the initial slice. There we identify the input exactly
(`Scene.first`), enabling a solver to use the specific broadcast.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances

namespace Rig

open Space

variable {m n k q : ℕ}

/-! ## Ordinary secants -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {g : E → F} {x v y : ℝ → E}

def inc (g : E → F) (x v : ℝ → E) (b : ℝ) : F :=
  g (x b + v b) - g (x b)

omit [NormedSpace ℝ E] in
lemma centered (h : Weak 1 x) : Weak 1 (fun b => x b - 0) :=
  h.congr' fun _ => (sub_zero _).symm

lemma inc_weak (hg : ContDiffAt ℝ ∞ g 0) (hx : Weak 1 x) (hv : Weak n v) (hn : 1 ≤ n) :
    Weak n (inc g x v) :=
  Weak.comp_sub (hv.congr' fun _ => (add_sub_cancel_left ..).symm)
    hg (centered (hx.add (hv.mono hn))) (centered hx)

lemma rectangle (hg : ContDiffAt ℝ ∞ g 0) (hx : Weak 1 x) (hy : Weak 1 y)
    (e : Weak 2 (fun b => y b - x b)) (hv : Weak q v) (hq : 2 ≤ q) :
    Weak (q+2) (inc g y v - inc g x v) := by
  let d := fderiv ℝ g
  have dd := e.comp_sub (hg.fderiv_right (m := ∞) (by simp)) (centered hy) (centered hx)
  have h : Weak (q+2) (fun b => d (y b) (v b) - d (x b) (v b)) :=
    hv.bilinear dd (.apply ℝ F)
  have hq' : 1 ≤ q := Nat.le_of_succ_le hq
  refine ((((secant hy hv hq' hg).sub (secant hx hv hq' hg)).mono
    (Nat.add_le_add_left hq q)).add h).congr' fun b => ?_
  rw [sub_sub_sub_comm, sub_add_cancel]
  rfl

lemma inc_mix (hg : ContDiffAt ℝ ∞ g 0) (hx : Weak 1 x)
    {v : Fin (k+1) → ℝ → E} (hv : ∀ j, Weak q (v j)) (hq : 1 ≤ q) :
    Weak (q+q) (inc g x (logmix v) - logmix fun j => inc g x (v j)) := by
  refine ((secant hx (weak_logmix hv) hq hg).sub (weak_logmix fun j =>
    secant hx (hv j) hq hg)).congr' fun b => ?_
  simp only [logmix, pmix_sub, Pi.sub_apply, map_pmix, inc, sub_sub_sub_cancel_right]

lemma inc_trace (hg : ContDiffAt ℝ ∞ g 0) (hx : Weak 1 x) (v : E) (hn : 1 ≤ n) :
    Trace n (inc g x (fun b => b^n • v)) (fun _ => deriv (fun r : ℝ => g (r • v)) 0) := by
  have hv := Trace.monomial n (P1.const (d := 0) v)
  have e : deriv (fun r : ℝ => g (r • v)) 0 = fderiv ℝ g 0 v := by
    have l : HasDerivAt (fun r : ℝ => r • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (HasFDerivAt.comp_hasDerivAt _
      (by simpa using (hg.differentiableAt (by simp)).hasFDerivAt) l).deriv
  rw [e]
  exact Trace.comp_sub (hv.congr' (fun _ => (add_sub_cancel_left ..).symm) (fun _ => rfl))
    hg (centered (hx.add (hv.weak.mono hn))) (centered hx)

end

/-! ## Changes in charts -/

variable {R : Type} [AddCommGroup R] [Module ℝ R]
variable {t : Rig R}
variable {K : Key} {π : Projection K R} {C : Cast K.count} {B : Badge R} {Γ : Seed K}
  {χ : Exchange K}

def delta (t : Rig R) (x v : Hist (Input R)) : Hist Output :=
  t.val (x+v) - t.val x

namespace Runs

variable (g : t.Runs π Γ C B χ)
include g
variable {x v y : Hist (Input R)}

omit g in
lemma chart_delta {i : t.space.Frame K.ω} [UIdx] {X V : ℝ → i → ℝ}
    (ex : ∀ b, chart i (X b) = x b) (ev : ∀ b, chart i (V b) = v b)
    (a : Tag) (z : Spot) (b : ℝ) :
    a.get z (t.delta x v b) = inc (fun y => a.get z (t.read (chart i y))) X V b := by
  simp only [delta, Pi.sub_apply, val, Pi.add_apply, inc, map_sub, map_add, ex, ev]

lemma changes (hx : t.space.Reach K.ω 1 x) (hv : t.space.Reach K.ω n v) (hn : 1 ≤ n) :
    Ev (Soft n (t.delta x v)) := by
  obtain ⟨i, ix, iv⟩ := (Eventually.and hx hv).exists
  filter_upwards [ix, iv, g.smoothChart i] with _ ⟨_, h, ex⟩ ⟨_, j, ev⟩ sm a z
  exact (inc_weak (sm a z) h j hn).congr' fun _ => (chart_delta ex ev a z _).symm

lemma primary (hx : t.space.Reach K.ω 1 x) {d : Hy (Input R)}
    (hd : t.space.screen.Ok K.ω.sub 1 d) (hn : 1 ≤ n) :
    Ev (Record n (t.delta x fun b => b^n • d)
      (fun _ => diff (fun r => t.read (r • d)))) := by
  obtain ⟨i, ix, iv⟩ := (Eventually.and hx (captureOk g.ok .sub hd)).exists
  filter_upwards [ix, iv, g.smoothChart i] with _ ⟨_, h, ex⟩ ⟨u, e⟩ sm a z
  exact (inc_trace (sm a z) h u hn).congr'
    (fun _ => (chart_delta ex (fun _ => by rw [map_smul, e]) a z _).symm)
    (fun _ => by simp only [Tag.get_diff, map_smul, e])

/-- Comparing the same correction about two different histories. -/
lemma secondary (hx : t.space.Reach K.ω 1 x) (hy : t.space.Reach K.ω 2 (y-x))
    (hv : t.space.Reach K.ω q v) (hq : 2 ≤ q) :
    Ev (Soft (q+2) (t.delta y v - t.delta x v)) := by
  obtain ⟨i, ⟨ix, iy⟩, iv⟩ := ((Eventually.and hx hy).and hv).exists
  filter_upwards [ix, iy, iv, g.smoothChart i] with _ ⟨X, h, ex⟩ ⟨Z, j, ey⟩ ⟨_, k, ev⟩ sm a z
  have e b : chart i (Z b + X b) = y b := by
    rw [map_add, ey, ex, Pi.sub_apply, sub_add_cancel]
  refine (rectangle (sm a z) h ((j.mono (by decide)).add h)
    (j.congr' fun _ => (add_sub_cancel_right ..).symm) k hq).congr' fun _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, chart_delta e ev, chart_delta ex ev]

/-- Changing the inputs by a log-interpolation of corrections
interpolates their defect changes, up to second order in the corrections. -/
lemma blend (hx : t.space.Reach K.ω 1 x) {v : Fin (k+1) → Hist (Input R)}
    (hv : ∀ j, t.space.Reach K.ω q (v j)) (hq : 1 ≤ q) :
    Ev (Soft (q+q) (t.delta x (logmix fun j => v j) - logmix fun j => t.delta x (v j))) := by
  obtain ⟨i, ix, iv⟩ := (Eventually.and hx (eventually_all.mpr hv)).exists
  filter_upwards [ix, eventually_all.mpr iv, g.smoothChart i] with _ ⟨_, h, ex⟩ iv sm a z
  choose V hh e using iv
  refine (inc_mix (sm a z) h hh hq).congr' fun b => ?_
  have f r : chart i (logmix V r) = logmix (fun j => v j) r := by
    simp only [logmix, map_pmix, e]
  rw [Pi.sub_apply, Pi.sub_apply, map_sub, chart_delta ex f]
  simp only [logmix, map_pmix, chart_delta ex (e _)]

end Runs

/-! ## Input histories -/

variable {w : Scale} {β : Budget} {s : Stage} {T : ℝ}

structure Back (t : Rig R) (w : Scale) {dof : ℕ} (C : Cast dof) (B : Badge R)
    (h : Hist (Duo R)) : Prop where
  hp : Hp t.bg w.sub 1 h
  zero : C.kind = .nonlinear → Ev (∀ b, h b = 0)
  lin : C.kind ≠ .nonlinear →
    Hp t.bg w.sub 1 (fun b => b • B.bgKick) ∧
    Hp t.bg w.sub 2 (fun b => h b - b • B.bgKick)

def args (h d : Hist (Duo R)) : Hist (Input R) :=
  fun b => (b^4, h b, d b)

def here : Duo R →ₗ[ℝ] Input R :=
  (LinearMap.inr ..).comp (LinearMap.inr ..)

lemma here_apply (d : Duo R) : here d = (0, 0, d) := rfl

def embed (v : Hist (Duo R)) : Hist (Input R) :=
  fun b => here (v b)

def raw (t : Rig R) (h d : Hist (Duo R)) : Hist Output :=
  t.val (args h d)

def dry (t : Rig R) (h d : Hist (Duo R)) : Hist Output :=
  fun b => t.F 0 (h b) (d b)

variable {h d : Hist (Duo R)} {c : Hist Output}

lemma SetUp.soft (p : t.SetUp w B n s h d) : Ev (Soft n (t.raw h d)) := by
  filter_upwards [p.weak] with _ h a z
  exact (h a z).mono (by cases s <;> simp only [accuracy] <;> (try split) <;> omega)

namespace Runs

variable (g : t.Runs π Γ C B χ)
include g

lemma noBack (hn : C.kind = .nonlinear) : t.Back K.ω C B 0 :=
  ⟨.zero g.bg, fun _ => .of_forall fun _ => rfl, fun h => (h hn).elim⟩

lemma kickSlim : Coeff t.act K.ω.slim 1 B.kick := by
  by_cases hn : C.kind = .nonlinear
  · exact (g.badged hn).coeff
  exact (Coeff.zero g.act).congr g.act (g.no_kick hn)

lemma kick : Coeff t.act K.ω.sub 1 B.kick :=
  g.kickSlim.mono g.act K.ω.slim_le

lemma active (p : t.SetUp K.ω B n s h d) : Hp t.act K.ω.sub 1 d :=
  ((p.tail.mono (by decide)).add g.kick.seed).copy
    (.of_forall fun _ => (sub_add_cancel ..).symm)

lemma freqHp : Hp t.freq K.ω.sub 4 (fun b => b^4) := by
  have h : Coeff t.freq K.ω.sub 4 1 :=
    ⟨(t.scalarOk).mpr (by simpa only [one_mul] using g.cost),
      .of_forall trivial, ⟨0, .of_forall trivial⟩⟩
  exact h.mon.copy (.of_forall fun _ => (mul_one _).symm)

lemma pack {p : Hist ℝ} (hp : Hp t.freq β n p) (hh : Hp t.bg β n h)
    (hd : Hp t.act β n d) :
    Hp t.space β n (fun b => (p b, h b, d b)) :=
  hp.prod (hh.prod hd g.bg g.act) t.freqOk (g.bg.prod g.act)

lemma argsHp (hh : Hp t.bg K.ω.sub 1 h) (hd : Hp t.act K.ω.sub 1 d) :
    Hp t.space K.ω.sub 1 (args h d) :=
  g.pack (g.freqHp.mono (by decide)) hh hd

lemma embeds (hd : Hp t.act β n d) :
    Hp t.space β n (embed d) :=
  g.pack (.zero t.freqOk) (.zero g.bg) hd

lemma wet (hh : Hp t.bg K.ω.sub 1 h) (hd : Hp t.act K.ω.sub 1 d) :
    Ev (Soft 4 (t.raw h d - t.dry h d)) := by
  have x := g.pack (.zero t.freqOk) hh hd
  have v := g.pack g.freqHp (.zero g.bg) (.zero g.act)
  simpa only [delta, Pi.add_def, Prod.mk_add_mk, zero_add, add_zero] using!
    g.changes (x.reach g.ok) (v.reach g.ok) (by decide)

lemma hush {p : Hist ℝ} (hp : Hp t.freq K.ω.sub 1 p) (hh : Hp t.bg K.ω.sub 1 h)
    (hz : Ev (∀ b, p b = 0) ∨ C.kind = .nonlinear) :
    Ev ((fun b => t.F (p b) (h b) 0) =ᶠ[𝓝[≠] 0] 0) :=
  ((g.pack hp hh (.zero g.act)).reach g.ok).germ g.ok
    (q := fun _ => True) (.of_forall (Eventually.of_forall fun _ => trivial))
    (fun _ _ hx _ => g.smooth.zero (hz.imp_left fun h => h.mono fun h => h _) (t.spaceDot hx))

lemma silence (hh : Hp t.bg K.ω.sub 1 h) :
    Ev (t.dry h 0 =ᶠ[𝓝[≠] 0] 0) :=
  g.hush (.zero t.freqOk) hh (.inl (.of_forall fun _ => rfl))

lemma lowDry (back : t.Back K.ω C B h) (e : Ev (∀ b, d b = b • B.kick)) :
    Ev (∃ S : Output, WaveZero S ∧ Record 2 (t.dry h d) (fun _ => S) ∧
      Record 2 (t.dry 0 (fun b => b • B.kick)) (fun _ => S)) := by
  by_cases hn : C.kind = .nonlinear
  · filter_upwards [e, back.zero hn, (g.badged hn).defect] with _ e a ⟨S, z, f⟩
    have k := (Record.mon 2 S).congr (EventuallyEq.symm
      (show (fun y => t.F 0 0 (y • B.kick)) =ᶠ[_] _ from
        f.filter_mono nhdsWithin_le_nhds))
    exact ⟨S, z, k.congr (.of_forall fun b => by rw [dry, e, a]), k⟩
  filter_upwards [e, g.no_kick hn, g.silence back.hp, g.silence (.zero g.bg)] with _ e z a b
  have k : Record 2 0 (fun _ => 0) := (Record.mon 2 0).congr (.of_forall fun _ => smul_zero _)
  refine ⟨0, fun _ => rfl, (k.congr a.symm).congr (.of_forall fun r => ?_),
    (k.congr b.symm).congr (.of_forall fun r => ?_)⟩
  · simp only [dry, e, z, smul_zero, Pi.zero_apply]
  · simp only [dry, z, smul_zero, Pi.zero_apply]

/-- Critical order-two coefficient: use the dry path (frequency zero) for the
origin in the slim budget rather than spending specific costs. -/
lemma low (back : t.Back K.ω C B h) (e : Ev (∀ b, d b = b • B.kick)) :
    ∃ S : Hy Output, Ev (Record 2 (t.raw h d) (fun _ => S)) ∧
      t.Origin K.ω K.ω.slim 2 S ∧ Ev (WaveZero S) := by
  obtain ⟨S, m⟩ := ev_exists.mp (g.lowDry back e)
  refine ⟨S, ?_, g.origin (g.embeds g.kickSlim.seed) .small m.right.right 0, m.left⟩
  filter_upwards [m.right.left, g.wet back.hp (g.kick.seed.copy e)] with _ k v
  exact k.move (v.mono (by decide))

lemma lowStart (back : t.Back K.ω C B h) (e : Ev (∀ b, d b = b • B.kick)) :
    t.SetUp K.ω B 2 .a h d where
  start _ h := (by cases h.1)
  premium _ h := (by omega)
  tail := (Hp.zero g.act).copy (e.mono fun e _ => sub_eq_zero.mpr (e _))
  early _ := e
  slow h := (h ⟨rfl, rfl⟩).elim
  weak :=
    let ⟨_, k, _⟩ := g.low back e
    k.mono fun k => k.soft

lemma blank {n : ℕ} (test : C.kind = .pin → n = 4)
    (kick : Ev (B.kick = 0)) (col : Ev (B.col = 0))
    (hw : Ev (Soft n (t.raw h 0))) : t.SetUp K.ω B n .a h 0 := by
  have e := kick.mono fun k (b : ℝ) => show (0 : Duo R) = b • B.kick from by rw [k, smul_zero]
  refine ⟨(Hp.zero g.act).copy (e.mono fun e _ => sub_eq_zero.mpr (e _)),
    fun _ => e, fun _ => g.act.slow.congr g.act.slow.zero ?_, hw,
    fun _ _ => .of_forall rfl, fun a _ ne => (ne ⟨test (g.award a), rfl⟩).elim⟩
  filter_upwards [e, col] with _ e z
  rw [← e, z, smul_zero, Pi.zero_apply, sub_self, sub_self]

lemma nilStart (hn : C.kind = .nonlinear) (kick : Ev (B.kick = 0)) (col : Ev (B.col = 0)) :
    t.SetUp K.ω B n .a 0 0 :=
  g.blank (by rw [hn]; exact nofun) kick col ((g.hush (g.freqHp.mono (by decide)) (.zero g.bg) (.inr hn)).mono
    fun h => Soft.of_zero h)

omit g in
lemma rows (h : C.kind ≠ .nonlinear) :
    C.kind.start = 2 ∨ (C.kind.start = 4 ∧ (C.kind = .control ∨ C.kind = .pin)) := by
  cases e : C.kind
  · exact (h e).elim
  · exact .inl rfl
  · exact .inr ⟨rfl, .inl rfl⟩
  · exact .inr ⟨rfl, .inr rfl⟩

omit g in
lemma starts (h : C.kind ≠ .nonlinear) : 2 ≤ C.kind.start := by
  rcases rows h with e|⟨e, _⟩ <;> omega

lemma linearStart (hn : C.kind ≠ .nonlinear) (back : t.Back K.ω C B h) :
    t.SetUp K.ω B C.kind.start .a h 0 := by
  rcases rows hn with e|⟨e, hc⟩
  · rw [e]
    exact g.lowStart back ((g.no_kick hn).mono fun k _ => by rw [k, smul_zero]; rfl)
  rw [e]
  refine g.blank (fun _ => rfl) (g.no_kick hn) (g.no_col hc) ?_
  filter_upwards [g.silence back.hp, g.wet back.hp (.zero g.act)] with _ z w
  exact (Soft.of_zero z).move w

end Runs

/-! ## Scene: a setup at an allowed stage -/

structure Scene (t : Rig R) (π : Projection K R) (Γ : Seed K) (C : Cast K.count) (B : Badge R)
    (χ : Exchange K) (n : ℕ) (s : Stage) (h d : Hist (Duo R)) : Prop where
  run : t.Runs π Γ C B χ
  row : 2 ≤ n
  start : C.kind.start ≤ n
  back : t.Back K.ω C B h
  setup : t.SetUp K.ω B n s h d

def scope (π : Projection K R) (C : Cast K.count) (T : ℝ) (n : ℕ)
    (h d : Hist (Duo R)) (r : ℝ) (q : Slot K) : Hy View :=
  K.radar q.1 T (C.role q.1 q.2) n (fun b => π q.1 (h b q.2)) (fun b => π q.1 (d b q.2)) r

namespace Scene

variable (o : t.Scene π Γ C B χ n s h d)
include o

lemma hp : Hp t.space K.ω.sub 1 (args h d) := o.run.argsHp o.back.hp (o.run.active o.setup)

lemma reach : t.space.Reach K.ω 1 (args h d) := o.hp.reach o.run.ok

lemma coeff : ∃ (c : Hist Output), Ev (Record n (t.raw h d) c) ∧ (∃ m, Ev (P1 m c)) :=
  let ⟨_, a, b, _⟩ := o.run.readout o.hp .sub o.setup.soft
  ⟨_, a, b⟩

variable (recH : Ev (Record n (t.raw h d) c))
include recH

/-- At the start of the fourth-order test the active history is blank.
The slice is fixed by the frequency derivative alone. -/
lemma first (r : ℝ) (hB : B.award) (hn : n = 4) (hs : s = .a) :
    Ev (c r = diff (fun y => t.F y 0 0)) := by
  have ok : t.space.screen.Ok K.ω.sub 1 (1, 0, 0) :=
    Screen.ok_prod.mpr ⟨(t.scalarOk).mpr (by simpa only [one_mul] using o.run.cost),
      Screen.ok_prod.mpr ⟨o.run.bg.valid.zero, o.run.act.valid.zero⟩⟩
  have x := (o.run.pack (.zero t.freqOk) o.back.hp (.zero o.run.act)).reach o.run.ok
  filter_upwards [recH, o.run.primary x ok (Nat.le_of_succ_le o.row),
    o.setup.start hB ⟨hn,hs⟩, o.run.silence o.back.hp] with _ w z d0 dry0
  have ey (y : ℝ) : y • ((1, 0, 0) : Input R) = (y, 0, 0) := by simp
  simp only [ey] at z
  refine congrFun (w.unique (z.congr ?_)) r
  filter_upwards [dry0] with b dry0
  change t.F 0 (h b) 0 = 0 at dry0
  simp [delta, val, read, hn, dry0, raw, args, d0]

lemma diagonal (hn : C.kind = .nonlinear) : Ev (∀ r, Diag (c r)) := by
  have a : Ev (∀ᶠ b in 𝓝[≠] 0, Diag (t.raw h d b)) :=
    o.reach.germ o.run.ok (q := fun _ => True) (.of_forall (Eventually.of_forall fun _ => trivial))
      fun _ _ hx _ => o.run.smooth.diag hn (t.spaceDot hx)
  filter_upwards [recH, a] with _ f a using f.diag a

lemma parity : Ev (∀ r, MirrorOutput (c r) (((-1 : ℝ)^n) • c r)) := by
  have a : Ev (∀ᶠ b in 𝓝[≠] 0, MirrorOutput (t.raw h d b) (t.raw h d (-b))) := by
    refine o.reach.germ o.run.ok (q := fun _ => True) (.of_forall (Eventually.of_forall fun _ => trivial))
      fun b _ hx hy => ?_
    have m := (o.hp.mirror o.run.ok).mono fun h => (h b).2
    have ny : t.Tiny ((-b)^4) (h (-b)) (d (-b)) := t.spaceDot hy
    have e (b : ℝ) : (-b)^4 = b^4 := (by decide : Even 4).neg_pow b
    simp only [e] at ny
    simp only [raw, val, args, e]
    exact o.run.smooth.mirror (t.spaceDot hx) ny m.left m.right
  filter_upwards [recH, a] with _ f a using f.parity a

lemma odd (hn : Odd n) : Ev (∀ r, SlowZero (c r)) :=
  (o.parity recH).mono fun p r => (p r).slow hn

lemma eligible (live : Live n s) (r : ℝ) : t.Eligible K C n s (c r) := by
  have org := o.run.origin o.hp .sub recH r
  have low (e : n = 2) : t.Origin K.ω K.ω.slim n (c r) ∧ Ev (WaveZero (c r)) := by
    subst n
    have hs : s = .a := by
      cases s
      · rfl
      all_goals exact (Nat.not_succ_le_self 2 live).elim
    obtain ⟨S, w, g, z⟩ := o.run.low o.back (o.setup.early ⟨rfl, hs⟩)
    have eq : Ev (c r = S) := (recH.and w).mono fun p => congrFun (p.1.unique p.2) r
    exact ⟨g.congr eq, (eq.and z).mono fun p => p.1.symm ▸ p.2⟩
  refine
    { origin := ?_
      music := o.run.music org ((o.parity recH).mono fun h => h r)
      odd := fun hn => (o.odd recH hn).mono fun h => h r
      diag := fun hn => (o.diagonal recH hn).mono fun h => h r
      low := fun e => (low e).2
      stageB := ?_
      stageC := ?_ }
  · by_cases e : n = 2
    · obtain ⟨_, _, song, b, eq, _⟩ := (low e).1
      exact ⟨_, _, _, _, t.spaceSong song, b.mono K.ω.slim_le, fun _ => b, eq⟩
    obtain ⟨_, _, song, b, eq, _⟩ := org
    exact ⟨_, _, _, _, t.spaceSong song, b, fun k => (e k).elim, eq⟩
  · rintro rfl
    filter_upwards [recH, o.setup.weak] with _ f w
    refine Tag.slow_zero fun a z ha => congrFun ((f a z).eq_zero_iff.mpr ?_) r
    simpa [accuracy, ha] using! w a z
  · rintro rfl
    filter_upwards [recH, o.setup.weak] with _ f w
    exact Tag.all_zero fun a z => congrFun ((f a z).eq_zero_iff.mpr (w a z)) r

lemma face (live : Live n s) (hT : K.Range T) (r : ℝ) (q : Slot K) :
    Ev (K.Face q.1 T (c r q.2) (scope π C T n h d r q)) := by
  obtain ⟨i, j⟩ := q
  let bg : Hist View := fun b => π i (h b j)
  let a : Hist View := fun b => π i (d b j)
  have ed : Ev (∀ᶠ b in 𝓝[≠] 0,
      let S := t.raw h d b j
      (∀ x ∈ K.aperture i T, K.phaseDefect C.kind (bg b) (a b) x = S.2.1 x) ∧
      ∀ x ∈ K.overlap i T, ∀ θ, K.waveDefect i T C.kind (C.force j) b (bg b) (a b) (x, θ)
        = S.1 x + S.2.2 (x, θ)) :=
    o.reach.germ o.run.ok (K.ω.a_pos.mono fun p => eventually_smallB p)
      fun _ hb hx _ => o.run.smooth.edge i j T hT hb (t.spaceDot hx)
  obtain ⟨_, music⟩ := (o.eligible recH live r).music
  filter_upwards [recH, music, ed] with _ f m e
  let S := K.reading i T C.kind (C.force j) n bg a r
  have wave x (hx : x ∈ K.overlap i T) :
      S.1 x = (c r j).1 x ∧ ∀ θ, S.2.2 (x, θ) = (c r j).2.2 (x, θ) := by
    let p ℓ θ := (c ℓ j).1 x + (c ℓ j).2.2 (x, θ)
    have mean : circleMean (p r) = (c r j).1 x := by
      rw [circleMean_add continuous_const (m j x).trig.continuous, circleMean_const,
        (m j x).mean, add_zero]
    have h θ : Trace n (fun b => K.waveDefect i T C.kind (C.force j) b (bg b) (a b) (x, θ))
        (fun ℓ => p ℓ θ) :=
      ((f .mean (j, x, θ)).add (f .wave (j, x, θ))).congr (e.mono fun _ h => (h.2 x hx θ).symm)
    have k := Key.reading_wave hx h r
    rw [mean] at k
    exact ⟨k.1, fun θ => (k.2 θ).trans (add_sub_cancel_left ..)⟩
  suffices K.Face i T S (c r j) from this.symm
  refine ⟨fun _ hx => (wave _ hx).1, fun x hx => ?_, fun _ hx => (wave _ hx).2 _⟩
  exact Key.reading_phase hx (c := fun ℓ => (c ℓ j).2.1 x)
    ((f .phase (j, x, 0)).congr (e.mono fun _ h => (h.1 x hx).symm)) r _

end Scene

/-! ## Actions -/

def Want (n : ℕ) (s : Stage) (a : Tag) : Prop := a = .wave → s ≠ .a ∨ n = 2

/-- Secant response f cancels the coefficient c on this stage's channels. -/
structure Answers (n : ℕ) (s : Stage) (f c : ℝ → Output) : Prop where
  soft : Soft n f
  trace {a : Tag} (ha : Want n s a) (z : Spot) :
    Trace n (fun b => a.get z (f b)) (fun r => -a.get z (c r))

namespace Answers

variable {f g c : ℝ → Output}

lemma move (h : Answers n s f c) (e : Soft (n+1) (g-f)) : Answers n s g c where
  soft := h.soft.move (e.mono (Nat.le_succ _))
  trace ha z := (h.trace ha z).of_sub (by simpa only [Pi.sub_apply, map_sub] using e _ z)

lemma mix {f c : Fin (k+1) → ℝ → Output} (h : ∀ j, Answers n s (f j) (c j)) :
    Answers n s (logmix f) (fun r => pmix (fun j => c j r) r) where
  soft a z := (weak_logmix fun j => (h j).soft a z).congr' fun _ => (map_pmix ..).symm
  trace ha z := (trace_logmix fun j => (h j).trace ha z).congr'
    (fun _ => (map_pmix ..).symm) (fun _ => by rw [map_pmix]; simp [pmix])

set_option backward.isDefEq.respectTransparency.types false in
lemma wins (h : Answers n s (g-f) c) (w : Record n f c) (a : Tag) (z : Spot) :
    Weak (accuracy (s.nextRow n) s.next a) (fun b => a.get z (g b)) := by
  by_cases ha : Want n s a
  · have k : Weak (n+1) (fun b => a.get z (g b)) :=
      Trace.trace_zero_iff.mp (((h.trace ha z).add (w a z)).congr'
        (fun _ => by rw [Pi.sub_apply, map_sub, sub_add_cancel]) (fun _ => neg_add_cancel _))
    exact k.mono (by cases s <;> simp [Stage.next, Stage.nextRow, accuracy]; split <;> omega)
  simp only [Want, Classical.not_imp, not_or, not_ne_iff] at ha
  obtain ⟨rfl, rfl, hn⟩ := ha
  simpa [Stage.next, Stage.nextRow, accuracy, hn] using (w.soft.move h.soft .wave z)

lemma rest (e : ∀ a, Want n s a → ∀ z r, a.get z (c r) = 0) : Answers n s 0 c where
  soft := .of_zero .rfl
  trace ha z := Trace.zero.congr' (fun _ => (map_zero _).symm)
    (fun _ => by rw [e _ ha, neg_zero])

lemma paid {S D X : Output}
    (hd : Record n f (fun _ => D)) (hx : Record n g (fun _ => X))
    (e : SlowZero (S + D + X) ∧ (s ≠ .a ∨ n = 2 → WaveZero (S + D + X))) :
    Answers n s (f+g) (fun _ => S) where
  soft a z := ((hd a z).weak.add (hx a z).weak).congr' fun _ => (map_add ..).symm
  trace {a} ha z := by
    have zro : a.get z (S+D+X) = 0 := by
      by_cases aw : a = .wave
      · subst a; exact Tag.wave_zero _ (e.2 (ha rfl))
      exact Tag.slow _ e.1 aw
    rw [add_assoc, map_add, map_add] at zro
    exact ((hd a z).add (hx a z)).congr' (fun _ => (map_add ..).symm)
      (fun _ => eq_neg_of_add_eq_zero_right zro)

end Answers

local instance {dof : ℕ} {C : Cast dof} : Decidable (Shifted C s) := inferInstanceAs (Decidable (_ ∧ _))

def length {dof : ℕ} (C : Cast dof) (n : ℕ) (s : Stage) := if Shifted C s then n-1 else n

def offset (w : Scale) (B : Badge R) (d : Hist (Duo R)) : Hy (Duo R) :=
  d w.a - w.a • B.kick - w.σ • B.col

namespace Scene

variable (o : t.Scene π Γ C B χ n s h d)

/-- Allowed change v that cancels the defect coefficient c.
tone: improved control on the slow row of the evaluated data. -/
structure Action (o : t.Scene π Γ C B χ n s h d) (v : Hist (Duo R)) (c : Hist Output) :
    Prop where
  hp : Hp t.act K.ω.sub (length C n s) v
  tone : t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (v K.ω.a + offset K.ω B d)
  answers : Ev (Answers n s (t.delta (args h d) (embed v)) c)
  premium : B.award → t.act.slow.Ok K.ω.sub (K.ω.a ^ B.precision)
    (v K.ω.a + (d K.ω.a - B.mark K.ω))

include o

lemma four (shift : Shifted C s) : 4 ≤ n := by
  have h := o.start
  rw [shift.1] at h
  exact h

lemma award (a : B.award) : 4 ≤ n := by
  have h := o.start
  rw [o.run.award a] at h
  exact h

lemma lengths : 2 ≤ length C n s ∧ length C n s ≤ n ∧ n+1 ≤ length C n s + length C n s := by
  have r := o.row
  unfold length
  split
  · rename_i shift; have := o.four shift; omega
  · omega

lemma notEarly : ¬ (s.nextRow n = 2 ∧ s.next = .a) := by
  have r := o.row
  cases s <;> simp [Stage.nextRow, Stage.next]
  omega

lemma finish {v : Hist (Duo R)} (p : o.Action v c) (w : Ev (Record n (t.raw h d) c)) :
    t.SetUp K.ω B (s.nextRow n) s.next h (d+v) where
  start a := by
    have := o.award a
    intro e
    exfalso
    cases s <;> simp [Stage.next, Stage.nextRow] at e
    omega
  premium a _ _ := o.run.act.slow.congr (p.premium a) (.of_forall (by
    intro; rw [Pi.add_apply, add_comm (d _), add_sub_assoc]))
  tail := ((p.hp.mono o.lengths.1).add o.setup.tail).copy (.of_forall fun _ => by
    rw [Pi.add_apply, Pi.add_apply, add_comm (d _), add_sub_assoc])
  early e := (o.notEarly e).elim
  slow _ := o.run.act.slow.congr p.tone (.of_forall (by
    intro
    rw [Pi.add_apply, add_comm (d _), add_sub_assoc, add_sub_assoc, offset]))
  weak := by
    filter_upwards [p.answers, w] with _ a w
    suffices Answers n s (t.raw h (d+v) - t.raw h d) c from this.wins w
    simpa only [delta, raw, args, embed, here_apply, Pi.add_def, Prod.mk_add_mk, add_zero] using! a

lemma mix {v : Fin (k+1) → Hist (Duo R)} {cv : Fin (k+1) → Hist Output}
    (p : ∀ j, o.Action (v j) (cv j))
    (e : Ev (∀ r, pmix (fun j => cv j r) r = c r)) :
    o.Action (logmix fun j => v j) c where
  hp := .logmix o.run.act fun j => (p j).hp
  premium a := by
    let y : Hy (Fin (k+1) → Duo R) := fun j => v j K.ω.a + (d K.ω.a - B.mark K.ω)
    have b : t.act.slow.Ok K.ω.sub (K.ω.a ^ B.precision) (pmix y (Real.log K.ω.a)) :=
      o.run.act.slow.sum fun j _ => o.run.act.slow.smul_one ((p j).premium a)
        ((polyBound (P1.pw_poly (Nat.lt_succ_iff.mp j.isLt)) (logSlim K.ω)).mono K.ω.slim_le)
    exact o.run.act.slow.congr b (.of_forall (by intro; simp only [y, pmix_add, pmix_const, logmix]))
  tone := by
    let y : Hy (Fin (k+1) → Duo R) := fun j => v j K.ω.a + offset K.ω B d
    have b : t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (pmix y (Real.log K.ω.a)) :=
      o.run.act.slow.sum fun j _ => o.run.act.slow.smul_one (p j).tone
        (polyBound (P1.pw_poly (Nat.lt_succ_iff.mp j.isLt)) (logSlim _))
    exact o.run.act.slow.congr b (.of_forall (by intro; simp only [y, pmix_add, pmix_const, logmix]))
  answers := by
    have b := o.run.blend o.reach
      (fun j => (o.run.embeds (p j).hp).reach o.run.ok)
      (Nat.le_of_succ_le o.lengths.1)
    filter_upwards [eventually_all.mpr (fun j => (p j).answers), b, e] with _ a b e
    rw [← funext e]
    refine (Answers.mix a).move ?_
    have he : @embed R _ _ (logmix fun j => v j) =
        (fun [UIdx] => logmix fun j => embed (v j)) := by
      funext _ _
      exact map_pmix ..
    rw [he]
    exact b.mono o.lengths.2.2

lemma sleep (w : Ev (Record n (t.raw h d) c)) (sl : ¬ Live n s) (ℓ : ℝ) :
    o.Action 0 (fun _ => c ℓ) where
  premium a := by
    refine o.run.act.slow.congr (o.setup.premium a (o.award a) ?_)
      (.of_forall (zero_add _))
    rintro ⟨rfl,rfl⟩
    exact sl ⟨2,rfl⟩
  hp := .zero o.run.act
  tone := by
    have e : ¬ (n = 2 ∧ s = .a) := by
      rintro ⟨rfl, rfl⟩
      exact sl (by decide : Even 2)
    exact o.run.act.slow.congr (o.setup.slow e) (.of_forall (zero_add _))
  answers := by
    have ee : Ev (∀ a, Want n s a → ∀ z r, a.get z (c r) = 0) := by
      by_cases sa : s = .a
      · subst s
        have ne : n ≠ 2 := by
          rintro rfl
          exact sl (by decide : Even 2)
        filter_upwards [o.odd w (Nat.not_even_iff_odd.mp sl)] with _ p a ha z r
        exact Tag.slow z (p r) fun e => ne ((ha e).resolve_left (not_not.mpr rfl))
      have ac a : accuracy n s a = n+1 := by
        cases s
        · contradiction
        · have row := o.row
          have : n = 2 := by unfold Live at sl; omega
          simp [accuracy, this]
        · rfl
      filter_upwards [w, o.setup.weak] with _ f k a _ z r
      exact congrFun ((f a z).eq_zero_iff.mpr (by simpa only [ac] using! k a z)) r
    have ze : @embed R _ _ 0 = (fun [UIdx] => 0) := by
      funext _ _
      exact map_zero _
    filter_upwards [ee] with _ p
    rw [ze, delta]
    simp only [add_zero, sub_self]
    exact Answers.rest fun a h z _ => p a h z ℓ

/-! ## A hit produces an action -/

variable {H D : Hy (Duo R)} {X : Hy Output}

def startPt (B : Badge R) : Hist (Input R) :=
  fun b => (0, b • B.bgKick, 0)

/-- The shift alone works one order better than expected. The exact identity in
a two-dimensional germ is stronger than a second derivative formula here. -/
lemma shiftTrace (hp : Hp t.act K.ω.sub (length C n s) (fun b => b^(n-1) • H))
    (no : ¬ Shifted C s → Ev (H = 0))
    (cross : Ev ((Shifted C s → ∀ᶠ z : ℝ × ℝ in 𝓝 0,
      t.F 0 (z.1 • B.bgKick) (z.2 • H) = (z.1 * z.2) • X) ∧
      (¬ Shifted C s → X = 0))) :
    Ev (Record n (t.delta (args h d) (embed fun b => b^(n-1) • H)) (fun _ => X)) := by
  by_cases sh : Shifted C s
  · have hn : C.kind ≠ .nonlinear := by rw [sh.1]; decide
    obtain ⟨bg, bgTail⟩ := o.back.lin hn
    have gap : Hp t.space K.ω.sub 2 (args h d - startPt B) := by
      refine (o.run.pack (o.run.freqHp.mono (by decide)) bgTail o.setup.tail).copy ?_
      filter_upwards [o.run.no_kick hn] with _ e b
      simp only [Pi.sub_apply, args, startPt, Prod.mk_sub_mk, e, smul_zero, sub_zero]
    have small := o.run.pack (.zero t.freqOk) bg (.zero o.run.act)
    have sec := o.run.secondary (small.reach o.run.ok) (gap.reach o.run.ok)
      ((o.run.embeds hp).reach o.run.ok) o.lengths.1
    have row := o.four sh
    have le : n+1 ≤ length C n s + 2 := by unfold length; split <;> omega
    have tend : Tendsto (fun b : ℝ => (b, b^(n-1))) (𝓝[≠] 0) (𝓝 0) :=
      Weak.id.tendsto.prodMk_nhds (((Weak.mon (n-1)).mono (by omega)).tendsto)
    filter_upwards [cross, sec, o.run.silence bg] with _ f s z
    refine Record.move ?_ (s.mono le)
    refine (Record.mon n X).congr ?_
    filter_upwards [tend.eventually (f.1 sh), z] with b e z
    simp only [dry, Pi.zero_apply] at z
    have eq : b * b^(n-1) = b^n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    simp only [delta, val, Pi.sub_apply, read, Pi.add_apply, embed, here_apply, Prod.mk_add_mk,
      add_zero, zero_add, e, z, eq, sub_zero]
  · filter_upwards [no sh, cross] with _ z f
    refine (Record.mon n X).congr (.of_forall fun _ => ?_)
    simp only [delta, val, Pi.sub_apply, Pi.add_apply, embed, f.2 sh, z, smul_zero, map_zero,
      add_zero, sub_self]

lemma highTone {j : ℕ} (three : 3 ≤ j) (ok : t.act.slow.Ok K.ω.sub 1 D) :
    t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (K.ω.a ^ j • D) := by
  apply pay o.run.act.slow (o.run.act.slow.smul ok (powMono K.ω.a_sub.bound three))
  ugrow [K.ω.a_sub, K.ω.a_pos]

variable {S : Hy Output}

lemma premium (hit : t.Hit K C B n s S D H) (a : B.award) :
    t.act.slow.Ok K.ω.sub (K.ω.a ^ B.precision)
      (update n D H K.ω.a + (d K.ω.a - B.mark K.ω)) := by
  have g := o.run.act.slow
  let ok (x : Hy (Duo R)) := t.act.slow.Ok K.ω.sub (K.ω.a ^ B.precision) x
  have shrunk {x : Hy (Duo R)} (k : ℕ) (h : t.act.slow.Ok K.ω.sub 0 x) :
      ok (K.ω.a ^ k • x) := by
    have ha : K.ω.a ^ k ≲[K.ω.sub] 1 := by simpa using K.ω.a_sub.bound.pow k
    exact g.mono (g.smul_one h ha) le_rfl .zero
  have shifted : ok (K.ω.a ^ (n-1) • H) := by
    refine shrunk _ ?_
    by_cases sh : Shifted C s
    · exact (hit.plus sh).2
    exact g.congr g.zero (hit.no sh)
  have four := o.award a
  have paid : ok ((K.ω.a ^ n • D) -
      if n = 4 ∧ s = .a then B.mark K.ω else 0) := by
    by_cases e : B.flash ∧ n = 4
    · have h := shrunk n (hit.label a e.1 e.2)
      refine g.congr h (.of_forall ?_)
      intro
      by_cases st : s = .a <;> simp [st, Badge.mark, e.1, e.2, smul_sub]
    have le : B.precision ≤ n := by
      unfold Badge.precision
      split
      · rename_i hy
        have : n ≠ 4 := fun h => e ⟨hy, h⟩
        omega
      · exact four
    have hi : ok (K.ω.a ^ n • D) := by
      unfold ok
      simpa only [mul_one] using g.smul (hit.high (by omega)) (powMono K.ω.a_sub.bound le)
    refine g.congr hi (.of_forall ?_)
    intro
    split
    · rename_i hy
      simp [Badge.mark, show ¬ B.flash = true from fun he => e ⟨he, hy.1⟩]
    · exact sub_zero _
  by_cases e : n = 4 ∧ s = .a
  · refine g.congr (g.add shifted paid) ((o.setup.start a e).mono fun hd => ?_)
    rw [ite_eq_left e, hd, update, add_comm (_ • D), add_assoc, Pi.zero_apply,
      zero_sub, sub_eq_add_neg]
  · refine g.congr (g.add (g.add paid shifted) (o.setup.premium a four e))
      (.of_forall ?_)
    intro
    rw [ite_eq_right e, sub_zero, update]

lemma tone (live : Live n s) (hit : t.Hit K C B n s S D H) :
    t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (update n D H K.ω.a + offset K.ω B d) := by
  have g := o.run.act.slow
  have h : t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (K.ω.a ^ (n-1) • H) := by
    by_cases sh : Shifted C s
    · exact o.highTone (by have := o.four sh; omega) (g.mono (hit.plus sh).2 le_rfl .zero)
    exact g.congr g.zero ((hit.no sh).mono fun e => by rw [e, smul_zero])
  unfold update
  suffices t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (K.ω.a ^ n • D + offset K.ω B d) from
    g.congr (g.add this h) (.of_forall (add_right_comm ..))
  by_cases e : n = 2
  · subst n
    have sa : s = .a := by
      cases s
      · rfl
      all_goals exact (Nat.not_succ_le_self 2 live).elim
    have k : t.act.slow.Ok K.ω.slim (K.ω.a ^ 2) (K.ω.a ^ 2 • (D - K.ω.L • B.col)) := by
      simpa only [mul_one] using g.smul (hit.low rfl)
        (Budget.Bound.refl (fun [UIdx] => K.ω.a ^ 2))
    refine g.congr k ?_
    filter_upwards [o.setup.early ⟨rfl, sa⟩] with _ eq
    rw [offset, eq, sub_self, Scale.σ, mul_smul, smul_sub, ← add_sub_assoc, add_zero]
  exact g.add (o.highTone (Nat.lt_of_le_of_ne o.row (Ne.symm e)) (hit.high e))
    (o.setup.slow fun p => e p.1)

/-- Superpose both increments allowed in a hit. First make the shifted
change, then about the resulting history make the primary change; these two
defect changes add, so it suffices to know their individual traces. -/
lemma hitAction (live : Live n s) (hit : t.Hit K C B n s S D H) :
    o.Action (update n D H) (fun _ => S) := by
  have hp : Hp t.act K.ω.sub (length C n s) (fun b => b^(n-1) • H) := by
    by_cases sh : Shifted C s
    · exact (hit.plus sh).1.mon (by simp [length, sh])
    exact (Hp.zero o.run.act).copy ((hit.no sh).mono fun e _ => by rw [e, smul_zero])
  refine ⟨(hit.coeff.mon o.lengths.2.1).add hp, o.tone live hit, ?_, o.premium hit⟩
  obtain ⟨X, cross⟩ := ev_exists.mp hit.cancel
  have x := o.shiftTrace hp hit.no (cross.left.and cross.right.left)
  have ok : t.space.screen.Ok K.ω.sub 1 (here D) :=
    Screen.ok_prod.mpr ⟨t.freqOk.valid.zero, Screen.ok_prod.mpr
      ⟨o.run.bg.valid.zero, hit.coeff.ok⟩⟩
  have z := o.run.primary
    (o.reach.add (((o.run.embeds hp).reach o.run.ok).mono (Nat.le_of_succ_le o.lengths.1)))
    ok (Nat.le_of_succ_le o.row)
  filter_upwards [x, z, cross.right.right] with _ x z e
  have eq (y : ℝ) : t.read (y • here D) = t.F 0 0 (y • D) := by
    rw [← map_smul]; rfl
  simp only [eq] at z
  refine (Answers.paid z x e).move (.of_zero (.of_forall fun b => ?_))
  simp only [delta, Pi.sub_apply, val, Pi.add_apply, embed, update, map_add, map_smul]
  rw [sub_add_sub_cancel, add_comm (_ • here D), ← add_assoc, sub_self]
  rfl

/-! ## Playing the game -/

/-- Play one slice. Retain the postcondition rather than modifying it (a controller
exchange may access its postcondition non-monotonically). -/
lemma slice (w : Ev (Record n (t.raw h d) c)) (hT : K.Range T) (r : ℝ) :
    ∃ win, K.EGame T n s C Γ χ (scope π C T n h d r) win ∧
      ∀ u, win u → ∃ v, o.Action v (fun _ => c r) ∧
        ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
          K.Seen q.1 T (fun b => π q.1 (v b q.2)) (u q) := by
  by_cases live : Live n s
  · refine ⟨_, o.run.slices o.row o.start live hT (o.eligible w live r) (o.first w r) _
      (o.face w live hT r), ?_⟩
    rintro u ⟨_, _, _, hits, seen⟩
    exact ⟨_, o.mix (fun j => o.hitAction live (hits j)) (.of_forall fun _ => pmix_const ..), seen⟩
  · refine ⟨fun u => u = (fun _ => (fun [UIdx] => 0)), ?_, ?_⟩
    · have row := o.row
      cases s
      · simp [Key.EGame, show ¬Even n from live]
      all_goals
        have e : n = 2 := by unfold Live at live; omega
        simp [Key.EGame, e]
    · rintro _ rfl
      exact ⟨_, o.sleep w live r, fun _ _ => .of_ev (.of_forall fun _ => map_zero _)⟩

end Scene

lemma SetUp.copy (p : t.SetUp w B n s h d) (act : t.act.Ok)
    {y : Hist (Duo R)} (e : Ev (∀ b, y b = d b)) : t.SetUp w B n s h y where
  tail := p.tail.copy (e.mono fun e _ => by rw [e])
  start a b := ((p.start a b).and e).mono fun q => (funext q.2).trans q.1
  premium a b c := act.slow.congr (p.premium a b c) (e.mono fun e => by rw [e])
  early a := by
    filter_upwards [e, p.early a] with _ e a b
    rw [e, a]
  slow a := act.slow.congr (p.slow a) (e.mono fun e => by rw [e])
  weak := by
    filter_upwards [e, p.weak] with _ e p
    rw [funext e]; exact p

namespace Scene

variable (o : t.Scene π Γ C B χ n s h d)
include o

lemma select (w : Ev (Record n (t.raw h d) c)) {v : Hist (Duo R)} (p : o.Action v c) :
    ∃ y, t.SetUp K.ω B (s.nextRow n) s.next h y ∧
      (C.kind = .nonlinear → ECell.Twin y ∧
        Hp t.act K.ω.sub n (fun b _ => y b false - d b false)) ∧
      Ev (∀ b, y b = d b + v b) := by
  by_cases hn : C.kind = .nonlinear
  · have dv := p.hp.diag (o.run.diag hn)
    have dd := (o.run.active o.setup).diag (o.run.diag hn)
    let y : Hist (Duo R) := fun b _ => d b false + v b false
    have e : Ev (∀ b, y b = d b + v b) := by
      unfold Diag at dv dd
      filter_upwards [dd, dv] with _ d v b
      funext j; cases j <;> simp only [y, Pi.add_apply, d, v]
    refine ⟨y, (o.finish p w).copy o.run.act e, fun _ => ⟨fun _ _ => rfl, ?_⟩, e⟩
    refine (p.hp.mono (by simp [length, Shifted, hn])).copy ?_
    unfold Diag at dv
    filter_upwards [dv] with _ v b
    funext j; cases j <;> simp only [y, v, add_sub_cancel_left]
  exact ⟨_, o.finish p w, fun h => (hn h).elim, .of_forall fun _ => rfl⟩

lemma session (hT : K.Range T) :
    Session
      (fun r => K.EGame T n s C Γ χ (scope π C T n h d r))
      (fun _ u =>
        ∃ y, t.SetUp K.ω B (s.nextRow n) s.next h y ∧
          (C.kind = .nonlinear → ECell.Twin y ∧
            Hp t.act K.ω.sub n (fun b _ => y b false - d b false)) ∧
          ∀ q : Slot K, (C.kind = .nonlinear → q.2 = false) →
            K.Seen q.1 T (fun b => π q.1 (y b q.2 - d b q.2))
              (logmix fun j => u j q)) := by
  obtain ⟨c, w, k, poly⟩ := o.coeff
  choose win games f using o.slice w hT
  refine ⟨k, win, games, fun _ le u p => ?_⟩
  choose v a seen using fun j => f _ _ (p j)
  obtain ⟨y, b, h, e⟩ := o.select w (o.mix a (poly.mono fun p => pmix_eq (p.mono le)))
  refine ⟨y, b, h, fun q hq => ?_⟩
  let L := (π q.1).comp (LinearMap.proj q.2 : Duo R →ₗ[ℝ] R)
  refine Key.Seen.trans (.of_ev ?_) (Key.Seen.map_logmix L fun j => seen j q hq)
  filter_upwards [e] with _ e b
  rw [e, Pi.add_apply, add_sub_cancel_left]; rfl

end Scene

end Rig

/-! ## Rate predicates -/

variable {P : Type} [NormedAddCommGroup P]

lemma limited_iff {p : Hy P} :
    Limited p ↔ ∃ r : ℕ, Ev (p ∈ Metric.ball 0 r) := by
  simp only [Metric.mem_ball, dist_zero_right, Limited, Ultra.Bound, abs_norm, abs_one, mul_one]
  constructor
  · rintro ⟨c, _, h⟩
    obtain ⟨r, e⟩ := exists_nat_gt c
    exact ⟨r, h.mono fun h => lt_of_le_of_lt h e⟩
  rintro ⟨r, h⟩
  exact ⟨r+1, by positivity, h.mono fun h => (lt_trans h (lt_add_one _)).le⟩

lemma standard (p : P) : Limited p := .const _

lemma unlimited : Plateau (fun p : Hy P => ¬ Limited p) := by
  simp only [limited_iff, not_exists, ← ev_not]
  exact .countable fun r => .ev fun p => p ∉ Metric.ball 0 r

variable {R : Type} [AddCommGroup R] [Module ℝ R]
variable {K : Key} {w : Scale} {t : Rig R} {B : Badge R} {n k : ℕ}

namespace Rig

lemma boundPlateau (W : Hy Weight) (w : Scale) (k : ℕ) :
    Plateau (Bound W w.sub (w.a ^ k)) := by
  let : Fintype Tag := ⟨{.mean, .phase, .wave}, by rintro (_|_|_) <;> simp⟩
  refine Plateau.congr ?_ fun _ => bound_iff.symm
  exact .countable fun a => .countable fun j => .all
    ((wide_sub w).pair (fun x : Output × V 4 × ℝ => ‖a.get (j, x.2) x.1‖) (fun x => w.a ^ k * a.wt W (j, x.2)))

lemma ratePlateau (s : t.act.Ok) :
    Plateau (fun x : Hy (Duo R × Duo R) => t.Rate w B k x.1 x.2) :=
  let a := (s.valid.plateau (wide_sub w) (w.a ^ 2)).pull
    (fun x : Duo R × Duo R => x.2 - w.a • B.kick)
  let b := (s.slow.plateau (wide_slim w) (w.a ^ 2)).pull
    (fun x : Duo R × Duo R => x.2 - w.a • B.kick - w.σ • B.col)
  let c := (boundPlateau t.wt w k).pull
    (fun x : Duo R × Duo R => t.F (w.a^4) x.1 x.2)
  let d : Plateau (fun x : Hy (Duo R × Duo R) => B.award →
      t.act.slow.Ok w.sub (w.a ^ B.precision) (x.2 - B.mark w)) :=
    .countable fun _ => (s.slow.plateau (wide_sub w) _).pull
      (fun x : Duo R × Duo R => x.2 - B.mark w)
  (a.and (b.and (c.and d))).congr fun _ =>
    ⟨fun ⟨x, y, z, p⟩ => ⟨x, y, z, p⟩, fun ⟨x, y, z, p⟩ => ⟨x, y, z, p⟩⟩

variable [NormedSpace ℝ P] {kick col : Hy (P → Duo R)}

omit [NormedSpace ℝ P] in
lemma closePlateau (s : t.act.Ok) (x : Hy (P → Duo R)) :
    Plateau (t.Close w k x) :=
  Plateau.all (.imp (unlimited.pull Prod.snd)
    ((s.valid.plateau (wide_sub w) (w.a ^ k)).pull (fun z : (P → Duo R) × P => x z.2 - z.1 z.2)))

lemma familyPlateau (s : t.act.Ok) :
    Plateau (t.FamilyRate w kick col k) := by
  have a : Plateau (fun x : Hy (P → Duo R) => ∀ r : ℕ,
      t.act.screen.FamilyOk w.sub (w.a ^ 2) (Metric.ball 0 r) (fun p => x p - w.a • kick p)) :=
    .countable fun _ => (s.valid.fplateau (wide_sub w) _ _).pull
      (fun (x : P → Duo R) p => x p - w.a • kick p)
  have b : Plateau (fun x : Hy (P → Duo R) => ∀ r : ℕ,
      t.act.slow.FamilyOk w.slim (w.a ^ 2) (Metric.ball 0 r)
        (fun p => x p - w.a • kick p - w.σ • col p)) :=
    .countable fun _ => (s.slow.fplateau (wide_slim w) _ _).pull
      (fun (x : P → Duo R) p => x p - w.a • kick p - w.σ • col p)
  have c : Plateau (fun x : Hy (P → Duo R) => ∀ p : Hy P, Limited p →
      Bound t.wt w.sub (w.a ^ k) (t.F (w.a ^ 4) 0 (x p))) :=
    .all (.imp (unlimited.pull Prod.snd) ((boundPlateau t.wt w k).pull
      (fun z : (P → Duo R) × P => t.F (w.a ^ 4) 0 (z.1 z.2))))
  exact (a.and (b.and c)).congr fun _ =>
    ⟨fun ⟨x, y, z⟩ => ⟨x, y, z⟩, fun ⟨x, y, z⟩ => ⟨x, y, z⟩⟩

namespace Runs

variable {π : Projection K R} {Γ : Seed K} {χ : Exchange K} {C : Cast K.count}
variable (g : t.Runs π Γ C B χ)
include g

lemma rate {h d : Hist (Duo R)}
    (back : Hp t.bg K.ω.sub 1 h) (p : t.SetUp K.ω B n .a h d)
    (large : 5 ≤ n) (le : k ≤ n) :
    t.Rate K.ω B k (h K.ω.a) (d K.ω.a) where
  amp := p.tail.eval g.act
  slow := p.slow (by omega)
  premium a := p.premium a (by omega) (by omega)
  defect := (g.bound (g.argsHp back (g.active p)) p.soft).mono le_rfl
    (powMono K.ω.a_sub.bound le)

lemma amp {d : Hy (Duo R)}
    (hd : t.act.screen.Ok K.ω.sub (K.ω.a ^ 2) (d - K.ω.a • B.kick)) :
    t.act.screen.Ok K.ω.sub K.ω.a d := by
  have h : t.act.screen.Ok K.ω.sub K.ω.a (K.ω.a • B.kick) := by
    simpa only [mul_one] using g.act.valid.smul g.kick.ok (Budget.Bound.refl K.ω.a)
  refine g.act.valid.congr (g.act.valid.add (g.act.valid.mono hd le_rfl ?_) h)
    (.of_forall (sub_add_cancel ..).symm)
  ugrow [K.ω.a_sub]

/-- Stability to a negligible change in background: the defect changes
negligibly too by path smoothness (on a greatly extended segment). -/
lemma stable {h h' d : Hy (Duo R)}
    (bg : t.bg.screen.Ok K.ω.sub K.ω.a h)
    (close : ∀ n : ℕ, t.bg.screen.Ok K.ω.sub (K.ω.a ^ n) (h - h'))
    (r : t.Rate K.ω B k h d) :
    t.Rate K.ω B k h' d := by
  let a : Hy ℝ := K.ω.a
  let y : Hy ℝ := a^(k+1)
  have nz : Ev (y ≠ 0) := K.ω.a_pos.mono fun h => pow_ne_zero _ h.ne'
  have tiny : y ≺[K.ω.sub] 1 := by
    unfold y
    simp only [pow_succ]
    ugrow [K.ω.a_sub, K.ω.a_sub.bound.pow k]
  have small : Ev (y ∈ Metric.ball 0 1) := by simpa using tiny.strict.lt
  let v : Hy (Duo R) := y⁻¹ • (h' - h)
  have step : t.bg.screen.Ok K.ω.sub a v := by
    refine g.bg.valid.mono (g.bg.valid.smul (show t.bg.screen.Ok K.ω.sub (a^(k+2)) (h'-h)
      from g.bg.valid.congr (g.bg.valid.neg (close (k+2))) (.of_forall (neg_sub ..).symm)) .rfl)
      le_rfl (.of_ev_eq ?_)
    filter_upwards [nz] with _ hn
    rw [pow_succ]; exact inv_mul_cancel_left₀ hn _
  have freq : t.freq.screen.Ok K.ω.sub a (a^4) := t.scalarOk.mpr (by ugrow [K.ω.a_sub, g.cost])
  have panel : t.space.Panel K.ω (fun z : ℝ => (a^4, h+z • v, d)) :=
    Screen.familyOk_prod.mpr
      ⟨t.freqOk.valid.family (payDust t.freqOk.valid freq), Screen.familyOk_prod.mpr
        ⟨g.bg.valid.fadd (g.bg.valid.family (payDust g.bg.valid bg))
           (familyOne g.bg.valid (payDust g.bg.valid step) contDiff_id),
         g.act.valid.family (payDust g.act.valid (g.amp r.amp))⟩⟩
  have z := ((g.output panel).bend small).mono (Budget.base_le _)
    (powMono K.ω.a_sub.bound (Nat.le_succ k))
  refine ⟨r.amp, r.slow, (z.add r.defect).congr ?_, r.premium⟩
  filter_upwards [nz] with _ p
  dsimp only [val, read, v]
  rw [zero_smul, smul_inv_smul₀ p, add_sub_cancel, add_zero, sub_add_cancel]

/-! ## Mixing with one extra order -/

variable [FiniteDimensional ℝ P]
open Space

/-- Preserve weakness of order n+1 in the defect when interpolating on a
sufficiently fine grid, given order-n closeness to data on a coarser grid.
To use Grid.Next.smooth_mix we go to a common chart with weak curves representing
the inputs. -/
lemma mixSoft {l L : Grid P} {x y : HistFam P (Input R)}
    (next : l.Next n L) (hn : 1 ≤ n) (rx : Ev (l.Reps x)) (ry : Ev (L.Reps y))
    (hx : ∀ i, t.space.Reach K.ω 1 (x (l.node i)))
    (hy : ∀ j, t.space.Reach K.ω n (y (L.node j) - x (L.node j)))
    (new : ∀ j, Ev (Soft (n+1) (t.val (y (L.node j))))) (p : Hy P) :
    Ev (Soft (n+1) (t.val (y p))) := by
  obtain ⟨i, ix, iy⟩ := ((eventually_all.mpr hx).and (eventually_all.mpr hy)).exists
  filter_upwards [rx, ry, eventually_all.mpr ix, eventually_all.mpr iy, g.smoothChart i,
    eventually_all.mpr new] with _ rx ry xok yok sm h a z
  choose v w e using xok
  choose d k f using yok
  let u j b := d j b + l.mix (fun i => v i b) (L.node j)
  have eu j b : chart i (u j b) = y (L.node j) b := by
    simp only [u, map_add, f, Pi.sub_apply, l.map_mix, e, rx.apply _ _, sub_add_cancel]
  have gap j : Weak n (fun b => u j b - l.mix (fun i => v i b) (L.node j)) :=
    (k j).congr' fun _ => (add_sub_cancel_right ..).symm
  have extra := next.smooth_mix hn (sm a z) (fun i => centered (w i)) gap p
  refine (extra.add (L.weak_mix _ (fun j => h j a z) p)).congr' fun b => ?_
  simp only [val, L.map_mix (chart i), eu, ry.apply _ _, sub_add_cancel]

end Runs

variable {h d : Hist (Duo R)}

lemma SetUp.swap (p : t.SetUp w B n .a h d) (s : t.act.Ok)
    {B' : Badge R} (kick : Ev (B.kick = B'.kick)) (col : Ev (B.col = B'.col))
    (na : ¬ B'.award) :
    t.SetUp w B' n .a h d where
  start a := (na a).elim
  premium a := (na a).elim
  tail := p.tail.copy (kick.mono fun e _ => by rw [e])
  early a := by
    filter_upwards [kick, p.early a] with _ e b
    rwa [← e]
  slow a := by
    refine s.slow.congr (p.slow a) ?_
    filter_upwards [kick, col] with _ e f
    rw [e, f]
  weak := p.weak

lemma SetUp.lower (p : t.SetUp w B n .a h d) (h₁ : 3 ≤ k) (h₂ : k ≤ n) (na : ¬ B.award) :
    t.SetUp w B k .a h d where
  start a := (na a).elim
  premium a := (na a).elim
  tail := p.tail
  early _ := by omega
  slow _ := p.slow (by omega)
  weak := p.soft.mono fun f => f.mono h₂

end Rig

variable [NormedSpace ℝ P]

section grid
variable [FiniteDimensional ℝ P]
variable {G : Screen R} {β : Budget} {M : Hy ℝ} {l : Grid P} {p : Hy P}
variable {x : Hy (P → R)}

lemma spanFamily (v : G.Valid) (rx : Ev (l.Reps x))
    (h : ∀ i, G.Ok β M (x (l.node i))) (r : ℕ) :
    G.FamilyOk β M (Metric.ball 0 r) x :=
  v.fcongr (v.fsum fun i _ => familyOne v (h i) (l.wt_smooth i))
    (rx.mono fun rx => (funext rx).symm)

lemma spanOk (v : G.Valid) (rx : Ev (l.Reps x))
    (h : ∀ i, G.Ok β M (x (l.node i))) (hp : Limited p) :
    G.Ok β M (x p) :=
  let ⟨r, b⟩ := limited_iff.mp hp
  v.slice (spanFamily v rx h r) b

lemma spanZero (rx : Ev (l.Reps x)) (h : ∀ i, Ev (x (l.node i) = 0)) :
    Ev (x p = 0) := by
  filter_upwards [rx, eventually_all.mpr h] with _ rx h
  rw [← rx]
  simp only [h, l.mix_const]

lemma spanHp {s : Space R} {x : HistFam P R} (v : s.Ok) (rx : Ev (l.Reps x))
    (h : ∀ i, Rig.Hp s β n (x (l.node i))) (hp : Limited p) :
    Rig.Hp s β n (x p) := by
  obtain ⟨r, b⟩ := limited_iff.mp hp
  have a i : l.wt i p ≲[β] 1 :=
    .trans (.of_abs_le (.of_forall (abs_abs _).ge))
      (AllJetAt.of_compact (isCompact_closedBall 0 r)
        (fun _ _ => (l.wt_smooth i).contDiffAt)
        (b.mono fun h => Metric.ball_subset_closedBall h)).val
  exact (Rig.Hp.sum (l := Finset.univ) v fun i => (h i).smul v (a i)).copy
    (rx.mono fun rx b => (rx.apply b _).symm)

lemma repsScale {f : P → R} (h : IsLinearMap ℝ f) (b : ℝ) :
    l.Reps (fun y => b • f y) :=
  Grid.Reps.id.map (b • h.mk' f)

end grid

/-! ## Desk assembly -/

namespace Desk

open Rig

variable {J : Type} {s : Desk K P R J}
variable {χ : Exchange K} {C : Cast K.count} {j : J}
variable {Γ : Seed K} {nl : Hy P → J} {role : Hy P → Chorus K.count}
variable {T : ℝ} {p : Hy P}

lemma plays {u : Stage} {h : Hist R} {d : Hist (Duo R)}
    (o : (s.rig j).Scene s.view Γ C (s.badge j) χ n u (fun b _ => h b) d)
    (base : C.kind = .nonlinear → s.rig j = s.base) (hT : K.Range T) :
    s.cell.Plays Γ j C χ n u T h d := by
  obtain ⟨k, _, games, finish⟩ := o.session hT
  refine ⟨k, _, games, fun _ le _ w => ?_⟩
  obtain ⟨y, b, f, e⟩ := finish _ le _ w
  exact ⟨y, fun _ => b, fun hn => ⟨(f hn).1, show Hp s.base.act _ _ _ by
    rw [← base hn]; exact (f hn).2⟩, e⟩

variable (s)

def mark (p : Hy P) : Badge R :=
  ⟨s.kick p, 0, s.col p, false, false, 0⟩

def tail (x : HistFam P R) : HistFam P (Duo R) :=
  fun p b => (fun _ => x p b) - b • s.kick p

def bend (x : HistFam P R) : Hy (P → Duo R) :=
  fun p => s.tail x p K.ω.a - K.ω.σ • s.col p

variable {s}

namespace Prepared

variable (g : s.Prepared Γ nl role)
include g

lemma run (hp : Limited p) :
    s.base.Runs s.view Γ (role p).dup (s.badge (nl p)) (fun _ _ _ _ => True) := by
  rw [← g.rig p hp]
  exact g.runs p _ hp

lemma ok : s.base.act.Ok := (g.run (standard 0)).act

lemma noAward (hp : Limited p) : ¬ (s.badge (nl p)).award := by
  intro h
  cases (g.kind p hp).symm.trans ((g.run hp).award h)

variable {d : Hist R}

lemma good (hp : Limited p) (hn : 2 ≤ n) :
    (s.cell.sheet nl).Good n T p d ↔
    s.base.SetUp K.ω (s.badge (nl p)) n .a 0 (fun b _ => d b) := by
  rw [← g.rig p hp]
  exact ⟨fun b => b hn, fun b _ => b⟩

lemma canonical (hp : Limited p) (hn : 2 ≤ n) :
    (s.cell.sheet nl).Good n T p d ↔
    s.base.SetUp K.ω (s.mark p) n .a 0 (fun b _ => d b) := by
  rw [g.good hp hn]
  exact ⟨fun b => b.swap g.ok (g.kick p hp) (g.col p hp) nofun,
    fun b => b.swap g.ok ((g.kick p hp).mono fun e => e.symm)
      ((g.col p hp).mono fun e => e.symm) (g.noAward hp)⟩

lemma origin : (s.cell.sheet nl).Good n T 0 0 := by
  intro _
  have b : Limited (0 : Hy P) := standard 0
  refine (g.runs 0 (fun _ _ _ _ => True) b).nilStart (g.kind _ b) ?_ ?_
  · filter_upwards [g.kick 0 b, g.kickLinear] with _ e h
    exact e.trans h.map_zero
  filter_upwards [g.col 0 b, g.colLinear] with _ e h
  exact e.trans h.map_zero

lemma kickstart (hp : Limited p) (hT : K.Range T) :
    ∃ x : Hist R, (s.cell.sheet nl).Good 2 T p x ∧ s.cell.Shift 1 T x ∧
      ∀ i, K.Seen i T (fun b => s.cell.view i (x b)) (waveMove 1 ((role p).gain i • Γ i)) := by
  have r := g.run hp
  have hn : (role p).dup.kind = .nonlinear := g.kind p hp
  let B := s.badge (nl p)
  let x : Hist R := fun b => b • B.kick false
  have e : Ev (∀ b, (fun _ => x b) = b • B.kick) := by
    filter_upwards [r.diag hn r.kick.ok] with _ h b
    change B.kick true = _ at h
    funext j; cases j
    · rfl
    rw [Pi.smul_apply, h]
  refine ⟨x, (g.good hp le_rfl).mpr (r.lowStart (r.noBack hn) e),
    r.kick.seed.copy e, fun i => ?_⟩
  filter_upwards [(r.badged hn).edge i T hT] with _ h b _
  change K.Face _ _ (s.view i (b • _)) _
  rw [map_smul]
  simpa [waveMove] using! h.smul b

variable [FiniteDimensional ℝ P] {l L : Grid P} {x y : HistFam P R}

lemma tailReps (hx : Ev (l.Reps x)) : Ev (l.Reps (s.tail x)) := by
  filter_upwards [hx, g.kickLinear] with _ h f
  exact .pi fun b => .sub (.pi fun _ => h.apply b) (repsScale f b)

lemma bendReps (hx : Ev (l.Reps x)) : Ev (l.Reps (s.bend x)) := by
  filter_upwards [g.tailReps hx, g.colLinear] with _ h f
  exact (h.apply _).sub (repsScale f _)

lemma eval (large : 5 ≤ n) (le : k ≤ n) (cl : (s.cell.sheet nl).Clean n T l x) :
    (s.cell.sheet nl).Rate k (K.evalFam x) := by
  have hn : 2 ≤ n := by omega
  have nodes i := (g.canonical (standard (l.node i)) hn).mp (cl.good _ (standard _))
  exact
    { amp := spanFamily g.ok.valid ((g.tailReps cl.reps).mono fun h => h.apply K.ω.a)
        fun i => (nodes i).tail.eval g.ok
      slow := spanFamily g.ok.slow (g.bendReps cl.reps)
        fun i => (nodes i).slow (by omega)
      defect := fun _ hp =>
        ((g.run hp).rate (.zero (g.run hp).bg) ((g.good hp hn).mp (cl.good _ hp)) large le).defect }

def activeFam (x : HistFam P R) : HistFam P (Duo R) :=
  fun p b _ => x p b

def argv (x : HistFam P R) : HistFam P (Input R) :=
  fun p b => (b ^ 4, 0, activeFam x p b)

omit g in
lemma activeReps (hx : Ev (l.Reps x)) : Ev (l.Reps (activeFam x)) :=
  hx.mono fun h => .pi fun b => .pi fun _ => h.apply b

omit g in
lemma argvReps (hx : Ev (l.Reps x)) : Ev (l.Reps (argv x)) :=
  (activeReps hx).mono fun h => .pi fun b => .prodMk (.const _) (.prodMk (.const _) (h.apply b))

lemma mix (hn : 1 ≤ n) (next : l.Next n L) (cl : (s.cell.sheet nl).Clean n T l x)
    (z : n = 1 → Ev (x = 0)) (ry : Ev (L.Reps y))
    (good : ∀ j, (s.cell.sheet nl).Good (n+1) T (L.node j) (y (L.node j)))
    (shift : ∀ j, s.cell.Shift n T (y (L.node j) - x (L.node j))) (hp : Limited p) :
    (s.cell.sheet nl).Good (n+1) T p (y p) ∧ s.cell.Shift n T (y p - x p) := by
  have two := Nat.succ_le_succ hn
  have nodes j := (g.canonical (standard _) two).mp (good j)
  constructor
  · refine (g.canonical hp two).mpr
      { tail := spanHp g.ok (g.tailReps ry) (fun j => (nodes j).tail) hp
        start := nofun
        premium := nofun
        slow := fun e => spanOk (x := s.bend y) (p := p) g.ok.slow (g.bendReps ry) (fun j => (nodes j).slow e) hp
        early := fun e => ?_
        weak := ?_ }
    · have ze : Ev (s.tail y p = 0) := spanZero (g.tailReps ry) fun i =>
        ((nodes i).early e).mono fun h => funext fun b => sub_eq_zero.mpr (h b)
      exact ze.mono fun h b => sub_eq_zero.mp (congrFun h b)
    · have r := g.run hp
      refine r.mixSoft next hn (argvReps cl.reps) (argvReps ry) (fun i => ?_) (fun j => ?_)
        (fun j => (nodes j).soft) p
      · refine (r.argsHp (.zero r.bg) ?_).reach r.ok
        rcases hn.eq_or_lt with eq|lt
        · refine (Hp.zero g.ok).copy ?_
          filter_upwards [z eq.symm] with _ e b
          funext _
          change x _ b = 0
          rw [e]; rfl
        exact (g.run (standard _)).active ((g.good (standard _) lt).mp (cl.good _ (standard _)))
      · refine ((r.embeds (shift j)).copy (.of_forall fun _ => ?_)).reach r.ok
        rw [Pi.sub_apply, argv, argv, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self, sub_self]
        rfl
  · exact spanHp g.ok (activeReps ((ry.and cl.reps).mono fun h =>
      h.1.sub (h.2.mono next.deg_le))) shift hp

lemma laws : (s.cell.sheet nl).Laws K where
  origin _ _ := g.origin
  initial _ _ h := (Nat.not_succ_le_self 1 h).elim
  restrict _ _ _ h := h
  lower e f hp _ h b := SetUp.lower (h (b.trans f)) e f (g.noAward hp)
  zero _ _ := Hp.zero g.ok
  add _ _ h k := Hp.add h k
  shrink _ _ h := h
  mix hn _ a b c d e f _ hp := g.mix hn a b c d e f hp
  eval := g.eval
  close _ le _ _ _ h p hp := g.ok.valid.congr
    (g.ok.valid.neg ((Hp.mono (h p hp) le).eval g.ok)) (.of_forall (neg_sub ..).symm)
  equivalence _ :=
    { refl := fun _ _ _ => g.ok.valid.congr g.ok.valid.zero (.of_forall (sub_self _))
      symm := fun h p hp => g.ok.valid.congr (g.ok.valid.neg (h p hp))
        (.of_forall (neg_sub ..).symm)
      trans := fun h k p hp => g.ok.valid.congr (g.ok.valid.add (h p hp) (k p hp))
        (.of_forall (sub_add_sub_cancel ..).symm) }
  plateau_rate _ := (familyPlateau g.ok).pull (fun (x : P → R) p _ => x p)
  plateau_close _ x := (closePlateau g.ok (fun p _ => x p)).pull (fun (x : P → R) p _ => x p)

lemma builds : s.cell.Builds Γ nl role where
  laws := g.laws
  kick hT hp := g.kickstart hp hT
  plays χ {n _ _ _ p _} hn hp e h := by
    have r := g.runs p χ hp
    have kind : (role p).dup.kind = .nonlinear := g.kind p hp
    refine plays ⟨r, hn, ?_, r.noBack kind, h hn⟩ (fun _ => g.rig p hp) e.small
    rw [kind]
    exact Nat.le_of_succ_le hn

end Prepared

namespace Task

variable (g : s.Prepared Γ nl role) (τ : s.Task Γ p j C χ)
include g τ

lemma back {d : Hist R} (h : (s.cell.sheet nl).Good n T p d) (hn : 2 ≤ n) :
    (s.rig j).Back K.ω C (s.badge j) (fun b _ => d b) := by
  have b := (g.good τ.limited hn).mp h
  have r := g.run τ.limited
  refine ⟨?_, fun hn => (τ.kind hn).elim, fun _ => ?_⟩
  · rw [τ.bg]; exact r.active b
  rw [τ.bg]
  have e : Ev ((s.badge j).bgKick = (s.badge (nl p)).kick) := by
    filter_upwards [τ.kick, g.kick p τ.limited] with _ e f using e.trans f.symm
  exact ⟨r.kick.seed.copy (e.mono fun e _ => by rw [e]),
    b.tail.copy (e.mono fun e _ => by rw [e])⟩

lemma smallBg {u : Hy (P → R)} (hu : (s.cell.sheet nl).Rate k u) :
    (s.rig j).bg.screen.Ok K.ω.sub K.ω.a (fun _ => u p) := by
  rw [τ.bg]
  obtain ⟨m, b⟩ := limited_iff.mp τ.limited
  exact (g.run τ.limited).amp (g.ok.valid.congr (g.ok.valid.slice
    (FamilyRate.amp hu m) b) ((g.kick p τ.limited).mono fun e => by rw [e]))

variable [FiniteDimensional ℝ P]

lemma responds : s.cell.Responds Γ nl p j C χ where
  laws :=
    { initial := fun _ b hn => τ.runs.linearStart τ.kind
        (back g τ b (Nat.le_succ_of_le hn))
      eval := fun _ large le cl h =>
        τ.runs.rate (back g τ (cl.good p τ.limited) (by omega)).hp (h (by omega)) large le
      plateau_rate := fun _ =>
        (ratePlateau τ.runs.act).pull (fun z : R × Duo R => (fun _ => z.1, z.2))
      stable := fun hu _ e h k =>
        τ.runs.stable (smallBg g τ (hu.rate k))
          (fun i => by rw [τ.bg]; exact e i p τ.limited) (h k) }
  plays hn e b h :=
    have two := (Runs.starts τ.kind).trans hn
    plays ⟨τ.runs, two, hn, back g τ b (Nat.le_succ_of_le two), h two⟩
      (fun n => (τ.kind n).elim) e.small

end Task
end Desk

theorem provider : API where
  builds p := Desk.Prepared.builds p
  responds p t := Desk.Task.responds p t

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.Engine.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Engine
