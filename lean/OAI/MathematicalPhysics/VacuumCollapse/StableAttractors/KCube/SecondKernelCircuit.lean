module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelChord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelConcert
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondKernelSpectral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelDynamics
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailLinPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI

/-!
# Cube coordinates and branch bounds

Along a concert with the rank hypothesis, identify modes by a fixed
ambient projection. Use a frame (`Aug.Branch.Frame`) and smooth dependence
of one-block response (`Aug.Branch.smooth_step`) to estimate cube differences,
at any enlarged step exhibiting quiet convergence for the branch
parameters (`Circuit.Tuneful`):

* `Circuit.dim`: long powers of backward echo, with slight exponential
  damping; thus later (in Compact) negative echo estimates on fields;
* `Circuit.ret`: unstable coefficient applied to a lab forcing,
  via seam recurrence (the input-side estimate for adjoint bounds);
* `Circuit.fields`: metric and forward fields on full cylinder interior.
  `Bow` records the required chime estimates coming from the branch.
  We read off pointwise estimates by sampling the traces
  (one-block and global), then use ordinary jet calculus on chords,
  e.g. `Bow.motion`. The orders here are substantial but finite;
  we are not assuming infinite differentiability of branch outputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube

set_option autoImplicit false
open Filter Set
open scoped Topology

noncomputable section

open scoped Source.Config

open Station Beat Wedge Kernel ER
open Aug
open Source (Config)
open scoped Accelerate FastAdditive Aug.SpectralMemo

variable {c : Config}

/-! ## Identifying modes -/

@[expose] public section

section Coordinates
variable (s r : Station c)

/-- Coordinates on a nearby mode space. -/
def down : r.U →L[ℝ] s.U :=
  s.orbit.take.comp r.orbit.Unstable.subtypeL

def up : s.U →L[ℝ] r.U := (down s r).inverse

def Joined : Prop :=
  Function.LeftInverse (down s r) (up s r) ∧ Function.RightInverse (down s r) (up s r)

variable {s r}

def Joined.equiv (h : Joined s r) : s.U ≃L[ℝ] r.U :=
  .equivOfInverse _ _ h.1 h.2

private lemma connect (e : s.U ≃L[ℝ] r.U) (he : ∀ x, e.symm x = down s r x) :
    Joined s r ∧ (∀ x, up s r x = e x) := by
  have hd : e.symm.toContinuousLinearMap = down s r := ContinuousLinearMap.ext he
  unfold Joined up
  rw [← hd, ContinuousLinearMap.inverse_equiv]
  exact ⟨⟨e.symm_apply_apply, e.apply_symm_apply⟩, fun _ => rfl⟩

variable [c.Ready]

lemma down_self (h : s.Good) (x) : down s s x = x :=
  h.host.dynamics.left _

lemma up_self (h : s.Good) (x) : up s s x = x :=
  (connect (.refl ℝ s.U) (fun x => (down_self h x).symm)).2 x

end Coordinates

/-- Stations bundled with modes. -/
abbrev Key (c : Config) := (s : Station c) × s.U

abbrev Key.s (p : Key c) := p.1
abbrev Key.x (p : Key c) : p.s.U := p.2

/-- The cube of keys parametrized in fixed coordinates. -/
def octaves (s : Station c) (q : Cube (Station c)) (b : Cube s.U) :
    Cube (Key c) := fun i j => ⟨q i j, up s (q i j) (b i j)⟩

/-- A concert, with unstable rank persistence and a choice of coordinates. -/
structure Circuit (s : Station c) (D : Drum) (R : ℝ) (K : Scale) (δ : ℋ ℝ)
    (q : ℋ (Cube (Station c))) extends Concert s D R K δ q where
  persistent : Ev (∀ i j, Module.finrank ℝ s.U ≤ Module.finrank ℝ (q i j).U)
  n : ℕ
  g : Grid c n
  move : Bool
  B : Set (X 3)
  box : Box B
  works : g.Works s.orbit
  br : Branch s.orbit g move B
  d : ℋ (Cube (Param s.orbit n B))
  rests : Ev (d.center = 0 ∧ ∀ i j, (q i j).orbit = br.play (d i j))
  moderate : CubeModt K δ d

end

variable {s : Station c} {D : Drum} {R : ℝ} {K : Scale} {δ : ℋ ℝ}
  {q : ℋ (Cube (Station c))} {τ : Gap}

namespace Circuit

variable (C : Circuit s D R K δ q)

public lemma make (h : Concert s D R K δ q)
    (hr : Ev (∀ i j, Module.finrank ℝ s.U ≤ Module.finrank ℝ (q i j).U)) :
    Nonempty (Circuit s D R K δ q) := by
  obtain ⟨n, g, m, B, hB, hg, b, d, e, hm⟩ := h.coordinates
  exact ⟨⟨h, hr, n, g, m, B, hB, hg, b, d, e, hm⟩⟩

include C

public lemma corner (i j) : Ev ((q i j).Deck D ∧ (q i j).Lobby R ∧ (q i j).v = s.v) :=
  C.corners.mono fun h => h i j

public lemma base : s.Deck D ∧ s.Lobby R := Ev.const_iff.mp (by
  evt [C.corner none none, C.center] with h e
  rw [← e]; exact ⟨h.1, h.2.1⟩)

public lemma good : s.Good := C.base.1.good

lemma eqn (i j) : Ev ((q i j).orbit = C.br.play (C.d i j)) :=
  C.rests.mono fun h => h.2 i j

/-- Quiet differences on branch parameters. -/
public abbrev Tuneful (τ : Gap) := Chime τ C.d 0

lemma dc : Cv (C.d none none) 0 :=
  cv_const.congr_ev (C.rests.mono fun h => h.1.symm)

public lemma loud : ∀ᶠ a in atTop, C.Tuneful (inflate C.step a) :=
  inflatable _ C.moderate C.dc

public lemma soft (r : Rest K δ) : C.Tuneful r.τ := r.chime C.moderate C.dc

lemma near (i j) : Cv (C.d i j) 0 :=
  C.loud.exists.choose_spec.corner i j

lemma stage (i j) : Ev ((q i j).orbit.toStage = s.orbit.toStage) := by
  evt [(C.near i j).ev C.br.trial, C.eqn i j] with h e
  rw [e]
  exact h.stage

public lemma L (i j) : Ev ((q i j).L = s.L) :=
  (C.stage i j).mono fun h => congrArg Aug.Stage.L h

variable [c.Ready]

lemma can : C.move = true → s.orbit.CanTune := fun _ => C.good.tune

def frame : C.br.Frame := Classical.choice (C.br.frame C.good.host C.works C.can C.box)

/-- How the frame relates to our fixed coordinates. -/
structure Link (r : Station c) (z : Param s.orbit C.n C.B) : Prop where
  joined : Joined s r
  basis (x) : (C.frame.basis z x).val = (up s r x).val.val
  power (m) (x) : up s r (C.frame.power m z x) = (r.orbit.act ^ m) (up s r x)
  read (x : Space c (work c+500)) : down s r (r.orbit.part x.val) = C.frame.read z x

lemma link (i j) : Ev (C.Link (q i j) (C.d i j)) := by
  evt [C.eqn i j, C.persistent, (C.near i j).ev C.frame.spec] with e hr f
  simp -zeta only [← e] at f -- keep spec's play let; faster than rw
  obtain ⟨g, hb, he, hd, hp⟩ := f (hr i j)
  obtain ⟨hj, hu⟩ := connect (r := q i j) g he
  refine ⟨hj, ?_, ?_, ?_⟩
  · simpa only [hu] using hb
  · simpa only [hu] using hp
  · intro; simp only [← hd, ← hu]; exact hj.1 _

public lemma joined (i j) : Ev (Joined s (q i j)) := (C.link i j).mono Link.joined

lemma self : C.Link s 0 := Ev.const_iff.mp (by
  evt [C.link none none, C.rests, C.center] with h e e'
  change C.Link q.center C.d.center at h
  rwa [e', e.1] at h)

lemma turning (ht : C.Tuneful τ) (m : ℤ) :
    Chime τ (fun i j => C.frame.power m (C.d i j)) (C.frame.power m 0) :=
  ht.post ((C.frame.power_reg m).lower (by decide))

end Circuit

/-! ## Backward powers -/

namespace Powers
open ContinuousLinearMap
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {T : F →L[ℝ] F}

lemma intertwine {U : F →L[ℝ] G} {A : G ≃L[ℝ] G}
    (h : ∀ x, U (T x) = (A ^ (-1 : ℤ)) (U x)) (n : ℕ) (x : F) :
    U ((T ^ n) x) = (A ^ (-(n : ℤ))) (U x) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, neg_zero, zpow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ, neg_add_rev, zpow_add, mul_apply_eq_comp, h, ih]; rfl

lemma damped [CompleteSpace F]
    {A : ℋ (Cube (F →L[ℝ] F))} {b : ℋ (Cube F)} {y} {a : ℝ}
    (hA : Chime τ A T) (hb : Chime τ b y)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ (n : ℕ) x, ‖(T^n) x‖ ≤ M * Real.exp (ε*n) * ‖x‖)
    (ha : 0 < a) {n : ℋ ℕ} (hn : Follows n atTop) :
    Chime τ (fun i j => Real.exp (-a*n) • (A i j ^ n) (b i j)) 0 := by
  have scale (L : F →L[ℝ] F) (k : ℕ) :
      (Real.exp (-a) • L)^k = Real.exp (-a*k) • L^k := by
    simp only [smul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ)]
  suffices hv : ∃ k : ℕ, 0 < k ∧ ‖(Real.exp (-a) • T)^k‖ < 1 by
    have z := vanish ((Chime.fixed _).smul hA) hv hn
    simpa only [scale, smul_apply, zero_apply] using z.apply hb
  obtain ⟨M, h⟩ := hT (a/2) (by positivity)
  have ht : Tendsto (fun n : ℕ => M * Real.exp (-a/2*n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (show -a/2 < 0 by linarith only [ha]))).const_mul M
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and (ht.eventually (ge_mem_nhds
    (show (0 : ℝ) < 1/2 by norm_num)))).exists
  refine ⟨k, hk, lt_of_le_of_lt (opNorm_le_bound _ (half_pos zero_lt_one).le ?_) (by norm_num)⟩
  intro x
  rw [scale, smul_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-a*k) * _ := mul_le_mul_of_nonneg_left (h k x) (Real.exp_pos _).le
    _ = M * Real.exp (-a/2*k) * ‖x‖ := by
      rw [show -a/2*k = -a*k+a/2*k by ring, Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hk' (norm_nonneg _)

end Powers

/-- The remote echo of a continued mode, damped by any small exponential,
still has quiet convergence (to zero). -/
public theorem Circuit.dim [c.Ready] (C : Circuit s D R K δ q) (ht : C.Tuneful τ)
    {b : ℋ (Cube s.U)} {x : s.U} (hb : Chime τ b x)
    {a : ℝ} (ha : 0 < a) {n : ℋ ℕ} (hn : Follows n atTop) :
    ∃ b' : ℋ (Cube s.U), Chime τ b' 0 ∧ ∀ i j, Ev (
      up s (q i j) (b' i j) =
        Real.exp (-a*n) • ((q i j).orbit.act ^ (-(n : ℤ))) (up s (q i j) (b i j))) := by
  have : FiniteDimensional ℝ s.U := C.good.host.dynamics.finite
  refine ⟨_, Powers.damped (C.turning ht (-1)) hb ?_ ha hn, fun i j => ?_⟩
  · intro ε hε
    refine (C.good.host.dynamics.backward _ hε).imp fun M h k x => ?_
    have e := Powers.intertwine (C.self.power _) k x
    simp only [up_self C.good, zpow_neg, zpow_natCast, ← inv_pow] at e
    simp only [e]
    exact h k x
  · evt [C.link i j] with h
    simp only [map_smul, Powers.intertwine (h.power _)]

/-! ## Weak return -/

section
variable {f : ℋ (Cube TenF)}

lemma Brush.bound (hf : Brush τ univ f) (n : ℕ) (i j) {r : ℝ} (hr : 0 < r) :
    Ev (CBd n (Cube.diff τ.ε f i j) r) := by
  obtain ⟨U, hc, _, ht⟩ := hf.compact
  have h : Ev (Weak.Test U (Cube.diff τ.ε f i j)) := ht.mono fun ht =>
    diff_rel (v := f) (fun g _ => Weak.Test U g)
      (fun ha hb c => (ha.sub hb).const_smul c) ht i j
  have word (w : List (Fin 4)) : Ev (∀ x, ‖pds w (Cube.diff τ.ε f i j) x‖ ≤ r) := by
    refine Ev.forall_iff.mpr fun x => ?_
    by_cases hx : Ev (x ∈ U)
    · obtain ⟨z, _, hz⟩ := exists_cv_mem hc hx
      have cv := (hf.chord z i j x hz).cv w le_top
      rw [base_zero, show pds w (0 : TenF) z = 0 from pds_zero w] at cv
      exact cv.norm.eventually (ge_mem_nhds (show ‖(0 : Ten ℝ)‖ < r by simpa))
    evt [Ev.not_iff.mpr hx, h] with hx ht
    rw [not_not.mp (mt (ht.pds w).mem hx), norm_zero]
    exact hr.le
  evt [Ev.forall_words (n := n) (fun w _ => word w), h] with hb ht
  exact ⟨ht.smooth.of_le (WithTop.coe_le_coe.mpr le_top), hb⟩

/-- Compact inputs become small even in the high forcing norm. -/
lemma Brush.shifted (hf : Brush τ univ f) (n : ℕ) (t : ℝ) :
    ∃ F : ℋ (Cube (Force n)), Ev (∀ i j, (F i j).val = ER.shift t (f i j)) ∧ Chime τ F 0 := by
  let F : ℋ (Cube (Force n)) := fun i j => Force.pack n (ER.shift t (f i j))
  have hv : Ev (∀ i j, (F i j).val = ER.shift t (f i j)) := hf.test.mono fun h i j =>
    let ⟨_, hb⟩ := (h i j).cBd n
    Force.val_pack (hb.translate _)
  refine ⟨F, hv, fun i j => ?_⟩
  rw [base_zero]
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  evt [hf.bound n i j (half_pos hr), hv] with hb hv
  have e : (Cube.diff τ.ε F i j).val = ER.shift t (Cube.diff τ.ε f i j) :=
    diff_rel (fun (G : Force n) g => G.val = ER.shift t g)
      (fun ha hb _ => by rw [CKSpace.val_smul, CKSpace.val_sub, ha, hb]; rfl) hv i j
  rw [dist_zero_right]
  have hb' : CBd n (Cube.diff τ.ε F i j).val (r/2) := e.symm ▸ hb.translate _
  obtain ⟨w, hw, he⟩ := hb'.ckBd univ
  rw [CKSpace.ext (he.mono subset_closure)]
  exact lt_of_le_of_lt hw (half_lt_self hr)

end

/-- One-block linearized response at a pair of working orders.
Returns end state and field record. -/
def answer (s : Station c) (k j : ℕ) (p : Play c) (f : Force (forceReg c)) (v : Space c k) :=
  let u := (Feed.ofForce f.val).ofReal
  let x := p.response false 0 p.L u v.val
  ((p.step u v.val).bundle j, p.linTraceC s.orbit.toStage s.orbit.block (2*c.W) x)

namespace Circuit
variable [c.Ready] (C : Circuit s D R K δ q)

/-- Smooth dependence in the requisite norms preserves quiet convergence,
so one-block answer estimates are immediate, with regularity loss.

We can have input order `workHi` (e.g. zero data)
and still receive state output at the level `work + 500` used by
the spectral readout. Or have that level as input (for the modes
given by the frame) and use field record output. -/
lemma harmonize (ht : C.Tuneful τ) {k j} (hk : Working c k) (hj : Working c j) (hl : j+20 ≤ k)
    {f : ℋ (Cube (Force (forceReg c)))} {g} (hf : Chime τ f g)
    {v : ℋ (Cube (Space c k))} {x} (hv : Chime τ v x) :
    Chime τ (fun i j' => answer s k j (q i j').orbit (f i j') (v i j'))
      (answer s k j s.orbit g x) := by
  have h : CAt 2 (fun z : Param s.orbit C.n C.B × Force (forceReg c) × Space c k =>
      answer s k j (C.br.play z.1) z.2.1 z.2.2) (0, g, x) :=
    (C.br.smooth_step C.good.host C.works C.can C.box hk hj hl g x).lower (by decide)
  have t := (ht.prod (hf.prod hv)).post h
  rw [C.br.origin.2] at t
  exact t.congr (fun i j => (C.eqn i j).mono fun e => by rw [e])

omit [c.Ready] in
lemma basis_level : Working c (work c + 500) := by
  unfold Working work workHi; omega

variable {C} in
lemma Link.kick {r : Station c} (hr : r.Good) {z} (h : C.Link r z)
    (f : Force (forceReg c)) :
    down s r (r.orbit.kick f.val) =
      C.frame.read z (answer s (workHi c) (work c+500) r.orbit f 0).1 := by
  rw [← h.read]
  suffices e : (answer s (workHi c) (work c+500) r.orbit f 0).1.val =
      r.orbit.step (Feed.ofForce f.val).ofReal 0 by rw [e]; rfl
  apply State.val_bundle
  have ha : r.orbit.Admits (work c + 500) (.ofForce f.val) :=
    ⟨⟨Source.Valid.zero, _, f.cBd.lower (by unfold work forceReg; omega)⟩, Or.inl rfl⟩
  exact hr.host.prop_has basis_level (hr.host.window false) hr.pos.le ha.ofReal
    ((level c).has_zero _)

/-- The individual unstable seam injection has quiet convergence. -/
lemma kick (ht : C.Tuneful τ) {f : ℋ (Cube TenF)} (hf : Brush τ univ f) (n : ℤ) :
    Chime τ (fun i j => down s (q i j)
      ((q i j).orbit.kick (ER.shift (n*(q i j).L) (f i j)))) 0 := by
  obtain ⟨F, hv, hf⟩ := hf.shifted (forceReg c) (n*s.L)
  have x := C.harmonize ht workHi_working basis_level (by unfold work workHi; omega) hf (.fixed 0)
  have z := (ht.post (C.frame.read_reg.lower (by decide))).apply x.fst
  have h0 : s.orbit.kick 0 = 0 := by
    simpa using C.good.host.dynamics.kick_smul Retarded.zero (0 : ℝ)
  simp only [← C.self.kick C.good, CKSpace.val_zero, h0, map_zero] at z
  apply z.congr
  intro i j
  evt [hv, C.link i j, C.corner i j, C.L i j] with v h g e
  simp only [e, ← v]
  exact h.kick g.1.good _

variable {C} in
lemma Link.power_down {r : Station c} {z} (h : C.Link r z) (m x) :
    C.frame.power m z (down s r x) = down s r ((r.orbit.act ^ m) x) :=
  h.joined.1.injective (by
    have e y : up s r (down s r y) = y := h.joined.2 _
    simp only [h.power, e])

/-- Variable-station estimate for the unstable response, tested on compact
lab inputs that are brushes. Only finitely many seams are needed. -/
public theorem ret (ht : C.Tuneful τ) {f : ℋ (Cube TenF)} (hf : Brush τ univ f) :
    Chime τ (fun i j => down s (q i j) ((q i j).orbit.retU (f i j))) 0 := by
  obtain ⟨U, hc, _, hu⟩ := hf.compact
  obtain ⟨M, hM⟩ := (hc.image (continuous_apply (0 : Fin 4)).abs).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (M/s.L)
  let b : ℤ := N
  let a : ℤ := -b
  have support (i j) :
      Ev (Retarded c (f i j) ∧ During (Ici (a*(q i j).L)) (f i j) ∧
        During (Iic (b*(q i j).L)) (f i j)) := by
    evt [hu, C.L i j] with hu e
    rw [e]
    have hd : During (Icc (a*s.L) (b*s.L)) (f i j) := by
      intro x hx
      contrapose! hx
      have hx' : |x 0| ≤ M := hM ⟨x, (hu i j).mem hx, rfl⟩
      simpa [a, b] using abs_le.mp (hx'.trans ((div_lt_iff₀ C.good.pos).mp hN).le)
    have ha := hd.mono Icc_subset_Ici_self
    exact ⟨⟨(hu i j).cBd _, _, ha⟩, ha, hd.mono Icc_subset_Iic_self⟩
  have run (m) (hm : a ≤ m) :
      Chime τ (fun i j =>
        down s (q i j) ((q i j).orbit.seamU ((q i j).orbit.ret (f i j)) m)) 0 := by
    induction m, hm using Int.leInduction with
    | base =>
      apply (Chime.fixed 0).congr
      intro i j
      evt [support i j, C.corner i j] with h g
      simp only [g.1.good.host.dynamics.seam_early h.1 h.2.1, map_zero]
    | succ m _ ih =>
      have x := ((C.turning ht 1).apply ih).add (C.kick ht hf m)
      simp only [map_zero, add_zero] at x
      apply x.congr
      intro i j
      evt [support i j, C.corner i j, C.link i j] with h g jn
      simpa only [map_add, jn.power_down, zpow_one] using!
        congrArg (down s (q i j)) (g.1.good.host.dynamics.seam h.1 m)
  have y := (C.turning ht (-b)).apply (run b (by omega))
  simp only [map_zero] at y
  apply y.congr
  intro i j
  evt [support i j, C.corner i j, C.link i j] with h g jn
  simp only [g.1.good.host.dynamics.seam_late h.1 h.2.2, jn.power_down, zpow_neg]
  exact congrArg _ (ContinuousLinearEquiv.symm_apply_apply _ _).symm

end Circuit

/-! ## Finite regularity via traces

A record can control many fields and jets in one chime estimate.
The difficult case is reading a continued mode field: use a
one-block record after translating time and mode. This works even
on the seams, since records read jets including at the boundary.
-/

variable [c.Ready]

/-- Linear record, one echo at a time. Evaluates on a copy of the
fundamental block; see `read` for translation into the actual echo. -/
def record (e : Aug.Stage) (p : Play c) (m : ℤ) (b : p.Unstable) :=
  p.linTrace e e.block (2*c.W) (p.responseR false 0 p.L 0 ((p.act ^ m) b).val.val)

lemma read {p : Play c} (hp : p.Host) {e} (he : p.toStage = e) (m : ℤ) (b : p.Unstable) :
    (∀ w : List (Fin 4), w.length ≤ c.W → ∀ y ∈ e.slab e.block,
      (record e p m b).1.jet w y = pds w (p.linG (p.continued b)) (y + X.cons (m*e.L) 0)) ∧
    (∀ w : List Unit, w.length ≤ c.W → ∀ t ∈ e.block,
      (record e p m b).2.jet w t = pds w (p.continued b).slots (t + m*e.L)) := by
  subst e
  -- On the first block the shifted continuation is a solution starting
  -- with exactly the data in the corresponding response.
  have hx : p.Lin p.block 0 ((p.continued b).shift (m*p.L)) :=
    (hp.dynamics.continued b).lin.shift hp m (fun _ _ => trivial)
  have hv := (hp.reads_shift_zero m).mpr (hp.reads_continued b m)
  obtain ⟨hy, h₀, hr⟩ := hp.responseR work_working (hp.window false) hp.stage.pos .zero
    hv.has (hv.real hp.stage five_work)
  have he := hp.unique hp.stage.pos (hp.window false) Source.Valid.zero hx hy
    (Snap.agree_real.mp (hv.agree.trans h₀.symm))
  -- Read both traces at their common order W to compare jets.
  unfold record Aug.Stage.block
  have hhi : 2*c.W + 1 ≤ mid c := by budget c []
  have low : c.W + 1 ≤ mid c := by omega
  have hlt : c.W ≤ 2*c.W := by omega
  have a := hp.linTrace hp.stage.pos hhi (hr.lower (by omega))
  have b' := hp.linTrace hp.stage.pos low hy.reg
  have r := hp.linTrace hp.stage.pos low hx.reg
  rw [hp.linTrace_congr hp.stage.pos low le_rfl hx.reg hy.reg he, hp.linG_shift] at r
  constructor
  · intro w hw y hy
    rw [a.field.jet w (hw.trans hlt) hy, ← b'.field.jet w hw hy, r.field.jet w hw hy]
    exact CBd.pds_translate ..
  · intro w hw t ht
    rw [a.slots.jet w (hw.trans hlt) ht, ← b'.slots.jet w hw ht, r.slots.jet w hw ht]
    exact CBd.pds_translate ..

namespace Circuit
variable {C : Circuit s D R K δ q}

lemma Link.record_eq {r : Station c} {z} (h : C.Link r z) (m : ℤ) (y) :
    record s.orbit.toStage r.orbit m (up s r y) =
      (answer s (work c + 500) (work c) r.orbit 0 (C.frame.basis z (C.frame.power m z y))).2.1 := by
  unfold record answer
  simp only [h.basis, h.power]
  rfl

end Circuit

abbrev Key.orbit (p : Key c) := p.s.orbit
abbrev Key.line (p : Key c) := p.orbit.continued p.x

abbrev Key.record (e : Aug.Stage) (m) (p : Key c) := KCube.record e p.orbit m p.x
abbrev Key.trace (e : Aug.Stage) (p : Key c) := p.orbit.trace e univ (2*c.W)
def Key.Like (p r : Key c) : Prop := r.s.Good ∧ r.orbit.toStage = p.orbit.toStage

/-- Trace estimates supplied by branch coordinates. -/
structure Bow (τ : Gap) (p : Key c) (u : ℋ (Cube (Key c))) : Prop where
  good : p.s.Good
  corner (i j) : Ev (p.Like (u i j))
  trace :
    let e := p.orbit.toStage
    Chime τ (fun i j => (u i j).trace e) (p.trace e)
  record (m : ℤ) :
    let e := p.orbit.toStage
    Chime τ (fun i j => (u i j).record e m) (p.record e m)

namespace Circuit

lemma bow (C : Circuit s D R K δ q) (ht : C.Tuneful τ)
    {b : ℋ (Cube s.U)} {x : s.U} (hb : Chime τ b x) :
    Bow τ ⟨s, x⟩ (octaves s q b) where
  good := C.good
  corner i j := ((C.corner i j).and (C.stage i j)).mono fun h => ⟨h.1.1.good, h.2⟩
  trace := by
    have h := ht.post ((C.br.smooth_trace C.good.host C.works C.can C.box).lower (by decide))
    rw [C.br.origin.2] at h
    change Chime τ (fun i j => (q i j).orbit.trace _ _ _) _
    exact h.congr (fun i j => (C.eqn i j).mono fun e => by rw [e])
  record m := by
    have hv := (ht.post (C.frame.basis_reg.lower (by decide))).apply ((C.turning ht m).apply hb)
    have h := (C.harmonize ht basis_level work_working (by omega) (.fixed 0) hv).snd
    change Chime τ _ (record _ _ m x)
    rw [← up_self C.good x, C.self.record_eq]
    exact h.fst.congr
      (fun i j => (C.link i j).mono fun h => h.record_eq m _)

end Circuit

namespace Bow
open Cyl (tube)
variable {p : Key c} {u : ℋ (Cube (Key c))}

section
variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Sound (_ : Bow τ p u) (k : ℕ∞) (z : E) (f : Key c → E → F) :=
  Chord τ k (fun i j => f (u i j)) z (f p)

variable (H : Bow τ p u) {z : E} {f : Key c → E → F} {U : Set E}

omit [c.Ready]
include H

lemma like : p.Like p := ⟨H.good, rfl⟩

/-- From record chimes to chords: for each evaluation point, find
a sample that applies to all the keys in question. -/
lemma sample {A : Set E} {k : ℕ}
    (R : ℤ → Key c → CKSpace k A F)
    (hR : ∀ m, Chime τ (fun i j => R m (u i j)) (R m p))
    (hz : U ∈ 𝓝 z)
    (hr : ∀ r, p.Like r → COn c.W (f r) U)
    (hs : ∀ y : ℋ E, Cv y z → ∀ w : List ι, w.length ≤ c.W →
      ∃ (m : ℤ) (a : ℋ E), Ev (y ∈ U → ∀ r, p.Like r →
        (R m r).jet w a = pds w (f r) y)) :
    H.Sound c.W z f := by
  have h := hr p H.like z (mem_of_mem_nhds hz)
  refine Chord.of_pds h (fun y hy i j => UCAt.of_ev ?_) ?_
  · evt [H.corner i j, hy.ev hz] with hl hy; exact hr _ hl y hy
  intro y hy w hw
  obtain ⟨m, a, ha⟩ := hs y hy w (by exact_mod_cast hw)
  have hv : Cv ((R m p).jet w a) (pds w (f p) z) := by
    refine Cv.congr_ev ((Burst.fixed h _ hy).cv w hw) ?_
    evt [ha, hy.ev hz] with he hu
    exact (he hu p H.like).symm
  refine ((hR m).sample (CKSpace.eval w a) (.all fun _ => CKSpace.bound ..) hv).congr
    (fun i j => ?_)
  evt [ha, hy.ev hz, H.corner i j] with he hu hl
  exact (he hu _ hl).symm

lemma transfer {k : ℕ∞} {g : Key c → E → F}
    (hz : U ∈ 𝓝 z) (h : H.Sound k z f)
    (e : ∀ r, p.Like r → EqOn (g r) (f r) U) : H.Sound k z g := by
  apply (h.ref ((e p H.like).eventuallyEq_of_mem hz)).congr
  intro y hy i j
  evt [hy.ev hz, H.corner i j] with hu hl
  exact e _ hl hu

end

local notation "stage" => p.orbit.toStage

lemma reports {r} (h : p.Like r) :
    Reports (r.trace stage) r.orbit.G r.orbit.slots := by
  rw [← h.2]
  exact h.1.host.solves.trace h.1.host.stage (by budget c [])

variable (H : Bow τ p u)

lemma G {z} (hz : tube 1 ∈ 𝓝 z) : H.Sound c.W z (fun r => r.orbit.G) := by
  refine H.sample (fun _ r => (r.trace stage).1) (fun _ => H.trace.fst) hz
    (fun _ h => h.1.host.solves.G_reg.lower (by exact_mod_cast c.W_mid)) ?_
  exact fun y _ w hw => ⟨0, y, Ev.all fun hy _ h =>
    (reports h).field.jet w (by omega) ⟨hy, trivial⟩⟩

lemma slots (t) : H.Sound c.W t (fun r => r.orbit.slots) := by
  refine H.sample (fun _ r => (r.trace stage).2) (fun _ => H.trace.snd) univ_mem
    (fun _ h => h.1.slots.lower (by exact_mod_cast c.W_mid)) ?_
  exact fun y _ w hw => ⟨0, y, Ev.all fun hy _ h =>
    (reports h).slots.jet w (by omega) hy⟩

/-- Pick a fixed echo block, including at a limiting seam. -/
lemma slice {L : ℝ} (hL : 0 < L) {t : ℋ ℝ} {a : ℝ} (ht : Cv t a) :
    ∃ m : ℤ, Ev (t - m*L ∈ Icc 0 L) := by
  obtain ⟨m, ⟨h₁, h₂⟩, _⟩ := existsUnique_sub_zsmul_mem_Ico hL a 0
  simp only [zsmul_eq_mul, zero_add] at h₁ h₂
  have hm : Cv (t - m*L) (a - m*L) := ht.sub tendsto_const_nhds
  by_cases h : Ev (0 ≤ t - m*L)
  · exact ⟨m, h.and (hm.ev (ge_mem_nhds h₂))⟩
  refine ⟨m-1, ?_⟩
  evt [Ev.not_iff.mpr h, hm.ev (le_mem_nhds ((neg_lt_zero.mpr hL).trans_le h₁))] with h₃ h₄
  push_cast
  constructor <;> linarith only [h₃, h₄]

lemma linG {z} (hz : tube 1 ∈ 𝓝 z) :
    H.Sound c.W z (fun r => r.orbit.linG r.line) := by
  refine H.sample (fun m r => (r.record stage m).1) (fun m => (H.record m).fst) hz ?_ ?_
  · exact fun r h y hy => h.1.host.linG_reg (by budget c [])
      (h.1.host.dynamics.continued r.x).reg y ⟨hy, trivial⟩
  intro y hy w hw
  have ht : Cv (y 0) (z 0) := ((continuous_apply 0).tendsto z).comp hy
  obtain ⟨m, hm⟩ := slice H.good.pos ht
  refine ⟨m, y - X.cons (m*p.orbit.L) 0, hm.mono fun ht hy r h => ?_⟩
  have ha : y - X.cons (m*p.orbit.L) 0 ∈ p.orbit.slab p.orbit.block := by
    refine ⟨?_, ht⟩
    change len (y - _).tail ≤ 1
    rw [X.tail_sub, X.tail_cons, sub_zero]
    exact hy
  have e := (read h.1.host h.2 m r.x).1 w hw _ ha
  rw [sub_add_cancel] at e; exact e

lemma linSlots (t) :
    H.Sound c.W t (fun r => r.line.slots) := by
  refine H.sample (fun m r => (r.record stage m).2) (fun m => (H.record m).snd) univ_mem
    (fun r h => (h.1.host.dynamics.continued r.x).reg.slots) ?_
  intro y hy w hw
  obtain ⟨m, hm⟩ := slice H.good.pos hy
  refine ⟨m, y - m*p.orbit.L, hm.mono fun ht _ r h => ?_⟩
  have e := (read h.1.host h.2 m r.x).2 w hw (y - m*p.orbit.L) ht
  rw [sub_add_cancel] at e; exact e

end Bow

/-! ## The aligned tensor -/

public lemma Chord.jac' {k : ℕ∞} {n d : ℕ} {v : ℋ (Cube (X n → X d))} {g : X n → X d} {y}
    (h : Chord τ (k+1) v y g) :
    Chord τ k (fun i j => jac (v i j)) y (jac g) :=
  (h.fderiv' le_rfl).clm Mat.clmEquiv.symm.toContinuousLinearMap

namespace Bow
open scoped EO Est
variable {p : Key c} {u : ℋ (Cube (Key c))}
  (H : Bow τ p u) {l : ℕ∞}

lemma motion (z) (hl : l+6 ≤ c.W) :
    H.Sound l z (fun r => r.orbit.phi) ∧
    H.Sound l z (fun r => r.orbit.linPhi r.line) := by
  -- Feed slots and linear slots into the pose evaluation and its differential.
  have tv := Chord.id (τ := τ) (x := z) (k := l+2+2+2) |>.clm
    (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)
  have v := (tv.seq ((H.slots (z 0)).lower (by enat_omega))).fst.fst.prod
    (Chord.id.clm (X.tailL 3))
  have a := (tv.seq ((H.linSlots (z 0)).lower (by enat_omega))).fst.fst
  have hg := (H.good.host.solves.charts.pose_valid (z 0)).smooth_fwd z.tail
  let L := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · have im := ((tv.lower (by enat_omega)).prod (v.post (hg.lower le_top))).clm L
    exact im.lower (by enat_omega)
  · have hv := v.post (hg.fderiv_c le_top)
    have d := hv.apply ((a.lower (by enat_omega)).prod (.const (.fixed 0)))
    refine H.transfer (f := fun r => r.orbit.displace r.line) univ_mem
      (((Chord.const (.fixed (0 : ℝ))).prod d).clm L) ?_
    exact fun _ h _ _ => Play.linPhi_eq _ (h.1.host.solves.charts.pose_valid _)

open Cyl (tube)
open Tail.Pull

/-- Finite-order estimates for both pulled fields. -/
theorem fields {z} (hz : z ∈ interior (tube 1)) (hl : l+10 ≤ c.W) :
    H.Sound l z (fun r y => (r.orbit.pull y, r.s.unstableField r.x y)) := by
  let F (a : Mat 4 × Mat 4) (b : Ten ℝ × Ten ℝ) :=
    (bi a.1 a.1 b.1, (2 : ℝ) • bi a.2 a.1 b.1 + bi a.1 a.1 b.2)
  have hz := mem_interior_iff_mem_nhds.mp hz
  obtain ⟨h, d⟩ := H.motion (l := l+2+1) z (by enat_omega)
  have v := (h.jac'.prod d.jac').prod (((H.G hz).prod (H.linG hz)).lower (by enat_omega))
  have w := v.post (g := fun z => F z.1 z.2) (by unfold F; est)
  refine H.transfer (f := fun r y =>
    F (jac r.orbit.phi y, jac (r.orbit.linPhi r.line) y)
      (r.orbit.G y, r.orbit.linG r.line y)) hz w ?_
  intro r hr y hy
  have t := lo hr.1.host.solves (hr.1.host.dynamics.continued r.x).reg
    (z := y) ⟨hy, trivial⟩
  exact Prod.ext (pull_bi _ _) (t.formula le_rfl)

end Bow

open Cyl (tube)

/-- The aligned field pair on the forward side. -/
public theorem Circuit.fields (C : Circuit s D R K δ q) (ht : C.Tuneful τ)
    {b : ℋ (Cube s.U)} {x : s.U} (hb : Chime τ b x)
    {z} (hz : z ∈ interior (tube 1)) {l : ℕ∞} (hl : l+10 ≤ c.W) :
    Chord τ l (fun i j y => ((q i j).orbit.pull y,
      (q i j).unstableField (up s (q i j) (b i j)) y)) z
      (fun y => (s.orbit.pull y, s.unstableField x y)) :=
  (C.bow ht hb).fields hz hl

public lemma mode_scale (hs : s.Good) {z} (hz : z ∈ tube 1) (b : s.U) (a : ℝ) :
    s.unstableField (a • b) z = a • s.unstableField b z := by
  have h := hs.host.solves
  have d := hs.host.dynamics
  have hr := (d.continued b).reg
  have hu : z ∈ s.orbit.slab univ := ⟨hz, trivial⟩
  unfold unstableField
  rw [h.linPull_congr (d.continued _).reg hu (hr.smul a)
    uniqueDiffWithinAt_univ (d.continued_smul a b), h.linPull_smul hr hu]

public lemma mode_shift (hs : s.Good) {z} (hz : z ∈ tube 1) (b : s.U) (m : ℤ) :
    s.unstableField b (z + X.cons (m*s.L) 0) =
      s.unstableField ((s.orbit.act ^ m) b) z := by
  have h := hs.host.solves
  have d := hs.host.dynamics
  change ER.shift (m*s.orbit.L) (s.orbit.linPull (s.orbit.continued b)) z = _
  rw [← h.linPull_shift]
  exact h.linPull_congr (I := univ) ((d.continued _).reg.shift hs.host m fun _ _ => trivial)
    ⟨hz, trivial⟩ (d.continued _).reg uniqueDiffWithinAt_univ (d.continued_echo b m)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube
