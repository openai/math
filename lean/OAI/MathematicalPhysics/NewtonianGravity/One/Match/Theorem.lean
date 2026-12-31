module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.MatchSpec
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Test.Pair
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge.SelectGauge
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.One.Match.Center
import OAI.MathematicalPhysics.NewtonianGravity.IndexNC
import OAI.MathematicalPhysics.NewtonianGravity.NCBasic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Power

/-!
# Matching theorem

We produce paired tests from layout and installations. Also we
complete the proof that tests meeting our spec suffice: finish by
NC evaluation of the local maps.
-/

noncomputable section

/-!
## Selecting experiments for matching

Paper I §§R, ZB, M. We prepare the infinite-matching argument (`book_spec`) by
selecting suitable individual paired tests. The *tail* of each table is chosen
first, with one period of tests per palette entry, exact comparison speeds,
and the reflected second copy giving zero total twist in a block. Start this tail
far enough out that its local cost bound can be paid for by the exponential
decay in the discrepancy with actual collinear speeds. For the now-determined
finite prefix, with schedules frozen on their default symbols, we can match the
collinear speeds exactly and make the twists as small as needed.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open Three (Dim)
open Two.Final (Access)
open Two.Final.Match NC Predict Filter Set
open OAI.MathematicalPhysics.NewtonianGravity.One.Match.Gauge (Flags)
open scoped Topology FastNormed FastBox FastCoord FastMatch

namespace Selection

variable {D : Dim} {r : ℕ}

/-! ### Individual tests -/

/-- Enough access hypotheses for pair solves at any speed requests,
with planar targets in `[a, 3*a]`. -/
structure Ready (R : Rig D r) (a : ℝ) : Prop where
  pos : 0 < a
  rich (j) : ∃ ε > 3*a, Rich (R.station j).plant (Icc R.col.B⁻¹ R.col.B) ε
  wall (j) : R.wall j ≠ .C
  port (j) (x : Access D.d) : x.Valid (R.station j).plant →
    Test.PortOK R.k (R.station j).toTerminalSite x

/-- Entry before charging the costs. -/
structure Ticket (R : Rig D r) (d : Side) (j : Slot → Option D.Ext)
    (v : Slot → ℝ) (q η : ℝ) (f : Flags) (u : Tune D) : Prop where
  site (s) : u.site s = (R.station (j s)).toTerminalSite
  flip (s) : u.flip s = f s
  certified (s) : Certified (R.wall (j s)) R.rule (s.side d) (u.site s) (u.acc s)
  axes (s) : (u.acc s).Axis (u.site s).plant (u.axes s)
  solution : u.toTest.Solution R.k R.t.l u.proc
  shape (s : Slot) : dist (s.get u.toTest.ideal.2).2 (aim _ (0, q)) ≤ η
  twist : |u.twist| ≤ η
  speeds (s : Slot) : s.get u.speeds = v s

variable {R : Rig D r} {a : ℝ}

/-- Use the pairing theorem and local solver; all flags together for the
cancellation. -/
theorem Ready.pair (h : Ready R a) (d : Side) (j : Slot → Option D.Ext)
    (v : Slot → ℝ) (hv : ∀ s, v s ∈ Icc R.col.B⁻¹ R.col.B)
    (q : ℝ) (hq : q ∈ Icc a (3*a)) {η : ℝ} (hη : 0 < η) :
    ∃ u : Flags → Tune D, (∀ f, Ticket R d j v q η f (u f)) ∧
      ∀ f, (u (fun s => !(f s))).twist = -(u f).twist := by
  obtain ⟨_, hn, rn⟩ := h.rich (j .near)
  obtain ⟨_, hf, rf⟩ := h.rich (j .far)
  have qp := lt_of_lt_of_le h.pos hq.1
  have zq : ‖((0:ℝ), q)‖ ≤ 3*a := by simpa [Prod.norm_def, abs_of_pos qp, h.pos.le] using hq.2
  let recv (s : Slot) := !(s.side d == .future)
  obtain ⟨x, y, t, -, -, pair⟩ := rn.paired rf (h.wall _) (h.wall _)
    (hv .near) (hv .far) (zq.trans_lt hn) (zq.trans_lt hf) qp.ne' hη
    (recv .near) (recv .far) R.rule R.rule
  have tests (f : Flags) : ∃ u, Ticket R d j v q η f u ∧ u.twist = t (f .near) (f .far) := by
    have hp := (pair (f .near) (f .far)).1
    let T : Test D := {
      site s := (R.station (j s)).toTerminalSite
      acc s := s.get (x (f .near) (f .far), y (f .near) (f .far))
      flip := f
      speeds := both v
      twist := t (f .near) (f .far)
    }
    have endpt (s) :
        HyperEnd (T.site s).plant (R.wall (j s)) (recv s) R.rule (0,q) η (T.acc s) := by
      cases s
      · exact hp.left
      · exact hp.right
    choose k hk using fun s => (endpt s).axis
    have cert (s) : Certified (R.wall (j s)) R.rule (s.side d) (T.site s) (T.acc s) := by
      refine ⟨(endpt s).valid, (endpt s).split, (endpt s).far, ?_⟩
      simp only [Access.out, (endpt s).recv, recv, Bool.not_not]
    have ready : T.Ready R.k :=
      ⟨fun s => h.port (j s) _ (endpt s).valid, hp.eqn, hp.full⟩
    obtain ⟨P, hP⟩ := ready.solver R.t.l
    refine ⟨⟨T, P, k⟩, ⟨fun _ => rfl, fun _ => rfl, cert, hk,
      hP, ?_, hp.twist.le, fun s => s.get_both v⟩, rfl⟩
    rintro (_|_)
    · exact hp.left.close.le
    · exact hp.right.close.le
  choose u ticket twist using tests
  refine ⟨u, ticket, fun f => ?_⟩
  rw [twist, twist]
  exact (pair _ _).2.2.2

/-! ### Tail -/

def flags (t : Theme r) (e : Edge) : Flags := fun s => flips t (s.enc e)

def sites (R : Rig D r) (e : Edge) (s : Slot) := R.col.site (s.enc e)

theorem flags_mod (t : Theme r) (e : Edge) :
    flags t ⟨e.side, e.i % t.K⟩ = flags t e := by
  funext s; cases s <;> simp [flags, flips, Nat.mod_add_mod]

theorem flags_flip (t : Theme r) (d : Side) {i : ℕ} (hi : i < t.P) :
    flags t ⟨d, t.P + i⟩ = (fun s => !(flags t ⟨d, i⟩ s)) := by
  have flip j (h : j ≤ t.P) :
      decide (t.P ≤ (t.P+j) % t.K) = !(decide (t.P ≤ j % t.K)) := by
    rw [Nat.mod_eq_of_lt (by unfold Theme.K; omega : j < t.K)]
    rcases lt_or_eq_of_le h with lt|rfl
    · simp [Nat.mod_eq_of_lt (by unfold Theme.K; omega : t.P+j < t.K), not_le.mpr lt]
    · simp [Theme.K, two_mul, (by omega : 0 < t.P).ne']
  funext s
  cases s <;> simp only [flags, flips, Slot.near_enc, Slot.far_enc, Edge.natAbs_near,
    Edge.natAbs_far, add_assoc] <;> exact flip _ (by omega)

theorem sites_mod (hc : R.col.Valid R.t) (e : Edge) :
    sites R ⟨e.side, e.i % R.t.P⟩ = sites R e := by
  funext s
  cases s
  · simpa [sites, Edge.near] using (hc.site e.side e.i).symm
  · simp only [sites, Slot.far_enc, Edge.far]
    rw [hc.site, Nat.mod_add_mod, ← hc.site]

variable {ρ σ : ℝ} {I : Ideal D.p}

/-- The comparison tests with exact cancellation. Valid for any song after
some flight index. -/
theorem tail (hp : 0 < R.t.P) (hc : R.col.Valid R.t) (hr : R.col.rate < ρ)
    (ha : Ready R a) (hi : I.Valid R.t R.col R.spin a) (hσ : 0 < σ) :
    ∃ (N : ℕ) (C : ℝ) (tests : Side → ℕ → Fin (r+1) → Tune D),
      (∀ d b, ∑ i ∈ Finset.range R.t.K, (tests d i b).twist = 0) ∧
      (∀ w : Song r, w.toTheme = R.t → ∀ e : Edge, N ≤ e.i → ∀ M ≥ C,
        (tests e.side (e.i % R.t.K) (w.entry e)).Valid R ρ (I.q e) σ M w e) := by
  let speed d i b s := R.col.speed d b i (Slot.side s d)
  have pair (d) (i : Fin R.t.P) (b) := ha.pair d (sites R ⟨d, i⟩) (speed d i b)
    (fun s => hc.speed _ _ _ _ i.isLt)
    (2*a) (by constructor <;> est [ha.pos]) (pow_pos hσ 4)
  choose u ticket swap using pair
  let phase (i : ℕ) : Fin R.t.P := ⟨i % R.t.P, Nat.mod_lt _ hp⟩
  let tests d i b := u d (phase i) b (flags R.t ⟨d, i⟩)
  have sum d b : ∑ i ∈ Finset.range R.t.K, (tests d i b).twist = 0 := by
    rw [Theme.K, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i gi => ?_
    dsimp only [tests]
    rw [show phase (R.t.P + i) = phase i by simp [phase],
      flags_flip _ _ (Finset.mem_range.mp gi), swap, add_neg_cancel]
  -- Finitely many costs. The local solver's amplification of the collinear
  -- speed error can be absorbed uniformly after sufficiently many flights.
  obtain ⟨C, bound⟩ := Finite.exists_le
    (fun db : Side × Fin R.t.P × Fin (r+1) × Flags =>
      (u db.1 db.2.1 db.2.2.1 db.2.2.2).proc.cost)
  obtain ⟨B, cmp⟩ := hc.cmp
  have rp := hc.rate.1.trans hr
  have limit := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_pos hc.rate.1 rp).le ((div_lt_one rp).mpr hr)).const_mul (C * B)
  rw [mul_zero] at limit
  obtain ⟨N, small⟩ := eventually_atTop.1 (limit.eventually (ge_mem_nhds (pow_pos hσ 4)))
  refine ⟨N+1, C, tests, sum, fun w hw e n M hM => ?_⟩
  have ph : phase (e.i % R.t.K) = phase e.i :=
    Fin.ext (Nat.mod_mod_of_dvd _ (dvd_mul_left _ _))
  unfold tests
  rw [flags_mod, ph, hi.tail e (by omega)]
  let test := u e.side (phase e.i) (w.entry e) (flags R.t e)
  have cap : test.proc.cost ≤ C :=
    bound (e.side, phase e.i, w.entry e, flags R.t e)
  have pass : Ticket R e.side (sites R e)
      (fun s => R.col.comparison R.t w.tape e (s.side e.side))
      (2*a) (σ^4) (flags R.t e) test := by
    have speedEq (s) : R.col.comparison R.t w.tape e (s.side e.side) =
        speed e.side (phase e.i) (w.entry e) s := by
      simp [Col.comparison, Song.entry, hw, speed, phase]
    rw [← sites_mod hc, funext speedEq]
    exact ticket e.side (phase e.i) (w.entry e) (flags R.t e)
  change test.Valid ..
  refine ⟨pass.site, pass.flip, pass.certified, pass.axes, pass.solution, cap.trans hM,
    pass.shape, pass.twist, fun s => ?_⟩
  rw [pass.speeds]
  specialize small e.i (by omega)
  rw [div_pow] at small
  est [cap, pass.solution.cost, cmp w.tape e (s.side e.side), small, pow_pos rp e.i]

/-! ### Prefix and assembling the page -/

theorem page (hp : 0 < R.t.P) (hc : R.col.Valid R.t) (hr : R.col.rate < ρ) (hr' : ρ < 1)
    (ha : Ready R a) (hi : I.Valid R.t R.col R.spin a)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hnc : NCConst σ) (k : ℕ) :
    ∃ p : Page D r, p.Valid R I ρ ∧ p.σ = σ ∧ k ≤ p.J := by
  obtain ⟨N, C, tail, zero, good⟩ := tail hp hc hr ha hi hσ
  let J := max k N
  have K : 0 < R.t.K := by unfold Theme.K; omega
  have K' : (1:ℝ) ≤ R.t.K := by exact_mod_cast K
  have Nle : N ≤ J * R.t.K :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_right _ K)
  -- Exact collinear matches on the prefix with fine tolerance.
  have rp := hc.rate.1.trans hr
  let η := σ ^ 4 * ρ ^ (J * R.t.K) / R.t.K
  have ηp : 0 < η := by unfold η; positivity
  have ηs : η ≤ σ ^ 4 := by
    unfold η
    est [hσ, K', pow_le_one₀ rp.le hr'.le (n := J*R.t.K)]
  let v e s := (R.col.wish (plain R.t) e (Slot.side s e.side)).speed
  have pre e : ∃ u, Ticket R e.side (sites R e) (v e) (I.q e) η (flags R.t e) u := by
    obtain ⟨u, p, -⟩ := ha.pair e.side (sites R e) (v e)
      (fun s => (hc.box _ _ _).speed) (I.q e) (hi.band e) ηp
    exact ⟨_, p _⟩
  choose pre pass using pre
  -- The cost cap for the page covers this finite prefix as well as the tail.
  -- Choose dummy placements at corresponding high accuracy.
  obtain ⟨B, cap⟩ := Finite.exists_le
    (fun i : Side × Fin (J * R.t.K) => (pre ⟨i.1, i.2⟩).proc.cost)
  let M := max 1 (max B C)
  have m : 1 ≤ M := le_max_left ..
  have fallback j : ∃ z, ‖z - (R.station j).band‖ ≤ σ ^ 4 / M ∧ NCConst z := by
    simp only [← dist_eq_norm]
    exact mem_closure_iff_nhds.mp (dense_ncConst _ (R.station j).band) _
      (Metric.closedBall_mem_nhds _ (div_pos (pow_pos hσ 4) (zero_lt_one.trans_le m)))
  choose dummy close nc using fallback
  let p : Page D r := {
    J, σ, M, dummy
    table := fun (d,i,b,n) =>
      if n < J * R.t.K then pre ⟨d,n⟩ else tail d i b
  }
  refine ⟨p, ⟨hσ, hσ', hnc, m, close, nc, ?_⟩, rfl, le_max_left ..⟩
  refine (eventually_songs ..).mpr (.of_forall fun _ w h => ?_)
  have hw : w.toTheme = R.t := h.1
  have pf : w.tape.Prefix R.t.pal J := by rw [← hw]; exact h.2.1
  have early (e : Edge) (l : e.i < J * R.t.K) : p.test w e = pre e := by
    simp [Page.test, p, Song.key, hw, min_eq_left l.le, l]
  have late (e : Edge) (l : J * R.t.K ≤ e.i) :
      p.test w e = tail e.side (e.i % R.t.K) (w.entry e) := by
    simp [Page.test, p, Song.key, hw, min_eq_right l]
  constructor
  · intro e
    change (p.test w e).Valid R ρ (I.q e) σ M w e
    rcases lt_or_ge e.i (J * R.t.K) with l|l
    · rw [early _ l]
      specialize pass e
      have c : (pre e).proc.cost ≤ M :=
        (cap (e.side, ⟨e.i, l⟩)).trans (le_max_of_le_right (le_max_left ..))
      refine ⟨pass.site, pass.flip, pass.certified, pass.axes, pass.solution, c,
        fun s => (pass.shape s).trans ηs, pass.twist.trans ηs, fun s => ?_⟩
      rw [hc.wish w.tape J pf e _ l, pass.speeds]
      unfold v
      rw [sub_self, abs_zero, mul_zero]
      positivity
    · rw [late _ l]
      exact good w hw e (Nle.trans l) _ (le_max_of_le_right (le_max_right ..))
  · intro d j
    let edge i : Edge := ⟨d, j * R.t.K + i⟩
    change |∑ i ∈ Finset.range R.t.K, (p.test w (edge i)).twist| ≤ σ ^ 4 * ρ ^ (j * R.t.K)
    rcases lt_or_ge j J with lt|ge
    · have l : j * R.t.K + R.t.K ≤ J * R.t.K := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
      refine (Finset.abs_sum_le_sum_abs ..).trans
        ((Finset.sum_le_sum (g := fun _ => η) fun i h => ?_).trans ?_)
      · rw [early _ (by have := Finset.mem_range.mp h; dsimp [edge]; omega)]
        exact (pass _).twist
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        unfold η
        est [pow_le_pow_of_le_one rp.le hr'.le (Nat.mul_le_mul_right R.t.K lt.le), K', hσ]
    · have sum : ∑ i ∈ Finset.range R.t.K, (p.test w (edge i)).twist = 0 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) (zero d (w.tape d j))
        intro i hi
        rw [late _ ((Nat.mul_le_mul_right _ ge).trans (Nat.le_add_right ..))]
        have l := Finset.mem_range.mp hi
        simp [edge, Song.entry, hw, add_comm (_ * _), Nat.mod_eq_of_lt l,
          Nat.add_mul_div_right _ _ K, Nat.div_eq_of_lt l]
      rw [sum, abs_zero]
      positivity

/-! ### Book and conclusion -/

def mesh (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity
lemma mesh_le (n : ℕ) : mesh n ≤ 1 := by unfold mesh; est
lemma mesh_zero : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma mesh_nc (n : ℕ) : NCConst (mesh n) := by
  rw [show mesh n = ((1 / (n+1) : ℚ) : ℝ) by simp [mesh]]
  nc

lemma rate {t : Theme r} (h : ∀ b, 1 < t.g b) {c d : ℝ} (hc : c < 1) (hd : d < 1) :
    ∃ ρ, Decay t ρ ∧ NCConst ρ ∧ c < ρ ∧ c ≤ ρ ^ 4 ∧ d ≤ ρ ^ 4 := by
  obtain ⟨ρ, hr⟩ := Decay.exists h
  have l := mesh_zero.const_sub 1
  rw [sub_zero] at l
  have m := l.pow 4
  rw [one_pow] at m
  obtain ⟨n, b, p, q, r⟩ := ((l.eventually (lt_mem_nhds hr.rate.2)).and
    ((l.eventually (lt_mem_nhds hc)).and
      ((m.eventually (lt_mem_nhds hc)).and (m.eventually (lt_mem_nhds hd))))).exists
  refine ⟨1 - mesh n, ⟨⟨hr.rate.1.trans b, sub_lt_self _ (mesh_pos n)⟩, hr.pos,
    fun i => (hr.bound i).trans b.le⟩, ?_, p, q.le, r.le⟩
  have := mesh_nc n
  nc

lemma parameters (idx : D.Idx) {m : Mass D.Body} (hm : m.Pos) {s : ℝ}
    (hs : NCConst s) :
    NCAt (fun m' => (s, (Three.Dim.Weights.ofMass idx m').1)) m := by
  have p : 0 < idx.M m := Finset.sum_pos (fun i _ => hm (idx.body i)) Finset.univ_nonempty
  have M : NCAt idx.M m := by
    change NCAt (fun z : Mass D.Body => ∑ i, z (idx.body i)) m
    nc
  dsimp only [Three.Dim.Weights.ofMass]
  nc
  exact p.ne'

end Selection
open Selection

/-- Produce the experiment book from layout and installations. -/
theorem selection (P : Problem) (k : Three.Knobs) (far : ℝ → ℝ) (profile : P.ProfilesAt k)
    (hint : P.HintsAt k) (inst : P.InstalledAt k) :
    ∃ b : Book P.D P.r, b.Valid ∧ b.toRig = P.matchRig k far := by
  let R := P.matchRig k far
  have col : R.col.Valid R.t := profile.col
  have step : 0 < R.t.l := P.l_pos k
  have period : 0 < R.t.P := P.period_pos
  choose eps rich using fun j => (inst.spec j).rich
  have spin j : 0 < R.spin j := (rich j).source.rootOK.params.1
  have spinNC j : NCConst (R.spin j) := by
    obtain ⟨s, h⟩ := (inst.spec j).spin
    rw [show R.spin j = s from h]
    nc
  -- A single small amplitude range across this installation.
  obtain ⟨i, _, mi⟩ := Finset.exists_min_image Finset.univ eps Finset.univ_nonempty
  obtain ⟨a, ap, tiny, small⟩ : ∃ a : ℝ, 0 < a ∧ 3*a < 1/1000 ∧ 3*a < eps i := by
    refine ⟨min (1/10000) (eps i / 4), ?_⟩
    refine ⟨?_, ?_, ?_⟩ <;> est [(rich i).pos]
  have ready : Ready R a := by
    refine ⟨ap, fun j => ⟨_, small.trans_le (mi j (Finset.mem_univ j)), rich j⟩, ?_, ?_⟩
    · intro j
      change Train.split j ≠ _
      cases j <;> simp [Train.split]
    · intro j x hx
      have site := (inst.spec j).terminal.site
      exact ⟨site.access x hx, site.depth⟩
  have Rgt : 1 < R.t.R := one_lt_pow₀ (by norm_num) step.ne'
  have gain b : 1 < R.t.g b := Real.one_lt_rpow Rgt (P.good b).1
  have lag : Test.lag R.k R.t.l < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg Rgt (neg_neg_of_pos (k.lo_pos _))
  obtain ⟨ρ, decay, nr, lc, rate, fee⟩ := rate gain col.rate.2 lag
  obtain ⟨I, ideal⟩ := Ideal.exists_valid col decay R.spin ap
  obtain ⟨g, gauge⟩ := Gauge.construction P.D.hd
  choose pages valid size lower using fun n =>
    page period col lc decay.rate.2 ready ideal (mesh_pos n) (mesh_le n) (mesh_nc n) n
  have fine : Tendsto (fun n => (pages n).σ) atTop (𝓝 0) := by
    rw [funext size]
    exact mesh_zero
  have long : Tendsto (fun n => (pages n).J) atTop atTop :=
    tendsto_atTop_mono lower tendsto_id
  let param j m := (R.spin j, (Three.Dim.Weights.ofMass (P.setup j).idx m).1)
  let B : Book P.D P.r := ⟨R, a, I, ρ, param, g, pages⟩
  refine ⟨B, ?_, rfl⟩
  refine ⟨step, period, spin, spinNC, fun j => (inst.spec j).terminal.placement,
    col, profile.profile ideal.frame, ⟨ap, tiny⟩, ideal, ?_, ?_, decay,
    rate, fee, nr, gauge, valid, fine, long, ?_, ?_⟩
  · exact fun j => Prod.ext rfl (inst.spec j).terminal.site.mass.symm
  · exact fun j => parameters _ P.m_pos (spinNC j)
  · obtain ⟨H, h⟩ := Finite.exists_le (fun u : Bool × P.D.Order => code u)
    exact ⟨H, fun f w j => h (f, P.hint k I.y f w j)⟩
  · intro _ C w j b f hw hj hf hb
    refine (hf.pair (hint ideal.frame hw hj hf ?_)).encode
    exact hb.mono fun x n => (Nat.div_le_self _ _).trans ((edgeAt_i_le _ .future).trans n)

end OAI.MathematicalPhysics.NewtonianGravity.One.Match

/-!
## Parallel local evaluations and matching theorem

To finish, on a successful page we have NC algorithms for

* the discrete commands (axes etc.);
* reading the exact tips of a flight and evaluating increments, etc.;
* discrepancy readout.

The latter two allow nearby masses as inputs, so are usable in the
predictor. Sufficient prefix of the schedule is required.

Then we conclude `matching` (Paper I §§R,ZB,M).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Match

open NC Predict Filter
open Three (Dim)
open scoped RealInnerProductSpace FastNormed FastBox FastBoxCLM FastCoord FastMatch

variable {D : Dim} {r : ℕ} {B : Study D r}
  {α β : Type} {C : Ctx α} {k : ℕ}

/-- Known by finite label. -/
def Label (C : Ctx α) (x : α → β) :=
  ∃ (ι : Type) (_ : Finite ι) (_ : Encode ι) (i : α → ι) (f : ι → β),
    Runs .nc C i ∧ (∀ᶠ a in C.l, f (i a) = x a)

namespace Label
variable {x : α → β}

lemma mk [Finite β] [Encode β] (h : Runs .nc C x) : Label C x :=
  ⟨β, inferInstance, inferInstance, x, id, h, Eventually.of_forall fun _ => rfl⟩

lemma of_set [Encode β] [Nonempty β] (h : Runs .nc C x) {s : Set β}
    (hs : s.Finite) (he : ∀ᶠ a in C.l, x a ∈ s) : Label C x := by
  classical
  let b : β := Classical.ofNonempty
  let t := insert b s
  let i (a : α) : t :=
    if h : x a ∈ s then ⟨_, Set.mem_insert_of_mem _ h⟩ else ⟨b, Set.mem_insert ..⟩
  have hi : ∀ᶠ a in C.l, (i a).val = x a := he.mono fun a ha => by simp [i, ha]
  exact ⟨t, hs.insert b, inferInstance, i, Subtype.val,
    show Runs .nc C (fun a => (i a).val) from h.congr (hi.mono fun _ => Eq.symm), hi⟩

lemma map {γ : Type} (h : Label C x) (f : β → γ) :
    Label C (fun a => f (x a)) := by
  obtain ⟨_, _, _, i, g, hi, he⟩ := h
  exact ⟨_, ‹_›, ‹_›, i, f ∘ g, hi, he.mono fun _ => congrArg f⟩

lemma runs [Encode β] (h : Label C x) : Runs .nc C x := by
  obtain ⟨_, _, _, i, g, hi, he⟩ := h
  exact (hi.finite g).congr he

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [Coord X] [Coord Y]

lemma split {y : α → Y} (h : Label C x)
    (hy : ∀ {F : Ctx α} [NeBot F.l], Ext C F id → ∀ b,
      (∀ᶠ a in F.l, x a = b) → RunsR .nc F y) :
    RunsR .nc C y := by
  obtain ⟨_, _, _, i, g, hi, he⟩ := h
  apply RunsR.finite_cases hi
  intro j
  rcases (C.on {a | i a = j}).l.eq_or_neBot with h|h
  · exact .of_false (eventually_false_iff_eq_bot.mpr h)
  refine hy (Ext.on C _) (g j) ?_
  exact C.eventually_on.mpr (he.mono fun _ h he =>
    h.symm.trans (congrArg g he))

lemma safe [FiniteDimensional ℝ X] {f : α → X → Y} {σ : ℝ} {z : α → X}
    (h : Label C f) (hp : 0 < σ)
    (hz : RunsR .nc C z) (hs : ∀ᶠ a in C.l, Safe σ (f a) (z a)) :
    RunsR .nc C (fun a => f a (z a)) := by
  refine h.split fun e p hp' =>
    (Safe.runs (p := p) hp (hz.lift e) ?_).congr (hp'.mono fun a ha => congrFun ha.symm _)
  exact ((e.tendsto.eventually hs).and hp').mono fun _ h => h.2 ▸ h.1

end Label

variable {e : α → Edge} {i : α → ℕ}

/-- Known schedule data on a successful page, for NC evaluation. -/
structure Score (B : Study D r) (C : Ctx α) where
  k : ℕ
  w : α → Song r
  dep : α → ℕ
  known : Song.Known .nc C w dep
  central : Tendsto (fun a => (w a).c) C.l atTop
  ready : ∀ᶠ a in C.l, (Stage.mk (B := B) k (w a)).Ready

namespace Score

variable (q : Score B C)

abbrev page := B.page q.k
abbrev stage (a) := Stage.mk (B := B) q.k (q.w a)

lemma good : ∀ᶠ a in C.l, (q.stage a).Good :=
  q.ready.mono fun _ h => h.calm.good

lemma theme : ∀ᶠ a in C.l, (q.w a).toTheme = B.t :=
  q.good.mono fun _ h => h.theme

def lift {F : Ctx β} {p : β → α} (e : Ext C F p) : Score B F where
  k := q.k
  w := q.w ∘ p
  dep := q.dep ∘ p
  known := q.known.lift e
  central := q.central.comp e.tendsto
  ready := e.tendsto.eventually q.ready

lemma pageValid : q.page.Valid B.toRig B.I B.ρ := B.valid.page q.k

lemma sig : RunsR .nc C (fun a => (q.stage a).σ) :=
  q.pageValid.nc.runsR

lemma poly {i : α → ℕ} (hi : ∀ᶠ a in C.l, i a ≤ q.dep a) : C.Poly i :=
  q.known.poly_depth.mono hi

lemma pow (hi : Runs .nc C i) (hp : C.Poly i) :
    SafeScale .nc C (fun a => B.ρ ^ i a) := by
  have hr : RunsR .nc C (fun _ => B.ρ) := B.valid.rateNC.runsR
  refine ⟨hr.pow_nat hi hp, ?_⟩
  have h : RunsR .nc C (fun a => (B.ρ ^ i a)⁻¹) := by
    simp only [← inv_pow]
    exact hr.inv_const.pow_nat hi hp
  simpa only [inv_inv] using h.upper.guarded_inv (.of_forall fun _ =>
    inv_pos.mpr (pow_pos B.rate _))

lemma eps (hi : Runs .nc C i) (hp : C.Poly i) :
    SafeScale .nc C (fun a => (q.stage a).eps (i a)) :=
  pow (B := B) (by nc [q.known.runs_c]) (q.known.poly_c.add hp)

/-! ### Discrete commands -/

lemma key (he : Runs .nc C e) (hb : ∀ᶠ a in C.l, (e a).i ≤ q.dep a) :
    Label C (fun a => (q.w a).key q.page.J (e a)) :=
  .of_set (q.known.key q.theme (.const _) he
    (hb.mono fun _ h => (Nat.div_le_self ..).trans h))
    (B.keys_finite _) (q.theme.mono fun _ h => B.key_mem _ h _)

variable {j : α → ℤ}

lemma site (hj : Runs .nc C j) : Runs .nc C (fun a => B.col.site (j a)) := by
  let s (a) := if 0 ≤ j a then Side.future else Side.past
  have hs (a) : (s a).enc (j a).natAbs = j a := by
    unfold s
    split <;> simp only [Side.enc_future, Side.enc_past] <;> omega
  have h : Label C (fun a => (s a, (j a).natAbs % B.t.P)) :=
    .of_set (by unfold s; nc) (Set.finite_univ.prod (Set.finite_Iio B.t.P))
      (.of_forall fun _ => ⟨trivial, Nat.mod_lt _ B.valid.period⟩)
  exact (h.map (fun p => B.col.site (p.1.enc p.2))).runs.congr
    (.of_forall fun a => (B.valid.col.site _ _).symm.trans (congrArg _ (hs a)))

lemma command (hj : Runs .nc C j) (hb : ∀ᶠ a in C.l, (j a).natAbs ≤ q.dep a) :
    Runs .nc C (fun a => (q.stage a).model.command (q.w a) (j a)) := by
  have ha (s : Side) := ((q.key (hj.edgeAt (.const s))
    (hb.mono fun _ h => (edgeAt_i_le _ s).trans h)).map
      (fun k => (B.atlas q.k).axes k s)).runs
  have hf : Runs .nc C (fun a => flips B.t (j a)) := by unfold flips; nc
  exact (site (B := B) hj).pair ((ha _).pair ((ha _).pair (B.valid.hint q.known hj hf hb)))

lemma slotSite (he : Runs .nc C e) (s : Slot) :
    Runs .nc C (fun a => B.site (e a) s) :=
  site (B := B) (he.edge_enc (he.edge_side.finite s.side))

/-! ### Diagonal parts for Picard -/

lemma scale {s : α → Side} (hs : Runs .nc C s) (hi : Runs .nc C i)
    (hb : ∀ᶠ a in C.l, i a ≤ q.dep a) :
    SafeScale .nc C (fun a => (q.stage a).scale (s a) (i a)) := by
  constructor
  · simp only [Stage.scale, weight, Finset.prod_inv_distrib, mul_inv, inv_inv]
    refine .mul (.prod_range hi (q.poly hb) ?_) ((pow (B := B) hi (q.poly hb)).pow 2).inv.runs
    intro _ _ _ e j hj hj'
    exact ((q.lift e).known.out (q.lift e).theme
      ((hs.lift e).mkEdge hj)
      ((hj'.and (e.tendsto.eventually hb)).mono fun _ h =>
        (Nat.div_le_self ..).trans (h.1.le.trans h.2))).snd
  · exact (Guarded.const one_pos).mono (q.good.mono fun a h => by
      simpa only [Stage.scale, weight_zero, pow_zero, one_pow, mul_one, inv_one] using
        h.monotone (s a) (Nat.zero_le (i a)))

/-! ### Pair solve -/

lemma div {x y : α → ℝ} (hx : RunsR .nc C x) (hy : SafeScale .nc C y) :
    RunsR .nc C (fun a => x a / y a) :=
  hx.div hy.runs (hy.guard.mono (.of_forall fun _ => le_abs_self _))

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]

lemma runsBoth {x : α → Slot → X} (hx : ∀ s, RunsR .nc C (fun a => x a s)) :
    RunsR .nc C (fun a => both (x a)) :=
  (hx _).pair (hx _)

lemma get (s : Slot) {x : α → Both X} (hx : RunsR .nc C x) :
    RunsR .nc C (fun a => s.get (x a)) := by
  cases s; exact hx.fst; exact hx.snd

end

/-- Bare input available, fitting the estimates, with layout access. -/
structure Armed (e : α → Edge) (x : α → Bare D) : Prop where
  edge : Runs .nc C e
  reach : ∀ᶠ a in C.l, (e a).i + 1 ≤ q.dep a
  bare : RunsR .nc C x
  fits : ∀ᶠ a in C.l, (q.stage a).Fits (e a) (x a)

namespace Armed

variable {q} {x : α → Bare D} (h : q.Armed e x)
include h

lemma laws : ∀ᶠ a in C.l, (q.stage a).Laws (e a) (x a) :=
  (h.fits.and q.ready).mono fun _ h => h.2.calm.laws _ _ h.1

lemma bound : ∀ᶠ a in C.l, (e a).i ≤ q.dep a :=
  h.reach.mono fun _ h => le_of_lt h

lemma test : Label C (fun a => (q.stage a).test (e a)) :=
  (q.key h.edge h.bound).map q.page.table

lemma layout :
    RunsR .nc C (fun a => (q.stage a).scene.h) ∧
    RunsR .nc C (fun a => (q.stage a).U (e a) (x a)) ∧
    (∀ s, RunsR .nc C (fun a => (q.stage a).wish (e a) (x a) s)) ∧
    (∀ s, RunsR .nc C (fun a => (q.stage a).ray (e a) (x a) s)) := by
  obtain ⟨a,b,c,d⟩ := B.layoutNC q.theme q.central
    ((h.fits.and q.good).mono fun _ h => h.1.box h.2)
    (q.known.mono (by nc [h.edge]) h.reach)
    h.bare.fst h.edge
  exact ⟨a, b, fun s => c.apply' (h.edge.edge_side.finite s.side),
    fun s => d.apply' (h.edge.edge_side.finite s.side)⟩

lemma wish (s) : RunsR .nc C (fun a => (q.stage a).wish (e a) (x a) s) := h.layout.2.2.1 s

lemma circ (s) : SafeScale .nc C (fun a => ((q.stage a).wish (e a) (x a) s).circ) :=
  ⟨(h.wish s).snd.snd, (Guarded.const q.pageValid.pos).mono
    (h.laws.mono fun _ h => h.circ _)⟩

lemma U : RunsR .nc C (fun a => (q.stage a).U (e a) (x a)) := h.layout.2.1

lemma tilt (s) : RunsR .nc C (fun a => (q.stage a).tilt (e a) (x a) s) :=
  (h.U.clm_apply (h.layout.2.2.2 s)).sub (.axis _)

lemma site (s) : Runs .nc C (fun a => B.site (e a) s) := slotSite (B := B) h.edge s

lemma A (s) : SafeScale .nc C (fun a => (q.stage a).A (e a) (x a) s) :=
  ⟨(RunsR.switch (x := fun _ => B.spin) (fun i => (B.valid.spinNC i).runsR)
    (h.site s)).mul (h.wish s).snd.fst, (Guarded.const q.pageValid.pos).mono
      (h.laws.mono fun _ h => h.A _)⟩

lemma ratio (s) : RunsR .nc C (fun a => (q.stage a).ratio (e a) (x a) s) :=
  ((h.A s).div (h.circ s)).runs

lemma thin : RunsR .nc C (fun a => (q.stage a).thin (e a) (x a)) :=
  (runsBoth h.tilt).pair
    (((q.eps (by nc [h.edge]) (q.poly h.reach)).runs.pow 2).mul
      (div h.bare.snd.snd.snd (h.A _)))

lemma bulk : RunsR .nc C (fun a => (q.stage a).bulk (e a) (x a)) :=
  (runsBoth h.ratio).pair (h.bare.snd.snd.fst.pair h.U)

lemma need : RunsR .nc C (fun a => (q.stage a).need (e a) (x a)) :=
  Safe.runs q.pageValid.pos (h.thin.pair h.bulk) (h.laws.mono fun _ h => h.need)

lemma param (s) : RunsR .nc C (fun a => B.param (B.site (e a) s) (x a).m) :=
  ((Label.mk (h.site s)).map B.param).safe q.pageValid.pos h.bare.fst.fst
    (h.laws.mono fun _ h => h.param s)

lemma ask : RunsR .nc C (fun a => (q.stage a).ask (e a) (x a)) := by
  unfold Stage.ask
  refine .pair (.pair (.pair (runsBoth fun s => (h.wish s).fst) h.need)
    (runsBoth h.param)) (runsBoth fun s => ?_)
  exact (get s h.bare.snd.fst).apply' (h.test.map (fun t => (t.acc s).out)).runs

lemma answer : RunsR .nc C (fun a => (q.stage a).answer (e a) (x a)) := by
  let n := fun a => (q.w a).n (e a).near
  have hn : Runs .nc C n := q.known.n q.theme h.edge.near
  have hp : C.Poly n :=
    ((IsPoly.const B.t.l).mul (q.known.poly_c.add (q.poly h.bound))).mono
      (q.theme.mono fun a ha => by simp [n, Song.n, Song.h, ha])
  have ht : Tendsto n C.l atTop := tendsto_atTop_mono' _ (q.theme.mono fun a ha => by
      simp only [n, Song.n, Song.h, ha]
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ B.valid.step))
    q.central
  refine h.test.split ?_
  intro F hF e' t he'
  have hs : t.toTest.Solution B.k B.t.l t.proc := by
    obtain ⟨a, ha, hh⟩ := (he'.and (e'.tendsto.eventually q.good)).exists
    rw [← ha]
    exact (hh.fits.test _).solution
  refine (hs.runs (hn.lift e') (e'.poly hp) (ht.comp e'.tendsto)
    (h.ask.lift e') ?_).congr ?_
  · exact (he'.and (e'.tendsto.eventually h.laws)).mono fun a ha => by
      rw [← ha.1]
      exact ha.2.patch
  · exact he'.mono fun a ha => by rw [← ha]; rfl

lemma detail : RunsR .nc C (fun a => (q.stage a).detail (e a) (x a)) :=
  (runsBoth (fun s => (get s h.answer.fst.snd).snd)).pair h.answer.fst.fst.snd

lemma decor : RunsR .nc C (fun a => (q.stage a).decor (e a) (x a)) :=
  (h.test.map (fun t => B.gauge.decor t.flip)).safe q.pageValid.pos
    (h.thin.pair (h.bulk.pair h.detail))
    (h.laws.mono fun _ h => h.decor)

lemma ψ : RunsR .nc C (fun a => (q.stage a).ψ (e a) (x a)) := h.decor.fst.fst

lemma tip (s) : RunsR .nc C (fun a => (q.stage a).tip (e a) (x a) s) :=
  let y := get s h.decor.snd
  let b := h.answer
  ((get s b.fst.fst.fst).pair (get s b.fst.snd)).pair
    (y.fst.pair (y.snd.pair (y.snd.sub (get s b.snd))))

lemma H (s) : RunsR .nc C (fun a => (q.stage a).H (e a) (x a) s) :=
  h.decor.fst.snd.sub ((h.ratio s).smul
    (B.valid.gauge.proj.runsR.clm_apply (get s h.decor.snd).fst))

lemma zerr : RunsR .nc C (fun a => (q.stage a).zerr (e a) (x a)) :=
  let a s := (h.U.clm_apply (h.H s)).inner (h.tilt s)
  div ((h.circ _).runs.mul ((a .near).sub (a .far)))
    ((q.eps h.edge.edge_i (q.poly h.bound)).pow 2)

end Armed

/-! ### Block primitive -/

lemma dummyW (he : Runs .nc C e) :
    RunsR .nc C (fun a => (q.stage a).dummyW (e a)) :=
  runsBoth (fun s => RunsR.switch (x := fun _ => q.page.dummy)
    (fun i => (q.pageValid.dummyNC i).runsR) (slotSite (B := B) he s))

variable {m : α → Mass D.Body} {s : α → Side}

lemma drift (hm : RunsR .nc C m) (hb : ∀ᶠ a in C.l, ‖m a - B.m‖ ≤ q.page.δ)
    (he : Runs .nc C e) (hr : ∀ᶠ a in C.l, (e a).i + 1 ≤ q.dep a) :
    RunsR .nc C (fun a => (q.stage a).drift (m a) (e a)) :=
  Armed.ψ (x := fun a => (q.stage a).dummy (e a) (m a)) (q := q)
    ⟨he, hr, (hm.pair .zero).pair ((q.dummyW he).pair (.pair .zero .zero)),
      hb.mono fun _ h => Stage.dummyFits _ _ h⟩

lemma prim (hm : RunsR .nc C m) (hb : ∀ᶠ a in C.l, ‖m a - B.m‖ ≤ q.page.δ)
    (hs : Runs .nc C s) (hi : Runs .nc C i)
    (hr : ∀ᶠ a in C.l, i a ≤ q.dep a) :
    RunsR .nc C (fun a => (q.stage a).prim (m a) (s a) (i a)) := by
  unfold Stage.prim Block.primitive
  refine .neg (.sum_range (by nc) ((IsPoly.const B.t.K).mono
    (.of_forall fun _ => (Nat.mod_lt _ B.period).le)) ?_)
  intro _ _ p e j hj hj'
  refine (q.lift e).drift (hm.lift e) (e.tendsto.eventually hb)
    (by unfold Block.start; nc) ?_
  exact (hj'.and (e.tendsto.eventually hr)).mono fun a h =>
    (show Block.start B.t.K (i (p a)) + (j a + 1) ≤ _ from
      (Nat.add_le_add_left h.1 _).trans ((Block.plus ..).le.trans h.2))

lemma clip {x : α → ℝ} (hx : RunsR .nc C x) :
    RunsR .nc C (fun a => (q.stage a).clip (x a)) := by
  unfold Stage.clip
  nc [q.sig]

lemma offset {x : α → ℝ} (hs : Runs .nc C s) (hx : RunsR .nc C x) :
    RunsR .nc C (fun a => (q.stage a).offset (s a) (x a)) := by
  unfold Stage.offset
  nc [q.sig]

/-! ### Local outputs -/

lemma local_play {x : α → Local D}
    (he : Runs .nc C e) (hx : RunsR .nc C x)
    (hr : ∀ᶠ a in C.l, (e a).i + 1 ≤ q.dep a)
    (ha : ∀ᶠ a in C.l, (q.stage a).Admits (e a) (x a)) :
    RunsR .nc C (fun a => (q.stage a).inc (e a) (x a)) ∧
    RunsR .nc C (fun a => (q.stage a).read (e a) (x a)) := by
  have hm := ha.mono fun _ h => h.mass
  have pf := q.prim hx.fst.fst hm he.edge_side (by nc) hr
  have pn := q.prim hx.fst.fst hm he.edge_side he.edge_i (hr.mono fun _ h => le_of_lt h)
  have h : q.Armed e (fun a => (q.stage a).input (e a) (x a)) := by
    refine ⟨he, hr, ?_, (ha.and q.ready).mono fun _ h => h.2.calm.input h.1⟩
    have hp := hx.snd.fst
    have angle := ((q.offset he.edge_side hp.fst).add pf).add (q.clip hx.snd.snd.fst)
    exact (hx.fst.fst.pair hp.snd).pair (hx.fst.snd.pair (angle.pair (q.clip hx.snd.snd.snd)))
  exact ⟨((h.ψ.add pf).sub pn).pair h.zerr, .pi fun s =>
    RunsR.switch (x := fun a b => (q.stage a).tip _ ((q.stage a).input _ _) (slot b s))
      (fun b => h.tip _) he.edge_side⟩

lemma width : Guarded C (fun a => (q.stage a).scene.h) := by
  have h := q.known.L q.theme (.const 0) (.const _)
  refine (h.upper.guarded_inv (.of_forall fun a => (q.stage a).L_pos _)).mono ?_
  refine q.good.mono fun a ha => le_trans ?_ ha.width.1
  exact inv_anti₀ ((q.stage a).tax_pos _)
    ((le_self_pow₀ ((q.stage a).tax_one _) (by decide : (10:ℕ) ≠ 0)).trans ((q.stage a).tax_small _))

lemma center {x : α → Central D} (hx : RunsR .nc C x)
    (hr : ∀ᶠ a in C.l, 1 ≤ q.dep a)
    (ha : ∀ᶠ a in C.l, (q.stage a).AtCenter (x a)) :
    RunsR .nc C (fun a => (q.stage a).center (x a)) := by
  have h (s) : q.Armed (fun _ => ⟨s,0⟩) (fun a => (q.stage a).probe (x a) s) := by
    refine ⟨.const _, hr, ?_, ha.mono fun _ h => Stage.probeFits _ h s⟩
    have hp := hx.snd.fst
    have hy := hx.snd.snd.apply s
    exact (hx.fst.pair hp.snd).pair ((q.dummyW (.const _)).pair
      (((q.offset (.const s) hp.fst).add (q.clip hy.fst)).pair (q.clip hy.snd)))
  have w : SafeScale .nc C (fun a => (q.stage a).scene.h) :=
    ⟨(h .past).layout.1, q.width⟩
  have A (s) : SafeScale .nc C (fun a => (q.stage a).action (x a) s) := (h s).A _
  have pole (s) : RunsR .nc C (fun a => (q.stage a).pole (x a) s) := by
    have p := (h s).bare.snd.snd
    have b := ((q.eps (.const 0) (.const _)).runs.pow 2).mul (div p.snd (A s))
    exact Safe.runs q.pageValid.pos ((h s).U.pair (p.fst.pair b))
      ((ha.and q.ready).mono fun _ h => h.2.guarded.pose h.1 _)
  have roll (s) : RunsR .nc C (fun a => (q.stage a).roll (x a) s) :=
    Safe.runs q.pageValid.pos (pole s) ((ha.and q.ready).mono fun _ h =>
      h.2.guarded.roll h.1 _)
  have val (s) : RunsR .nc C (fun a => (q.stage a).axisVal (x a) s) :=
    ((A s).runs.smul (B.valid.gauge.proj.runsR.clm_apply (pole s))).inner (.axis _)
  have σ : RunsR .nc C (fun a => (q.stage a).σ⁻¹) :=
    RunsR.inv_const (t := q.page.σ) q.sig
  unfold Stage.center
  nc [w.inv.runs]

/-- All required NC access to the model. -/
lemma canPlay :
    ((B.atlas q.k).model B.toRig).CanPlay B.m q.page.δ C q.w q.dep := by
  refine ⟨q.command, ?_, ?_, q.center⟩
  · intro e j he hj h
    have hb := h.mono fun _ h => Nat.le_of_lt h.2
    exact ((q.scale he.edge_side he.edge_i
      (h.mono fun _ h => h.1.trans (Nat.le_of_lt h.2))).div (q.scale he.edge_side hj hb)).runs
  · intro e x he hx hb ha
    have hl := q.local_play he hx hb ha
    exact ⟨hl.1, .pi fun s => (hl.2.apply s).snd.snd.snd⟩

end Score

/-! ### Conclusion -/

def Study.PageOK.score (h : B.PageOK k)
    {w : α → Song r} {b : α → ℕ} (hw : Tendsto w C.l (songs B.t (B.page k).J))
    (hb : Song.Known .nc C w b) : Score B C where
  k := k
  w := w
  dep := b
  known := hb
  ready := hw.eventually h
  central := by
    apply tendsto_atTop.2
    intro i
    refine hw.eventually ((eventually_songs _ _ (fun w => i ≤ w.c)).mpr ?_)
    exact (eventually_ge_atTop i).mono fun _ hi _ e => e.2.2.symm ▸ hi

theorem Study.PageOK.solution (h : B.PageOK k) :
    (B.atlas k).Valid B.toRig := by
  refine B.valid_atlas h ?_ ?_
  · intro α C w b hw hb
    exact (h.score hw hb).canPlay
  · intro α C w e x hw hb he hx ha
    exact ((h.score hw hb).local_play he hx (.of_forall fun _ => le_rfl) ha).2

/-- Analytic matching theorem: given a book of paired tests, there
is a valid atlas. -/
theorem book_spec (b : Book D r) (hb : b.Valid) :
    ∃ A : Atlas D r, A.Valid b.toRig := by
  obtain ⟨B, rfl⟩ := hb.study
  obtain ⟨k, hk⟩ := B.pageOK
  exact ⟨_, hk.solution⟩

/-- Reference solves and pole matching atlases for prediction. -/
public theorem matching (P : Problem) (profile : P.Profiles) (hints : P.Hints)
    (installed : P.Installed) : P.Matched := by
  filter_upwards [profile, hints, installed] with k hp hh hi
  intro far
  obtain ⟨b, hb, h⟩ := selection P k far hp hh hi
  rw [Problem.atlasFor_def, ← h]
  exact select_spec (book_spec b hb)

end OAI.MathematicalPhysics.NewtonianGravity.One.Match
