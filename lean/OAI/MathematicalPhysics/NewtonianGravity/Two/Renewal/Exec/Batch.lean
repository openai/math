module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Voyage
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Counts
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec.Job
import OAI.MathematicalPhysics.NewtonianGravity.Read

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Set Metric

variable {d : ℕ} {c : Config d}

@[expose] public section

/-- Criterion to compare additive contributions (across active labels). -/
def Compared (k : ℕ) (f : c.Chamber → VF d) : Prop :=
  ∀ h, ∀ {α : Type} [Fintype α] {u v : α → Color c.n}, Matched k u v →
    ∑ j, f (h, u j) = ∑ j, f (h, v j)

/-- Readings during exposure. -/
structure Observation (s : Setup c) (e : Env c) where
  valid : e.Valid
  meter : Meter e
  field (a : c.Chamber) (Y : Samples e.machine) : VF d
  rate (a : c.Chamber) (Y : Samples e.machine) : ℝ
  calibrate (a) (Y : Samples e.machine) :
    Y.Valid s.k → e.sharing.Shared Y → e.sharing.Fixed Y → rate a Y = meter.charge Y
  packet (a) (Y : Samples e.machine) : Y.Valid s.k →
    PacketLaw s.k c.N c.M s.R s.δ s.ε s.L (field a Y) (rate a Y)
  /-- Traverse an exposed word between placements (data to chamber). -/
  segments {D : Set (PC d)} {w : Word d} {ψ φ : Aut d} {p q} :
    (∀ α ∈ w, Virtual (c.n ^ 2) α) → (w.length : ℝ) ≤ c.M →
    AtLeast c.M ψ → ψ.trans w.equiv = φ →
    (∀ x ∈ D, Exposed s.k (c.n ^ 2) c.N w ψ x) →
    e.Active p (e.plan.stream (w.flatMap s.compile)) q →
    ∃ rs : c.Chamber → List (Read e.machine),
      (∀ a, Leg s D (c.N ^ 2)⁻¹ p q (e.plan.stream (w.flatMap s.compile)).length
        (ψ.trans (e.plan.box a)) (φ.trans (e.plan.box a)) (rs a)) ∧
      (∀ Y : Samples e.machine, Y.Valid s.k → Compared s.k (fun a => tally Y (rs a))) ∧
      ∀ Y : Samples e.machine, Y.Valid s.k → e.sharing.Shared Y →
        ∀ a, Near s D 1 (tally Y (rs a)) (readField φ (field a Y) - readField ψ (field a Y))

end

namespace Exposure

/-! ## The error tuple -/

variable {s : Setup c} {e : Env c} {r : Shot c}

/-- Edge representing a shot. -/
structure Represents (b : e.machine.Edge) (r : Shot c) (a : c.Chamber) : Prop where
  active : c.active b.src
  token : e.token b.src = r.token
  version : b.toVersion = r.ver a

def edge (hr : r.Valid) {p} (hp : e.token p = r.token) (a : c.Chamber) : e.machine.Edge where
  toVersion := r.ver a
  src := p
  mem := by
    change r.ver a ∈ c.slot (e.token p)
    rw [hp]
    exact hr.mem a

open Classical in
def err (Y : Samples e.machine) (a : c.Chamber) (r : Shot c) : VF d :=
  if h : ∃ b : e.machine.Edge, Represents b r a then
    readField (r.before a) (Y h.choose (r.site a))
  else 0

/-- Error tuple in a chamber. -/
def errors (Y : Samples e.machine) (a : c.Chamber) (t : Tick d) : VF d :=
  ((e.plan.shots t).map (err Y a)).sum

theorem err_eq {b : e.machine.Edge} {a : c.Chamber} {Y : Samples e.machine}
    (hb : Represents b r a) (hs : e.sharing.Shared Y) :
    err Y a r = readField (r.before a) (Y b (r.site a)) := by
  have h : ∃ b : e.machine.Edge, Represents b r a := ⟨_, hb⟩
  have hb' := h.choose_spec
  have rel : e.sharing.rel h.choose b :=
    ⟨hb'.version.trans hb.version.symm, hb'.token.trans hb.token.symm,
      .inr ⟨hb'.active, hb.active⟩⟩
  rw [err, dite_eq_left h, hs rel]

theorem represents (he : e.Valid) {t} (hr : r ∈ e.plan.shots t) (a : c.Chamber) :
    ∃ b : e.machine.Edge, Represents b r a := by
  obtain ⟨p, ha, hp⟩ := he.reps _ _ hr
  exact ⟨edge (he.tick.valid t r hr) hp a, ha, hp, rfl⟩

/-! ## Constituents -/

structure Usable (r : Shot c) : Prop where
  valid : r.Valid
  spec (a : c.Chamber) : Constituent c.N c.M (r.before a) (r.site a)

theorem usable (s : Setup c) (he : e.Valid) (t : Tick d) : ∀ r ∈ e.plan.shots t, Usable r := by
  suffices H : ∀ (l : List (Shot c)) (f : c.Chamber → Aut d),
      (∀ a, Follows a (f a) l (t.equiv.trans (e.plan.box a))) →
      (∀ a, Ratio (f a) (c.ell ^ 2)) → (∀ r ∈ l, r.Valid) → ∀ r ∈ l, Usable r from
    H _ _ (he.tick.follows t) e.plan.ratio (he.tick.valid t)
  intro l
  induction l with
  | nil => exact fun _ _ _ _ _ h => (List.not_mem_nil h).elim
  | cons r l ih =>
    intro f hf ratio valid
    obtain ⟨hr, hl⟩ := List.forall_mem_cons.mp valid
    simp only [Follows] at hf
    have rr (a : c.Chamber) : Ratio (r.before a) (c.ell ^ 2) :=
      (hf a).1 ▸ ratio a
    refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    · exact ⟨hr, fun a => ⟨hr.poly a, ⟨_, rr a, c.box_lower⟩,
        s.roomy.quad _ ((hr.poly a).sub (.const _)) (hr.small a)⟩⟩
    · exact ih _ (fun a => (hf a).2) (fun a => (rr a).trans_one (Word.isChart _)) hl

theorem source (s : Setup c) (he : e.Valid) {Y : Samples e.machine} (hY : Y.Valid s.k)
    (a : c.Chamber) : HasSource s.k c.N c.M s.R (errors Y a) := by
  intro t
  refine ⟨_, ?_, rfl, ?_⟩
  · rw [List.length_map]
    exact (Nat.cast_le.mpr (he.tick.short t)).trans s.N_le_M
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    have h := represents he hr a
    have hr' := usable s he t r hr
    have ha := interior_subset (hr'.valid.site_mem a)
    have ha' : r.site a ∈ h.choose.K := by rw [h.choose_spec.version]; exact ha
    rw [err, dite_eq_left h]
    exact ⟨_, _, _, s.version_point (hr'.valid.mem a) ha,
      hr'.spec a, hY _ _ ha', rfl⟩

/-! ## Calibration -/

def value (Y : Samples e.machine) (q : Probe e.machine) : PC d :=
  Y q.edge q.site q.site

/-- A probe reads one calibration tick error (when errors are shared and
constant at special versions). It works simultaneously for all chambers. -/
theorem probe (he : e.Valid) (t : Tick d) (ht : e.plan.Single t) {v : PC d}
    (tr : ∀ x, t.equiv x = x + v) :
    ∃ q : Probe e.machine, (DyadPoint q.site ∧ q.site ∈ interior q.edge.K) ∧
      Convex ℝ q.edge.K ∧
      ∀ Y : Samples e.machine, e.sharing.Shared Y → e.sharing.Fixed Y →
        ∀ a, errors Y a t = fun _ => c.ell⁻¹ • value Y q := by
  obtain ⟨r, hr, w, hw⟩ := ht
  have mem : r ∈ e.plan.shots t := hr.symm ▸ List.mem_singleton.mpr rfl
  let o : c.Chamber := (c.gate.1, dark _, dark _)
  obtain ⟨b, hb⟩ := represents he mem o
  have ho : r.site o ∈ interior b.K := by
    rw [hb.version]
    exact (he.tick.valid t r mem).site_mem o
  obtain ⟨z, hz, dy⟩ := DyadPoint.dense.inter_open_nonempty _ isOpen_interior ⟨_, ho⟩
  have hc : Convex ℝ b.K := by
    rw [hb.version]
    exact (he.tick.valid t r mem).convex o
  refine ⟨⟨b, z⟩, ⟨dy, hz⟩, hc, fun Y hs hfix a => ?_⟩
  have rep : Represents b r a :=
    ⟨hb.active, hb.token, (hb.version.trans (hw o)).trans (hw a).symm⟩
  have foll := he.tick.follows t a
  rw [hr, Follows, Follows] at foll
  obtain ⟨box, eq⟩ := foll
  rw [← box, ← rep.version] at eq
  have box_value x : e.plan.box a x = c.ell • x + e.plan.origin a := by
    change dil c.ell x + e.plan.origin a = _
    rw [dil_apply c.ell_pos.ne']
  have special : e.sharing.special b := by
    refine ⟨c.ell • v, Equiv.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (e.plan.box a).surjective y
    change ((e.plan.box a).trans b.G) x = e.plan.box a x + c.ell • v
    rw [eq, Equiv.trans_apply, box_value, box_value, tr, smul_add, add_right_comm]
  obtain ⟨u, hu⟩ := hfix b special
  change errors Y a t = fun _ => c.ell⁻¹ • Y b z z
  rw [errors, hr, List.map_singleton, List.sum_singleton, err_eq rep hs, hu, ← box,
      TickPlan.box, readField_trans (ratio_dil c.ell_pos.ne') (.addRight _ _),
      readField_addRight, readField_dil c.ell_pos.ne']

theorem dyadic (s : Setup c) : IsDyad (4 * c.ell⁻¹) ∧ |4 * c.ell⁻¹| ≤ c.M := by
  have q : (4 : ℝ) ≤ c.N ^ 24 := calc
    (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ c.N ^ 2 := pow_le_pow_left₀ (by norm_num) s.roomy.two_le_N _
    _ ≤ _ := pow_le_pow_right₀ c.one_le_N (by decide)
  constructor
  · have inv : IsDyad c.N⁻¹ := by
      rw [Config.N, resolution, Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) = 2 ^ 4 by norm_num,
          ← pow_mul]
      exact .inv_two_pow _
    rw [Config.ell, mul_inv, inv_inv, ← inv_pow]
    exact (IsDyad.ofNat 4).mul ((inv.pow _).mul ((IsDyad.natCast _).pow _))
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr c.ell_pos.le)),
      mul_inv_le_iff₀ c.ell_pos, Config.ell, mul_left_comm, mul_inv_cancel₀ c.M_pos.ne', mul_one]
    exact q

def Measured (s : Setup c) (a : c.Chamber) (Y : Samples e.machine) (χ : ℝ) : Prop :=
  ∀ u v, errors Y a (Tick.Q s.axis) = (fun _ => u) →
    errors Y a (Tick.P s.axis) = (fun _ => v) → χ = 4 * (u.1 s.axis + v.2 s.axis)

theorem meter (s : Setup c) (he : e.Valid) :
    ∃ m : Meter e, ∀ a (Y : Samples e.machine), e.sharing.Shared Y → e.sharing.Fixed Y →
      ∀ χ, Measured s a Y χ → χ = m.charge Y := by
  obtain ⟨q, hq, cq, qval⟩ := probe he _ (he.tick.q s.axis) (Tick.Q_apply s.axis)
  obtain ⟨p, hp, cp, pval⟩ := probe he _ (he.tick.p s.axis) (Tick.P_apply s.axis)
  refine ⟨⟨⟨_, s.axis, q, p⟩, (dyadic s).1, (dyadic s).2, hq, hp, cq, cp⟩, ?_⟩
  intro a Y hs hf χ hχ
  rw [hχ _ _ (qval Y hs hf a) (pval Y hs hf a)]
  change 4 * (c.ell⁻¹ * (value Y q).1 s.axis + c.ell⁻¹ * (value Y p).2 s.axis) =
    4 * c.ell⁻¹ * ((value Y q).1 s.axis + (value Y p).2 s.axis)
  rw [← mul_add, mul_assoc]

/-! ## Matching a single contribution -/

variable {D : Set (PC d)} {p q : c.Label} {ψ : Aut d} {z : ℝ}

/-- The contribution of a single constituent read matches under color coupling.
In fact, there's a choice of free side not affecting version or site. Varying
that side therefore gives, on each input, readings of a single polynomial
in a displacement depending additively on bits. -/
theorem compare (hr : Usable r) (hp : e.token p = r.token)
    (hψ : Ratio ψ z)
    {k : ℕ} {Y : Samples e.machine} (hY : Y.Valid k) :
    Compared k (fun a =>
      readField (ψ.trans (r.before a)) (Y (edge hr.valid hp a) (r.site a))) := by
  intro h _ _ u v hm
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, r.Free (fun y => (h, pair b x y)) := by
    rcases hr.valid.free h with l | r
    · exact ⟨false, l⟩
    · exact ⟨true, r⟩
  funext w
  rw [Fintype.sum_apply, Fintype.sum_apply]
  refine hm.sum b (fun c =>
    readField (ψ.trans (r.before (h, c))) (Y (edge hr.valid hp (h, c)) (r.site (h, c))) w) ?_
  intro x
  let a y := (h, pair b x y)
  let o := a (dark _)
  let f := ψ.trans (r.before o)
  let errY := Y (edge hr.valid hp o) (r.site o)
  obtain ⟨_, hro, -⟩ := (hr.spec o).chart
  obtain ⟨offsets, law⟩ := (hb x).offsets
  have poly : IsPoly k errY :=
    (hY (edge hr.valid hp o) _ (interior_subset (hr.valid.site_mem o))).poly
  refine ⟨offsets, _, (poly.translate (f w)).clm (fderiv ℝ f.symm (f w)), fun y => ?_⟩
  have hed : edge hr.valid hp (a y) = edge hr.valid hp o := by
    rw [edge, edge, Machine.Edge.mk.injEq]
    exact ⟨(hb x).ver y, rfl⟩
  have hs : r.site (a y) = r.site o := (hb x).site y
  have he : ψ.trans (r.before (a y)) = f.trans (Equiv.addRight (offset offsets y)) :=
    Equiv.ext (fun z => law y (ψ z))
  change readField (ψ.trans (r.before (a y))) (Y (edge hr.valid hp (a y)) (r.site (a y))) w = _
  rw [hed, hs, he, readField_trans (hψ.trans hro) (.addRight _ _), readField_addRight]
  rfl

/-! ## Execution in an active interval -/

/-- Suitable chamber-input placement. -/
structure Safe (s : Setup c) (D : Set (PC d)) (ψ : Aut d) : Prop where
  lands : MapsTo ψ D (closedBall 0 c.N)
  small {f : Aut d} {z} : Constituent c.N c.M f z →
    ∀ x ∈ D, CBound (s.k + 1) (fun w => f (ψ w) - z) x (c.N ^ 2)⁻¹

/-- Execution paths and their two tally properties. -/
def Trace (s : Setup c) (D : Set (PC d)) (e : Env c)
    (p q : c.Label) (n : ℕ) (src dst : c.Chamber → Aut d)
    (fee : Samples e.machine → c.Chamber → VF d) : Prop :=
  ∃ rs : c.Chamber → List (Read e.machine),
    (∀ a, Leg s D (c.N ^ 2)⁻¹ p q n (src a) (dst a) (rs a)) ∧
    (∀ Y : Samples e.machine, Y.Valid s.k → Compared s.k (fun a => tally Y (rs a))) ∧
    ∀ Y, e.sharing.Shared Y → ∀ a, tally Y (rs a) = fee Y a

namespace Trace

variable {src mid dst : c.Chamber → Aut d}
  {fee fee₁ fee₂ : Samples e.machine → c.Chamber → VF d}

theorem nil (h : ∀ Y a, fee Y a = 0) : Trace s D e p p 0 src src fee :=
  ⟨fun _ => [], fun _ => .nil,
    fun _ _ _ _ _ _ _ _ => rfl, fun Y _ a => (h Y a).symm⟩

theorem seq {i : c.Label} {n m : ℕ}
    (h₁ : Trace s D e p i n src mid fee₁)
    (h₂ : Trace s D e i q m mid dst fee₂)
    (he : ∀ Y a, fee Y a = fee₁ Y a + fee₂ Y a) :
    Trace s D e p q (n + m) src dst fee := by
  obtain ⟨rs, path₁, cmp₁, val₁⟩ := h₁
  obtain ⟨ts, path₂, cmp₂, val₂⟩ := h₂
  refine ⟨fun a => rs a ++ ts a, fun a => (path₁ a).append (path₂ a), ?_, ?_⟩
  · intro Y hY h _ _ u v hm
    simp only [tally_append, Finset.sum_add_distrib]
    rw [cmp₁ Y hY h hm, cmp₂ Y hY h hm]
  · intro Y hs a
    rw [tally_append, val₁ Y hs, val₂ Y hs, he]

theorem single (hr : Usable r) (ha : c.active p) (hp : e.token p = r.token)
    (hψ : Ratio ψ z) (safe : Safe s D ψ) :
    Trace s D e p (e.next p) 1
      (fun a => ψ.trans (r.before a))
      (fun a => (ψ.trans (r.before a)).trans (r.ver a).G)
      (fun Y a => readField ψ (err Y a r)) := by
  let rd (a) : Read e.machine :=
    ⟨edge hr.valid hp a, ψ.trans (r.before a), r.site a⟩
  have ht (Y : Samples e.machine) (a) :
      tally Y [rd a] = readField (ψ.trans (r.before a)) (Y (edge hr.valid hp a) (r.site a)) :=
    add_zero _
  refine ⟨fun a => [rd a], fun a => ?_, ?_, ?_⟩
  · have inside := (hr.valid.fits a).comp safe.lands
    refine ⟨PathOn.single (rd a) inside (hr.valid.convex a), rfl, ?_⟩
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact ⟨hr.valid.convex a, inside, interior_subset (hr.valid.site_mem a), safe.small (hr.spec a)⟩
  · intro Y hY
    simp only [ht]
    exact compare hr hp hψ hY
  · intro Y hs a
    have rep : Represents (edge hr.valid hp a) r a := ⟨ha, hp, rfl⟩
    obtain ⟨_, ratio, -⟩ := (hr.spec a).chart
    dsimp only
    rw [ht, err_eq rep hs, readField_trans hψ ratio]

theorem shots {l : List (Shot c)}
    (hψ : Ratio ψ z) (safe : Safe s D ψ)
    (foll : ∀ a, Follows a (src a) l (dst a)) (hl : ∀ r ∈ l, Usable r)
    (ha : e.Active p (l.map Shot.token) q) :
    Trace s D e p q l.length (fun a => ψ.trans (src a)) (fun a => ψ.trans (dst a))
      (fun Y a => readField ψ ((l.map (err Y a)).sum)) := by
  induction l generalizing p src with
  | nil =>
    have : p = q := ha
    rw [this, funext (show ∀ a, src a = dst a from foll)]
    exact nil (fun _ _ => map_zero _)
  | cons r l ih =>
    simp only [Follows] at foll
    rw [List.map_cons, Env.Active] at ha
    obtain ⟨hr, hl⟩ := List.forall_mem_cons.mp hl
    rw [funext (fun a => (foll a).1), List.length_cons, Nat.add_comm]
    refine (single hr ha.1 ha.2.1 hψ safe).seq (ih (fun a => (foll a).2) hl ha.2.2) ?_
    exact fun _ _ => map_add _ _ _

theorem ticks (he : e.Valid) (ts : List (Tick d)) (hψ : Ratio ψ z)
    (safe : ∀ l, l <+: ts → Safe s D (ψ.trans (run Tick.equiv l)))
    (ha : e.Active p (e.plan.stream ts) q) :
    Trace s D e p q (e.plan.stream ts).length
      (fun a => ψ.trans (e.plan.box a))
      (fun a => (ψ.trans (run Tick.equiv ts)).trans (e.plan.box a))
      (fun Y a => readField ψ (Tick.variation ts (errors Y a))) := by
  induction ts generalizing p ψ with
  | nil =>
    rw [show p = q from ha]
    exact nil (fun _ _ => map_zero _)
  | cons t ts ih =>
    have st : e.plan.stream (t :: ts) =
        (e.plan.shots t).map Shot.token ++ e.plan.stream ts :=
      List.map_append
    rw [st] at ha
    obtain ⟨i, hl, hr⟩ := ha.split
    have left := shots hψ (safe [] List.nil_prefix) (he.tick.follows t)
      (usable s he t) hl
    have right := ih (p := i) (hψ.trans_one t.ratio)
      (fun l h => safe (t :: l) (h.imp (fun _ eq => congrArg (t :: ·) eq))) hr
    rw [st, List.length_append, List.length_map]
    refine left.seq right (fun Y a => ?_)
    rw [Tick.variation_cons, map_add, readField_trans hψ t.ratio]
    rfl

end Trace

end Exposure

open Exposure in
/-- Observation supplied by the compensation toolkit. -/
public theorem Setup.observation (s : Setup c) {e : Env c} (he : e.Valid) :
    Nonempty (Observation s e) := by
  obtain ⟨m, hm⟩ := meter s he
  choose! field rate packet trace estimate using
    fun a (Y : Samples e.machine) (hY : Y.Valid s.k) =>
      s.encodes.exposure (source s he hY a)
  refine ⟨he, m, field, rate, ?_, packet, ?_⟩
  · exact fun a Y hY hs hf => hm a Y hs hf _ (trace a Y hY)
  · intro D w ψ φ p q hv hlen hψ eq hx ha
    have sf (l) (hl : l <+: w.flatMap s.compile) : Safe s D (ψ.trans (run Tick.equiv l)) :=
      ⟨fun x h => mem_closedBall_zero_iff.mpr ((s.encodes.excursion (hx x h) hl).1.norm_le),
        fun hc x h => (s.encodes.excursion (hx x h) hl).2 hc⟩
    subst φ
    have tr := Trace.ticks he _ hψ.choose_spec.1 sf ha
    rw [s.encodes.endpoint hv] at tr
    obtain ⟨rs, paths, cmp, exact_read⟩ := tr
    refine ⟨rs, paths, cmp, fun Y hY hs a => ?_⟩
    rw [exact_read Y hs a]
    exact .one (fun x h => estimate a Y hY (hx x h) hψ hlen)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Metric Set

variable {d : ℕ} {c : Config d}

abbrev Setup.Law (s : Setup c) : VF d → ℝ → Prop :=
  PacketLaw s.k c.N c.M s.R s.δ s.ε s.L

/-- Parameters supplied to the job-placement engine. -/
def Setup.job (s : Setup c) : Job.Config d where
  k := s.k
  N := c.N
  bits := c.n ^ 2
  R := s.R
  δ := s.δ
  L := s.L

abbrev Setup.size (s : Setup c) (p : Bool) : ℕ := s.job.size p

/-! ## Packet -/

variable {ι : Type}

/-- A packet in data units (possibly empty). Balance when the ledger is needed. -/
structure Packet (s : Setup c) (M : Mission c) (draw frame : ι → Aut d) : Prop where
  drawing (i) : Drawing s M.D (draw i)
  balance : M.track → Nonempty ι →
    ∃ (p : Bool) (a : ι ≃ Fin (s.size p)) (f : Aut d),
      Exact f ∧
      (∀ x ∈ M.D, CBound (s.k + 1) f x s.R) ∧
      ∀ i, frame i = f ∧ ∀ x ∈ M.D, (s.L p).Close s.k c.N s.δ f (a i) (draw i) x

variable {s : Setup c} {M : Mission c} {e : Env c}

namespace Packet

variable [Fintype ι] {draw frame : ι → Aut d}

/-- The contribution at each read is negligible after accounting for scale. -/
theorem reading (hp : Packet s M draw frame) (ht : M.track)
    {Z : VF d} {χ : ℝ} (hz : s.Law Z χ)
    {A} (hA : Shrunk c.N c.M s.R A) :
    Near s M.D (Fintype.card ι)
      (∑ i, readField ((draw i).trans A) Z)
      (∑ i, χ • readField (frame i) euler) := by
  cases isEmpty_or_nonempty ι
  · rw [Fintype.sum_empty, Fintype.sum_empty]
    exact .refl
  obtain ⟨p, a, f, hf, hb, h⟩ := hp.balance ht ‹Nonempty ι›
  refine Near.mono (Near.one ?_) Fintype.card_pos
  intro x hx
  have hc : ∀ b, (s.L p).Close s.k c.N s.δ f b (draw (a.symm b)) x := by
    intro b
    simpa only [Equiv.apply_symm_apply] using (h (a.symm b)).2 x hx
  have hread := hz p hf.isChart (hb x hx) (fun b => draw (a.symm b))
    (fun _ => (hp.drawing _).exact.isChart) hc hA
  simp only [← Finset.sum_sub_distrib, fun i => (h i).1]
  rw [← Equiv.sum_comp a.symm]
  exact hread

private theorem tally_small (hp : Packet s M draw frame) (ht : M.track)
    {Y : Samples e.machine} (hY : Y.Valid s.k) {rs : List (Read e.machine)}
    (hr : ∀ r ∈ rs, Shrunk c.N c.M s.R r.before ∧ r.site ∈ r.edge.K) :
    Near s M.D (Fintype.card ι * rs.length) (∑ i, tally Y (preReads (draw i) rs)) 0 := by
  induction rs with
  | nil =>
    simp only [preReads, List.map_nil, tally_nil, Finset.sum_const_zero]
    exact .refl
  | cons r rs ih =>
    obtain ⟨⟨h₁, h₂⟩, hr⟩ := List.forall_mem_cons.mp hr
    have hl := s.encodes.packet (hY _ _ h₂) (s.version_point r.edge.mem h₂)
    have h := hp.reading ht hl h₁
    simp only [zero_smul, Finset.sum_const_zero] at h
    simp only [preReads, List.map_cons, tally_cons, Finset.sum_add_distrib]
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact (add_zero (0 : VF d)) ▸ h.add (ih hr)

/-- Voyage via sealed travels. For each label, give a sealed path of the prescribed
duration whose endpoints, composed with the drawings, are as desired. -/
theorem via_sealed {p q n} {src dst : FleetPos c ι} (hp : Packet s M draw frame)
    (he : e.Valid)
    (hs : ∀ j, e.token j = M.token → ∃ a b,
      e.Sealed p a q b n ∧ (IsPlacement c.M a ∨ IsPlacement c.M b) ∧
      ∀ i, (draw i).trans a = src j i ∧ (draw i).trans b = dst j i) :
    Voyage s e M p q n n src dst 0 := by
  apply Voyage.small
  intro j hj
  obtain ⟨a, b, ⟨rs, rfl, hpth, ht⟩, hpl, hout⟩ := hs j hj
  have hsite : ∀ r ∈ rs, r.site ∈ r.edge.K := by
    intro r hr
    rw [(ht r hr).2]
    exact interior_subset (hpth.fits r hr
      (mem_closedBall_self (pow_nonneg c.N_pos.le _)))
  refine ⟨fun i => preReads (draw i) rs, fun i => ?_, fun hm Y hY => ?_⟩
  · rw [← (hout i).1, ← (hout i).2]
    exact Leg.trip {
      toPathOn := hpth.pre (hp.drawing i).room
      length := length_preReads _ _
      small := by
        intro t hmem
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
        refine ⟨hpth.convex r hr, (hpth.fits r hr).comp (hp.drawing i).room,
          hsite r hr, fun x hx => ?_⟩
        change CBound _ (fun z => (draw i).trans r.before z - r.site) _ _
        rw [(ht r hr).2]
        exact (hp.drawing i).small (ht r hr).1 hx
    }
  · apply hp.tally_small hm hY
    intro r hr
    have hpr := (hpth.along.placement he.enlarges.toRegular hpl).2.2 r hr
    refine ⟨⟨⟨_, hpr.ratio c.M_pos.ne', le_rfl⟩, ?_, (ht r hr).1⟩, hsite r hr⟩
    rw [← (ht r hr).2]
    exact s.version_point r.edge.mem (hsite r hr)

end Packet

/-! ## Binned states -/

variable {u : ι → Job.Stone c.lanes}

theorem good_packet (hu : Job.Good s.job M.D M.track u) (b : c.Bin) :
    Packet s M
      (fun i : {i // (u i).bin = b} => (u i.val).draw)
      (fun i => (u i.val).frame) where
  drawing i := ⟨(hu.valid i.val).exact_draw, (hu.valid i.val).draw⟩
  balance ht := by
    rintro ⟨i⟩
    obtain ⟨p, f, a, h⟩ := hu.balanced ht b ⟨_, i.property⟩
    obtain rfl := (h i).1
    exact ⟨p, a, _, (hu.valid _).exact_frame, (hu.valid _).frame, h⟩

section

variable [Fintype ι]

/-- Sealed voyages organized by bins. Give a sealed traversal for the whole bin
of any given role. -/
theorem Voyage.good_sealed {p q n} {src dst : FleetPos c ι} (he : e.Valid)
    (hu : Job.Good s.job M.D M.track u)
    (hs : ∀ j, e.token j = M.token → ∀ i, ∃ a b,
      e.Sealed p a q b n ∧ (IsPlacement c.M a ∨ IsPlacement c.M b) ∧
      ∀ z, (u z).bin = (u i).bin →
        (u z).draw.trans a = src j z ∧ (u z).draw.trans b = dst j z) :
    Voyage s e M p q n n src dst 0 := by
  apply sigma (Equiv.sigmaFiberEquiv (fun i => (u i).bin))
  intro bin
  rcases isEmpty_or_nonempty {i // (u i).bin = bin} with _ | ⟨⟨i⟩⟩
  · exact .empty
  · refine (good_packet hu bin).via_sealed he (fun j hj => ?_)
    obtain ⟨a, b, h, hpl, hz⟩ := hs j hj i
    exact ⟨a, b, h, hpl, fun z => hz z (z.property.trans i.property.symm)⟩

/-- Reading the chamber field on a good state gives, to tolerance,
the Euler readings of that state's frames, weighted by the rate.
Assumes tracking (hence balanced packets). -/
theorem lane_reading (hu : Job.Good s.job M.D M.track u) (ht : M.track)
    {Z : VF d} {χ : ℝ} (hz : s.Law Z χ) :
    Near s M.D (Fintype.card ι)
      (∑ i, readField ((u i).place c.N) Z)
      (∑ i, χ • readField (u i).frame euler) := by
  let bin (i) := (u i).bin
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv bin), Fintype.card_sigma,
    ← Fintype.sum_fiberwise bin (fun i => readField ((u i).place c.N) Z),
    ← Fintype.sum_fiberwise bin (fun i => χ • readField (u i).frame euler)]
  apply Near.sum
  intro b
  have pl (i : {i // bin i = b}) :
      (u i.val).place c.N = (u i.val).draw.trans (c.lanes.enter c.N b) :=
    congrArg (fun z => (u i.val).draw.trans (c.lanes.enter c.N z)) i.property
  simp only [pl]
  exact (good_packet hu b).reading ht hz (s.lane b)

end

theorem place_atLeast (hu : Job.Good s.job M.D M.track u) (i : ι) :
    AtLeast c.M ((u i).place c.N) := by
  obtain ⟨_, hr, hl⟩ := (s.lane (u i).bin).chart
  exact ⟨_, (hu.valid i).exact_draw.isChart.one_trans hr, hl⟩

/-! ## Substates and job restriction -/

namespace Job

variable {l : Lanes d} {j : Config d} {D D' : Set (PC d)} {track track' : Prop}
  {u v : ι → Stone l} {script : List (Event l)}

/-- Restrict to a set of roles determined by bin membership. -/
theorem Good.subtype (hu : Good j D track u) (P : ι → Prop)
    (hp : ∀ i i', (u i).bin = (u i').bin → P i → P i') :
    Good j D track (fun i : Subtype P => u i.val) where
  valid i := hu.valid i.val
  balanced ht b := by
    rintro ⟨i, hi⟩
    obtain ⟨p, f, a, h⟩ := hu.balanced ht b ⟨i, hi⟩
    let e : {z : Subtype P // (u z.val).bin = b} ≃ {z // (u z).bin = b} := {
      toFun := fun z => ⟨z.val, z.property⟩
      invFun := fun z => ⟨⟨_, hp _ _ (hi.trans z.property.symm) i.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
    exact ⟨p, f, e.trans a, fun z => h (e z)⟩

theorem Good.weaken (hu : Good j D track u) (hd : D' ⊆ D) (ht : track' → track) :
    Good j D' track' u where
  valid i := {
    exact_draw := (hu.valid i).exact_draw
    draw := fun _ hx => (hu.valid i).draw _ (hd hx)
    exact_frame := (hu.valid i).exact_frame
    frame := fun _ hx => (hu.valid i).frame _ (hd hx)
  }
  balanced ht' b hb := by
    obtain ⟨p, f, a, h⟩ := hu.balanced (ht ht') b hb
    exact ⟨p, f, a, fun i => ⟨(h i).1, fun _ hx => (h i).2 _ (hd hx)⟩⟩

namespace Played

theorem weaken (hu : Played j D track script u v) (hd : D' ⊆ D) (ht : track' → track) :
    Played j D' track' script u v := by
  induction hu with
  | nil h => exact .nil (h.weaken hd ht)
  | cons h ha _ ih =>
    exact .cons (h.weaken hd ht) (fun i =>
      ⟨(ha i).bins, (ha i).wait, (ha i).endpoint, fun hb _ hx => (ha i).small hb _ (hd hx)⟩) ih

theorem start (hu : Played j D track script u v) : Good j D track u := by
  cases hu with
  | nil h | cons h => exact h

theorem finish (hu : Played j D track script u v) : Good j D track v := by
  induction hu with
  | nil h => exact h
  | cons _ _ _ ih => exact ih

end Played
end Job

/-! ## Waiting -/

/-- This address can wait sealed through this program. -/
def Waits (e : Env c) (x : c.Addr) (ops : List (Op c)) : Prop :=
  ∀ ⦃p q n⦄, e.Drives p ops q n → e.Sealed p (e.home x) q (e.home x) n

namespace Waits

variable {x : c.Addr} {ops ops' : List (Op c)}

theorem nil : Waits e x [] := by
  intro p q n hd
  cases hd
  exact .nil

theorem append (hl : Waits e x ops) (hr : Waits e x ops') :
    Waits e x (ops ++ ops') := by
  intro p q n hd
  obtain ⟨_, _, _, rfl, h₁, h₂⟩ := hd.split
  exact (hl h₁).append (hr h₂)

theorem flatMap {l : List ι} {f : ι → List (Op c)} (h : ∀ i ∈ l, Waits e x (f i)) :
    Waits e x (l.flatMap f) := by
  induction l with
  | nil => exact nil
  | cons i l ih =>
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp h
    exact h₁.append (ih h₂)

theorem call {a : Call c} (hx : ¬ a.participates x) :
    Waits e x [.call a] :=
  fun _ _ _ hd => Env.Called.wait hd.runs.2 x hx

theorem mid {y : c.Port ↪ c.Addr} (hx : x ∉ range y) : Waits e x [.mid y] :=
  fun _ _ _ hd => Env.Excursion.wait hd.runs.2 x hx

end Waits

/-! ## Deployed jobs -/

variable {α : Type} {reg : α → c.Reg}

/-- The placement of data for jobs in their bins; registers given by `reg`.
Cache full for these deployments. -/
def deploy (e : Env c) (reg : α → c.Reg) (u : ι → Job.Stone c.lanes) :
    FleetPos c (α × ι) :=
  fun j z => (u z.2).draw.trans (e.home (e.filled j true (reg z.1) (u z.2).bin))

/-- Splitting off participating roles. Complement on the left. -/
private def splitJobs (α : Type) (P : ι → Prop) [DecidablePred P] :
    α × {i // ¬P i} ⊕ α × {i // P i} ≃ α × ι :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (.refl _) <|
    (Equiv.sumComm _ _).trans (Equiv.sumCompl P))

variable [Fintype ι] [Fintype α]

theorem Voyage.jobs_sealed {p q n} {src dst : FleetPos c (α × ι)} (he : e.Valid)
    (hu : Job.Good s.job M.D M.track u)
    (hs : ∀ j, e.token j = M.token → ∀ k i, ∃ a b,
      e.Sealed p a q b n ∧ (IsPlacement c.M a ∨ IsPlacement c.M b) ∧
      ∀ z, (u z).bin = (u i).bin →
        (u z).draw.trans a = src j (k, z) ∧ (u z).draw.trans b = dst j (k, z)) :
    Voyage s e M p q n n src dst 0 := by
  apply sigma (Equiv.sigmaEquivProd α ι)
  exact fun k => good_sealed he hu (fun j hj => hs j hj k)

/-- All deployed addresses wait. -/
theorem Voyage.jobs_wait {p q n} (he : e.Valid) (hu : Job.Good s.job M.D M.track u)
    (hw : ∀ j, e.token j = M.token → ∀ k i,
      let x := e.filled j true (reg k) (u i).bin
      e.Sealed p (e.home x) q (e.home x) n) :
    Voyage s e M p q n n (deploy e reg u) (deploy e reg u) 0 := by
  apply jobs_sealed he hu
  intro j hj k i
  refine ⟨_, _, hw j hj k i, .inl (he.placement _), fun z hz => ?_⟩
  rw [← hz]
  exact ⟨rfl, rfl⟩

theorem Pays.jobs_wait {ops} (he : e.Valid) (hu : Job.Good s.job M.D M.track u)
    (hw : ∀ j, e.token j = M.token → ∀ k b, Waits e (e.filled j true (reg k) b) ops) :
    Pays s e M ops (deploy e reg u) (deploy e reg u) 0 :=
  fun _ _ _ hd => Voyage.mono
    (Voyage.jobs_wait he hu (fun j hj k _ => hw j hj k _ hd))
    (Nat.le_mul_of_pos_left _ (by decide))

private theorem Voyage.no_gap {p q n b} {src dst : FleetPos c ι} {pay : Bill e} {G : Set ι}
    (hg : ∀ i, i ∉ G) (hv : Voyage s e M p q n b src dst pay) :
    Voyage s e M p q n b src dst pay G :=
  (Set.eq_empty_of_forall_notMem hg).symm ▸ hv

private theorem IsAffineBound.cost {R : ℝ} {f : Aut d} (h : IsAffineBound R f) (z) :
    ‖fderiv ℝ f z‖ ≤ R := by
  obtain ⟨L, hL, E⟩ := h
  rw [funext E, fderiv_const_add, L.fderiv]
  exact hL

/-- Paying for the gate op. All jobs in a departing bin are in fact at the
corresponding excursion address (we use this for a single job). Every
role present there is supposed to have a gap, with the required data and endpoints.

Ledgers here are only for undisturbed roles (the gap lists use placeholders);
their use in a certificate is only for through versions with no gap. -/
theorem Pays.jobs_mid {x : c.Port ↪ c.Addr}
    (he : e.Valid) (hu : Job.Good s.job M.D M.track u) (bin : c.Port ↪ c.Bin)
    (hx : ∀ j, e.token j = M.token → ∀ k i, e.filled j true (reg k) (bin i) = x i)
    (hgap : ∀ a i, (u a).bin = bin i →
      M.D = i.val.band c.M false ∧ M.pin = Scene.pins i ∧ (u a).draw = Equiv.refl _) :
    Pays s e M [.mid x] (deploy e reg u) (deploy e reg u) 0
      {z | (u z.2).bin ∈ range bin} := by
  classical
  intro p q n hd
  have hr : e.Excursion p q n x := hd.runs.2
  refine Voyage.mono ?_ (Nat.le_mul_of_pos_left n (by decide))
  apply Voyage.split (splitJobs α (fun a => (u a).bin ∈ range bin))
  · apply Voyage.no_gap (fun z => z.2.property)
    have hu' := hu.subtype (fun a => (u a).bin ∉ range bin) (fun _ _ he => he ▸ id)
    refine Voyage.jobs_wait (reg := reg) he hu' (fun j hj k a => hr.wait _ ?_)
    rintro ⟨i, h⟩
    exact a.property ⟨i, congrArg (fun z => z.2.2) ((hx j hj k i).trans h)⟩
  · apply Voyage.small
    intro j hj
    refine ⟨fun _ => [], fun ⟨k, a⟩ => ?_, fun _ _ _ => ?_⟩
    · change Trip _ _ _ _ _ _ _ (deploy e reg u j (k, a.val)) (deploy e reg u j (k, a.val)) _ _
      constructor
      · exact fun hn => (hn a.property).elim
      · intro _ _
        obtain ⟨i, hi⟩ := a.property
        obtain ⟨hD, hp, draw⟩ := hgap a i hi.symm
        have eq : deploy e reg u j (k, a.val) = e.home (x i) := by
          rw [deploy, draw, ← hi, hx j hj k]
          rfl
        rw [hD, hp, eq]
        obtain ⟨l, r, hl, hr, len, L, R, both⟩ := hr.mid i
        obtain ⟨aff, aff'⟩ := List.forall_mem_append.mp both
        exact ⟨l, r, hl, hr, len,
          ⟨L, fun a ha z _ => (aff a ha).cost z⟩,
          ⟨R, fun a ha z _ => (aff' a ha).cost z⟩⟩
    · simp only [tally_nil, Finset.sum_const_zero]
      exact .refl

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
end

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec

open Metric Set

variable {d : ℕ} {c : Config d} {s : Setup c} {e : Env c} {M : Mission c}
  {α ι : Type}

/-! ## Compiling the call -/

@[expose] public section

/-- Program leaves packets outside these jobs (or with different cache) undisturbed. -/
def Quiet (e : Env c) (reg : α → c.Reg) (t : c.Tok) (os : List (Op c)) : Prop :=
  ∀ x : c.Addr, ¬(x.2.1.cache = some t ∧ x.2.1.reg ∈ range reg) → Waits e x os

/-- Parameters for parallel jobs indexed by `α`. -/
structure Batch (s : Setup c) (α : Type) where
  reg : α ↪ c.Reg
  domain : Set c.Low
  pattern : Pattern c.n s.k domain α

namespace Batch

variable (b : Batch s α)

/-- The instruction for an event, handling one token. Selections determined by
job register, low label and cache. Use compensation compiler for tick list
(truncation here does nothing on legal events, see `Batch.ticks`). -/
def call (t : c.Tok) (evt : Job.Event c.lanes) : Call c where
  selects k a := k.cache = some t ∧ k.low ∈ b.domain ∧
    ∃ g, k.reg = b.reg g ∧ a = b.pattern.color k.low g
  unique := by
    rintro k _ _ ⟨-, -, g, hg, rfl⟩ ⟨-, -, g', hg', rfl⟩
    rw [b.reg.injective (hg.symm.trans hg')]
  inj := by
    rintro k k' _ ⟨hc, hl, g, hg, rfl⟩ ⟨hc', hl', g', hg', h⟩
    obtain ⟨low, rfl⟩ := b.pattern.inj hl hl' h
    exact Key.ext low (hc.trans hc'.symm) (hg.trans hg'.symm)
  bins := evt.bins
  ticks := (evt.word.flatMap s.compile).take (resolution c.n ^ 48)
  short := List.length_take_le _ _

def program (t : c.Tok) (evts : List (Job.Event c.lanes)) : List (Op c) :=
  evts.map (fun evt => .call (b.call t evt))

theorem length_program (t) (evts) : (b.program t evts).length = evts.length := List.length_map _

theorem mids_program (t) (evts) : mids (b.program t evts) = 0 := by
  induction evts with
  | nil => rfl
  | cons evt l ih =>
    change 0 + mids (b.program t l) = 0
    rw [ih]

theorem quiet (t) (evts) : Quiet e b.reg t (b.program t evts) := by
  intro x hx
  induction evts with
  | nil => exact .nil
  | cons evt l ih =>
    refine Waits.append (Waits.call (a := b.call t evt) ?_) ih
    rintro ⟨⟨_, h, _, g, hg, _⟩, _⟩
    exact hx ⟨h, g, hg.symm⟩

/-! ## Payoff formula -/

def chamber (j : c.Label) (g : α) : c.Chamber :=
  (j.1, b.pattern.color j.2 g)

variable [Fintype α] [Fintype ι] (o : Observation s e)

/-- Prorate scale change by chamber, on the frames. Our payoff is the difference
of these values. -/
def gauge (u : ι → Job.Stone c.lanes) : Bill e :=
  fun j Y => ∑ g, ∑ i, o.rate (b.chamber j g) Y • readField (u i).frame euler

def charge (m : ℕ) (j : c.Label) (Y : Samples e.machine) : ℝ :=
  ∑ g, (m : ℝ) * o.rate (b.chamber j g) Y

/-- Under shared samples constant at special edges, charge is just calibration
charge times the total number of roles (`m` roles per job). -/
theorem charge_cal (m) (j) {Y : Samples e.machine}
    (hY : Y.Valid s.k) (hs : e.sharing.Shared Y) (hf : e.sharing.Fixed Y) :
    b.charge o m j Y = ((Fintype.card α * m : ℕ) : ℝ) * o.meter.charge Y := by
  simp only [charge, fun a => o.calibrate a Y hY hs hf, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

theorem gauge_uniform {u : ι → Job.Stone c.lanes} {f : Aut d}
    (h : ∀ i, (u i).frame = f) (j) (Y) :
    b.gauge o u j Y = b.charge o (Fintype.card ι) j Y • readField f euler := by
  simp only [gauge, h, charge, Finset.sum_smul, mul_smul, Nat.cast_smul_eq_nsmul,
    Finset.sum_const, Finset.card_univ]

end Batch
end

/-! ## Length -/

public theorem flat_length {α β : Type} (l : List α) (f : α → List β) {n : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ n ?_).trans ?_
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact h x hx
  · rw [List.length_map, smul_eq_mul]

namespace Batch

variable (b : Batch s α) {evt : Job.Event c.lanes}

theorem ticks (t) (hl : evt.Legal s.job) :
    (b.call t evt).ticks = evt.word.flatMap s.compile := by
  apply List.take_of_length_le
  have short : ∀ x ∈ evt.word, (s.compile x).length ≤ resolution c.n :=
    fun _ hx => (Nat.cast_le (α := ℝ)).mp (s.encodes.short (hl.virtual _ hx))
  have len : evt.word.length ≤ resolution c.n ^ 40 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact hl.length
  refine (flat_length _ _ short).trans ((Nat.mul_le_mul_right _ len).trans ?_)
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)

/-! ## The exposed interval -/

/-- Position at chamber. -/
def dock (e : Env c) (u : ι → Job.Stone c.lanes) : FleetPos c (α × ι) :=
  fun j z => (u z.2).draw.trans (e.plan.dock (b.chamber j z.1) (u z.2).bin)

variable [Fintype α] [Fintype ι] (o : Observation s e)
  {u v : ι → Job.Stone c.lanes} {p q : c.Label}

/-- Exposed part of one event, considering only participants.
Cost: one unit for the exposed-word estimate, two for packet estimates
at its boundaries. -/
theorem exposed
    (hl : evt.Legal s.job)
    (hu : Job.Good s.job M.D M.track u)
    (hv : Job.Good s.job M.D M.track v)
    (acts : ∀ i, evt.Acts s.job M.D (u i) (v i))
    (part : ∀ i, (u i).bin ∈ evt.bins)
    (ha : e.Active p (e.plan.stream (evt.word.flatMap s.compile)) q) :
    Voyage s e M p q (e.plan.stream (evt.word.flatMap s.compile)).length 3
      (b.dock e u) (b.dock e v) (b.gauge o v - b.gauge o u) := by
  choose rs paths cmp estimate using
    fun i => o.segments hl.virtual (hl.length.trans (s.pow_le_M (by decide)))
      (place_atLeast hu i) ((acts i).endpoint (part i))
      (fun x hx => ⟨hl.virtual, (acts i).small (part i) x hx⟩) ha
  let routes j (z : α × ι) := rs z.2 (b.chamber j z.1)
  refine ⟨routes, fun j _ z => (paths z.2 (b.chamber j z.1)).trip, ?_⟩
  -- Signature at a reference label, with the active high part.
  refine ⟨fun Y => ∑ z, tally Y (routes c.gate z), fun ht j _ Y hY => ⟨?_, ?_⟩⟩
  · intro (high : j.1 = c.gate.1)
    dsimp only
    suffices h : ∑ z, tally Y (routes j z) = ∑ z, tally Y (routes c.gate z) by
      rw [h]; exact .refl
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [routes, chamber]
    rw [high]
    exact cmp i Y hY _ (b.pattern.mat _ _)
  · intro hs
    simp only [Fintype.sum_prod_type, Pi.sub_apply, gauge, Fintype.card_prod]
    rw [← Finset.sum_sub_distrib, Nat.mul_assoc]
    apply Near.sum_same
    intro g
    have read := Near.sum_same (fun i => estimate i Y hY hs (b.chamber j g))
    rw [Finset.sum_sub_distrib] at read
    have law := o.packet (b.chamber j g) Y hY
    exact (read.trans ((lane_reading hv ht law).sub (lane_reading hu ht law))).mono (by omega)

/-- One event on participants. -/
theorem participants
    (domain : ∀ j, e.token j = M.token → j.2 ∈ b.domain)
    (hl : evt.Legal s.job)
    (hu : Job.Good s.job M.D M.track u)
    (hv : Job.Good s.job M.D M.track v)
    (acts : ∀ i, evt.Acts s.job M.D (u i) (v i))
    (part : ∀ i, (u i).bin ∈ evt.bins) :
    Pays s e M [.call (b.call M.token evt)] (deploy e b.reg u) (deploy e b.reg v)
      (b.gauge o v - b.gauge o u) := by
  intro p q n hd
  have pos := hd.runs.1
  obtain ⟨p', q', n₁, n₂, len, ha, sealed⟩ := Env.Called.expose hd.runs.2
  have path (j) (hj : e.token j = M.token) (g) {x} (hx : x ∈ evt.bins) :
      let a := e.home (e.filled j true (b.reg g) x)
      let w := e.plan.dock (b.chamber j g) x
      e.Sealed p a p' w n₁ ∧ e.Sealed q' w q a n₂ :=
    sealed j.1 ⟨j.2, some (e.token j), b.reg g⟩ (b.pattern.color j.2 g)
      ⟨congrArg some hj, domain j hj, g, rfl, rfl⟩ x hx
  have left : Voyage s e M p p' n₁ n₁ (deploy e b.reg u) (b.dock e u) 0 := by
    refine Voyage.jobs_sealed o.valid hu (fun j hj g i =>
      ⟨_, _, (path j hj g (part i)).1, .inl (o.valid.placement _), fun z hz => ?_⟩)
    rw [← hz]; exact ⟨rfl, rfl⟩
  have right : Voyage s e M q' q n₂ n₂ (b.dock e v) (deploy e b.reg v) 0 := by
    refine Voyage.jobs_sealed o.valid hv (fun j hj g i =>
      ⟨_, _, (path j hj g ((acts i).bins.mp (part i))).2, .inr (o.valid.placement _),
        fun z hz => ?_⟩)
    rw [← hz]; exact ⟨rfl, rfl⟩
  rw [b.ticks _ hl] at ha len
  subst n
  have mid := b.exposed o hl hu hv acts part ha
  exact (((left.seq mid).seq right).payoff (by rw [add_zero, zero_add])).mono (by omega)

/-! ## Whole jobs -/

theorem delta_subtype (P : ι → Prop) [DecidablePred P] (he : ∀ i, ¬ P i → u i = v i) :
    b.gauge o (fun i : Subtype P => v i.val) - b.gauge o (fun i : Subtype P => u i.val)
      = b.gauge o v - b.gauge o u := by
  funext j Y
  simp only [Pi.sub_apply, gauge, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  conv => rhs; rw [← Fintype.sum_subtype_add_sum_subtype P]
  refine (add_eq_left.mpr (Finset.sum_eq_zero ?_)).symm
  intro i _
  rw [he _ i.property, sub_self]

theorem event
    (domain : ∀ j, e.token j = M.token → j.2 ∈ b.domain)
    (hl : evt.Legal s.job)
    (hu : Job.Good s.job M.D M.track u)
    (hv : Job.Good s.job M.D M.track v)
    (acts : ∀ i, evt.Acts s.job M.D (u i) (v i)) :
    Pays s e M [.call (b.call M.token evt)] (deploy e b.reg u) (deploy e b.reg v)
      (b.gauge o v - b.gauge o u) := by
  classical
  let P i := (u i).bin ∈ evt.bins
  have wait i : ¬ P i → u i = v i := (acts i).wait
  apply Pays.split (splitJobs α P)
  · intro p q n hd
    have idle := hu.subtype (fun i => ¬ P i) (fun _ _ he => by unfold P; rw [he]; exact id)
    refine Voyage.mono (Voyage.endpoints (Voyage.jobs_wait (reg := b.reg)
      o.valid idle ?_) ?_) (Nat.le_mul_of_pos_left n (by decide))
    · intro j _ g i
      exact Env.Called.wait hd.runs.2 _ (fun h => i.property h.2)
    · intro j _ z
      refine ⟨rfl, ?_⟩
      change deploy e b.reg u j (z.1, z.2.val) = deploy e b.reg v j (z.1, z.2.val)
      rw [deploy, deploy, wait _ z.2.property]
  · have hu' := hu.subtype P (fun _ _ he => by unfold P; rw [he]; exact id)
    have hv' := hv.subtype P (fun i j he hi => (acts j).bins.mpr (by
      rw [← he]; exact (acts i).bins.mp hi))
    exact (b.participants o domain hl hu' hv' (fun i => acts i.val)
      (fun i => i.property)).payoff (b.delta_subtype o P wait)

/-- Voyage through a batch of jobs. -/
public theorem pays {evts : List (Job.Event c.lanes)}
    (domain : ∀ j, e.token j = M.token → j.2 ∈ b.domain)
    (hl : ∀ evt ∈ evts, evt.Legal s.job)
    (hp : Job.Played s.job M.D M.track evts u v) :
    Pays s e M (b.program M.token evts) (deploy e b.reg u) (deploy e b.reg v)
      (b.gauge o v - b.gauge o u) := by
  induction hp with
  | nil => rw [sub_self]; exact .nil
  | cons hu acts tail ih =>
    obtain ⟨hl, hr⟩ := List.forall_mem_cons.mp hl
    exact ((b.event o domain hl hu tail.start acts).seq (ih hr)).payoff (by
      rw [add_comm, sub_add_sub_cancel])

end Batch

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Exec
