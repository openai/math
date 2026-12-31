module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearTrace -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.TangencyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugInputAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.ProfileAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Linear augmented flow [V F4–5]

Complex-linear propagation on short slabs in the ambient-state formulation
of `State`, `Linear`. Main results for hosts at each working level:

* existence (`response`), uniqueness on domain (runs: nondegenerate
  slabs) and cost for complex linearized solutions and transported
  states (`prop`); propagation identities and compatibility
  with real data. States are always projected at output but needn't be
  projected at input; the level isn't used in these definitions.
* reduction of parameter smoothness to real inputs.

We track both an input state and a final state of a run. This always
makes sense and yields a linear relation, even on a degenerate interval;
for uniqueness of the final state we only need uniqueness of runs on
*nondegenerate* slabs! Existence comes from the short estimate on real
data (`ShortAPI`): restrict and shift to the desired window, then join real
and imaginary parts.

See also

* `StateAPI`: conversion between field snapshots and ambient states;
* `BasicAPI`: algebra, shifts, linearity of the equations;
* `Join`: global solutions assembled by blocks;
* `PolyAPI`: polynomial bounds for this same flow;
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
noncomputable section

open scoped Price Source.Config

open Set Filter Topology
open Source (Config)

public theorem Feed.shift_cancel {E : Type} (u : Feed E) {s t : ℝ} (h : s + t = 0) :
    (u.shift s).shift t = u := /-impl-/ by
  refine Prod.ext rfl (Prod.ext rfl (funext fun x => congrArg u.force ?_))
  rw [add_assoc, ← X.cons_add, add_comm t s, h, add_zero, X.cons_zero_zero, add_zero]

variable {c : Config} [c.Ready] {p : Play c} (hp : p.Host) {free : Bool} {a b : ℝ}
  {k : ℕ} (hk : Working c k) (hw : p.Window free a b)

namespace Play.Host

include hp

/-- Uniqueness modulo domain, without seam regularity.
Repackage the real uniqueness from `TangencyAPI`. -/
public theorem unique {u : Feed ℝ} {x y : Run c ℝ}
    (hab : a < b) (hw : p.Window free a b) (hu : Source.Valid u.profile)
    (hx : p.LinWith free (Icc a b) u x)
    (hy : p.LinWith free (Icc a b) u y)
    (h₀ : Snap.Agree (p.slice a) (p.linSnap u x a) (p.linSnap u y a)) :
    p.Same (Icc a b) x y := /-impl-/
  hp.linear_unique hab hw hu hx hy h₀

public theorem uniqueC {u : Feed ℂ} {x y : Run c ℂ}
    (hab : a < b) (hw : p.Window free a b)
    (hu : Source.Valid u.re.profile) (hu' : Source.Valid u.im.profile)
    (hx : p.LinWithC free (Icc a b) u x)
    (hy : p.LinWithC free (Icc a b) u y)
    (h₀ : Snap.Agree (p.slice a) (p.linSnapC u x a) (p.linSnapC u y a)) :
    p.Same (Icc a b) x y := /-impl-/ by
  have ht := left_mem_Icc.mpr hab.le
  rw [hp.agree_linSnapC ⟨hu, hu'⟩ hx.reg ht] at h₀
  exact Same.iff.mpr
    ⟨hp.unique hab hw hu hx.1 hy.1 (h₀.1.trans (hp.linSnap_re hu hu' hy.reg ht)),
      hp.unique hab hw hu' hx.2 hy.2 (h₀.2.trans (hp.linSnap_im hu hu' hy.reg ht))⟩

end Play.Host

-- begin internal

/-! ## Segments: the short linear relation

Track a run, its inputs (feed and state) and its output state.
Closed under linear combinations, and under period shifts between
allowed windows. A witness of this relation already ensures the
canonical choices (`response` and `prop`) work; the final state is
uniquely determined.
-/

theorem room : 4*c.W + 1 ≤ mid c := by
  price only [c.wave_sizes]

namespace Play

omit [c.Ready] in
theorem Window.left {t} (h : p.Window free a b) (ht : t ≤ b) :
    p.Window free a t :=
  ⟨ht.trans h.short, h.start⟩

omit [c.Ready] in
theorem AdmitsC.profiles {u} (h : p.AdmitsC k u) :
    Source.Valid u.re.profile ∧ Source.Valid u.im.profile :=
  ⟨h.1.profile, h.2.profile⟩

structure Segment (p : Play c) (k : ℕ) (free : Bool) (a b : ℝ)
    (u : Feed ℂ) (v : State c) (x : Run c ℂ) (w : State c) : Prop where
  hp : p.Host
  hk : Working c k
  hw : p.Window free a b
  hab : a ≤ b
  admits : p.AdmitsC k u
  has : v.Has k
  lin : p.LinWithC free (Icc a b) u x
  reg : p.Reg (Icc a b) (5*c.W) x
  initial : Snap.Agree (p.slice a) (p.linSnapC u x a) v.decode
  final : p.Holds k b (p.linSnapC u x b) w

namespace Segment
variable {v w v' w' : State c}

section
variable {u u' : Feed ℂ} {x y : Run c ℂ} (h : p.Segment k free a b u v x w)
include h

theorem add (h' : p.Segment k free a b u' v' y w') :
    p.Segment k free a b (u+u') (v+v') (x+y) (w+w') := by
  have ha {t} (ht : t ∈ Icc a b) := h.hp.linSnapC_add h.admits.profiles h.lin.reg ht
    h'.admits.profiles h'.lin.reg
  refine ⟨h.hp, h.hk, h.hw, h.hab, h.admits.add h'.admits, h.has.add h'.has,
    h.lin.add h'.lin h.hp (canRead_window h.hp.stage.pos h.hw), h.reg.add h'.reg, ?_, ?_⟩
  · rw [State.decode_add h.hk.five h.has h'.has]
    exact (ha ⟨le_rfl, h.hab⟩).trans (h.initial.add h'.initial)
  · exact (h.final.add h.hp.stage h.hk.five h'.final).congr (ha ⟨h.hab, le_rfl⟩).symm

theorem smul (z : ℂ) :
    p.Segment k free a b (z • u) (z • v) (z • x) (z • w) := by
  have ha {t} (ht : t ∈ Icc a b) := h.hp.linSnapC_smul h.admits.profiles h.lin.reg ht z
  refine ⟨h.hp, h.hk, h.hw, h.hab, h.admits.smul z, h.has.smul z,
    h.lin.smul h.hp (canRead_window h.hp.stage.pos h.hw) z, h.reg.smul z, ?_, ?_⟩
  · rw [State.decode_smul h.hk.five h.has]
    exact (ha ⟨le_rfl, h.hab⟩).trans (h.initial.smul _)
  · exact (h.final.smul h.hp.stage h.hk.five z).congr (ha ⟨h.hab, le_rfl⟩).symm

theorem same (hl : a < b) (hy : p.LinWithC free (Icc a b) u y)
    (h₀ : Snap.Agree (p.slice a) (p.linSnapC u y a) v.decode) :
    p.Same (Icc a b) x y :=
  h.hp.uniqueC hl h.hw h.admits.1.profile h.admits.2.profile h.lin hy
    (h.initial.trans h₀.symm)

theorem finish {d : ℝ} (hd : b ≤ d) (hy : p.LinWithC free (Icc a d) u y)
    (h₀ : Snap.Agree (p.slice a) (p.linSnapC u y a) v.decode) :
    p.Holds k b (p.linSnapC u y b) w := by
  apply h.final.congr
  rcases h.hab.eq_or_lt with rfl | hl
  · exact h.initial.trans h₀.symm
  · have hy' := hy.mono (Icc_subset_Icc_right hd)
    exact h.hp.linSnapC_congr hl h.admits.profiles rfl rfl h.lin.reg hy'.reg
      (h.same hl hy' h₀) ⟨h.hab, le_rfl⟩

theorem canonical :
    p.Segment k free a b u v (p.response free a b u v) w := by
  obtain ⟨hy, hi, hg⟩ := Classical.epsilon_spec (show ∃ y,
    p.LinWithC free (Icc a b) u y ∧
    Snap.Agree (p.slice a) (p.linSnapC u y a) v.decode ∧
    p.Reg (Icc a b) (5*c.W) y from ⟨_, h.lin, h.initial, h.reg⟩)
  exact {h with lin := hy, initial := hi, reg := hg, final := h.finish le_rfl hy hi}

theorem endpoint : p.prop free a b u v = w := by
  unfold Play.prop
  split
  · subst b
    exact (h.hp.stage.holds_project h.hk.five h.has).unique h.hp.stage h.hk.five
      (h.final.congr h.initial)
  · exact h.canonical.final.encode_eq h.hp.stage h.hk.five

theorem trace {j : ℕ} (hj : c.W ≤ j) (hi : j ≤ 4*c.W) (hl : a < b) :
    p.linTraceC p.toStage (Icc a b) j (p.response free a b u v) =
      p.linTraceC p.toStage (Icc a b) j x := by
  have g := h.canonical
  have le : j ≤ 5*c.W := by omega
  exact h.hp.linTraceC_congr hl ((Nat.succ_le_succ hi).trans room) hj (g.reg.lower le)
    (h.reg.lower le) (g.same hl h.lin h.initial)

end

theorem join {u u' : Feed ℝ} {x y : Run c ℝ}
    (h : p.Segment k free a b u.ofReal v x.ofReal w)
    (h' : p.Segment k free a b u'.ofReal v' y.ofReal w') :
    p.Segment k free a b (Feed.join u u') (v + Complex.I • v') (x.join y) (w + Complex.I • w') :=
  h.add (h'.smul Complex.I)

include hw in
theorem shift {u : Feed ℂ} {x : Run c ℂ} {n : ℤ}
    (h : p.Segment k free (a+n*p.L) (b+n*p.L) u v x w) :
    p.Segment k free a b (u.shift (n*p.L)) v (x.shift (n*p.L)) w := by
  have sub : ∀ t ∈ Icc a b, t + (n : ℝ)*p.L ∈ Icc (a+n*p.L) (b+n*p.L) :=
    fun _ ht => ⟨add_le_add_left ht.1 _, add_le_add_left ht.2 _⟩
  refine ⟨h.hp, h.hk, hw, le_of_add_le_add_right h.hab, h.admits.shift _, h.has,
    h.lin.shift h.hp n sub, h.reg.shift h.hp n sub, ?_, ?_⟩
  · rw [h.hp.linSnapC_shift, ← h.hp.stage.echo.int_mul n a]
    exact h.initial
  · rw [h.hp.linSnapC_shift]
    simpa only [Int.cast_neg, neg_mul, add_neg_cancel_right] using h.final.shift h.hp.stage (-n)

end Segment

/-! ## Obtaining segments at bounded cost

From real bounded segments, complexify. Transfer estimates from
a segment to its canonical counterpart using `Segment.trace`.
-/

namespace Host

omit [c.Ready] in
theorem parts_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : Reality E) (h : ∀ x, ‖R.conj x‖ = ‖x‖) (x : E) :
    ‖R.re x‖ ≤ ‖x‖ ∧ ‖R.im x‖ ≤ ‖x‖ := by
  have hd (y : E) : ‖R.re y‖ ≤ ‖y‖ := by
    show ‖(R.re y : E)‖ ≤ _
    rw [R.coe_re, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    have g := norm_add_le y (R.conj y)
    rw [h] at g
    linarith only [g]
  refine ⟨hd x, (hd (-Complex.I • x)).trans ?_⟩
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]

omit [c.Ready] in
theorem parts {d} {v : State c} (hv : v.Bd k d) :
    ∃ r i : State c, r.Real ∧ i.Real ∧ r.Bd k d ∧ i.Bd k d ∧ r + Complex.I • i = v :=
  let X : Space c k := ⟨v, hv.has⟩
  let R := (level c).reality k
  let r : RealSpace c k := R.re X
  let i : RealSpace c k := R.im X
  have h := parts_norm R ((level c).reality_norm) X
  ⟨r.raw, i.raw, r.real, i.real,
    r.val.bd.mono (h.1.trans hv.norm_le), i.val.bd.mono (h.2.trans hv.norm_le),
    congrArg HScale.Space.val (R.re_add_I_im X)⟩

variable (hab : a ≤ b)

omit [c.Ready] in
include hp hw in
theorem shift_exists : ∃ m : ℤ, a + m*p.L ∈ p.block ∧
    p.Window free (a + m*p.L) (a + m*p.L + p.L) := by
  by_cases hf : free = false
  · refine ⟨0, ?_⟩
    rw [hw.start hf, Int.cast_zero, zero_mul, add_zero, zero_add]
    exact ⟨⟨le_rfl, hp.stage.pos.le⟩, ⟨by rw [zero_add], fun _ => rfl⟩⟩
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp.stage.pos a 0).exists
  rw [zsmul_eq_mul, zero_add] at hm
  exact ⟨m, ⟨hm.1, hm.2.le⟩, le_rfl, fun h => (hf h).elim⟩

section
include hp hk hw hab

theorem embed {u : Feed ℝ} {v w : State c} {x : Run c ℝ}
    (hu : p.Admits k u) (hv : v.Has k)
    (hx : p.LinWith free (Icc a b) u x) (hr : p.Reg (Icc a b) (5*c.W) x)
    (hi : Snap.Agree (p.slice a) (p.linSnap u x a).ofReal v.decode)
    (hf : p.Holds k b (p.linSnap u x b).ofReal w) :
    p.Segment k free a b u.ofReal v x.ofReal w :=
  ⟨hp, hk, hw, hab, hu.ofReal, hv, hp.lin_ofReal hx, hr.ofReal,
    (hp.linSnap_ofReal hu.profile hx.reg ⟨le_rfl, hab⟩).trans hi,
    hf.congr (hp.linSnap_ofReal hu.profile hx.reg ⟨hab, le_rfl⟩).symm⟩

variable {move : Bool} {B : Set (X 3)} {M R : ℝ}
variable (ho : move = true → p.CanTune) (hs : p.Short move B k M)
include ho hs

/-- Obtain bounded real solutions on any window from a short estimate. -/
theorem charge_real {u : Feed ℝ} {v : State c}
    (hu : u.Reg (k+500)) (ha : u.Allowed move)
    (hb : u.Bound c B (k+500) R) (hv : v.Bd k R) (hr : v.Real) :
    ∃ (x : Run c ℝ) (w : State c), p.Segment k free a b u.ofReal v x.ofReal w ∧
      w.Bd k (M*R) ∧ (a < b → ‖p.linTrace p.toStage (Icc a b) (4*c.W) x‖ ≤ M*R) := by
  have hm : move = false ∨ move = true := by cases move <;> simp
  have hu : p.Admits k u := ⟨hu, hm.imp ha ho⟩
  obtain ⟨m, hbase, hwin⟩ := hp.shift_exists hw
  obtain ⟨x, hx, hi, hg, ht, he⟩ := hs free _ hbase hwin
    (u.shift (-(m*p.L))) v R (hu.toReg.shift _) ha (hb.shift _) hv hr

  have sub : ∀ s ∈ Icc a b, s + m*p.L ∈ Icc (a+m*p.L) (a+m*p.L+p.L) :=
    fun _ h => ⟨add_le_add_left h.1 _, (add_le_add_left (h.2.trans hw.short) _).trans
      (add_right_comm ..).le⟩
  have hb' := sub _ ⟨hab, le_rfl⟩
  obtain ⟨w, hf, bd⟩ := he _ hb'
  have hi' := Icc_subset_Icc_right (b := a+m*p.L) hb'.2
  have hs' := hp.embed hk (hwin.left hb'.2) hb'.1 (hu.shift _) hv.has
    (hx.mono hi') (hg.mono hi') hi hf
  refine ⟨x.shift (m*p.L), w, ?_, bd, fun hl => ?_⟩
  · rw [← u.ofReal.shift_cancel (neg_add_cancel (m*p.L))]
    exact hs'.shift hw
  · exact (hp.linTrace_shift (lt_add_of_pos_right _ hp.stage.pos) room hl
      (hg.lower (by omega)) m sub).trans ht

/-- Canonical complex segment with estimates. -/
theorem charge {u : Feed ℂ} {v : State c}
    (hu : u.RegC (k+500)) (ha : u.Allowed move)
    (hb : u.Bound c B (k+500) R) (hv : v.Bd k R) :
    p.Segment k free a b u v (p.response free a b u v) (p.prop free a b u v) ∧
    (p.prop free a b u v).Bd k ((M+M)*R) ∧
    (a < b → ‖p.linTraceC p.toStage (Icc a b) (4*c.W) (p.response free a b u v)‖ ≤ (M+M)*R) := by
  obtain ⟨r, i, rr, ri, dr, di, rfl⟩ := parts hv
  obtain ⟨x, g, hx, dg, cx⟩ := hp.charge_real hk hw hab ho hs hu.1
    (fun h => congrArg (Complex.re ∘ ·) (ha h)) hb.re dr rr
  obtain ⟨y, f, hy, df, cy⟩ := hp.charge_real hk hw hab ho hs hu.2
    (fun h => congrArg (Complex.im ∘ ·) (ha h)) hb.im di ri
  have h := hx.join hy
  rw [Feed.join_parts] at h
  rw [h.endpoint, add_mul]
  refine ⟨h.canonical, dg.add ?_, fun hl => ?_⟩
  · simpa only [Complex.norm_I, one_mul] using df.smul Complex.I
  · rw [h.trace (by omega) le_rfl hl, Play.linTraceC_join, Prod.norm_def]
    exact (max_le (cx hl) (cy hl)).trans (le_add_of_nonneg_right dg.nonneg)

end

omit [c.Ready] in
theorem bounded {u} (hu : p.AdmitsC k u) :
    ∃ (B : Set (X 3)) (r : ℝ), Box B ∧ u.Bound c B (k+500) r := by
  obtain ⟨B, r, hB, hr⟩ := hu.1.toReg.bounded c
  obtain ⟨D, s, hD, hs⟩ := hu.2.toReg.bounded c
  have g : (Feed.join u.re u.im).Bound c (B ∪ D) (k+500) _ :=
    (hr.ofReal.widen subset_union_left).add
      ((hs.ofReal.smul Complex.I).widen subset_union_right)
  rw [Feed.join_parts] at g
  exact ⟨_, _, hB.union hD, g⟩

omit [c.Ready] in
theorem move_exists {u} (hu : p.AdmitsC k u) :
    ∃ move : Bool, (move = true → p.CanTune) ∧ u.Allowed move := by
  by_cases h : p.CanTune
  · exact ⟨true, fun _ => h, fun h => by cases h⟩
  · exact ⟨false, fun h => (by cases h), fun _ => funext fun i =>
      Complex.ext
        (congrFun (hu.1.turn.resolve_right h) i) (congrFun (hu.2.turn.resolve_right h) i)⟩

include hp hk hw in
/-- Under plain regularity, obtain the canonical segment (forget estimates). -/
theorem segment (hab : a ≤ b) {u} {v : State c}
    (hu : p.AdmitsC k u) (hv : v.Has k) :
    p.Segment k free a b u v (p.response free a b u v) (p.prop free a b u v) := by
  obtain ⟨B, r, hB, hb⟩ := bounded hu
  obtain ⟨move, ho, ha⟩ := move_exists hu
  obtain ⟨M, _, hs⟩ := hp.short hB hk ho
  exact (hp.charge hk hw hab ho hs ⟨hu.1.toReg, hu.2.toReg⟩ ha
    (hb.mono (le_max_left _ _)) (hv.bd.mono (le_max_right _ _))).1

end Host
end Play

-- end internal

/-! ## Cost and propagator API -/

namespace Play.Host

include hp hk in
/-- A real short estimate implies a complex cost bound with twice the constant. -/
public theorem cost_of_short {B : Set (X 3)} {move : Bool} {M : ℝ}
    (ho : move = true → p.CanTune) (hs : p.Short move B k M) :
    p.Cost move B k (M+M) := /-impl-/ by
  intro free a b hw hab u v r hu ha hb hv
  exact (hp.charge hk hw hab ho hs hu ha hb hv).2

include hp

/-- Linear flow cost, over variable short intervals, including
estimates for low spacetime derivatives. -/
public theorem cost {B : Set (X 3)} (hB : Box B) {k : ℕ} (hk : Working c k)
    {move : Bool} (ho : move = true → p.CanTune) :
    ∃ M, 0 < M ∧ p.Cost move B k M := /-impl-/ by
  obtain ⟨M, hM, hs⟩ := hp.short hB hk ho
  exact ⟨_, add_pos hM hM, hp.cost_of_short hk ho hs⟩

include hk hw

section

variable (hab : a < b) {u : Feed ℂ} {v : State c}
  (hu : p.AdmitsC k u) (hv : v.Has k)
include hab hu hv

/-- Existence of a linearized run with the given inputs. -/
public theorem response :
    let x := p.response free a b u v
    p.LinWithC free (Icc a b) u x ∧
    Snap.Agree (p.slice a) (p.linSnapC u x a) v.decode ∧
    p.Reg (Icc a b) (5*c.W) x := /-impl-/
  let h := hp.segment hk hw hab.le hu hv
  ⟨h.lin, h.initial, h.reg⟩

/-- Characterizes propagation along any solution on this interval,
not just `response`. -/
public theorem holdsC {x : Run c ℂ}
    (hx : p.LinWithC free (Icc a b) u x)
    (h₀ : Snap.Agree (p.slice a) (p.linSnapC u x a) v.decode)
    {t} (ht : t ∈ Icc a b) :
    p.Holds k t (p.linSnapC u x t) (p.prop free a t u v) := /-impl-/
  let _ := hab -- strict windows here for uniformity
  (hp.segment hk (hw.left ht.2) ht.1 hu hv).finish ht.2 hx h₀

end

public theorem responseR (hab : a < b)
    {u : Feed ℝ} {v : State c} (hu : p.Admits k u) (hv : v.Has k) (hr : v.Real) :
    let x := p.responseR free a b u v
    p.LinWith free (Icc a b) u x ∧
    Snap.Agree (p.slice a) (p.linSnap u x a).ofReal v.decode ∧
    p.Reg (Icc a b) (5*c.W) x := /-impl-/ by
  have h := hp.segment hk hw hab.le hu.ofReal hv
  have hi := ((hp.agree_linSnapC h.admits.profiles h.lin.reg
    (left_mem_Icc.mpr hab.le)).mp h.initial).1
  refine ⟨h.lin.1, ?_, h.reg.re⟩
  have g := Snap.agree_real.mpr hi
  rw [State.decode_real hk.five hv hr] at g
  exact g

public theorem holds (hab : a < b)
    {u : Feed ℝ} {v : State c} (hu : p.Admits k u) (hv : v.Has k)
    {x : Run c ℝ} (hx : p.LinWith free (Icc a b) u x)
    (h₀ : Snap.Agree (p.slice a) (p.linSnap u x a).ofReal v.decode)
    {t} (ht : t ∈ Icc a b) :
    p.Holds k t (p.linSnap u x t).ofReal (p.propR free a t u v) := /-impl-/
  (hp.holdsC hk hw hab hu.ofReal hv (hp.lin_ofReal hx)
    ((hp.linSnap_ofReal hu.profile hx.reg (left_mem_Icc.mpr hab.le)).trans h₀) ht).congr
      (hp.linSnap_ofReal hu.profile hx.reg ht)

variable (hab : a ≤ b)
include hab

public theorem prop_real {u : Feed ℝ} {v : State c} (hu : p.Admits k u) (hv : v.Has k)
    (hr : v.Real) : (p.propR free a b u v).Real := /-impl-/ by
  rcases hab.eq_or_lt with rfl | hl
  · have h := hp.stage.holds_project (t := a) hk.five hv
    rw [← State.decode_real hk.five hv hr] at h
    rw [Play.propR, Play.prop, ite_eq_left rfl]
    exact h.real hp.stage hk.five
  · obtain ⟨hx, hi, _⟩ := hp.responseR hk hw hl hu hv hr
    exact (hp.holds hk hw hl hu hv hx hi (right_mem_Icc.mpr hab)).real hp.stage hk.five

section
variable {u : Feed ℂ} {v : State c} (hu : p.AdmitsC k u) (hv : v.Has k)
include hu hv

public theorem prop_has : (p.prop free a b u v).Has k := /-impl-/
  (hp.segment hk hw hab hu hv).final.has

public theorem project_prop :
    p.project b (p.prop free a b u v) = p.prop free a b u v := /-impl-/
  (hp.segment hk hw hab hu hv).final.fixed

public theorem prop_project :
    p.prop free a b u (p.project a v) = p.prop free a b u v := /-impl-/ by
  have h := hp.segment hk hw hab hu hv
  have g := hp.stage.holds_project (t := a) hk.five hv
  exact Segment.endpoint {h with has := g.has, initial := h.initial.trans g.agree}

public theorem prop_add {u' : Feed ℂ} {v' : State c} (hu' : p.AdmitsC k u') (hv' : v'.Has k) :
    p.prop free a b (u+u') (v+v') = p.prop free a b u v + p.prop free a b u' v' := /-impl-/
  ((hp.segment hk hw hab hu hv).add (hp.segment hk hw hab hu' hv')).endpoint

public theorem prop_smul (z : ℂ) :
    p.prop free a b (z • u) (z • v) = z • p.prop free a b u v := /-impl-/
  ((hp.segment hk hw hab hu hv).smul z).endpoint

public theorem prop_split :
    p.prop free a b u v = p.prop free a b u 0 + p.prop free a b 0 v := /-impl-/ by
  rw [← hp.prop_add hk hw hab hu (HScale.has_zero ..) .zero hv, add_zero, zero_add]

/-- Evolution law with frozen readings. -/
public theorem prop_comp (hf : free = true) {t} (ht : t ∈ Icc a b) :
    p.prop free t b u (p.prop free a t u v) = p.prop free a b u v := /-impl-/ by
  subst free
  have h := hp.segment hk hw hab hu hv
  have he := (hp.segment hk (hw.left ht.2) ht.1 hu hv).finish ht.2 h.lin h.initial
  have hw' : p.Window true t b :=
    ⟨hw.short.trans (add_le_add_left ht.1 _), fun h => by cases h⟩
  have hs := Icc_subset_Icc_left (b := b) ht.1
  exact Segment.endpoint
    ⟨hp, hk, hw', ht.2, hu, he.has, h.lin.mono hs, h.reg.mono hs, he.agree, h.final⟩

public theorem prop_shift (hf : free = true) (n : ℤ) :
    p.prop free (a+n*p.L) (b+n*p.L) u v = p.prop free a b (u.shift (n*p.L)) v := /-impl-/ by
  subst free
  let τ := (n : ℝ) * p.L
  have hw' : p.Window true (a+τ) (b+τ) :=
    ⟨(add_le_add_left hw.short τ).trans (add_right_comm ..).le, fun h => by cases h⟩
  have h := hp.segment hk hw' (add_le_add_left hab _) hu hv
  exact (h.shift hw).endpoint.symm

end

public theorem prop_op_of_cost {B : Set (X 3)} {move : Bool} {M : ℝ}
    (hc : p.Cost move B k M) :
    (level c).Op k (level c) k (p.prop free a b 0) M := /-impl-/ by
  refine ⟨fun hx hy => ?_, fun z _ hx => ?_, fun hx => ?_⟩
  · simpa only [add_zero] using hp.prop_add hk hw hab .zero hx .zero hy
  · simpa only [smul_zero] using hp.prop_smul hk hw hab .zero hx z
  · exact (hc free a b hw hab 0 _ _ ⟨.zero, .zero⟩ (fun _ => rfl)
      (Feed.Bound.zero.mono hx.nonneg) hx).1

public theorem prop_op : ∃ M, (level c).Op k (level c) k (p.prop free a b 0) M := /-impl-/ by
  obtain ⟨M, _, hc⟩ := hp.cost .empty hk (move := false) (fun h => by cases h)
  exact ⟨_, hp.prop_op_of_cost hk hw hab hc⟩

omit hw hab

/-- `mono` is the bundled monodromy at any working level. -/
public theorem mono_val (x : Space c k) : (p.mono k x).val = p.mon x.val := /-impl-/ by
  obtain ⟨_, h⟩ := hp.prop_op hk (hp.window false) hp.stage.pos.le
  exact Classical.epsilon_spec (show ∃ L : Space c k →L[ℂ] Space c k,
    ∀ y, (L y).val = p.mon y.val from ⟨h.clm, h.clm_val⟩) x

-- begin internal

omit hp hk in
theorem commute {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : Reality E) (L : E →L[ℂ] E)
    (h : ∀ x : R.real, R.conj (L x) = L x) (x : E) :
    L (R.conj x) = R.conj (L x) := by
  rw [← R.re_add_I_im x, map_add, map_add L, map_add L, map_add,
    map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, h, h,
    R.mem_real.mp (R.re x).property, R.mem_real.mp (R.im x).property]

-- end internal

public theorem mono_conj (x : Space c k) :
    p.mono k (((level c).reality k).conj x) = ((level c).reality k).conj (p.mono k x) := /-impl-/ by
  apply commute
  intro y
  apply HScale.Space.ext
  rw [HScale.reality_conj, hp.mono_val hk]
  change (p.propR false 0 p.L 0 y.val.val).Real
  exact hp.prop_real hk (hp.window false) hp.stage.pos.le .zero y.val.property (RealSpace.real y)

end Play.Host

/-! ## Smooth period dependence via complexification -/

-- begin internal

namespace Play.Host

include hp hk in
theorem step_real {u} (hu : p.Admits k u) (v : RealSpace c k) :
    p.Segment k false 0 p.L u.ofReal v.raw (p.responseR false 0 p.L u v.raw).ofReal
      (p.stepR u v.raw) := by
  have hw := hp.window false
  have hab := hp.stage.pos
  obtain ⟨hx, hi, hg⟩ := hp.responseR hk hw hab hu v.val.property v.real
  exact hp.embed hk hw hab.le hu v.val.property hx hg hi
    (hp.holds hk hw hab hu v.val.property hx hi (right_mem_Icc.mpr hab.le))

variable {j : ℕ}

omit [c.Ready] in
theorem bundle_pair {w w' : State c} (hw : w.Has j) (hw' : w'.Has j) :
    (w + Complex.I • w').bundle j = w.bundle j + Complex.I • w'.bundle j := by
  apply HScale.Space.ext
  rw [State.val_bundle (hw.add (hw'.smul _)), HScale.Space.val_add,
    HScale.Space.val_smul, State.val_bundle hw, State.val_bundle hw']

omit [c.Ready] in
/-- General dependence criterion for merging two real paths (state and trace);
the force enters the real part only. -/
theorem smooth_merge {E F V Y T : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (R : Reality V) {n : ℕ∞}
    {X : E × F × R.real → Y × T} {Z : E × F × V → Y × T × T}
    (h : ∀ f v, CAt n X (0, f, v))
    (hs : ∀ᶠ e in 𝓝 0, ∀ f v, Z (e, f, v) =
      let r := X (e, f, R.re v)
      let i := X (e, 0, R.im v)
      (r.1 + Complex.I • i.1, r.2, i.2))
    (f : F) (v : V) : CAt n Z (0, f, v) := by
  have hi : CAt n (fun z => z) ((0 : E), f, v) := contDiffAt_id
  have r := (h f (R.re v)).chain (f := fun z : E × F × V => (z.1, z.2.1, R.re z.2.2))
    (hi.fst.prodMk (hi.snd.fst.prodMk (CAt.clm hi.snd.snd R.re)))
  have i := (h 0 (R.im v)).chain (f := fun z : E × F × V => (z.1, 0, R.im z.2.2))
    (hi.fst.prodMk (contDiffAt_const.prodMk (CAt.clm hi.snd.snd R.im)))
  refine CAt.congr ((r.fst.add (i.fst.const_smul Complex.I)).prodMk (r.snd.prodMk i.snd)) ?_
  exact (continuous_fst.continuousAt.eventually hs).mono fun z hz => hz z.2.1 z.2.2

end Play.Host

open Play.Host

-- end internal

/-- Smooth linear step: joint dependence of one-period propagation and traces
on (parameter, real external force, complex initial state), at parameter zero.
It suffices to have the analogous dependence for real solutions. As usual,
allow measuring output data at a lower level. -/
public theorem smooth_step_of_real
    {s : Stage} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → Play c} (hp : ∀ᶠ e in 𝓝 0, (p e).Host ∧ (p e).toStage = s)
    {k j : ℕ} (hk : Working c k) (hl : j ≤ k)
    (h : ∀ f v, CAt 10 (fun z : E × Force (forceReg c) × RealSpace c k =>
      let q := p z.1
      let u := Feed.ofForce z.2.1.val
      let x := q.responseR false 0 q.L u z.2.2.raw
      ((q.stepR u z.2.2.raw).bundle j, q.linTrace s s.block (2*c.W) x))
      (0, f, v)) (f : Force (forceReg c)) (v : Space c k) :
    CAt 10 (fun (z : E × Force (forceReg c) × Space c k) =>
      let q := p z.1
      let u : Feed ℂ := (Feed.ofForce z.2.1.val).ofReal
      let x := q.response false 0 q.L u z.2.2.val
      ((q.step u z.2.2.val).bundle j, q.linTraceC s s.block (2*c.W) x))
      (0, f, v) := /-impl-/ by
  refine smooth_merge ((level c).reality k) h ?_ f v
  clear h
  filter_upwards [hp] with e he f v
  rcases he with ⟨host, rfl⟩
  let r : RealSpace c k := ((level c).reality k).re v
  let i : RealSpace c k := ((level c).reality k).im v
  have he : r.raw + Complex.I • i.raw = v.val :=
    congrArg HScale.Space.val (((level c).reality k).re_add_I_im v)
  have hk' : k + 500 ≤ forceReg c := by budget c [hk]
  have hu : (p e).Admits k (Feed.ofForce f.val) :=
    ⟨(show Feed.Reg _ _ from ⟨.zero, _, f.cBd⟩).lower hk', .inl rfl⟩
  have m : (Feed.ofForce f.val).ofReal = Feed.join (Feed.ofForce f.val) 0 := by
    rw [Feed.join, show Feed.ofReal 0 = 0 from rfl, smul_zero, add_zero]
  -- Join step segments: force enters the real part.
  have hx := host.step_real hk hu r
  have hy := host.step_real hk .zero i
  have h := hx.join hy
  rw [he, ← m] at h
  have pos := host.stage.pos
  have hi : 2*c.W ≤ 4*c.W := by omega
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hl
  exact Prod.ext
    ((congrArg (State.bundle · j) h.endpoint).trans
      (bundle_pair (hx.final.has.lower hj') (hy.final.has.lower hj')))
    ((h.trace (by omega) hi pos).trans (Play.linTraceC_join _ _ _))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
