module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamLamp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler.MacroAdmit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Pass.SeamCorrect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.SeamSeed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Solve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run.Scaling -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Existence of polarized seam waves

Result `seam`. Given macro settings including a good clock and coupler,
we build a book of polarized waves through short time slabs around seams.
See ESplice. Here we assemble
the columns into `Page`s (one per seam time and tile), then a book:

* Trim wave amplitudes in time (at the ends of the slab).
  Currents are tame and have short support.
* `Stock`: desired amplitude and residual bounds on a column, and
  displacement prescription if Start (all before trimming).
  Gives `Book.WorksAt` after trimming.
* Start columns directly by the WKB twin solve.
* Polarized columns by `Profile.correct`; add companion copy (response
  or zero). Each block and copy gives a lit leaf:
  `Filled` + `Lead` properties give the special properties
  (constraint, pure gauge) and display at any test sight.
* Issue a page at this time and tile; finally collect all pages by saturation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open scoped Price

-- begin internal

section
variable [Epoch]

/-!
## Book assembly by tile
-/

private structure Page (k : Shape) where
  amp : Fiber k → k.Field
  ink : (b : k.Pair) → Ink k b

namespace Page
variable {R : Region} {k : Shape}

/-- Assemble a book. -/
private def book [Cur] (f : ℝ × R.Tile → Page k) : LitBook R k where
  amp a := (f (a.s, a.tile)).amp a.fiber
  palette := palette R k
  ink s j := (f (s, j)).ink

/-- Requirements at a single tile. -/
private structure Fit (c : Clock) (C : ℋ (Coupler k)) (m : ℝ) (s : ℋ ℝ) (j : ℋ R.Tile)
    (p : ℋ (Page k)) : Prop where
  works (i : Fiber k) : Book.WorksAt c C (book (fun _ => p)).toBook ⟨s, j, i⟩ m
  lit (b : k.Pair) : Leaf.Lit c.d m (palette R k) ((book (fun _ => p)).leaf s j b)

end Page

namespace Pass
open scoped Dominance

variable {R : Region} (A : Pass R) {k : Shape}

open Filter Topology ER
open Ep (K)

/-! ## Trimming the ends -/

private def veil [Cur] : X 4 → ℝ :=
  R.cut (A.s - 9.5*A.c.d) - R.cut (A.s + 9.5*A.c.d)

private theorem thin : Ev (R.h < A.c.d / 4) := by
  unfold Region.h
  dominance only [A.good.d_mag, R.mesh_pos, A.c.eventual]

variable {x : ℋ (X 4)}

private theorem veil_in (hx : A.time 9 x) : Ev (A.veil =ᶠ[𝓝 x] 1) := by
  evt [hx, A.thin] with hx w
  rw [veil, ← sub_zero (1 : X 4 → ℝ)]
  exact (R.cut_right (by price +defeq only [hx, w, A.c.pos])).sub
    (R.cut_left (by price +defeq only [hx, A.c.pos]))

private theorem veil_out (hx : Ev (x ∉ A.lot.all)) : Ev (A.veil =ᶠ[𝓝 x] 0) := by
  evt [hx, A.thin] with hx w
  change ¬ (A.s - 10*A.c.d < x 0 ∧ x 0 < A.s + 10*A.c.d) at hx
  unfold veil
  rcases not_and_or.mp hx with l | r
  · rw [← sub_self (0 : X 4 → ℝ)]
    exact (R.cut_left (by price only [l, A.c.pos])).sub
      (R.cut_left (by price only [l, A.c.pos]))
  · rw [← sub_self (1 : X 4 → ℝ)]
    exact (R.cut_right (by price only [r, w, A.c.pos])).sub
      (R.cut_right (by price only [r, w, A.c.pos]))

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Narrow (b : ℝ) (v : ℋ (X 4 → F)) := WKB.Pack K Set.univ A.lot.tube R.mesh b v

private def trim [Cur] (v : X 4 → F) (x : X 4) := A.veil x • v x

private theorem trim_in (v : ℋ (X 4 → F)) (hx : A.time 9 x) :
    Ev (A.trim v =ᶠ[𝓝 x] v) := by
  evt [A.veil_in hx] with e
  filter_upwards [e] with y hy
  rw [trim, hy, Pi.one_apply, one_smul]

private theorem trim_out (v : ℋ (X 4 → F)) (hx : Ev (x ∉ A.lot.all)) :
    Ev (A.trim v =ᶠ[𝓝 x] 0) := by
  evt [A.veil_out hx] with e
  filter_upwards [e] with y hy
  rw [trim, hy, Pi.zero_apply, zero_smul]
  rfl

private theorem narrow {b : ℝ} {v : ℋ (X 4 → F)} (h : A.Amp b v) :
    A.Narrow b (A.trim v) := by
  constructor
  · intro x _
    by_cases hx : Ev (x ∈ A.lot.all)
    · have t : K.Tame x R.mesh 0 A.veil := (R.tame_cut ..).sub (R.tame_cut ..)
      simpa only [zero_add] using! t.smul (h.tame x hx)
    · exact Scale.Tame.zero.congr (A.trim_out v (Ev.not_iff.mpr hx))
  · intro x _ off
    by_cases hx : Ev (x ∈ A.lot.all)
    · evt [h.localize x hx off] with e
      filter_upwards [e] with y hy
      rw [trim, hy, Pi.zero_apply, smul_zero]
    · exact A.trim_out v (Ev.not_iff.mpr hx)

end

private theorem time_mono (hx : A.time 8 x) : A.time 9 x := by
  evt [hx]
  price only [hx, A.c.pos]

private def view : View K (X 4) := View.of K {x | |x 0 - A.s| ≤ 8*A.c.d}

section
variable {ι : Type} [Fintype ι]

private theorem wave_in (v : ℋ (X 4 → ι → ℂ)) (hx : A.time 9 x) :
    Ev (A.wave (A.trim v) =ᶠ[𝓝 x] A.wave v) := by
  evt [A.trim_in v hx] with e
  filter_upwards [e] with y hy
  simp only [wave, WKB.wave, hy]

private theorem wave_pack {b : ℝ} {v : ℋ (X 4 → ι → ℂ)} (h : A.Narrow b v) :
    WKB.Pack K Set.univ A.lot.tube A.m b (A.wave v) := by
  simpa only [zero_add] using!
    (h.mono A.mpm le_rfl).smul
      (fun _ _ ht => A.slim.carrier (A.slim.core_tube ht) A.mag.bd A.mpm)

end

private theorem view_sub : A.view.Sub (WKB.slab K A.lot) :=
  fun _ h => ⟨A.span (r := 8) h (by norm_num), Gauge.Dom.refl⟩

/-! ## Currents -/

variable {C : ℋ (Coupler k)}

private theorem off (g : Coupler.Good R C) (x : ℋ (X 4)) (hx : Ev (x ∈ A.lot.tube)) :
    K.Tame x R.mesh 0 (C.back R).off := by
  have safe := A.safe_zone (A.slim.zone (A.slim.core_tube hx))
  exact (g.tame _ (A.good.scope.margin.mul (by norm_num) (by norm_num)) x safe).1.weaken
    (soft R) le_rfl

private theorem twin (g : Coupler.Good R C) (hx : Ev (x ∈ A.lot.tube)) :
    K.Tame x A.m 0 (C.back R) :=
  (((A.pilot k).tame x (A.slim.zone (A.slim.core_tube hx))).prodMk (A.off g x hx)).weaken
    A.mpm le_rfl

private def current [Cur] (C : Coupler k) (v : k.Field) : k.Field :=
  (C.back R).comm (R.cut A.s) (A.wave v)

section
variable {v : ℋ k.Field} (h : A.Narrow (2*A.m) v)
include h

private theorem current_out (hx : Ev (x ∉ A.lot.tube)) :
    Ev (A.current C v =ᶠ[𝓝 x] 0) := by
  evt [(A.wave_pack h).localize x (.all trivial) hx] with e
  filter_upwards [e.eventually_nhds] with y ey
  exact Twin.comm_eq_zero _ _ ey

private theorem current_tame (g : Coupler.Good R C) :
    K.Tame x A.m (100*A.m) (A.current C v) := by
  by_cases hx : Ev (x ∈ A.lot.tube)
  · have p := A.twin g hx
    have q := (A.wave_pack h).tame x (.all trivial)
    have r := (R.tame_cut A.s x).weaken A.mpm le_rfl
    refine (((r.smul q).act p).weaken le_rfl ?_).sub ((r.smul (q.act p)).weaken le_rfl ?_) <;>
      price only [A.mpm, R.mesh_pos]
  · exact Scale.Tame.zero.congr (A.current_out h (Ev.not_iff.mpr hx))

private theorem current_short :
    Ev (∀ x, A.current C v x ≠ 0 →
      x 0 ∈ Set.Icc A.s (A.s + R.h) ∧ dist x A.a.pt ≤ K.val ^ (-0.9 * R.mesh)) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have ht : Ev (x ∈ A.lot.tube) := by
    by_contra ex
    exact Ev.not_iff.mp hx ((A.current_out (C := C) h (Ev.not_iff.mpr ex)).mono
      fun e => e.self_of_nhds)
  have q := (A.wave_pack h).tame x (.all trivial)
  have it : Ev (x 0 ∈ Set.Icc A.s (A.s + R.h)) := by
    evt [hx, q.smooth] with hx hu
    constructor
    · exact le_of_not_gt fun e =>
        hx (Twin.comm_eq_zero_of_const _ (R.cut_left e) (hu.lower le_top))
    · exact le_of_not_gt fun e =>
        hx (Twin.comm_eq_zero_of_const _ (R.cut_right e) (hu.lower le_top))
  have b : K.Bd (-R.mesh) (x 0 - A.s) := by
    apply Scale.Bd.of_le
    evt [it]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr it.1)]
    exact sub_le_iff_le_add'.mpr it.2
  simp only [dist_eq_norm]
  exact it.and (A.good.tube_short A.half A.pos ht b _ (by price only [R.mesh_pos]))

end

/-! ## Stock before trimming; basic promises after trimming -/

private def resid [Cur] (C : Coupler k) (v : k.Field) :=
  (C.back R).act (A.wave v)

private theorem resid_in (v : ℋ k.Field) (hx : A.time 8 x) :
    Ev (A.resid C v =ᶠ[𝓝 x] A.resid C (A.trim v)) := by
  evt [A.wave_in v (A.time_mono hx)] with e
  filter_upwards [e.eventually_nhds] with y ey
  exact Twin.act_congr _ (EventuallyEq.symm ey)

-- `Atom.Start` for a fixed fiber

private def Start (i : Fiber k) := ∃ j, i = .inl j

private structure Stock (C : ℋ (Coupler k)) (i : Fiber k) (v : ℋ k.Field) : Prop where
  amp : A.Amp (2*A.m) v
  initial : Ev (∀ j, i = .inl j → ∀ y,
    A.wave v (X.cons A.s y) = Pi.single j (R.grid.euAtom A.tile y))
  null_start : Start i → A.Null (A.resid C v)
  tiny : ¬ Start i → A.Tiny (A.resid C v)

private theorem works {i : Fiber k} {v : ℋ k.Field} (g : Coupler.Good R C)
    (s : A.Stock C i v) :
    Book.WorksAt A.c C ⟨fun _ => A.trim v⟩ ⟨A.s, A.tile, i⟩ A.m := by
  have n := A.narrow s.amp
  have p : 2*A.m ≤ 100*A.m := by price only [A.mpm, R.mesh_pos]
  have null_start (hi : Start i) : A.view.Null (A.resid C (A.trim v)) :=
    ((s.null_start hi).restrict A.view_sub).germ fun _ hx => A.resid_in v hx
  refine ⟨n.weaken p, fun x => ((A.wave_pack n).weaken p).tame x (.all trivial),
    fun _ => A.current_tame n g, A.current_short n, ?_, ?_, ?_⟩
  · have init : Ev (∀ y, A.wave (A.trim v) (X.cons A.s y) = A.wave v (X.cons A.s y)) := by
      refine Ev.forall_iff.mpr fun y => (A.wave_in v ?_).mono fun e => e.self_of_nhds
      evt []
      change |A.s - A.s| ≤ _
      rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) A.c.pos.le
    evt [init, s.initial] with t h
    exact fun j e y => (t y).trans (h j e y)
  · intro x q hx hq
    by_cases hi : Start i
    · exact ((null_start hi).bd _).of_val x hx
    · have b := s.tiny hi x (A.time_mono hx) q (hq.mono fun h => h.resolve_left hi)
      exact (b.mono (by price only [A.mpm, R.mesh_pos])).congr
        ((A.resid_in v hx).mono fun e => e.self_of_nhds)
  · intro h
    exact null_start (h.exists.choose_spec)

/-! ## Start columns -/

private def jump [Cur] (j : Twin.Idx k.Idx) (y : X 3) : Twin.Idx k.Idx → ℂ :=
  Pi.single j (R.grid.bump A.tile.1 y : ℂ)

private theorem jump_seed (j : Twin.Idx k.Idx) :
    WKB.Seed K A.lot R.mesh 0 (A.jump j) := by
  let L : ℝ →L[ℝ] Twin.Idx k.Idx → ℂ :=
    (ContinuousLinearMap.single ℝ _ j).comp Complex.ofRealCLM
  refine A.slim.seed (fun y _ => (A.bump_tame y).clm L) ?_
  intro y hy
  evt [hy]
  have e : R.grid.bump A.tile.1 y = 0 := by
    by_contra n
    exact hy (A.bump_box n)
  simp [jump, e]

private theorem tone : Ev (∀ y,
    WKB.carrier A.lot.φ A.a.M (X.cons A.s y) * R.grid.bump A.tile.1 y =
      R.grid.euAtom A.tile y) := by
  refine Ev.forall_iff.mpr fun y => ?_
  by_cases h : Ev (R.grid.bump A.tile.1 y = 0)
  · evt [h]
    simp [h, Grid.euAtom]
  have hy : Ev (y ∈ A.lot.D) := (Ev.not_iff.mpr h).mono fun h => A.bump_box h
  have e := A.slim.plane_self A.slim.seam (A.slim.label_near hy) A.slim.p_ne
  evt [e, A.pos] with e p
  change A.lot.φ (X.cons A.s y) = _ at e
  have m : A.a.M • A.lot.p = Torus.lat A.tile.2 := smul_inv_smul₀ p.ne' _
  rw [WKB.carrier, e, mul_assoc, ← Complex.ofReal_mul, ← smul_eq_mul A.a.M,
    ← dotProduct_smul, m, Grid.euAtom, Torus.wave, dotProduct_comm]

private theorem wave_zero {ι : Type} [Cur] : A.wave (ι := ι) 0 = 0 := by
  funext x
  simp [wave, WKB.wave]

private theorem seed_start (g : Coupler.Good R C) (j : Twin.Idx k.Idx) :
    ∃ v : ℋ k.Field, A.Stock C (.inl j) v := by
  obtain ⟨v, h, e, n, _⟩ := WKB.solve_twin (P := C.back R) (A.pilot k) (A.off g)
    A.mag A.gap le_rfl (A.jump_seed j) WKB.Pack.zero
  refine ⟨v, h.weaken (by price only [A.mpm, R.mesh_pos]), ?_, ?_, fun hi => (hi ⟨j, rfl⟩).elim⟩
  · evt [e, A.tone] with e t
    intro j' hj y
    cases hj
    have eq : v (X.cons A.s y) = A.jump j y := congrFun e y
    rw [wave, WKB.wave, eq, jump, ← t]
    funext i
    by_cases hi : i = j <;> simp [hi]
  · intro _
    change A.Null (A.resid C v - A.wave 0) at n
    simpa only [wave_zero, sub_zero] using n

/-! ## Adding the companion copy -/

private theorem tiny_pair {u : ℋ k.Field}
    (h : A.Tiny (Twin.row false u)) (h' : A.Tiny (Twin.row true u)) : A.Tiny u := by
  intro x hx q v
  refine .of_dom (.pi ?_)
  rintro ⟨(_|_), i⟩
  · exact (h x hx q v).dom.clm (.proj i)
  · exact (h' x hx q v).dom.clm (.proj i)

private theorem resid_second [Cur] (C : Coupler k) (v : X 4 → k.Idx → ℂ) :
    A.resid C (Twin.join 0 v) = Twin.join 0 (Twin.single (waveEq R k) (A.wave v)) := by
  have z : Twin.row false (A.wave (Twin.join 0 v)) = 0 := A.wave_zero
  rw [resid, Twin.act, z]
  simp only [Wave.Coeff.acc_zero, Twin.single_zero, ← Pi.zero_def, sub_zero]
  rfl

private theorem companion {v : ℋ (X 4 → k.Idx → ℂ)} (g : Coupler.Good R C)
    (h : A.Amp A.m v) (t : A.Tiny (Twin.single (waveEq R k) (A.wave v))) (c : Bool) :
    ∃ w : ℋ k.Field,
      A.Amp (2*A.m) w ∧ A.Tiny (A.resid C w) ∧
      ∀ [Cur], Twin.row c w = v ∧ (c = true → Twin.row false w = 0) := by
  have h2 := h.weaken (show _ ≤ 2*A.m by price only [A.mpm, R.mesh_pos])
  cases c
  · obtain ⟨z, hz, _, n, _⟩ := WKB.solve_second (P := C.back R) (A.pilot k) (A.off g)
      A.mag A.gap h WKB.Pack.zero WKB.Pack.zero
    refine ⟨Twin.join v z, h2.twinJoin (hz.weaken (by price only)), A.tiny_pair t ?_,
      fun [_] => ⟨rfl, by simp⟩⟩
    intro x hx q _
    change A.Null (Twin.row true (A.resid C (Twin.join v z)) - A.wave 0) at n
    simp only [wave_zero, sub_zero] at n
    exact (n.bd _).of_val x (A.span hx (by norm_num))
  · refine ⟨Twin.join 0 v, WKB.Pack.zero.twinJoin h2, ?_, fun [_] => ⟨rfl, fun _ => rfl⟩⟩
    simp only [resid_second]
    refine A.tiny_pair ?_ t
    exact fun _ _ _ _ => Scale.Bd.zero

private theorem column {b : k.Pair} (g : Coupler.Good R C)
    (i : Slot k b) {u : ℋ (X 4 → RootV k (ofLex b).2)}
    (h : A.Profile k (ofLex b).2 u) :
    ∃ w : ℋ k.Field, ∃ z : ℋ (X 4 → Four ℂ),
      A.Stock C (.inr ⟨b, i⟩) w ∧
      A.Filled k (ofLex b).2 u (Twin.row (ofLex b).1 w) z ∧
      ((ofLex b).1 = true → ∀ [Cur], Twin.row false w = 0) := by
  obtain ⟨v, z, f⟩ := h.correct
  obtain ⟨w, a, t, r⟩ := A.companion g f.amp f.tiny (ofLex b).1
  have e [Cur] := r.1
  refine ⟨w, z, ⟨a, .all (by simp), ?_, fun _ => t⟩, by simpa only [e], fun p => r.2 p⟩
  simp [Start]

/-! ## Leaf: all columns of a block -/

private theorem linC_germ [Cur] {v w : X 4 → Ten ℂ} {x : X 4} (h : v =ᶠ[𝓝 x] w) :
    linC R v =ᶠ[𝓝 x] linC R w := by
  filter_upwards [h.eventually_nhds] with y e
  exact linC_congr R e

private theorem read_germ [Cur] (b : k.Block) {v v' : X 4 → k.Idx → ℂ}
    {z z' : X 4 → Four ℂ} {x : X 4} (e : Basis2 ℝ)
    (hv : v =ᶠ[𝓝 x] v') (hz : z =ᶠ[𝓝 x] z') :
    readBlock R k b v z e x = readBlock R k b v' z' e x := by
  induction k, b using Shape.visit
  · exact hv.self_of_nhds
  · exact hv.self_of_nhds
  · exact linC_congr R hv
  · exact congrArg (Raw.readTT (fun i j => (e i j : ℂ))) hv.self_of_nhds
  · exact hz.self_of_nhds

private theorem preserve_null {v : ℋ (X 4 → Ten ℂ)} (h : A.Null (linC R (A.wave v))) :
    A.view.Null (linC R (A.wave (A.trim v))) :=
  (h.restrict A.view_sub).germ fun _ hx =>
    (A.wave_in v (A.time_mono hx)).mono fun e => (linC_germ e).symm

private theorem preserve_pure {v : ℋ (X 4 → Ten ℂ)} {z : ℋ (X 4 → Four ℂ)}
    (h : Ev (Set.EqOn (A.wave v) (lie R (A.wave z)) A.lot.all)) :
    Ev (Set.EqOn (A.wave (A.trim v)) (lie R (A.wave (A.trim z)))
      {x | |x 0 - A.s| ≤ 8*A.c.d}) := by
  refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
  have t := A.time_mono hx
  evt [A.wave_in v t, A.wave_in z t, A.span t (by norm_num), h] with p q r h
  rw [p.self_of_nhds, h r, lie_congr R q]

/-- Data leading to a leaf: profiles, twin column and potential gauge vector amplitudes,
before trimming. -/
private structure Side (k : Shape) (b : k.Pair) where
  u : Slot k b → X 4 → RootV k (ofLex b).2
  w : Slot k b → k.Field
  z : Slot k b → X 4 → Four ℂ

variable {b : k.Pair}

private def leaf [Cur] (s : Side k b) : Leaf R k b where
  s := A.s
  tile := A.tile
  amp i := A.trim (s.w i)
  ink := ⟨A.lamp k b s.u, fun i => A.trim (s.z i)⟩

/-- Each column meets the extra requirements beyond Stock. -/
private structure Bright (s : ℋ (Side k b)) : Prop where
  lead : A.Lead k (ofLex b).2 s.u
  column (i : Slot k b) : A.Filled k (ofLex b).2 (s.u i) (Twin.row (ofLex b).1 (s.w i)) (s.z i)
  zero (i : Slot k b) : (ofLex b).1 = true → ∀ [Cur], Twin.row false (s.w i) = 0

private theorem bright (b : k.Pair) (g : Coupler.Good R C) :
    ∃ s : ℋ (Side k b), A.Bright s ∧ ∀ i, A.Stock C (.inr ⟨b, i⟩) (s.w i) := by
  obtain ⟨u, l⟩ := A.exists_lead k (ofLex b).2
  choose w z st col zero using fun i => A.column (b := b) g i (l.profile i)
  exact ⟨⟨u, fun i => w i, fun i => z i⟩, ⟨l, col, zero⟩, st⟩

private theorem special {b : k.Block} {c : Bool} {s : ℋ (Side k (k.pair c b))}
    (h : A.Bright s) :
    Leaf.special A.c.d A.m c k b (A.leaf s) := by
  induction k, b using Shape.visit <;> try exact trivial
  · exact ⟨fun i => A.preserve_null (h.column i).purity.2,
      fun i x => (A.narrow (h.column i).purity.1).tame x (.all trivial)⟩
  · exact ⟨fun i => A.preserve_null (h.column i).purity.2.1,
      fun i => A.narrow (h.column i).purity.1,
      Filter.eventually_all.mpr fun i => A.preserve_pure (h.column i).purity.2.2⟩

section
variable {s : ℋ (Side k b)}

private theorem focus {z : ℋ Sight} (hz : Ev ((A.leaf s).Test A.c.d z)) : A.Focus z where
  time := hz.mono fun h => h.time
  ray := hz.mono fun h => h.ray
  screen := hz.mono fun h => h.screen
  size := .of_le (hz.mono fun h => h.size)
  near := .of_le (hz.mono fun h => by rw [← dist_eq_norm]; exact h.near)

variable (h : A.Bright s)
include h

private theorem lead_off (i : Slot k b) {e : ℋ (Basis2 ℝ)}
    (hx : A.time 9 x) (he : K.Bd blur e) :
    K.Bd (-A.m) ((A.leaf s).read i e x - A.leading k (ofLex b).2 (s.u i) e x) := by
  refine ((h.column i).lead x e (A.span hx (by norm_num)) he).congr ?_
  evt [A.wave_in (Twin.row (ofLex b).1 (s.w i)) hx, A.wave_in (s.z i) hx] with p q
  exact congrArg (· - _) (read_germ (ofLex b).2 e p.symm q.symm)

private theorem display {z : ℋ Sight} (hz : A.Focus z) :
    Ev ((A.leaf s).Display (palette R k) z) := by
  refine Ev.mp ?_ (Ev.mp (h.lead.backward hz) (Ev.mp (h.lead.forward hz)
    (.all (Leaf.Display.mk (L := A.leaf s) (P := palette R k) (z := z)))))
  refine Filter.eventually_all.mpr fun i => Ev.forall_iff.mpr fun x =>
    Ev.forall_iff.mpr fun y => Ev.forall_iff.mpr fun e => Ev.imp_iff.mpr fun hx =>
      Ev.imp_iff.mpr fun hy => Ev.imp_iff.mpr fun he => ?_
  simp only [dist_eq_norm] at hx hy he
  have dx := Scale.Bd.of_le hx
  have de := Scale.Bd.of_le he
  have xt := A.time_add hz.time (by norm_num : (8 : ℝ) < 9) dx (by price only [R.mesh_pos])
  exact h.lead.reading hz i dx (.of_le hy) de ((A.leaf s).read i e x)
    (A.lead_off h i xt (by dominance only [de, hz.size, A.scale.1, R.mesh_pos]))

private theorem lit : Leaf.Lit A.c.d A.m (palette R k) (A.leaf s) := by
  refine ⟨?_, A.special h,
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hz => A.display h (A.focus hz),
    fun _ hz => h.lead.bound (A.focus hz)⟩
  intro p
  evt []
  intro i
  change A.wave (A.trim (Twin.row false (s.w i))) = 0
  rw [h.zero i p]
  have n : A.trim (0 : X 4 → k.Idx → ℂ) = 0 := by funext x; simp [trim]
  rw [n, wave_zero]

end

/-! ## The page for this tile -/

private theorem issue (g : Coupler.Good R C) :
    ∃ p : ℋ (Page k), Page.Fit A.c C A.m A.s A.tile p := by
  choose v hv using A.seed_start g
  choose s hs h using fun b => A.bright b g
  let raw : ℋ (Fiber k → k.Field) := Sum.elim (fun j => v j) fun i => (s i.1).w i.2
  refine ⟨⟨fun i => A.trim (raw i), fun b => (A.leaf (s b)).ink⟩,
    ?_, fun b => A.lit (hs b)⟩
  intro i
  have stk : A.Stock C i (raw i) := by
    rcases i with j | ⟨b, i⟩
    · exact hv j
    · exact h b i
  cases A.works g stk
  -- Transport the properties one by one: only the amplitude for this fiber matters.
  constructor <;> assumption

end Pass
end

/-!
## Collecting pages into a book

Select by saturation on `Page.Fit` itself, using the clipped magnitude exponent
from `Run.Sat`. In the needed working range that exponent is the true one
and the selection works (thanks to `Pass.issue`).
-/

section
open scoped Sat.Tactic
open Ep (K)
open Scaling
variable [Epoch] {R : Region} {k : Shape}

attribute [local sat_rule] satBd satTame

variable {Z : ℋ (Type*)} {μ : (ℋ Z) → ℝ}

@[local sat_rule]
private theorem leaf_sat
    (hm : ∀ a b, Sat fun z : ℋ Z => Test a b (μ z))
    (d : ℋ ℝ) (rep : Bool) (k : Shape) (b : k.Block)
    {L : (ℋ Z) → ℋ (Leaf R k (k.pair rep b))}
    (hL : Ptwise L) :
    Sat fun z : ℋ Z => Leaf.special d (μ z) rep k b (L z) := by
  cases k, b using Shape.visit <;> simp only [Leaf.special, Shape.visit] <;> sati

-- Saturating `WorksAt.error`: only need to test rational accuracies.

@[local sat_rule]
private theorem error_sat
    {E : Type} [Norm E] (r : ℋ ℝ)
    {p₀ p₁ : (ℋ Z) → ℋ Prop} {x : (ℋ Z) → ℋ (X 4)} {y : (ℋ Z) → ℋ E}
    (hm : ∀ a b, Sat fun z : ℋ Z => Test a b (μ z))
    (hp₀ : Ptwise p₀) (hp₁ : Ptwise p₁) (hx : Ptwise x) (hy : Ptwise y) :
    Sat fun z : ℋ Z =>
      ∀ q : ℝ, Ev (p₀ z) → Ev (p₁ z ∨ R.Vac R.host (x z) r q) → K.Bd (q + μ z) (y z) := by
  have : Sat fun z : ℋ Z =>
      ∀ q : ℚ, Ev (p₀ z) → Ev (p₁ z ∨ R.Vac R.host (x z) r q) → K.Bd (q + μ z) (y z) := by sati
  refine this.iff fun z => ⟨?_, fun h q => h q⟩
  intro h q h₀ h₁ c hc
  obtain ⟨s, hs, hs'⟩ := exists_rat_btwn (lt_sub_iff_add_lt.mpr hc)
  refine h s h₀ ?_ c (lt_sub_iff_add_lt.mp hs')
  evt [h₁]
  have le := Real.rpow_le_rpow_of_exponent_le K.one_lt.le hs.le
  exact h₁.imp_right fun v x hx => (v x hx).imp (·.trans le) (·.trans le)

@[local sat_rule]
private theorem works_sat (hm : ∀ a b, Sat fun z : ℋ Z => Test a b (μ z))
    (c : Clock) (C : ℋ (Coupler k)) {B : (ℋ Z) → ℋ (Book R k)}
    {a : (ℋ Z) → ℋ (Atom R k)} (hb : Ptwise B) (ha : Ptwise a) :
    Sat fun z : ℋ Z => Book.WorksAt c C (B z) (a z) (μ z) := by
  sati

-- Switch from testing (standard) fibers one by one on a page to
-- testing an internal atom in the assembled book. Sat implies invariant
-- under eventual equality.

private theorem assemble_works (c : Clock) (C : ℋ (Coupler k)) (f : ℋ (ℝ × R.Tile → Page k))
    (a : ℋ (Atom R k)) (m : ℝ)
    (h : Page.Fit c C m a.s a.tile (f (a.s, a.tile))) :
    Book.WorksAt c C (Page.book f).toBook a m := by
  have sat : Sat (fun a' : ℋ (Atom R k) => Book.WorksAt c C (Page.book f).toBook a' m) := by sati
  obtain ⟨i, hi⟩ := Ev.exists_const a.fiber
  exact sat.congr (x := ⟨a.s, a.tile, i⟩)
    (by cases h.works i; constructor <;> assumption)
    (hi.mono fun e => by rw [← e])

set_option backward.isDefEq.respectTransparency.types false in
private theorem collect {c : Clock} {C : ℋ (Coupler k)} (hs : 0 < blur ∧ blur < R.soft)
    (hc : c.Good R) (hC : Coupler.Good R C) (x : ℝ) :
    ∃ B : ℋ (LitBook R k), LitBook.Lit c C x B := by
  have : Nonempty (Page k) :=
    ⟨⟨fun _ => 0, fun _ => ⟨fun _ => .refl _ _, fun _ => 0⟩⟩⟩
  obtain ⟨f, hf⟩ := Sat.selector
    (R := fun (a : ℋ (ℝ × R.Tile)) (p : ℋ (Page k)) =>
      Page.Fit c C (clipped K (R.base/4) (2*x) (len (R.grid.phase a.2).2)) a.1 a.2 p)
    (by sati)
  have h (s : ℋ ℝ) (j : ℋ R.Tile)
      (hpt : Ev (R.safeAt (0.75*c.δ) (X.cons s (R.grid.phase j).1)))
      (m : ℝ) (hm : m ∈ Set.Icc (R.base/4) (2*x))
      (hfq : K.Mag m (len (R.grid.phase j).2)) :
      Page.Fit c C m s j (f (s, j)) := by
    let A : Pass R := ⟨c, hc, m, j, s, hpt, hfq, by price only [hm.1], hs⟩
    have ok := hf (s, j)
    dsimp only at ok
    rw [clipped_eq K _ _ hm hfq] at ok
    exact ok (A.issue hC)

  exact ⟨Page.book f,
    (fun a p m hm g => assemble_works _ _ _ a m (h a.s a.tile p m hm g)),
    palette_bound hc,
    (fun s j b p m hm g => (h s j p m hm g).lit b)⟩

end

-- end internal

open scoped Tactic.Generic

/-- Issue a book with all `LitBook.Lit` properties, working up to
twice exponent `x`. -/
public theorem seam : Usually (
    ∀ (R : Region) (k : Shape) (c : Clock) (C : ℋ (Coupler k)) (x : ℝ),
      c.Good R → Coupler.Good R C →
        ∃ B : ℋ (LitBook R k), LitBook.Lit c C x B) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    intro R k c C x hc hC
    refine collect ?_ hc hC x
    cases R <;> simp only [Region.soft, Region.mesh, Region.base] <;> price only

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
