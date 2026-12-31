module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Physics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.CanvasProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Tagged.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalBootExec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecFD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Gate driver settings

Cf. Cs2–3.

Clean station and reading give data for WKB. Basic tests; arc polynomiality; execution.
The cancellation estimate through first order (using corresponding
near-mark points); cost validation. Concludes the driver proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Cc WJ EAlg Ultra Stab Code Param Feas
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open WKB

section Tests

abbrev Shade (g : Hy Gate) (w : Bool) : Prop :=
  Ev (decide (g.kind = .write) = w)

lemma shade (g : Hy Gate) : ∃ w, Shade g w := finite_constant _

variable [Bench] [Scope] [Colors]

section
variable [UIdx] (st : Station) (g : Gate) (c : ℤ)

/-- The V term in the linearized triple defect. -/
def side (S : Slots) : ℝ :=
  let r := Colors.red st g c
  let a := Colors.mark st g c
  if g.kind = .write ∧ S.card = 3 then
    2 * bil (Reduced.psym (bg st g c)) (freq (zeta st g c) S) (r.a • grad r.T a)
  else 0

def gesture (h : ℝ) (s : V 2) (m : Fld) : Setup where
  w := canvas st g c
  h := h
  s := s
  lin := Gauge.lin.mix st g c h m
  tab x n := (Gauge.book n).mix st g c h m x
  den := den st g 0
  b := side st g c

lemma Gauge.mix_poly {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Gauge E) (h : ℝ) (m : Fld) :
    Taylor.IsPoly quadOrder (G.mix st g c h m) :=
  (isPoly_cut ..).add ((isPoly_cut ..).const_smul _)

end

open Tagged (Test TV GoodReal)

/-- Basic symbol tests at a relative position. To test polynomial
data a `Snapshot` at every standard node suffices. -/
structure Snapshot (T : Test driverLvl) (w : Bool) (s : TV Setup) (x : Hy (V 4)) : Prop where
  write : T.On (s.w.write = w)
  h : T.ok 1 s.h
  pow (p : Power) : T.ok (exponent w p) (Complex.ofReal (s.h ^ exponent w p))
  inv (p : Power) : T.ok (-exponent w p) (Complex.ofReal (s.h ^ exponent w p)⁻¹)
  tilt (i : Fin 2) : T.ok 0 (s.s i)
  den {S} : Plays S → T.ok 0 (s.den S)
  den_inv {S} : Plays S → T.ok 0 (Complex.ofReal (s.den S)⁻¹)
  b {S} : Plays S → T.ok 0 (s.b S)
  U (i : Fin 4) : T.ok 0 (s.w.U i x)
  V : T.ok 0 (s.w.V x)
  time : T.ok 0 (s.w.T x)
  linA (i j : Fin 4) : T.ok 0 ((s.lin x).a i j)
  linB (i : Fin 4) (k l : SymIx) : T.ok 0 ((s.lin x).b i k l)
  linC (k l : SymIx) : T.ok 0 ((s.lin x).c k l)
  tab (n : ℕ) (i : Fin n → JetIx4) (k : SymIx) : T.ok 0 (s.tab x n i k)

lemma base_of_snapshot {T : Test driverLvl} {w : Bool}
    {st : TV Station} {g : TV Gate} {c : TV ℤ} {h : TV ℝ} {s : TV (V 2)} {m : TV Fld}
    (test : ∀ x : Hy (V 4), (∀ i : Fin 4, T.ok 0 (x i)) →
      Snapshot T w (gesture st g c h s m) x) :
    Base T w (gesture st g c h s m) := by
  have b := test 0 fun _ => .zero_real
  have n := fun (a : Hy (Multiset (Fin 4))) ha => test (Taylor.node a) (fun i => Tagged.Test.ok.node ha i)
  refine ⟨b.write, b.h, b.pow, b.inv, b.tilt, b.den, b.den_inv, b.b,
    fun i => .of_nodes std_quadOrder (.of_forall ((canvas_shape ..).U i)) (fun a ha => (n a ha).U i),
    .of_nodes std_quadOrder (.of_forall (canvas_shape ..).V) (fun a ha => (n a ha).V),
    .of_nodes (std_quadOrder.map _) (.of_forall (canvas_shape ..).T) (fun a ha => (n a ha).time),
    fun i j => .of_nodes std_quadOrder ?_ (fun a ha => (n a ha).linA i j),
    fun i k l => .of_nodes std_quadOrder ?_ (fun a ha => (n a ha).linB i k l),
    fun k l => .of_nodes std_quadOrder ?_ (fun a ha => (n a ha).linC k l),
    fun j i k => .of_nodes std_quadOrder
      (.of_forall ((((Gauge.book j).mix_poly ..).apply i).apply k))
      (fun a ha => (n a ha).tab j i k)⟩
  all_goals
    refine .of_forall ?_
    intro _ _
    have p := Gauge.lin.mix_poly st g c h m
    have q := p.clm (.snd ..)
  · exact ((p.clm (.fst ..)).apply i).apply j
  · exact (((q.clm (.fst ..)).apply i).apply k).apply l
  · exact ((q.clm (.snd ..)).apply k).apply l

variable [Cal.Device] [Cal.Program] [Built] [Stock] [ColorsOK] [DrumClean]

/-! ## Polynomiality -/

namespace Kine.Mark

variable [Scale] [Fact Scale.Ok] {q : Hy Req} {g : Hy Gate} {m : Hy (ℝ → Fld)}
    (a : Mark q g) (c : Hy ℤ) (h : Hy ℝ)

include a

lemma arc_mix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hm : ReadArc m) (G : Gauge E) (x : Hy (V 4)) :
    APoly (fun t => G.mix (factory q) g c h (m t) x) :=
  .add (.const _) ((APoly.const h).smul ((a.turn_poly c G m hm).apply x))

open Tagged (arcTest arcLift arc_real arc_on)

lemma valid_arc {w : Bool} (wrt : Shade g w) (s : Hy (V 2)) (hm : ReadArc m) :
    Valid (arcTest (by decide)) w (gesture (factory q) g c h s (arcLift m)) := by
  refine (base_of_snapshot (fun x _ => ?_)).valid (fun h => h)
  have l := a.arc_mix c h hm .lin x
  refine ⟨arc_on.mpr (fun _ _ => wrt), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i j => arc_real.mpr ((l.fst.apply i).apply j),
    fun i j k => arc_real.mpr (((l.snd.fst.apply i).apply j).apply k),
    fun i j => arc_real.mpr ((l.snd.snd.apply i).apply j),
    fun n i k => arc_real.mpr (((a.arc_mix c h hm (.book n) x).apply i).apply k)⟩
  all_goals
    intros
    apply arc_real.mpr
    dsimp only [Tagged.arcAt, gesture]
    exact .const _

lemma arc_emit (s : Hy (V 2)) (hm : ReadArc m) {z : Hy (ℝ → Fin 4 → Cell)}
    (p : APoly z) (e : ∀ t : Hy ℝ, Arc t → ∀ i : Fin 4, Cell.Fits {i} (z t i)) :
    let y : Hy (ℝ → Cell) := fun t => (gesture (factory q) g c h s (m t)).emit (z t)
    APoly y ∧ ∀ t : Hy ℝ, Arc t → Cell.Fits Finset.univ (y t) := by
  obtain ⟨w, hw⟩ := shade g
  have b := (a.valid_arc c h hw s hm).emit (d := 0) (z := arcLift z)
    (fun i k => Tagged.good_arc ((p.apply i).apply k) (fun t ht => e t ht i k))
  intro y
  refine ⟨.pi (fun k => ?_), fun _ ht k => (b k).fits_arc ht⟩
  obtain ⟨l, e⟩ := finite_constant k
  have u : APoly (fun t => y t l) := (b l).aPoly
  exact u.congr (fun t _ => e.mono fun e => congrArg (y t) e.symm)

lemma fits_emit (s : Hy (V 2)) {m : Hy Fld} (hm : ReadCost 0 m) {z : Hy (Fin 4 → Cell)}
    (e : ∀ i : Fin 4, Cell.Fits {i} (z i)) :
    Cell.Fits Finset.univ ((gesture (factory q) g c h s m).emit z) :=
  (a.arc_emit c h s ⟨APoly.const m, fun _ _ => hm⟩ (APoly.const z) (fun _ _ => e)).2
    0 (.of_forall (by norm_num))

end Kine.Mark

end Tests

section Execution

/-! ## Execution -/

lemma std_exponent (w : Bool) (b : Power) : Std driverLvl (exponent w b) := by
  cases b <;> simp only [exponent, toll] <;> upar

variable [Session] {p : Precision} {W : Work}

lemma level_le (p : Precision) : driverLvl ≤ (plan p).k :=
  le_trans (by decide) p.min

lemma comp_exponent (w : Bool) (b : Power) :
    Comp (plan p) W (exponent w b) := by
  apply Comp.rational_std ((std_exponent w b).mono ((level_le p).trans (plan p).early.le))
  refine .of_forall ?_
  intro
  change QReal _
  cases b <;> simp only [exponent, toll] <;> (try split_ifs) <;> show_qreal

lemma comp_pow {h : Var ℝ} (ch : Comp (plan p) W h)
    (pos : Here W (0 < h))
    (unit : ∀ [Feas.Point], Active W → h ≐[(plan p).poly] 1)
    (w : Bool) (b : Power) :
    Comp (plan p) W (h ^ exponent w b) ∧ Comp (plan p) W (h ^ exponent w b)⁻¹ := by
  have u [Feas.Point] (a : Active W) : h ^ exponent w b ≐[(plan p).poly] 1 := by
    simpa only [Real.one_rpow] using (unit a).rpow (plan p).powers
      ((std_exponent w b).mono (level_le p)) (pos.ev a) (.of_forall one_pos)
  have c := ch.rpow (comp_exponent w b) pos (fun a => (unit a).2) (fun a => (u a).1)
  exact ⟨c, c.inv fun a => (u a).2⟩

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [ColorsOK]
  [ColorsExec]

namespace Kine.ReadMark

variable {g : Hy Gate} {q : Var Req} (e : ReadMark p W q g) (c : Var ℤ)

include e

lemma side_grad (w : Ev (g.kind = .write)) :
    Comp (plan p) W (let r := Colors.red (factory q) g c
      r.a • grad r.T (Colors.mark (factory q) g c)) := by
  have v := ColorsExec.red e.req ((e.mem.and w).mono fun e => circuit.mem_writes.mpr e) c
  refine v.a.smul (.pi_fixed fun i => Comp.pds _ (.const [i]) ?_ ?_)
  · intro _ a y t
    have d := Loom.tinyYY (p := p) t
    exact ((((e.mark a).writes c w).T.halo (by simpa [Colors.hinge] using d)).of_le
      (show Ev (2 ≤ J) by upar)).mono_budget (level_le_sub.trans p.sub_le)
  · exact fun _ cy d => v.T.app cy fun a => Loom.tinyYY (p := p) (d a)

variable [Scope] [DrumClean] [DrumExec]

lemma comp_side (S : Slots) :
    Comp (plan p) W (side (factory q) g c S) := by
  by_cases hw : Ev (g.kind = .write)
  · have k : Comp (plan p) W (freq (zeta (factory q) g c) S) :=
      Comp.sum _ _ (fun i _ => (e.zeta_eval c).app i)
    have σ := symbol (e.value c) (fun a => ((e.mark a).clean c).good)
    exact .ite (.fixed _) (Comp.mul (.ofNat (n := 2))
      (k.dot (σ.mulVec (e.side_grad c hw)))) .zero
  exact Comp.zero.congr (.of fun _ => (ev_not.mpr hw).mono fun E => by simp [side, E])

open Tagged (execLift execTest exec_real exec_on)

variable {h : Var ℝ} (ch : Comp (plan p) W h)
include ch

omit [DrumExec] in
lemma mix {m : Var Fld} (cm : ReadExec p W (cal.time c) m)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]
    {G : Gauge E} (r : G.Runs p W)
    {x : Var (V 4)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (G.mix (factory q) g c h m x) :=
  (e.normal c r cx).add (ch.smul (e.turn c r cm cx))

variable [Cal.BootPlan] [ColorsGloss] [Flags] [KickOK]
  (pos : Here W (0 < h))
  (unit : ∀ [Feas.Point], Active W → h ≐[(plan p).poly] 1)
  {s : Var (V 2)} (cs : Comp (plan p) W s)
  {m : Var Fld} (cm : ReadExec p W (cal.time c) m)

include pos unit cs cm

set_option synthInstance.maxSize 192 in
lemma valid_exec {w : Bool} (wrt : Shade g w) :
    Valid (execTest (plan p) W (level_le p)) w
      (execLift (gesture (factory q) g c h s m)) := by
  refine (base_of_snapshot (fun x hx => ?_)).valid (fun h => h)
  have cx : Comp (plan p) W x := Comp.pi_fixed fun i => exec_real.mp (hx i)
  have a := e.comp c cx
  have l := e.mix c ch cm (Gauge.lin_runs p W) cx
  have t (n : ℕ) := e.mix c ch cm (Gauge.book_runs n p W) cx
  refine ⟨exec_on.mpr (.of fun _ => wrt),
    exec_real.mpr ch,
    fun b => exec_real.mpr (comp_pow ch pos unit w b).1,
    fun b => exec_real.mpr (comp_pow ch pos unit w b).2,
    fun i => exec_real.mpr (cs.app i),
    fun _ => exec_real.mpr (e.den_eval 0 _), ?_,
    fun _ => exec_real.mpr (e.comp_side c _),
    fun i => exec_real.mpr (a.U i), exec_real.mpr a.V, exec_real.mpr a.T,
    fun i j => exec_real.mpr (l.fst.entry i j),
    fun i j k => exec_real.mpr ((l.snd.fst.app i).entry j k),
    fun i j => exec_real.mpr (l.snd.snd.entry i j),
    fun n i k => exec_real.mpr (((t n).app i).app k)⟩
  intro S hs
  refine exec_real.mpr ((e.den_eval 0 S).inv fun a => ?_)
  exact (KickOK.den (e.mark a).tiny e.mem (.of_forall ⟨hs.1, Nat.le_of_lt_succ hs.2⟩)).2.mono
    (level_le_sub.trans p.sub_le)

lemma comp_emit {z : Var (Fin 4 → Cell)}
    (run : ∀ i : Fin 4, Cell.Runs (plan p) W (z i))
    (fit : ∀ [Feas.Point], Active W → ∀ i : Fin 4, Cell.Fits {i} (z i)) :
    Cell.Runs (plan p) W ((gesture (factory q) g c h s m).emit z) := by
  obtain ⟨w, hw⟩ := shade g
  exact fun k => ((e.valid_exec c ch pos unit cs cm hw).emit (d := 0) (z := execLift z)
    (fun i l => Tagged.Good.of_runsP (run i l) (fun a => fit a i l)) k).runsP

end Kine.ReadMark
end Execution

/-!
# Estimates through first order

Tools for comparing the symbolic data, the clean data at a corresponding
near-mark point, and the data at mark.
-/

section Folding

abbrev coarse (w : Bool) : Hy ℝ := exponent w .spread

@[upar_def] def fine (w : Bool) : Hy ℝ := coarse w + coarse w

lemma coarse_bounds (w : Bool) :
    Ev (fee ≤ coarse w ∧ q0 ≤ coarse w ∧ fine w ≤ 0.012 ∧ gain w ≤ fine w) := by
  cases w <;> simp only [fine, coarse, exponent, gain, toll, Bool.false_eq_true, ↓reduceIte] <;> upar

lemma fee_coarse (w : Bool) : Ev (fee ≤ coarse w) := (coarse_bounds w).mono fun e => e.1

lemma coarse_nn (w : Bool) : Ev (0 ≤ coarse w) := by upar [coarse_bounds w]

lemma fine_nn (w : Bool) : Ev (0 ≤ fine w) := by upar [coarse_nn w]

lemma coarse_fine (w : Bool) : Ev (coarse w ≤ fine w) := by upar [coarse_nn w]

lemma fine_cap (w : Bool) : Ev (fine w ≤ 200 * (A : ℝ)) := by upar [coarse_bounds w]

variable [Scale] [Fact Scale.Ok]
  {w : Bool}

abbrev Twin {E : Type} [NormedAddCommGroup E] (r : Hy ℝ) :=
  PairBound (E := E) sub (hh ^ r) 1

section
variable {E : Type} [NormedAddCommGroup E] {r : Hy ℝ} {x y z : Hy E}

omit [Fact Scale.Ok] in
lemma PairBound.error (h : Twin r x y) : Cost r (x - y) := h.diff_unit

omit [Fact Scale.Ok] in
lemma PairBound.norm_small (h : Twin r x y) (e : Ev (y = 0)) : Cost r x :=
  h.error.congr (e.mono fun e => by rw [e, sub_zero])

lemma PairBound.from_cost (hr : Ev (0 ≤ r)) (hy : ‖y‖ ≲[CPU.sub] 1) (e : Cost r (x - y)) :
    Twin r x y :=
  .of_unit ((Cost.of_one hy).of_diff (e.mono hr)).bound_one hy e

lemma PairBound.join (h : Twin (fine w) x y) (k : Twin (coarse w) y z) :
    Twin (coarse w) x z :=
  .of_unit h.left k.right ((h.error.mono (coarse_fine w)).tri k.error)

omit [Fact Scale.Ok] in
lemma PairBound.smul {a b : Hy ℝ} (h : Twin r a b)
    {v u : Hy (V 4)} (k : Twin r v u) :
    Twin r (a • v) (b • u) :=
  .pi fun i => h.unit_mul (k.apply i)

end

abbrev Tip (w : Bool) (x : Hy (V 4)) := Cost (coarse w) x

variable {a x : Hy (V 4)}

lemma Tip.patch (hx : Tip w x) : Cost q0 x :=
  hx.mono ((coarse_bounds w).mono fun e => e.2.1)

local notation "yl" => Budget.level YY

lemma Tip.tiny (hx : Tip w x) : ‖x‖ ≺[yl] 1 :=
  tiny_patch hx.patch

namespace Loom

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma near {f : Hy (V 4 → E)}
    (h : ∀ y : Hy (V 4), ‖y‖ ≺[yl] 1 → JetAt yl 1 1 f y)
    (hx : Tip w x) : Twin (coarse w) (f x) (f 0) := by
  have z : ‖(0 : V 4)‖ ≺[yl] 1 := by simp only [norm_zero]; ugrow []
  have l := halo_lipschitz (x := 0) (k := YY) (y := x) (z := 0)
    (fun y hy => h y (by simpa only [sub_zero] using hy))
    (by simpa only [sub_zero] using hx.tiny) (by simpa only [sub_zero] using z)
  simp only [sub_zero] at l
  exact .from_cost (coarse_nn w) ((h 0 z).val.mono level_le_sub)
    ((l.mono level_le_sub).trans hx)

variable {f g : Hy (V 4 → E)}

lemma Thick.diff (h : Thick g) (hx : Tip w x) : Ev (DifferentiableAt ℝ g x) :=
  ((h x hx.tiny).of_le (show Ev (1 ≤ _) by upar)).cd.mono
    fun c => c.differentiableAt (by simp)

lemma Thick.span (h : Thick (fun y => g (a + y))) (hx : Tip w x) :
    Twin (coarse w) (g (a + x)) (g a) := by
  simpa only [add_zero] using near (fun y hy => (h y hy).of_le (by upar)) hx

lemma Thick.span_pd (h : Thick (fun y => g (a + y))) (i : Fin 4) (hx : Tip w x) :
    Twin (coarse w) (pd i g (a + x)) (pd i g a) := by
  have u := near (fun y hy => ((h y hy).pd i).of_le (by upar)) hx
  simpa only [pd, fderiv_comp_add_left, add_zero] using u

lemma Mold.last (h : Mold f (fun y => g (a + y))) (hx : Tip w x) :
    Twin (fine w) (f x) (g (a + x)) :=
  .from_cost (fine_nn w) (h.thick.span hx).left
    ((Cost.of_bound (h.sound.gap x hx.patch).val).mono (fine_cap w))

lemma Mold.last_pd (h : Mold f (fun y => g (a + y))) (i : Fin 4) (hx : Tip w x) :
    Twin (fine w) (pd i f x) (pd i g (a + x)) := by
  refine .from_cost (fine_nn w) (h.thick.span_pd i hx).left ?_
  refine ((Cost.of_bound (((h.sound.gap x hx.patch).pd (k := 1) i).val)).mono
    (fine_cap w)).congr ?_
  filter_upwards [h.clay.thick.diff hx, h.thick.diff hx] with _ p q
  rw [pd_fun_sub p q]
  simp only [pd, fderiv_comp_add_left]

lemma Thick.span_grad {f : Hy (V 4 → ℝ)}
    (h : Thick (fun y => f (a + y))) (hx : Tip w x) :
    Twin (coarse w) (grad f (a + x)) (grad f a) :=
  .pi fun i => h.span_pd i hx

end Loom

/-- Use nullity of missing slot `K-k` to reduce the first-order triple
symbol to a linear term in T and V. -/
lemma fold_defect {A A₀ : Hy (Mat 4 4)} {k k₀ K m m₀ n n₀ : Hy (V 4)} {t v : Hy ℝ}
    (symm : Ev A.IsSymm)
    (null : Ev (bil A (K - k) (K - k) = 0))
    (signed : Cost (fine w) (K - (t • m + v • n)))
    (hA : Twin (coarse w) A A₀) (hk : Twin (coarse w) k k₀)
    (hm : Twin (coarse w) m m₀) (hn : Twin (coarse w) n n₀)
    (ht : Cost (coarse w) t) (hv : Cost (coarse w) v) :
    Cost (fine w)
      (bil A k k - (2 * bil A₀ k₀ m₀ * t + 2 * bil A₀ k₀ n₀ * v)) := by
  have small :=
    (ht.smul_right (Cost.of_one hm.left)).add (hv.smul_right (Cost.of_one hn.left))
  have fine_K := PairBound.from_cost (fine_nn w) (small.mono (coarse_nn w)).bound_one signed
  have coarse_K : Twin (coarse w) K 0 := fine_K.join
    (.from_cost (coarse_nn w) b_zero (by simpa only [sub_zero] using small))

  let l : Hy (V 4) := k + k - K
  have hl : Twin (coarse w) l (k₀ + k₀) := by
    simpa only [sub_zero] using (hk.add hk).sub coarse_K

  -- bil A k k = bil A l K
  --         ≈ bil A l m * t + bil A l n * v.
  refine Cost.tri (y := bil A l m * t + bil A l n * v) ?_ ?_
  · refine (PairBound.bil (.self hA.left) (.self hl.left) fine_K).error.congr ?_
    filter_upwards [null, symm] with _ h s
    rw [bil_add_right, bil_smul_right, bil_smul_right, mul_comm t, mul_comm v]
    congr 1
    rw [bil_sub_self s, bil_comm s K k] at h
    dsimp only [l]
    rw [bil_sub_left, bil_add_left]
    linarith only [h]
  · refine (((hA.bil hl hm).error.mul ht).add ((hA.bil hl hn).error.mul hv)).congr ?_
    refine .of_forall ?_
    intro
    rw [bil_add_left, bil_add_left]
    ring

/-! ## Signed gradient identity -/

namespace Loom
variable {b : Hy Hinge} {r : Hy RedFuse}

def slip (b : Hinge) (r : RedFuse) (x : V 4) :=
  b.signed x - r.a * r.V x * r.T x

lemma slip_jet (h : Hinge.Writes b r) (hx : Cost q0 x) :
    JetAt sub 2 (hh ^ (200 * (A : ℝ))) (fun y => slip b r (b.mark + y)) x := by
  have u : Thick (fun y => slip b r (b.mark + y)) := by
    intro y e
    have mul {f g : Hy (V 4 → ℝ)} (p : JetAt yl (quadOrder + 1) 1 f y)
        (q : JetAt yl (quadOrder + 1) 1 g y) :
        JetAt yl (quadOrder + 1) 1 (fun x => f x * g x) y := by
      simpa only [mul_one] using p.mul q (Budget.level_powers YY (by upar))
    refine .sub (.sum fun i _ => mul (.const (.const _)) (thick_arm h.toIngress i y e))
      (mul (mul (.const h.a_unit.1.abs) (thick_patch h.V y e)) (thick_patch h.T y e))
  refine jet_flat u.soft ?_ hx
  filter_upwards [u.jet.cd, max_order, h.signed] with _ p l z
  apply (flat_iff p).mp
  rw [jnorm_comp_add_left, add_zero]
  exact le_antisymm ((jnorm_mono (Nat.le_of_succ_le l)).trans z.le) (jnorm_nonneg ..)

def phase (b : Hinge) (i : Fin 4) := fun y => b.U y i

def notes (b : Hinge) (X : V 4) (i : Fin 4) := Hb.sign i • grad (phase b i) X

lemma signature (h : Hinge.Writes b r) (hx : Tip w x) :
    let X : Hy (V 4) := b.mark + x
    Cost (fine w)
      (freq (notes b X) Finset.univ -
        (r.T X • (r.a • grad r.V X) + r.V X • (r.a • grad r.T X))) := by
  intro X
  refine Cost.mono (Cost.of_bound (b_pi (fun i => ?_))) (fine_cap w)
  refine b_congr ((slip_jet h hx.patch).pd (k := 1) i).val ?_
  have u (i : Fin 4) : Thick (fun y => phase b i (b.mark + y)) := thick_arm h.toIngress i
  filter_upwards [(thick_patch h.T).diff hx, (thick_patch h.V).diff hx,
    ev_of_all fun j => (u j).diff hx] with _ t v p
  have e : ∀ j ∈ Finset.univ, DifferentiableAt ℝ
      (fun y => Hb.sign j * phase b j (b.mark + y)) x :=
    fun j _ => (p j).const_mul _
  change pd i (fun y => (∑ j, Hb.sign j * phase b j (b.mark + y)) - _) x = _
  rw [pd_fun_sub (.fun_sum e) ((v.const_mul r.a).fun_mul t), pd_fun_sum e,
    pd_fun_mul (v.const_mul r.a) t]
  simp only [pd_const_mul]
  simp only [freq, notes, grad, pd, fderiv_comp_add_left, Finset.sum_apply, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, X]
  ring

end Loom

end Folding

/-!
# Clean triple cancellation
-/

section Cancellation

open Loom

namespace Kine.Mark

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [ColorsOK]
  {q : Hy Req} {g : Hy Gate} {w : Bool} {x : Hy (V 4)}
  (p : Mark q g) (c : Hy ℤ)

include p

local notation "st" => factory q
local notation "ctr" => Colors.mark st g c
local notation "gate" => Colors.hinge st g c
local notation "fuse" => Colors.red st g c
local notation "X" => ctr + x
local notation "symb" => Reduced.psym (uT st X)
local notation "tones" => notes gate X

section
variable [Scope] [DrumClean]

lemma bg_echo : Ev (bg st g c = bg st g 0) := by
  have k := cleanTicket p.tiny
  filter_upwards [k.period, k.periodic_u, ColorsOK.mark_echo st g c] with _ per u m
  have t : tx (cal.time c) (0 : V 3) = c • tx (Scope.P st) 0 := by
    rw [per, ← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero]
    rfl
  unfold bg
  rw [m, t]
  exact u.zsmul c _

lemma pose_echo : Ev (pose st g c = pose st g 0) := by
  filter_upwards [p.bg_echo c] with _ e
  simp only [pose, e]

variable [Cal.BootPlan] [ColorsGloss]

lemma zeta_echo : Ev (zeta st g c = zeta st g 0) := by
  filter_upwards [p.zeta_eq c, p.zeta_eq 0, p.pose_echo c] with _ a b e
  rw [a, b, e]

lemma den_echo (S : Slots) : Ev (den st g c S = den st g 0 S) := by
  filter_upwards [p.den_eq c S, p.den_eq 0 S, p.pose_echo c] with _ a b e
  rw [a, b, e]

end

variable [Scale] [Fact Scale.Ok]

lemma span_freq (hx : Tip w x) (S : Slots) :
    Twin (coarse w) (freq tones S) (freq (zeta st g c) S) :=
  .sum fun i => PairBound.smul (.const _) ((p.mold_u c i).thick.span_grad hx)

section
variable (wr : Ev (g.kind = .write))
include wr

omit [Fact Scale.Ok] in
lemma err_a : ‖(fuse).a‖ ≲[sub] 1 :=
  (p.writes c wr).a_unit.1.abs.mono level_le_sub

lemma span_V (hx : Tip w x) :
    Twin (coarse w) ((fuse).a • grad (fuse).V X)
      ((fuse).a • grad (fuse).V ctr) :=
  PairBound.smul (.self (p.err_a c wr)) ((p.mold_V c wr).thick.span_grad hx)

lemma small_V (hx : Tip w x) : Cost (coarse w) ((fuse).V X) :=
  ((p.mold_V c wr).thick.span hx).norm_small (p.writes c wr).V_zero

lemma span_T (hx : Tip w x) :
    Twin (coarse w) ((fuse).a • grad (fuse).T X)
      ((fuse).a • grad (fuse).T ctr) :=
  PairBound.smul (.self (p.err_a c wr)) ((p.mold_T c wr).thick.span_grad hx)

lemma small_T (hx : Tip w x) : Cost (coarse w) ((fuse).T X) :=
  ((p.mold_T c wr).thick.span hx).norm_small (p.writes c wr).T_zero

end

variable [Scope]

section
variable [DrumClean]

lemma span_symbol (hx : Tip w x) :
    Twin (coarse w) symb (Reduced.psym (bg st g c)) :=
  ((p.base c .lin).span hx).fst

lemma side_unit (S : Slots) : ‖side st g c S‖ ≲[sub] 1 := by
  by_cases hw : Ev (g.kind = .write ∧ S.card = 3)
  · have z : Tip true 0 := .zero
    have h := (PairBound.unit_mul (.const 2) ((p.span_symbol c z).bil (p.span_freq c z S)
      (p.span_T c (hw.mono And.left) z))).right
    exact b_congr h (hw.mono fun e => (ite_eq_left e).symm)
  exact b_congr b_zero ((ev_not.mpr hw).mono fun e => (ite_eq_right e).symm)

end

variable [Cal.BootPlan] [ColorsGloss]

lemma luster (hx : Tip w x) (i : Fin 4) :
    Gloss.Luster (uT st X) (grad (Loom.phase gate i) X) := by
  have h := p.mem.mono fun e => circuit.arm_mem_sockets.mpr (mem_arm e i)
  refine ((ColorsGloss.gloss p.tiny).socket h c).halo ?_
  refine fun h => hx.tiny (h.trans (.of_ev_eq ?_))
  filter_upwards [(p.ingress c).center_in] with _ e
  have eq : (Colors.face st (.arm (arm g i)) c).center = ctr := e i
  rw [eq, add_sub_cancel_left]

lemma missing (hx : Tip w x) {S : Slots} (hs : S.card = 3) :
    Ev (bil symb (freq tones Finset.univ - freq tones S)
      (freq tones Finset.univ - freq tones S) = 0) := by
  obtain ⟨i, e⟩ := Finset.card_eq_one.mp
    (show Sᶜ.card = 1 by rw [Finset.card_compl, hs]; rfl)
  filter_upwards [(p.luster c hx i).char] with _ u
  unfold freq
  rw [← Finset.sum_add_sum_compl S, add_sub_cancel_left, e, Finset.sum_singleton, notes,
    bil_smul_smul, u, mul_zero]

variable [DrumClean]

lemma write_triple (wr : Ev (g.kind = .write)) (hx : Tip w x)
    {S : Slots} (hs : S.card = 3) :
    Cost (fine w) (bil symb (freq tones S) (freq tones S) -
      (den st g 0 S * (fuse).T X + side st g c S * (fuse).V X)) := by
  refine (fold_defect (p.luster c hx 0).isSymm (p.missing c hx hs)
    (signature (p.writes c wr) hx)
    (p.span_symbol c hx) (p.span_freq c hx S)
    (p.span_V c wr hx) (p.span_T c wr hx)
    (p.small_T c wr hx) (p.small_V c wr hx)).congr ?_
  filter_upwards [p.den_echo c S, wr] with _ e u
  rw [← e, den, denom, ite_eq_left ⟨decide_eq_true u, hs⟩, slope, ite_eq_left u]
  simp [side, u, hs]
  rfl

lemma plain (hx : Tip w x) (S : Slots) (u : Ev (¬ (g.kind = .write ∧ S.card = 3))) :
    Cost (coarse w) (bil symb (freq tones S) (freq tones S) - den st g 0 S) := by
  have k := p.span_freq c hx S
  refine ((p.span_symbol c hx).bil k k).error.congr ?_
  filter_upwards [p.den_echo c S, u] with _ e h
  rw [← e, den, denom, ite_eq_right (by simpa using h)]

end Kine.Mark
end Cancellation

/-!
# WKB cost validation
-/

section Prices

open Loom

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] [ColorsOK] [Scope]
  [DrumClean] [Scale] [Fact Scale.Ok]

/-- Cost validation setting: wavelength, tilt, reader field. -/
structure Clip (q : Hy Req) (g : Hy Gate) (h : Hy ℝ) (s : Hy (V 2)) (m : Hy Fld) (w : Bool) : Prop where
  mark : Kine.Mark q g
  wave : ExactCost 1 h
  tilt : Cost 0.012 s
  read : ReadCost 0 m
  shade : Shade g w

namespace Clip

variable {q : Hy Req} {g : Hy Gate} {h : Hy ℝ} {s : Hy (V 2)} {m : Hy Fld} {w : Bool}
  (p : Clip q g h s m w) (c : Hy ℤ)
include p
local notation "st" => factory q
local notation "wv" => gesture st g c h s m

section
variable {x : Hy (V 4)} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mix_nom (hx : ‖x‖ ≲[sub] 1) (G : Gauge E) :
    Cost 1 (G.mix st g c h m x - G.normal st g c x) := by
  have u := Soft.resin (p.mark.change c G p.read)
  exact (p.wave.cost.smul_right (Cost.of_one (u.val hx))).congr (.of_forall
    (add_sub_cancel_left (G.normal st g c x) _).symm)

lemma mix_unit (hx : ‖x‖ ≲[sub] 1) (G : Gauge E) : ‖G.mix st g c h m x‖ ≲[sub] 1 :=
  ((Cost.of_one ((p.mark.base c G).soft.resin.val hx)).of_diff
    ((p.mix_nom c hx G).mono (by upar))).bound_one

lemma mix_fine (hx : Tip w x) (G : Gauge E) :
    Twin (fine w) (G.mix st g c h m x) (G.base st (Colors.mark st g c + x)) := by
  have e := (p.mark.base c G).cut.last hx
  exact .from_cost (fine_nn w) e.right (((p.mix_nom c (hx.mono (coarse_nn w)).bound_one G).mono
    (by upar [coarse_bounds w])).tri e.error)

end

section

omit [ColorsOK] [DrumClean]

omit [Bench] [Stock] [Colors] [Scope] in
lemma power (a : Power) : ExactCost (exponent w a) (h ^ exponent w a) := by
  simpa only [one_mul] using p.wave.rpow ((std_exponent w a).mono (by decide))

variable [Flags] [KickOK]

omit [Fact Scale.Ok] in
lemma denominator {S : Slots} (u : Plays S) : den st g 0 S ≐[sub] 1 := by
  have h := (KickOK.den p.mark.tiny p.mark.mem
    (.of_forall ⟨u.1, Nat.le_of_lt_succ u.2⟩))
  exact ⟨h.1.mono level_le_sub, h.2.mono level_le_sub⟩

end

lemma base [Flags] [KickOK] : Base costs w wv := by
  refine base_of_snapshot (fun x e => ?_)
  have hx := b_pi (fun i => real_unit.mp (e i))
  have l := p.mix_unit c hx .lin
  have a := p.mark.bounded c
  refine ⟨p.shade.mono (by intros u v i _; exact v),
    real_cost.mpr p.wave.cost,
    fun i => real_cost.mpr (p.power i).cost,
    fun i => real_cost.mpr (p.power i).inv.cost,
    fun i => real_unit.mpr (b_apply (p.tilt.mono (by upar)).bound_one i),
    fun u => real_unit.mpr (p.denominator u).1.abs, ?_,
    fun _ => real_unit.mpr (p.mark.side_unit c _),
    fun i => real_unit.mpr (((a.U i).mono_budget level_le_sub sub_pow).val hx),
    real_unit.mpr ((a.V.mono_budget level_le_sub sub_pow).val hx),
    real_unit.mpr ((a.T.mono_budget level_le_sub sub_pow).val hx),
    fun i j => real_unit.mpr (b_apply (b_apply (b_fst l) i) j),
    fun i j k => real_unit.mpr (b_apply (b_apply (b_apply (b_fst (b_snd l)) i) j) k),
    fun i j => real_unit.mpr (b_apply (b_apply (b_snd (b_snd l)) i) j),
    fun n i k => real_unit.mpr (b_apply (b_apply (p.mix_unit c hx (.book n)) i) k)⟩
  intro S u
  refine real_unit.mpr ?_
  change ‖(den st g 0 S)⁻¹‖ ≲[sub] 1
  simp only [Real.norm_eq_abs]
  ugrow [p.denominator u]

/-! ## Independent variables -/

section
variable {v : Hy Args} (hv : ‖v‖ ≲[sub] 1)
include hv

omit [ColorsOK] [DrumClean] in
lemma amp (j : Fin 4) : Twin (fine w) ((wv).freqAmp (angles v) j) (Hb.sign j) := by
  have d : Cost 0.012 (s ⬝ᵥ angles v) := .sum (.const Finset.univ) fun i _ =>
    (Cost.of_bound (b_apply p.tilt i)).mul_right (.of_one (b_apply hv (Vars.angle i)))
  have l := Cost.of_one (good_real_unit (Base.harm_good j) hv)
  have f := p.wave.cost.mul (l.div (p.power .harmonic))
  refine .from_cost (fine_nn w) (.const _) ?_
  refine ((((Cost.const (Hb.sign j)).mul_left d).mono
    ((coarse_bounds w).mono fun e => e.2.2.1)).add (f.mono ?_)).congr ?_
  · simp only [exponent]
    upar [coarse_bounds w]
  · refine .of_forall ?_
    intro
    dsimp only [Setup.freqAmp, gesture, exponent]
    ring

variable [Flags] [KickOK]
local notation "site" => Setup.x wv v
local notation "loc" => Colors.mark st g c + site
local notation "tones" => notes (Colors.hinge st g c) loc
local notation "fuse" => Colors.red st g c

lemma tip : Tip w site :=
  Cost.of_bound (b_pi fun i => good_real_eval ((p.base c).x_gain i) hv)

lemma freq_fine (S : Slots) : Twin (fine w) ((wv).k S v) (freq tones S) :=
  .sum fun j => (p.amp c hv j).smul
    (.pi fun i => (p.mark.mold_u c j).last_pd i (p.tip c hv))

lemma symbol_fine (S : Slots) :
    Twin (fine w) ((wv).symbol S v)
      (bil (Reduced.psym (uT st loc)) (freq tones S) (freq tones S)) :=
  (p.mix_fine c (p.tip c hv) .lin).fst.bil (p.freq_fine c hv S) (p.freq_fine c hv S)

lemma T_fine (e : Ev (g.kind = .write)) :
    Twin (fine w) ((wv).T v) ((fuse).T loc) :=
  (p.mark.mold_T c e).last (p.tip c hv)

lemma V_fine (e : Ev (g.kind = .write)) :
    Twin (fine w) ((wv).w.V site - h ^ (0.06 : ℝ) * v .v) ((fuse).V loc) := by
  have u := (p.mark.mold_V c e).last (p.tip c hv)
  have d : Cost (fine w) (h ^ (0.06 : ℝ) * v .v) :=
    ((p.power .v).cost.mul_right (.of_one (b_apply hv Vars.v))).mono
      (by simp only [exponent]; upar [coarse_bounds w])
  exact .from_cost (fine_nn w) u.right
    ((u.error.sub d).congr (.of_forall (sub_right_comm ..)))

lemma model_fine {S : Slots} (u : Plays S) (wr : Ev (g.kind = .write)) (hs : S.card = 3) :
    Twin (fine w) ((wv).model S v)
      (den st g 0 S * (fuse).T loc + side st g c S * (fuse).V loc) := by
  simp only [Setup.model, pole, ite_eq_left hs]
  exact .add (.unit_mul (.self (p.denominator u).1.abs) (p.T_fine c hv wr))
    (.unit_mul (.self (p.mark.side_unit c S)) (p.V_fine c hv wr))

variable [Cal.BootPlan] [ColorsGloss]

lemma gap_cost {S : Slots} (u : Plays S) :
    Cost (fee + rent w S) ((wv).gap S v) := by
  have d := (p.symbol_fine c hv S).error
  have z := p.tip c hv
  by_cases e : w = true ∧ S.card = 3
  · have wr := p.shade.mono fun i => of_decide_eq_true (i.trans e.1)
    -- Triple cancellation.
    exact ((d.tri (p.mark.write_triple c wr z e.2)).tri
      (p.model_fine c hv u wr e.2).error.symm).mono (by upar [coarse_bounds w, rent_le w S])
  -- Plain: just the price of motion off the mark.
  have bad : Ev (¬ (g.kind = .write ∧ S.card = 3)) :=
    p.shade.mono fun i a => e ⟨i.symm.trans (decide_eq_true a.1), a.2⟩
  have le : Ev (fee + rent w S ≤ coarse w) := by
    by_cases hs : S.card = 3
    · have nw : ¬ w = true := fun h => e ⟨h, hs⟩
      simpa only [rent, ite_eq_left hs, toll, ite_eq_right nw, add_zero] using fee_coarse w
    · simpa only [rent, ite_eq_right hs, add_zero] using fee_coarse w
  refine (((d.mono (coarse_fine w)).tri (p.mark.plain c z S bad)).tri (.diff_of_eq ?_)).mono le
  filter_upwards [bad] with _ b
  have t : pole S ((wv).T v) = 1 := by
    unfold pole
    split_ifs with hs
    · exact ite_eq_right (fun h => b ⟨of_decide_eq_true h, hs⟩)
    · rfl
  have y : (wv).b S = 0 := ite_eq_right b
  rw [Setup.model, t, y, mul_one, zero_mul, add_zero]
  rfl

lemma target [SymbolAPI] :
    Target w wv (Kine.smallBook (bg st g 0)) (zeta st g 0) v := by
  have z := p.tip c hv
  constructor
  · intro S
    refine ((((p.freq_fine c hv S).join (p.mark.span_freq c z S)).error.tri
      (.diff_of_eq ?_)).mono (fee_coarse w)).bound
    filter_upwards [p.mark.zeta_echo c] with _ e
    rw [e]
  · by_cases hw : w = true
    · have r := p.shade.mono fun i => of_decide_eq_true (i.trans hw)
      rw [ite_eq_left hw]
      exact ((((p.T_fine c hv r).error.mono (coarse_fine w)).tri
        (by simpa only [sub_zero] using p.mark.small_T c r z)).mono (fee_coarse w)).bound
    · rw [ite_eq_right hw]
      refine (Cost.diff_of_eq (p.shade.mono fun i => ?_)).bound
      exact ite_eq_right fun e => hw (i.symm.trans e)
  · intro n i j d
    have u := ((p.mix_fine c z (.book n)).join ((p.mark.base c (.book n)).span z))
    refine ((((u.apply i).apply j).error.tri (.diff_of_eq ?_)).mono (fee_coarse w)).bound
    filter_upwards [(p.mark.clean c).good.ev_good, p.mark.bg_echo c] with _ G e
    change taylor Reduced.form (stateT st (Colors.mark st g c)) n i j =
      taylor Reduced.form (vac (bg st g 0)) n i j
    exact congrFun (SymbolAPI.taylor_two G e d) j

end

variable [Flags] [KickOK] [Cal.BootPlan] [ColorsGloss]

lemma prices : Costs w wv := by
  refine ⟨⟨p.base c, ?_⟩, .of_forall (canvas_shape ..), p.wave.pos, ?_, ?_⟩
  · intro S u
    obtain ⟨d, hd, f⟩ := ((p.base c).gap u).poly
    refine .of_poly hd f (fun v hv => ?_)
    let x : Hy Args := fun [i : UIdx] => @v i ⟨0, 0⟩
    have hx : ‖x‖ ≲[sub] 1 := b_pi (fun i => real_unit.mp (hv i))
    exact real_cost.mpr (p.gap_cost c hx u)
  · change h ≐[sub] hh
    simpa only [Real.rpow_one] using p.wave.same
  · intro S u
    change Ev (den st g 0 S ≠ 0)
    ugrow [p.denominator u]

end Clip
end Prices

/-!
# The gate driver
-/

variable [Cal.Device] [Bench] [Scope] [Stock] [Colors] [Annual]

@[instance_reducible] def pen : Driver where
  drive g c h s m := (gesture (ticket (cal.label c)) g c h s m).emit

attribute [local instance] pen

variable [Cal.Program] [Built] [AnnualOK]

section
variable [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {s : Hy (V 2)}

omit [Bench] [Scope] [Stock] [Colors]

lemma Run.mark (r : Run g c h s) :
    Kine.Mark (actual (cal.label c)).req g :=
  ⟨r.alive.plate.live.tiny, r.gate⟩

lemma Run.clip (r : Run g c h s) {m : Hy Fld} (hm : ReadCost 0 m) {w : Bool}
    (hw : Shade g w) :
    Clip (actual (cal.label c)).req g h s m w :=
  ⟨r.mark, .mk' r.pos (by simpa only [Real.rpow_one] using r.wave), r.tilt, hm, hw⟩

end

variable [Cal.BootPlan] [ColorsOK] [ColorsGloss] [DrumClean] [Flags] [KickOK] [SymbolAPI]

lemma result [Scale] {g : Hy Gate} {c : Hy ℤ} {h : Hy ℝ} {s : Hy (V 2)}
    (r : Run g c h s) : DriverResult g c h s := by
  let := r.alive.plate.live.ok.fact
  obtain ⟨w, hw⟩ := shade g
  constructor
  · intro m z hm e
    exact r.mark.fits_emit c h s hm e
  · intro m d z hm _ e
    exact cell_cost.mp (((r.clip hm hw).prices c).valid.emit (d := d) (z := z)
      (fun i => cell_cost.mpr (e i)))
  · intro m d z hm _ e x t hx ht
    have k := r.clip hm hw
    exact b_congr (leading (k.prices c).valid (z := z) (d := d) e (k.prices c).den hx ht
      (k.target c hx)) (hw.mono fun a => by rw [← a]; rfl)
  · intro m z hm u e
    exact (r.mark.arc_emit c h s hm u e).1

lemma penOK [DrumExec] [ColorsExec] : DriverOK where
  result := result
  comp := by
    intro _ p W g c h s m z hg ht ch cs cm cz active
    refine Kine.ReadMark.comp_emit ⟨ht.req, hg⟩ c ch (.of fun a => (active a).1.pos)
      ?_ cs cm cz (fun a => (active a).2)
    intro _ a
    have u := (active a).1.wave
    exact ⟨(u.1.mono p.sub_le).trans p.hh_same.1, p.hh_same.2.trans (u.2.mono p.sub_le)⟩

variable [Cal.DeviceOK] [Drum] [DrumForecast] [DrumOK] [CbLow] [Quartic] [RootOK]

lemma penAgrees : DriverAgrees where
  eval := by
    intro _ g c h s ℓ m n z f d x t r hm hn he hz hd hf near
    let := r.alive.plate.live.ok.fact
    obtain ⟨w, hw⟩ := shade g
    refine (physical ((r.clip hm hw).prices c) hn hz hd hf near (fun y hy => ?_)).bound
    have u := Reading.build r.alive r.gate r.wave hm hn he hy
    refine ⟨u.chamber, u.lc_price,
      fun k i j => b_apply (b_apply (u.price (.book k)) i) j, ?_⟩
    exact (hn.atZ u.chamber).firm.good.ev_good.mono fun e _ _ => SymbolAPI.taylor_high e

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Quad.pen SmoothBranching.CPU.Quad.penOK SmoothBranching.CPU.Quad.penAgrees

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad
