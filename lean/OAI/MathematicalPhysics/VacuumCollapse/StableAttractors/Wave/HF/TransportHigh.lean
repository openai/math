module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Velocity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.Q.TransportRicLimit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRGrid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportEgorov -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHFDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs

/-!
# Qualitative defect propagation for waves

Uses Riccati diagonalization and observable transport of the sign energies
([V] A5; also rough perturbations for L2).

* `evolve`: HF relation for sequences of wave evolutions.
* `perturbed`: HF allowing an acceleration error, small against jet tests.

Common proof (`Arg.Stage`): take as sign displacement the velocity relative to
the opposite graph, transformed by an order −1 parametrix. Apply `law_pair`
of `Egorov`; read off the HF claim using the principal symbol at endpoints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF

set_option autoImplicit false

noncomputable section

open Set

@[expose] public section

/-- Convergence of waves used to obtain the HF relation.
Only tests on compact subsets needed (will be used for periodic coefficients). -/
structure Approx {ι : Type} [Fintype ι]
    (l : ℋ (LinearEq ι)) (a b : ℋ ℝ) (L : LinearEq ι) (s t : ℝ) : Prop where
  left : Cv a s
  right : Cv b t
  jets (x : ℋ (X 4)) (y : X 4) : Cv x y → Ev (x 0 ∈ uIcc a b) →
    Ev (CAt 100 l x) ∧
    (∀ w : List (Fin 4), w.length ≤ 100 → ordinary.Dom (pds w l x) 1) ∧
    CvJet 1 l x L y

end

-- begin internal

namespace Arg

open PDO Filter Topology Weyl Ric Ric.Q
open scoped Matrix.Norms.Elementwise

-- Match the internal Riccati files here only (not used on the public interface).

open scoped Accelerate FastAdditive FastMat WeylNotation

variable {ι : Type} [Fintype ι]

/-! ### Displacement extraction at the endpoints -/

/-- Tracking a vector obtained as operator output. -/
def Reads {κ : Type} [Fintype κ] (x : ℋ (V 3 κ)) (m : ℝ)
    (p : Spot 3 → Matrix ι κ ℂ) (y : ℋ (V 3 ι)) : Prop :=
  ∃ a : ℋ (MatSym 3 ι κ), Op m a ∧ Ev (a ⋆ₒ x = y) ∧
    ∀ d : Spot 3, d.Shows m (a d.z) (p d)

namespace Reads

variable {κ : Type} [Fintype κ] {x : ℋ (V 3 κ)} {m n : ℝ}
  {p q : Spot 3 → Matrix ι κ ℂ} {y z : ℋ (V 3 ι)}

theorem const (x : ℋ (V 3 κ)) (C : Matrix ι κ ℂ) :
    Reads x 0 (fun _ => C) ((fun _ => C) ⋆ₒ x) :=
  ⟨_, Plan.S.const C, Ev.all rfl, fun _ => Spot.Shows.at_zero.mpr cv_const⟩

variable (hx : Has 0 x)
include hx

theorem sub (hy : Reads x m p y) (hz : Reads x m q z) :
    Reads x m (p-q) (y-z) := by
  obtain ⟨a, ha, ea, ca⟩ := hy
  obtain ⟨b, hb, eb, cb⟩ := hz
  refine ⟨_, ha.sub hb, ?_, fun d => (ca d).sub (cb d)⟩
  evt [ea, eb, ha.sub_act hb hx] with ea eb e
  rw [e, ea, eb]

theorem act {b : ℋ (SymbM ι)} {s : Spot 3 → EndMat ι}
    (hy : Reads x m p y) (hb : Op n b)
    (cb : ∀ d : Spot 3, d.Shows n (b d.z) (s d)) :
    Reads x (n+m) (fun d => s d * p d) (b ⋆ₒ y) := by
  obtain ⟨a, ha, ea, ca⟩ := hy
  refine ⟨_, hb.cir ha, ?_, fun d => d.shows_compM hb ha (cb d) (ca d)⟩
  evt [ea, hb.cir_act ha hx] with ea e
  rw [e, ea]

theorem lift [DecidableEq ι] (hy : Reads x m p y) (j : ℝ) :
    Reads x (j+m) p (up j y) := by
  simpa only [Matrix.one_mul, wt_act] using!
    hy.act (s := fun _ => 1) hx (wt_op j) fun d => by
      simpa only [d.freq_q, Real.one_rpow, one_smul] using!
        ((principal_weight (ι := ι) j).shows d)

end Reads

variable [DecidableEq ι]

def F : Matrix ι (ι ⊕ ι) ℂ :=
  Matrix.of fun i => Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0)
def S : Matrix ι (ι ⊕ ι) ℂ :=
  Matrix.of fun i => Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0)

theorem read_state {j : ℝ} {x : ℋ (State ι)} (hx : Has 0 (normalized j x)) :
    Reads (normalized j x) (-j) (fun _ => F) x.1 ∧
    Reads (normalized j x) (-(j-1)) (fun _ => S) x.2 := by
  have e (x : State ι) : (fun _ => F) ⋆ₒ normalized j x = up j x.1 := by
    rw [opM_freq _ (fun _ => F)]
    ext i k
    rw [Fintype.sum_sum_type]
    simp [F, normalized]
  have g (x : State ι) : (fun _ => S) ⋆ₒ normalized j x = up (j-1) x.2 := by
    rw [opM_freq _ (fun _ => S)]
    ext i k
    rw [Fintype.sum_sum_type]
    simp [S, normalized]
  simpa only [e, g, add_zero, up_up, neg_add_cancel, up_zero] using!
    And.intro ((Reads.const _ F).lift hx (-j)) ((Reads.const _ S).lift hx (-(j-1)))

omit [Fintype ι] in
theorem proj_eq (L : LinearEq ι) (s : ℝ) (e : Bool) (d : Spot 3) :
    (a L s d e - a L s d (!e))⁻¹ • (S - a L s d (!e) • F) = projection L e s d.q := by
  unfold projection
  simp only [slope, show len d.q.2 = 1 from d.freq_q, div_one]
  congr 1
  ext i j
  rw [Matrix.sub_apply, Matrix.smul_apply]
  rcases j with (j|j) <;> by_cases h : i = j <;> simp [S, F, h, a, Wave.ham]

/-- Velocity relative to the opposite graph. -/
def relVel (l : LinearEq ι) (e : Bool) (r : ℝ) (x : State ι) : V 3 ι :=
  x.2 - A l (!e) r ⋆ₒ x.1

/-- Displacement on a sign. -/
def signed (l : LinearEq ι) (e : Bool) (r : ℝ) (x : State ι) : V 3 ι :=
  (smooth l).Linv e r ⋆ₒ relVel l e r x

variable {W : Window} {l : ℋ (LinearEq ι)} {J : Set ℝ} {L : LinearEq ι}
  {j : ℝ} {e : Bool}

/-- This sign variable has the right principal action. -/
theorem endpoint (h : Regime W l J L)
    {r : ℋ ℝ} {s : ℝ} (hr : Ev (r ∈ W.I)) (hs : Cv r s)
    {x : ℋ (State ι)} (hx : Weak (Y ι) j x)
    {b : SymbM ι} (hb : Obs b) :
    defect (up j (signed l e r x)) b = atSign L j e s x b := by
  have w := hx.normalized
  obtain ⟨f, g⟩ := read_state w.has
  have u := f.act (s := fun d => a L s d (!e) • 1) w.has
    ((h.control.graph (!e)).eval r hr).sy (h.show_A hr hs (!e))
  rw [show 1 + -j = -(j-1) by ring] at u
  have v := (g.sub w.has u).act (s := fun d => (a L s d e - a L s d (!e))⁻¹ • 1) w.has
    ((h.control.Linv e).eval r hr).sy (h.show_Linv hr hs e)
  have y := v.lift w.has j
  rw [show j + (-1 + -(j-1)) = 0 by ring] at y
  obtain ⟨B, hB, eqn, shows⟩ := y
  have ready : Ready L J := ⟨_, h.op, subset_rfl, h.base⟩
  have pr : Principal 0 B (projection L e s) :=
    principal_iff.mpr ⟨hB, ready.projection (h.mem _ _ hr hs) _, fun d => by
      simpa only [Pi.sub_apply, Matrix.smul_mul, Matrix.one_mul, proj_eq] using! shows d⟩
  exact (defect_congr_ev eqn b).symm.trans (defect_output w pr _ hb)

/-! ### Reduction to signs -/

omit [DecidableEq ι] in
/-- Error estimate for the sign equation from that on relative velocity.
`k` is the extractor symbol (derivative `d`), `v` relative velocity (derivative `w`).
`hi` is the intertwining effect. -/
theorem displace
    {v w f : ℋ (V 3 ι)} {k d g a : ℋ (SymbM ι)}
    (hv : Weak (H 3 ι) (j-1) v) (hw : Has (j-2) w) (hf : Has (j-1) f)
    (he : Small (H 3 ι) (j-1) (w - g ⋆ₒ v - f))
    (hk : Op (-1) k) (hd : Op (-1) d) (hg : Op 1 g) (ha : Op 1 a)
    (hi : Op (-2) (d + k ⋆ₛ g - a ⋆ₛ k)) :
    Small (H 3 ι) j (d ⋆ₒ v + k ⋆ₒ w - a ⋆ₒ k ⋆ₒ v - k ⋆ₒ f) := by
  refine ((hk.actS he).add (hi.gainS hv)).congr ?_
  have v₀ := hv.has
  have plus := (hd.order (by norm_num : (-1:ℝ) ≤ -1+1)).add (hk.cir hg)
  evt [hk.act_sub (hw.sub (hg.act v₀).lower) hf, hk.act_sub hw (hg.act v₀),
    plus.sub_act (ha.cir hk) v₀, hd.add_act (hk.cir hg) v₀,
    hk.cir_act hg v₀, ha.cir_act hk v₀] with h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  abel

omit [DecidableEq ι] in
theorem pieces {x : ℋ (State ι)} (hx : Weak (Y ι) j x) :
    Weak (H 3 ι) j x.1 ∧ Weak (H 3 ι) (j-1) x.2 :=
  ⟨hx.op (Ev.all (Y.fst_op j)) (Ev.all (Y.fst_op _)),
    hx.op (Ev.all (Y.snd_op j)) (Ev.all (Y.snd_op _))⟩

open Torus (ConeCover grid tor)

/-- Common setup. Equation at level j with acceleration error f.
An open window W enclosing each slab,
open J enclosing the limiting time interval. -/
structure Stage (W : Window) (l : ℋ (LinearEq ι)) (J : Set ℝ) (L : LinearEq ι)
    (a b : ℋ ℝ) (s t : ℝ) (j : ℝ)
    (m : ℋ Mode) (x : ℋ (ℝ → State ι)) (f : ℋ (ℝ → V 3 ι)) : Prop where
  bounds : ∃ M N, Ev (l.Bounds m (uIcc a b) j M N)
  cost (n : ℕ) : ordinary.Dom (m.cost n) 1
  sol : Ev (l.Solves m (uIcc a b) x (fun r => (0, f r)))
  reg : Regime W l J L
  left : Cv a s
  right : Cv b t
  slab : uIcc s t ⊆ J
  subset : Ev (uIcc a b ⊆ W.I)
  cx : Ev ((Y ι).ContOn j x (uIcc a b))
  cf : Ct (uIcc a b) (j-1) f
  wx : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Weak (Y ι) j (x r)

variable {a b : ℋ ℝ} {s t : ℝ} {m : ℋ Mode} {x : ℋ (ℝ → State ι)} {f : ℋ (ℝ → V 3 ι)}

def TestPass (l : ℋ (LinearEq ι)) (a b : ℋ ℝ) (j : ℝ) (x : ℋ (ℝ → State ι))
    (f : ℋ (ℝ → V 3 ι)) (e : Bool) : Prop :=
  PairTest a b (fun r => up j (signed l e r (x r))) (fun r => up j ((smooth l).Linv e r ⋆ₒ f r))

def acc (L : LinearEq ι) (m : Mode) (x : ℝ → State ι) (f : ℝ → V 3 ι) (r : ℝ) :=
  (L.gen m r (x r)).2 + f r

omit [DecidableEq ι] in
theorem coord_der {u v : ℝ → V 3 ι} {d : Set ℝ}
    (hp : ∀ i, (tor 3).Prim (fun r => u r i) (fun r => v r i) d)
    (hv : (H 3 ι).ContOn j v d) (hi : d.OrdConnected) : Der d u v :=
  fun i => (hp i).deriv_read ((((H 3 ι).op_lower le_rfl).atIndex i).contOn hv) hi

namespace Stage

variable (h : Stage W l J L a b s t j m x f)
include h

section
open scoped Price
omit [DecidableEq ι]

theorem ready : Ready L (uIcc s t) := ⟨_, h.reg.op, h.slab, h.reg.base⟩

theorem mem {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a b)) : Ev (r ∈ W.I) := by
  evt [hr, h.subset] with hr sub; exact sub hr

theorem cu : Ct (uIcc a b) j (fun r => (x r).1) :=
  h.cx.mono fun hx => (Y.fst_op _).contOn hx

theorem cv : Ct (uIcc a b) (j-1) (fun r => (x r).2) :=
  h.cx.mono fun hx => (Y.snd_op _).contOn hx

theorem cz : Ct (uIcc a b) (j-2) (acc l m x f) := by
  obtain ⟨_, _, hb⟩ := h.bounds
  evt [hb, h.cx, h.cf] with hb hx hf
  exact (((Y.snd_op _).contOn (hb.valid.cont_gen hx)).lower (by price only)).add
    (hf.lower (by price only))

theorem du : Ev (Der (uIcc a b) (fun r => (x r).1) (fun r => (x r).2)) := by
  evt [h.sol, h.cv] with hs hv
  refine coord_der ?_ hv ordConnected_uIcc
  simpa only [Prod.fst_add, add_zero] using! (Y.prim_iff.mp hs).1

theorem dv : Ev (Der (uIcc a b) (fun r => (x r).2) (acc l m x f)) := by
  evt [h.sol, h.cz] with hs hz
  exact coord_der (Y.prim_iff.mp hs).2 hz ordConnected_uIcc

/-- We may replace the generator by a para generator for the equation estimates. -/
theorem compare {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a b)) :
    ∃ (c : ℋ (ConeCover 3)) (B : ℋ ℕ), (∀ n, ordinary.Dom ((Mode.para c B).cost n) 1) ∧
      Small (Y ι) j (l.gen m r (x r) - l.gen (.para c B) r (x r)) := by
  let cell0 : ConeCover 3 := grid ∅ 1
  by_cases e : Ev (m = .raw)
  · obtain ⟨M, N, hb⟩ := h.bounds
    obtain ⟨p, C, _, g⟩ := LinearEq.op_gen_gain ι j
      (Ev.const_iff.mp (by evt [e, hb]; exact hb.level e))
    refine ⟨cell0, 0, (fun _ => cv_const.dom), ((h.wx r hr).small (sub_one_lt _)).op
      (C := C * cell0.cost p ^ p * (M + N))
      (f := fun y => l.gen m r y - l.gen (.para cell0 0) r y) ?_⟩
    evt [hb, e, hr]
    rw [e] at hb ⊢
    exact g hb _ _ _ hr
  · let : Nonempty (ConeCover 3) := ⟨cell0⟩
    have alt : ∀ m : Mode, m ≠ .raw → ∃ c B, m = .para c B
      | .para _ _, _ => ⟨_, _, rfl⟩
      | .raw, g => (g rfl).elim
    obtain ⟨c, hc⟩ := Ev.exists_iff.mp ((Ev.not_iff.mpr e).mono fun h => alt _ h)
    obtain ⟨B, hc⟩ := Ev.exists_iff.mp hc
    refine ⟨c, B, fun n => ?_, (Small.zero _ _).congr (by evt [hc]; rw [hc, sub_self])⟩
    exact (h.cost n).congr (by evt [hc]; rw [hc])

end

theorem cn (e) : Ct (uIcc a b) (j-1) (fun r => relVel l e r (x r)) :=
  h.cv.sub (h.cu.act (h.reg.control.graph (!e)).ts h.subset)

theorem wn {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a b)) (e) :
    Weak (H 3 ι) (j-1) (relVel l e r (x r)) := by
  obtain ⟨u, v⟩ := pieces (h.wx _ hr)
  exact v.sub (((h.reg.control.graph (!e)).eval r (h.mem hr)).sy.actW u)

def relVel' (L : LinearEq ι) (m : Mode) (x : ℝ → State ι) (f : ℝ → V 3 ι) (e : Bool) (r : ℝ) :=
  acc L m x f r - (PDO.dt (A L (!e)) r ⋆ₒ (x r).1 + A L (!e) r ⋆ₒ (x r).2)

theorem error (r : ℋ ℝ) (hr : Ev (r ∈ uIcc a b)) (e : Bool) :
    Small (H 3 ι) (j-1) (relVel' l m x f e r - G l e r ⋆ₒ relVel l e r (x r) - f r) := by
  obtain ⟨c, B, hc, he⟩ := h.compare hr
  obtain ⟨p, q, hp, hq, eqn⟩ := h.reg.control.velocity (h.mem hr) c B hc e
  obtain ⟨u, v⟩ := pieces (h.wx _ hr)
  refine ((he.op (Ev.all (Y.snd_op j))).sub ((hp.gainS u).add (hq.gainS v))).congr ?_
  evt [eqn (x r) u.has v.has] with eqn
  rw [Prod.snd_sub, sub_eq_iff_eq_add.mp eqn]
  unfold relVel relVel' acc
  abel

theorem law (pt : TestPass l a b j x f e) :
    Law (flow L e) j s t (signed l e a (x a)) (signed l e b (x b)) := by
  let n : ℋ (ℝ → V 3 ι) := fun r => relVel l e r (x r)
  let w : ℋ (ℝ → V 3 ι) := relVel' l m x f e
  have hi : Ev (uIcc a b).OrdConnected := Ev.all ordConnected_uIcc
  have c := h.reg.control
  have g := c.graph (!e)
  have gd := ts_dt g
  have k := c.Linv e
  -- Equation of the relative velocity n.
  have cw : Ct (uIcc a b) (j-2) w :=
    h.cz.sub ((h.cu.act gd h.subset).lower.add (h.cv.act g.ts h.subset).lower)
  have d : Ev (Der (uIcc a b) n w) := by
    evt [h.dv, g.ts.opM_der (by decide) (1/2) h.subset hi h.du h.cu h.cv] with h k
    exact h.sub k
  -- Transform once more by the extractor.
  refine law_pair (u := fun r => signed l e r (x r)) (g := A l e)
    (q := fun r => (smooth l).Linv e r ⋆ₒ f r) h.reg.op (h.reg.reg e) h.left h.right h.slab
    ((h.cn e).act k.ts h.subset).lower
    (k.ts.opM_der (by decide) (1/2) h.subset hi d (h.cn e) cw)
    (h.cf.act k.ts h.subset).lower pt
    (fun r hr => (k.eval r (h.mem hr)).sy.actW (h.wn hr e)) ?_
    (fun r _ hr hs => ⟨_, h.reg.sign (h.mem hr) hs e⟩)
  -- Error in the transformed equation.
  intro r hr
  have rr := h.mem hr
  exact displace (h.wn hr e) (cw.has hr) (h.cf.has hr) (h.error _ hr e)
    (k.eval r rr).sy ((ts_dt k).eval r rr)
    ((c.g_str e).eval r rr).sy ((c.graph e).eval r rr).sy
    ((c.extractor e).eval r rr).sy

theorem conclude (pt : ∀ e, TestPass l a b j x f e) :
    HF L j s t (x a) (x b) := by
  have con : Obs (d := 3) (1 : Symb 3 ℝ) := Cos.const 1
  have ha := Ev.all (show a ∈ uIcc a b from left_mem_uIcc)
  have hb := Ev.all (show b ∈ uIcc a b from right_mem_uIcc)
  refine ⟨h.ready, con, h.wx _ ha, h.wx _ hb, fun e B hB => ?_⟩
  have law := h.law (pt e)
  have hp := h.ready.pull hB con j e
  rw [← endpoint (e := e) h.reg (h.mem hb) h.right (h.wx _ hb) hB, law.pull _ hB,
    ← endpoint (e := e) h.reg (h.mem ha) h.left (h.wx _ ha) hp]
  refine defect_congr_off_zero fun z hz => ?_
  simp only [Flow.pull, flow_ray,
    flow_wt (h.reg.base.track (by decide) h.slab hz e), maskPull, Pi.one_apply, one_smul]

end Stage

/-! ### Energy tests for the robust case

To get `PairTest` in the equation for signed displacement, suffice to get
it for (relative velocity, f): see `EnergyTest.act`. On pairing f with
a Hermitian test of the relative velocity, the latter test can be rewritten
through first derivatives, modulo harmless error: see `Velocity.choir`.
-/

section robust
omit [DecidableEq ι]

def NullTest (a b : ℋ ℝ) (f v : ℋ (ℝ → V 3 ι)) : Prop :=
  Ct (uIcc a b) 0 v ∧ Cv (∫ r in a..b, rpair (f r) (v r)) 0

namespace NullTest
open StableAttractors.Extensions
variable {u v : ℋ (ℝ → V 3 ι)}

theorem add (hf : Ct (uIcc a b) 0 f) (hu : NullTest a b f u) (hv : NullTest a b f v) :
    NullTest a b f (u+v) := by
  refine ⟨hu.1.add hv.1, ?_⟩
  have hc := hu.2.add hv.2
  rw [add_zero] at hc
  apply Cv.congr_ev hc
  evt [hf.rp hu.1, hf.rp hv.1, hf, hu.1, hv.1] with c d F h g
  rw [← intervalIntegral.integral_add c.intervalIntegrable d.intervalIntegrable]
  exact intervalIntegral.integral_congr fun r hr =>
    (rpair_add (F.has hr) (h.has hr) (g.has hr) (by simp)).symm

theorem small (ha : Cv a s) (hb : Cv b t) (hf : Ct (uIcc a b) 0 f) (hu : Ct (uIcc a b) 0 u)
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Small (H 3 ι) (-1) (f r))
    (hw : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Weak (H 3 ι) 1 (u r)) :
    NullTest a b f u := by
  have h : Ev (∃ r ∈ uIcc a b, (∫ p in a..b, rpair (f p) (u p)) = rpair (f r) (u r) * (b-a)) := by
    evt [hf.rp hu] with h
    simpa using mvt_uIcc_within
      (fun r hr => h.integral_hasDerivWithinAt ordConnected_uIcc left_mem_uIcc hr)
  obtain ⟨r, hr⟩ := Ev.exists_iff.mp h
  have rr := hr.mono (·.1)
  have c := ((hs r rr).conv_rpair (hw r rr).bd (by simp)).mul (hb.sub ha)
  rw [zero_mul] at c
  exact ⟨hu, c.congr' (hr.mono fun h => h.2.symm)⟩

end NullTest

def JetTest (T : Clock) (a b : ℋ ℝ) (x : ℋ (ℝ → State ι)) (f : ℋ (ℝ → V 3 ι)) : Prop :=
  ∀ B : ℋ (TM ι), plan.TStrong T 1 1 10 0 1 B →
    Ev (∀ r ∈ T.dom, ∀ z, (B r z).conjTranspose = B r z) →
    ∀ i, Cv (∫ r in a..b, rpair (f r) (B r ⋆ₒ (x r).jet (some i))) 0

theorem pair_rate {D : ℋ (SymbM ι)} (hd : Op 0 D)
    {u v : ℋ (V 3 ι)} (hu : Has 0 u) (hv : Has 0 v) :
    Ev (pairRate D u v = rpair v ((D + ct D) ⋆ₒ u)) := by
  evt [hd.rp_act hv hu, hd.add_act hd.ct hu, hv, hd.act hu, hd.ct.act hu] with h e hv a b
  rw [pairRate, e, rpair_add hv a b (by simp), ← h, rpair_comm u]

end robust

namespace Stage
variable (h : Stage W l J L a b s t 1 m x f)
include h
open Velocity

omit [DecidableEq ι] in
theorem source : Ct (uIcc a b) 0 f := by simpa using! h.cf

theorem rel_ct (e) : Ct (uIcc a b) 0 (fun r => relVel l e r (x r)) := by simpa using! h.cn e

variable (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Small (H 3 ι) (-1) (f r))
  (ht : JetTest W.t a b x f)
include hs ht

theorem vanishes (e : Bool) {B : ℋ (TM ι)} (hb : plan.TStrong W.t 1 1 10 0 1 B)
    (hg : Ev (∀ r ∈ W.I, ∀ z, (B r z).conjTranspose = B r z)) :
    NullTest a b f (fun r => B r ⋆ₒ relVel l e r (x r)) := by
  let p : ℋ (TSy ℝ) := (smooth l).root (!e)
  have c := h.reg.control
  have hp : plan.TStrong W.t 1 1 10 1 1 p :=
    ((c.root (!e)).strong.lower_time (by decide)).lower (by decide)
  let w (i : Fin 4) : ℋ (ℝ → V 3 ι) :=
    fun r => voice 1 (p r) (B r) i ⋆ₒ (x r).jet (some i)
  -- One test per derivative, then combine.
  have test (i) : NullTest a b f (w i) := by
    have g := voice_strong hp hb .refl .refl i
    rw [one_mul] at g
    have j : Ct (uIcc a b) 0 (fun r => (x r).jet (some i)) := by
      evt [h.cx] with hx
      simpa using! (Y.op_jet_all _ (some i)).contOn hx
    exact ⟨(j.act g.ts h.subset).lower,
      ht _ g (hg.mono fun h r hr z => voice_herm _ _ _ _ _ (h r hr z)) i⟩
  let u : ℋ (ℝ → V 3 ι) := quad (fun i => w i)
  let v : ℋ (ℝ → V 3 ι) := fun r => B r ⋆ₒ relVel l e r (x r)
  have hf := h.source
  have hu : NullTest a b f u :=
    (test 0).add hf (((test 1).add hf (test 2)).add hf (test 3))
  -- It's the desired test modulo a test improving regularity by one.
  suffices k : NullTest a b f (v-u) by
    simpa only [sub_add_cancel] using! k.add hf hu
  have cv : Ct (uIcc a b) 0 v := ((h.rel_ct e).act hb.ts h.subset).lower
  refine NullTest.small h.left h.right hf (cv.sub hu.1) hs fun r hr => ?_
  have rr := h.mem hr
  obtain ⟨d, v₀⟩ := pieces (h.wx r hr)
  have one : (@plan 3).g.Dom (1 : ℋ ℝ) (1 : ℋ ℝ) := .refl
  obtain ⟨E, hE, eqn⟩ := choir (hp.eval _ rr)
    (((c.zero_order (!e)).eval _ rr).lower (by decide))
    (hb.eval _ rr) .refl .refl
    (l := 0) (γ := 1) (by decide) (by simpa using one)
    (by
      change (@plan 3).g.Dom ((1:ℝ)^2 * (1*1)) 1
      simpa using one)
    (x r) (has_plan d.has) (has_plan v₀.has)
  exact (hE.sy.actW d).neg.congr (eqn.mono fun g => by rw [g, neg_sub]; rfl)

theorem test_rel (e : Bool) :
    EnergyTest W.t a b (fun r => relVel l e r (x r)) f := by
  intro B hb
  refine (h.vanishes hs ht e (hb.add hb.conjTranspose) ?_).2.congr_ev ?_
  · exact Ev.all fun r _ z => by simp [add_comm]
  have eqn : Ev (∀ r ∈ uIcc a b,
      pairRate (B r) (relVel l e r (x r)) (f r) =
        rpair (f r) ((B r + ct (B r)) ⋆ₒ relVel l e r (x r))) := by
    exact Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun hr =>
      pair_rate (hb.ts.eval _ (h.mem hr)) ((h.rel_ct e).has hr) (h.source.has hr)
  exact eqn.mono fun g => (intervalIntegral.integral_congr g).symm

theorem test_sign (e : Bool) :
    EnergyTest W.t a b (fun r => up 1 (signed l e r (x r)))
      (fun r => up 1 ((smooth l).Linv e r ⋆ₒ f r)) := by
  let K : ℋ (TM ι) := fun r => Weyl.wt 1 ⋆ₛ (smooth l).Linv e r
  have hw : (@plan 3).TStrong W.t 1 1 10 1 1 (fun _ => Weyl.wt (ι := ι) 1) :=
    ((plan.strong_weightM ι 1).lower le_top).tStrong
  have hk : plan.TStrong W.t 1 1 10 (-1) 1 ((smooth l).Linv e) :=
    ((h.reg.control.Linv e).lower_time (by decide)).lower (by decide)
  have k : plan.TStrong W.t 1 1 10 0 1 K := by
    simpa only [one_mul, add_neg_cancel] using! hw.compM hk (1/2)
  have ct := h.rel_ct e
  have cf := h.source
  refine (h.test_rel hs ht e).act h.subset ct cf k fun r hr => ?_
  have rr := h.mem hr
  have w := hw.ts.eval _ rr
  have k := hk.ts.eval _ rr
  evt [w.cir_act k (ct.has hr), w.cir_act k (cf.has hr)] with p q
  exact ⟨by rw [signed, ← wt_act, ← p], by rw [← wt_act, ← q]⟩

end Stage

/-! ### Setting up -/

omit [DecidableEq ι] in
/-- Trim endpoints with negligible change (avoids regularity beyond them). -/
theorem trim (hx : Ev ((Y ι).ContOn j x (uIcc a b))) (hn : Ev (a ≠ b))
    {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a b)) (hs : Cv r s) :
    ∃ u : ℋ ℝ, Ev (u ∈ uIoo a b) ∧ Cv u s ∧ Small (Y ι) j (x r - x u) := by
  obtain ⟨ε, h0, hp⟩ := exists_pos_cv_zero
  have he : Ev (∃ u ∈ uIoo a b, dist r u < ε ∧ (Y ι).Bd j (x u - x r) ε) := by
    evt [hx, hn, hr, hp]
    have g := (hx r hr).mono (nhdsWithin_mono r uIoo_subset_uIcc_self)
    have : (𝓝[uIoo a b] r).NeBot := by
      rwa [← mem_closure_iff_nhdsWithin_neBot, closure_uIoo hn]
    apply Eventually.exists (f := 𝓝[uIoo a b] r)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds r hp),
      g.ev, g.tendsto.eventually (gt_mem_nhds hp)] with u hu hd has bd
    exact ⟨hu, Metric.mem_ball'.mp hd, (has.sub g.has).bd.mono bd.le⟩
  obtain ⟨u, he⟩ := Ev.exists_iff.mp he
  refine ⟨u, he.mono (·.1), ?_, ?_⟩
  · exact hs.congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (he.mono fun h => h.2.1.le) h0)
  · apply Small.of_bd _ h0
    evt [he]; rw [← neg_sub]; exact he.2.2.neg

theorem pass_zero (e : Bool) : TestPass l a b j x 0 e := by
  have h : up j (0 : V 3 ι) = 0 := by rw [← wt_act, opM_zero]
  simp only [TestPass, Pi.zero_apply, opM_zero, h]
  exact pairTest_zero _ _ _

variable {M N : ℝ}

def interior (a b : ℋ ℝ) : Window := ⟨uIoo a b, Ev.all isOpen_Ioo⟩

omit [DecidableEq ι] in
theorem setup (hr : Ready L (uIcc s t)) (hc : Approx l a b L s t) (hl : Ev (l.Low (uIcc a b) M)) :
    ∃ J, uIcc s t ⊆ J ∧ Regime (interior a b) l J L := by
  obtain ⟨J, hJ, hi, hb⟩ := hr
  have sub : Ev ((interior a b).I ⊆ uIcc a b) := by evt []; exact uIoo_subset_uIcc_self
  have cv (r : ℋ ℝ) (h : Ev (r ∈ (interior a b).I)) :=
    conv_uIcc hc.left hc.right (r := r) (by evt [sub, h]; exact sub h)
  refine ⟨J, hi, hJ, hb, ?_, Or.inl (fun r h => ⟨_, (cv r h).1⟩), ?_, ?_, ?_⟩
  · intro r u hr hu
    rw [tendsto_nhds_unique hu (cv _ hr).1]; exact hi (cv _ hr).2
  · evt [hl, sub]
    exact fun r h => (hl.bd r (sub h)).1.per
  · evt [hl, sub]
    exact fun x h => hl.good x (sub h)
  · exact fun x y h g => hc.jets x y h (by evt [sub, g]; exact sub g)

omit [DecidableEq ι] in
theorem op_U (ha : Cv a s) (hb : Cv b t) (hl : Ev (l.Bounds m (uIcc a b) j M N))
    (cost : ∀ n, ordinary.Dom (m.cost n) 1) {r : ℋ ℝ} (hr : Ev (r ∈ uIcc a b)) :
    ∃ C : ℝ, Ev ((Y ι).Op j (Y ι) j (l.U m r a) C) := by
  obtain ⟨n, g⟩ := LinearEq.uniform_U ι j
  obtain ⟨c, hc⟩ := (cost n).exists_cv
  obtain ⟨C, _, u⟩ := g M N (|t-s|+1) (c+1)
  refine ⟨C, ?_⟩
  evt [hl, hr, hc.ev (ge_mem_nhds (lt_add_one _)),
    Cv.ev ((hb.sub ha).abs) (ge_mem_nhds (lt_add_one _))] with h r p q
  exact u h p r left_mem_uIcc ((abs_sub_left_of_mem_uIcc r).trans q)

omit [DecidableEq ι] in
theorem fixed (hL : L.Backdrop 100 univ)
    {U : Set ℝ} (hc : IsCompact U) (hi : Ev (W.I ⊆ U)) :
    Regime W L univ L := by
  refine ⟨isOpen_univ, ⟨fun x hx => (hL.reg x hx).lower (by decide), hL.per, hL.good⟩,
    fun _ _ _ _ => trivial, Or.inl ?_, ?_, ?_, fun _ _ hx _ =>
      near_fixed (hL.reg _ (show _ ∈ univ from trivial)) hx⟩
  · intro r hr
    obtain ⟨s, _, hs⟩ := exists_cv_mem (x := r) hc (by evt [hi, hr]; exact hi hr)
    exact ⟨s, hs⟩
  · evt []; exact fun r _ => hL.per r trivial
  · evt []; exact fun x _ => hL.good x trivial

end Arg

-- end internal

public section
variable {ι : Type} [Fintype ι]
variable {l : ℋ (LinearEq ι)} {a b : ℋ ℝ} {L : LinearEq ι} {s t : ℝ}

open Arg -- internal

theorem Approx.of_cv (ha : Cv a s) (hb : Cv b t)
    (h : ∀ (x : ℋ (X 4)) (y : X 4), Cv x y → Ev (x 0 ∈ uIcc a b) → CvJet 100 l x L y) :
    Approx l a b L s t := /-impl-/
  ⟨ha, hb, fun x y hx ht => Ric.Q.near_cv (h x y hx ht)⟩

variable [DecidableEq ι]

/-- Qualitative propagation for a sequence of wave evolutions. -/
theorem evolve (hL : Ready L (uIcc s t)) (hc : Approx l a b L s t)
    {j M N : ℝ} {m : ℋ Mode}
    (hb : Ev (l.Bounds m (uIcc a b) j M N))
    (hm : ∀ n, ordinary.Dom (m.cost n) 1)
    (hj : Ev (m = .raw → 0 ≤ j))
    {x : ℋ (State ι)} (hx : Weak (Y ι) j x) :
    HF L j s t x (l.U m b a x) := /-impl-/ by
  have hv := hb.mono fun h => h.valid
  have hy := hx.has
  let y : ℋ (ℝ → State ι) := fun r => l.U m r a x
  have ya : Ev (y a = x) := by evt [hv, hy]; exact hv.U_self left_mem_uIcc hy
  by_cases e : Ev (a = b)
  · obtain rfl := tendsto_nhds_unique (hc.left.congr_ev e) hc.right
    exact (refl hL hx).congr
      (by simpa using! Small.zero (Y ι) j)
      ((Small.zero _ _).congr (by evt [e, ya]; change 0 = y b - x; rw [← e, ya, sub_self]))
  have ne := Ev.not_iff.mpr e
  have cont : Ev ((Y ι).ContOn j y (uIcc a b)) := by
    evt [hv, hy]; exact hv.cont_U left_mem_uIcc hy
  -- Take the slab interior as window. Trim times to it.
  obtain ⟨p, hp, ha, sp⟩ := trim cont ne (Ev.all left_mem_uIcc) hc.left
  obtain ⟨q, hq, hq', sq⟩ := trim cont ne (Ev.all right_mem_uIcc) hc.right
  obtain ⟨J, hi, h⟩ := setup hL hc (hb.mono fun h => h.low)
  have hint : Ev (uIcc p q ⊆ (Arg.interior a b).I) := by
    evt [hp, hq]
    exact ordConnected_Ioo.uIcc_subset hp hq
  have sub : Ev (uIcc p q ⊆ uIcc a b) := by
    evt [hint]
    exact hint.trans uIoo_subset_uIcc_self
  -- Build the stage on the trimmed slab.
  have low : Ev (l.Bounds m (uIcc a b) (j-1) M N) := by
    evt [hb, hj]; exact hb.lower (sub_one_lt _).le fun h => by linarith only [hj h]
  have v : Stage (Arg.interior a b) l J L p q s t j m y 0 := by
    refine ⟨⟨M, N, ?_⟩, hm, ?_, h, ha, hq', hi, hint, ?_, ?_, ?_⟩
    · evt [hb, sub]; exact hb.subset sub ordConnected_uIcc isCompact_uIcc
    · evt [hv, hy, sub]; exact HScale.Prim.subset (hv.solves_U left_mem_uIcc hy) sub
    · evt [cont, sub]; exact cont.mono sub
    · exact Ev.all (HScale.has_zero _ _).contOn_const
    -- Weak smallness using estimates at this level and one lower.
    intro r hr
    have rr : Ev (r ∈ uIcc a b) := by evt [hr, sub]; exact sub hr
    exact hx.op (op_U hc.left hc.right hb hm rr).choose_spec
      (op_U hc.left hc.right low hm rr).choose_spec
  exact (v.conclude pass_zero).congr (sp.congr (by evt [ya]; rw [ya])) sq

open PDO
open scoped Matrix.Norms.Elementwise

/-- Robust defect propagation. The acceleration perturbation `f` is allowed loss one
but must pass a family of energy tests. Used with [V] L2 perturbations.
Hypotheses for convenience as in the application; for example the
continuity assumption on x could here also be weakened to level 1. -/
theorem perturbed (hL : L.Backdrop 100 univ)
    (ha : Cv a s) (hb : Cv b t)
    {x : ℋ (ℝ → State ι)} {f : ℋ (ℝ → V 3 ι)}
    (hx : Ev ((Y ι).ContOn 2 x (uIcc a b)))
    (hf : Ev ((H 3 ι).ContOn 0 f (uIcc a b)))
    (he : Ev (L.Solves .raw (uIcc a b) x (fun r => (0, f r))))
    (hw : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Weak (Y ι) 1 (x r))
    (hs : ∀ r : ℋ ℝ, Ev (r ∈ uIcc a b) → Small (H 3 ι) (-1) (f r))
    (hp : ∀ (J : Set ℝ) (hJ : IsOpen J), Ev (uIcc a b ⊆ J) →
      ∀ B : ℋ (ℝ → Symb 3 (EndMat ι)), plan.TStrong (clock J (Ev.all hJ)) 1 1 10 0 1 B →
        Ev (∀ r ∈ J, ∀ z, Matrix.conjTranspose (B r z) = B r z) →
        ∀ i, Cv (∫ r in a..b, rpair (f r) (opM (1/2) (B r) ((x r).jet (some i)))) 0) :
    HF L 1 s t (x a) (x b) := /-impl-/ by
  -- Uniform bounds, using backdrop on a fixed collar.
  obtain ⟨J, hJ, ho, hc, hi, _⟩ := collar_uIcc (s := s) (t := t) isOpen_univ (subset_univ _)
  have hj := ev_uIcc ha hb hJ hi
  obtain ⟨M, hM⟩ := LinearEq.exists_low_of_COn (a := L)
    ho.convex.closure.ordConnected hc ((infinite_of_mem_nhds _
      (hJ.mem_nhds (hi left_mem_uIcc))).nontrivial.mono subset_closure)
    (fun x _ => (hL.reg x trivial).lower (by decide)) (fun r _ => hL.per r trivial)
    (fun x _ => hL.good x trivial)
  -- Can now build on any fixed bounded open window containing the slabs.
  have build (U) (u : IsOpen U) (c : IsCompact (closure U)) (i : Ev (uIcc a b ⊆ U)) :
      Stage ⟨U, Ev.all u⟩ L univ L a b s t 1 .raw x f := by
    refine ⟨⟨M, M, ?_⟩, fun _ => cv_const.dom, he, fixed hL c (Ev.all fun h => subset_closure h),
      ha, hb, subset_univ _, i, hx.mono (fun h => h.lower (by norm_num)), by simpa using! hf, hw⟩
    evt [hj]
    exact (hM.subset (hj.trans subset_closure)).bounds ordConnected_uIcc isCompact_uIcc _
      (by norm_num) (by norm_num)
  -- So apply to the collar; to justify each energy test, just use its window.
  exact (build J hJ hc hj).conclude fun e U u c i =>
    (build U u c i).test_sign hs (hp U u i) e

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF
