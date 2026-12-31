module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Arrivals
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Resolution
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.ShortAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearTrace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugParameter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fredholm

/-!
# Return estimates and linear inversion

We analyze linear evolutions, then a moving Jacobian useful in the seam
problem, with polynomial control.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive BoardMemo
@[expose] public section
noncomputable section

section

open Set Filter Topology Scale
open Source (Config)

variable {c : Config} {s : Stage} {K : Scale} {p q : ℋ (Play c)} {m : Bool}
variable {j k : ℕ} {B : Set (X 3)}

theorem Play.Cost.mono {p : Play c} {M N : ℝ} (h : p.Cost m B k M) (le : M ≤ N) :
    p.Cost m B k N := by
  intro free a b hw hab u v r hu hm hb hv
  obtain ⟨h₁, h₂⟩ := h free a b hw hab u v r hu hm hb hv
  have e := mul_le_mul_of_nonneg_right le hb.nonneg
  exact ⟨h₁.mono e, fun ha => (h₂ ha).trans e⟩

theorem Venue.canTune (h : Venue K s p m) : Ev (m = true → p.CanTune) :=
  h.can.mono fun h e => by cases e; exact h

variable [c.Ready]

theorem Venue.cost (h : Venue K s p m) (hB : Box B) (hk : Working c k) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (p.Cost m B k M) := by
  obtain ⟨M, hM, he⟩ := h.estimate hB hk
  refine ⟨_, hM.add hM, ?_⟩
  evt [he, h.host_ev, h.canTune] with he hp ho
  exact hp.cost_of_short hk ho he.2

abbrev Play.spin (p : Play c) (f : Bool) := p.prop f 0 p.L 0

omit [c.Ready] in
theorem Play.Window.spin {p : Play c} {f} : p.Window f 0 p.L :=
  ⟨(zero_add _).ge, fun _ => rfl⟩

theorem PolyHost.spin (h : PolyHost K s p) (f : Bool) (hk : Working c k) :
    MildOp K (level c) k (p.spin f) :=
  let ⟨M, hM, hc⟩ := h.venue.cost Box.empty hk
  ⟨M, hM, h.host_ev.mp (hc.mono fun hc hp =>
    hp.prop_op_of_cost hk .spin hp.stage.pos.le hc)⟩

theorem PolyHost.mon (h : PolyHost K s p) (hk : Working c k) :
    MildOp K (level c) k p.mon := h.spin false hk

/-! ## Linearization of the IVP and linear propagation

From now on we use exclusively the slab based at zero.
-/

omit [c.Ready] in
theorem Drive.admits {p : Play c} (ho : m = true → p.CanTune) {l : ℕ}
    (hk : k+500 ≤ l) (e : Drive c B l) : p.Admits k (e.send m) :=
  ⟨(e.reg m).lower hk, by cases m; exact .inl rfl; exact .inr (ho rfl)⟩

variable {r : ℕ}

/-- Any real solution computes the block response trace. -/
theorem Play.Host.trace_response {p : Play c} (hp : p.Host) {f u} {v : State c}
    (hk : Working c k) (hl : c.W ≤ r) (hr : r ≤ 4*c.W)
    (hu : p.Admits k u) (hv : v.Has k) (vr : v.Real)
    {x} (hx : p.LinWith f p.block u x)
    (hi : Snap.Agree (p.slice 0) (p.linSnap u x 0).ofReal v.decode)
    (hg : p.Reg p.block r x) :
    p.linTrace p.toStage p.block r x =
      p.linTrace p.toStage p.block r (p.responseR f 0 p.L u v) := by
  obtain ⟨hy, hy', hy''⟩ := hp.responseR (free := f) hk .spin hp.stage.pos hu hv vr
  exact hp.linTrace_congr hp.stage.pos (by costs c [hr]) hl hg (hy''.lower (by omega))
    (hp.unique hp.stage.pos .spin hu.profile hx hy
      (Snap.agree_real.mp (hi.trans hy'.symm)))

namespace Game

/-- A return map at a point corresponding to q, with the expected value
and differential. -/
structure Shows (g : Game c) {I : Set ℝ}
    (D : g.Entry k → Board c j × Record c ℝ g.s I r)
    (d : g.Entry k) (q : Play c) : Prop where
  host : q.Host
  stage : q.toStage = g.s
  seam : (D d).1.val = d.2.val
  trace : (D d).2 = q.trace g.s I r
  push (v) :
    let y := fderiv ℝ D d v
    let u := v.1.send g.move
    y.1.val = q.propR g.free 0 q.L u v.2.val ∧
    y.2 = q.linTrace g.s I r (q.responseR g.free 0 q.L u v.2.val)

namespace Model

variable {g : Game c} {F : ℋ (g.IVP 0)} {d : ℋ (g.Entry k)}
    (h : g.Model K p 0 F)

omit [c.Ready] in
theorem here (h : g.Model K p 0 F) : Ev (g.s.L ∈ g.I 0) := h.last (Ev.all rfl)

include h
variable (hit : g.Hit K p 0 q d)
include hit

theorem venue : Venue K g.s q g.move := (h.transfer hit.toGuest).1

theorem predicted (le : base c ≤ k) (hr : r ≤ 4*c.W) :
    Ev (F.predict g.s.L (g.lower le d) = d.2.val ∧
      F.record r (g.lower le d) = q.trace g.s (g.I 0) r) := by
  evt [h.prepare.rolls, (h.venue hit).prepare.rolls, hit.state,
    h.capture (hit.lower le) hr, h.here]
    with hp hq hs hc ht
  exact ⟨by rw [hc.2 _ ht, hp.looped.state.eq, hq.looped.state.eq, hs], hc.1⟩

theorem shows (f : g.View k j r) : Ev (g.Shows (F.display f g.s.L) d q) := by
  have hv := h.venue hit
  have hb : (c.r+1)+500 ≤ g.h := by costs c [h.budget]
  evt [hv.stage, hv.host_ev, hv.canTune, h.tangent f hit, h.here,
    h.predicted hit f.enter f.limit, h.display_val h.here f hit.small]
    with hs hq ho ht he hp hd
  refine ⟨hq, hs, hd.trans hp.1, hp.2, fun v => ?_⟩
  obtain ⟨x, hl, hg, hi, read⟩ := ht v
  obtain ⟨ar, tr⟩ := read _ he
  have I : g.I 0 = q.block := by rw [hs]; simp [Game.I, Stage.block]
  rw [I] at hl hg
  rw [←hs] at hi
  have hw : Working c (c.r+1) := by costs c []
  have hy := Drive.admits ho hb v.1
  have hv := v.2.has.lower (Nat.cast_le.mpr f.input)
  constructor
  · have hr := right_mem_Icc.mpr hq.stage.pos.le
    have ha := hq.holds hw .spin hq.stage.pos hy hv hl hi hr
    rw [hs] at ha ⊢
    exact (ar.lower ((by decide : 5 ≤ 10).trans f.output)).unique h.valid le_rfl
      (ha.lower (by costs c []))
  · apply tr.symm.trans
    rw [I, ←hs]
    exact hq.trace_response hw f.order f.limit hy hv v.2.real hl hi
      (hg.lower (by costs c [f.limit]))

/-- Comparison at two hits (here the second is the center), with
loss, via the differential description. -/
theorem change (f : g.View k j r)
    (v : ℋ (g.Entry k)) (hv : K.Modt v) :
    Tiny K (level c) j
      (q.propR g.free 0 q.L (v.1.send g.move) v.2.val -
        p.propR g.free 0 p.L (v.1.send g.move) v.2.val) := by
  have hf := h.display h.here f
  have hn := (hf.fderiv (m := 1) (by decide)).negl le_rfl (negl_sub_origin.mpr hit.small)
  refine (tiny_leaf.mpr (hn.at_modt hv).fst).congr ?_
  evt [h.shows hit f, h.shows h.refl f] with hd hz
  exact congrArg₂ (· - ·) (hd.push v).1 (hz.push v).1

omit hit in
/-- Decomposition at center: para evolutor plus smoothing. -/
theorem split (hk : c.r+1 ≤ k) :
    Ev (∀ v : g.Entry k,
      p.propR g.free 0 p.L (v.1.send g.move) v.2.val =
      F.prop g.s.L 0 v.2.val + (F.slope g.s.L (g.lower (h.low hk).enter v)).val) := by
  have f := h.low hk
  evt [h.shows h.refl f, h.center h.here f] with hd he
  exact fun v => (hd.push v).1.symm.trans (he v)

end Model
end Game

/-! ## Real-imaginary reduction -/

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {S : HScale E} {x : ℋ E}
    {A B : ℋ (E → E)}

/-- Splitting into real pieces; includes a clause allowing us to carry
lower-level negligibility, useful when working with HF sequences. -/
theorem Mild.split (h : Mild K S k x) :
    ∃ u v : ℋ (Leaf S k), K.Modt u ∧ K.Modt v ∧
      Ev (u.val + Complex.I • v.val = x) ∧
      ∀ l, l ≤ k → Tiny K S l x → Tiny K S l u.val ∧ Tiny K S l v.val := by
  let w : ℋ (S.Space k) := S.pack k x
  have we : Ev (w.val = x) := h.has.mono fun h => h.pack_val
  have hm : K.Modt w := (h.congr (we.mono Eq.symm)).norm.mono_norm (Ev.all le_rfl)
  refine ⟨_, _, hm.fixL Leaf.re, hm.fixL Leaf.im, we.mono (Leaf.split w |>.trans ·), ?_⟩
  intro l le hx
  let y : ℋ (S.Space l) := S.incl (Nat.cast_le.mpr le) w
  have hy : Tiny K S l y.val := hx.congr (we.mono Eq.symm)
  have hy : K.Negl y := hy.norm.mono_norm (Ev.all le_rfl)
  exact ⟨tiny_leaf.mpr (hy.fixL Leaf.re), tiny_leaf.mpr (hy.fixL Leaf.im)⟩

theorem Tiny.by_parts {l : ℕ} (le : l ≤ k)
    (ha : MildOp K S l A) (hb : MildOp K S l B) (hx : Mild K S k x)
    (h : ∀ u : ℋ (Leaf S k), K.Modt u →
      (∀ i, i ≤ k → Tiny K S i x → Tiny K S i u.val) →
      Tiny K S j (A u.val - B u.val)) :
    Tiny K S j (A x - B x) := by
  obtain ⟨u, v, hu, hv, e, g⟩ := hx.split
  have hr := h u hu (fun i hi ht => (g i hi ht).1)
  have hi := h v hv (fun i hi ht => (g i hi ht).2)
  refine (hr.add (hi.smul (K.const_bd Complex.I).modt)).congr ?_
  evt [ha.ev, hb.ev, e] with ha hb e
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  have h₁ := u.has.lower (Nat.cast_le.mpr le)
  have h₂ := v.has.lower (Nat.cast_le.mpr le)
  rw [← e, ha.add h₁ (h₂.smul _), hb.add h₁ (h₂.smul _),
    ha.smul _ h₂, hb.smul _ h₂, smul_sub, add_sub_add_comm]

end

/-! ## Contraction on high frequencies -/

namespace Game.Model
variable {g : Game c} {F : ℋ (g.IVP 0)}

theorem contract_spin (h : g.Model K p 0 F) (hk : Working c k) (hb : k+500 ≤ g.h) :
    Contract K (level c) k (p.spin g.free) := by
  have bk : base c < k := by costs c [hk]
  have hc := h.contract (Ev.all rfl) Negl.zero (k := k) (by
    constructor <;> costs c [hk])
  have hp := h.prop h.here Negl.zero (k := base c) (by costs c [])
  have hm := h.spin g.free hk
  refine hc.perturb hm fun x hx hl => ?_
  have hl' := hl.raise hx bk
  refine ⟨(hp.1.tiny hl').lower (by costs c []), Tiny.by_parts le_rfl hm hc.op hx ?_⟩
  intro u _ hu
  have hz : K.Negl (g.lower bk.le (0, u)) :=
    Negl.zero.prodMk (tiny_leaf.mp (hu _ bk.le hl'))
  refine ((tiny_leaf.mpr ((h.slope h.here).at_negl hz)).lower (by costs c [hk, hb])).congr ?_
  evt [h.split hk.1] with he
  have he := he (0, u)
  rw [Drive.zero] at he
  exact (sub_eq_iff_eq_add'.mpr he).symm

end Game.Model

theorem PolyHost.contract (h : PolyHost K s p) (f : Bool) (hk : Working c k) :
    Contract K (level c) k (p.spin f) :=
  let ⟨_, hg⟩ := (h.venue.game Box.empty (l := k+500) (by costs c [hk]) f).model
  hg.contract_spin hk le_rfl

theorem PolyHost.contract_mon (h : PolyHost K s p) (hk : Working c k) :
    Contract K (level c) k p.mon :=
  h.contract false hk

/-! ## Comparison to a guest -/

theorem Venue.seam (hp : Venue K s p m) (hq : Guest K p m q)
    (kh : k ≤ high c-1) :
    ∃ v : ℋ (Board c k), K.Negl v ∧ Ev (v.val = q.state 0 - p.state 0) := by
  obtain ⟨h, h'⟩ := hp.transfer hq
  have hv := (h' 0).lower kh
  have hr : Ev (State.Real (q.state 0 - p.state 0)) := by
    evt [hp.prepare.rolls, h.prepare.rolls] with hp hq
    exact ((level c).bar_sub ..).trans (congrArg₂ (· - ·) (hq.real _) (hp.real _))
  exact ⟨_, hv.pack hr, hv.has.mp (hr.mono fun hr hv => Leaf.pack_val hv hr)⟩

theorem Venue.change (hp : Venue K s p m) (hq : Guest K p m q)
    {l : ℕ} (budget : c.r+501 ≤ l ∧ l ≤ forceReg c)
    (hk : c.r+1 ≤ k) (kh : k ≤ high c-1)
    (hj : 10 ≤ j) (room : j ≤ roof c l) (gap : j+18 ≤ k)
    (hB : Box B) {u : ℋ (Drive c B l)} (hu : K.Modt u)
    {v : ℋ (Board c k)} (hv : K.Modt v) :
    Tiny K (level c) j (q.stepR (u.send m) v.val - p.stepR (u.send m) v.val) := by
  obtain ⟨A, hA, f⟩ := hq.drive hp
  obtain ⟨x, hx, hx'⟩ := f (B ∪ A) subset_union_right _ budget.2
  obtain ⟨y, hy, hy'⟩ := hp.seam hq kh
  let g : Game c := ⟨s, B ∪ A, l, m, false⟩
  have hit : g.Hit K p 0 q (x, y) := ⟨hq, (by intro e; cases e), hx', hy', hx.prodMk hy⟩
  have view : g.View k j (4*c.W) := ⟨hk, hj, room, gap, by omega, le_rfl⟩
  obtain ⟨F, h⟩ := (hp.game (hB.union hA) budget false).model

  let w : ℋ (Drive c (B ∪ A) l) := Drive.pack _ _ _ (u.send m)
  have ub := fun [Cur] => (u.bound m).widen (subset_union_left (t := A))
  have hw : K.Modt w := hu.norm.mono_norm (Ev.all (ub.pack_le (u.reg m).profile))
  refine (h.change hit view (w, v) (hw.prodMk hv)).congr ?_
  evt []
  have e : w.send m = u.send m := ub.send_pack (u.reg m).profile (u.allowed m)
  rw [← e]
  rfl

theorem Venue.step_change (hp : Venue K s p m) (hq : Guest K p m q)
    (hk : Working c k) {x : ℋ (State c)} {l : ℕ}
    (kl : k ≤ l) (lh : l ≤ high c-1)
    (hx : Mild K (level c) l x)
    (hj : 10 ≤ j) (jk : j ≤ k) (jl : j+18 ≤ l) :
    Tiny K (level c) j (q.mon x - p.mon x) := by
  refine Tiny.by_parts kl ((hp.transfer hq).1.mon hk) (hp.mon hk) hx ?_
  intro v hv _
  refine (hp.change hq (l := forceReg c) (by costs c []) (hk.1.trans kl) lh hj
    (by costs c [hk, jk]) jl Box.empty Modt.zero hv).congr ?_
  evt []
  rw [Drive.zero]
  rfl

theorem Venue.loss (hp : Venue K s p m) (hq : Guest K p m q)
    (hk : Working c k) {x : ℋ (State c)} (hx : Mild K (level c) k x) (jk : j < k) :
    Tiny K (level c) j (q.mon x - p.mon x) :=
  (hp.step_change hq hk le_rfl (by costs c [hk]) hx le_rfl
    (by costs c [hk]) (by costs c [hk])).raise
    ((((hp.transfer hq).1.mon hk).mild hx).sub ((hp.mon hk).mild hx)) jk

theorem Venue.forced_change (hp : Venue K s p m) (hq : Guest K p m q)
    (hk : Working c k) {u : Feed ℝ} (hu : u.Reg (k+500)) (hm : u.Allowed m) :
    Tiny K (level c) k (q.stepR u 0 - p.stepR u 0) := by
  obtain ⟨B, _, hB, hb⟩ := hu.bounded c
  rw [←hb.send_pack hu.profile hm]
  exact hp.change hq (k := k+18) (u := Drive.pack c B (k+500) u) (v := 0)
    (by costs c [hk]) (by costs c [hk]) (by costs c [hk])
    (by costs c [hk]) (by costs c [hk]) le_rfl hB (const_m _) Modt.zero

end

/-!
## The moving linear problem

To solve the seam equation later we will factor out a moving Jacobian.
This is made from the base derivative, by moving only the para
propagator.

Here we analyze these operators by the same methods (Fredholm by
compact regularization, contraction, lower bounds). The work-level
Jacobian at zero is exactly the augmented seam map from linearized
evolution including the grid controls, so a lower bound for it is
available from the ordinary fixed-grid hypothesis (or in the pinning
setup). We obtain moderate inverses of the moved operators at higher
levels.
-/

open Set Filter Topology Scale
open Source (Config)

/-- Product of state and knob spaces. -/
abbrev Seat (c : Config) (n k : ℕ) := Board c k × X n

variable {c : Config} {n j k : ℕ}

def dropSeat (le : j ≤ k) : Seat c n k →L[ℝ] Seat c n j :=
  (Leaf.lower le).prodMap (ContinuousLinearMap.id _ _)

theorem drop_drop {l : ℕ} (a : j ≤ k) (b : k ≤ l) (x : Seat c n l) :
    dropSeat a (dropSeat b x) = dropSeat (a.trans b) x :=
  Prod.ext (Leaf.ext rfl) rfl

theorem seat_drop (le : j ≤ k) (x : Seat c n k) :
    (dropSeat le x).1.val = x.1.val := rfl

theorem seat_ext {x y : Seat c n k} (h : x.1.val = y.1.val) (g : x.2 = y.2) :
    x = y := Prod.ext (Leaf.ext h) g

/-- Grid with a lift, and standard settings for the full-budget IVP. -/
structure Chair (c : Config) (n : ℕ) extends Grid c n where
  s : Stage
  move : Bool
  B : Set (X 3)
  turn : X n →L[ℝ] Drive c B (forceReg c)
  send (z) : (turn z).send move = toGrid.control z

namespace Chair

variable (C : Chair c n)

abbrev game : Game c := ⟨C.s, C.B, forceReg c, C.move, false⟩

/-- External input and target for the observation. -/
abbrev Ask := Drive c C.B (forceReg c) × X n

/-- Level at which we can define the Jacobian. -/
def Range (c : Config) (k : ℕ) :=
  work c ≤ k ∧ k ≤ roof c (forceReg c)

variable [c.Ready]

theorem Range.base_le (h : Range c k) : base c ≤ k := by costs c [h.1]
theorem Range.large (h : Range c k) : 10 ≤ k := by costs c [h.1]
theorem Range.test (h : Range c k) : k ∈ testLevels c := by
  constructor <;> costs c [h.1, h.2]

theorem atWork : Range c (work c) := ⟨le_rfl, by costs c []⟩
theorem atHigh : Range c (workHi c) := ⟨by costs c [], by costs c []⟩

/-- Homogeneous input, as increment. -/
def sit (hk : Range c k) : Seat c n k →L[ℝ] C.game.In :=
  (C.turn.comp (ContinuousLinearMap.snd ..)).prod
    ((Leaf.lower hk.base_le).comp (ContinuousLinearMap.fst ..))

def see (hk : Range c k) : Seat c n k →L[ℝ] X n :=
  (show Seat c n (work c) →L[ℝ] X n from C.observe).comp (dropSeat hk.1)

theorem sit_drop (hj : Range c j) (hk : Range c k) (le : j ≤ k) (x : Seat c n k) :
    C.sit hj (dropSeat le x) = C.sit hk x :=
  Prod.ext rfl (Leaf.ext rfl)

omit [c.Ready] in
theorem see_apply (hk : Range c k) (x : Seat c n k) :
    C.see hk x = C.read x.1.val x.2 := by
  let y := dropSeat hk.1 x
  have he := State.raw_realBundle y.1.has y.1.real
  have h : y.1 = y.1.val.realBundle (work c) := Leaf.ext he.symm
  exact congrArg C.observe (Prod.ext h rfl)

/-! ### Jacobian -/

variable (F : C.game.IVP 0)

/-- Our family of operators. -/
def J (hk : Range c k) (d : C.game.In) : Seat c n k →L[ℝ] Seat c n k :=
  (((1 - F.roll C.s.L k d).comp (ContinuousLinearMap.fst ..)) -
    (Leaf.lower hk.2).comp ((F.slope C.s.L).comp (C.sit hk))).prod (C.see hk)

theorem J_fst (hk : Range c k) (d : C.game.In) (x : Seat c n k) :
    (C.J F hk d x).1 = x.1 - F.roll C.s.L k d x.1 -
      Leaf.lower hk.2 (F.slope C.s.L (C.sit hk x)) := rfl

theorem J_snd (hk : Range c k) (d : C.game.In) (x : Seat c n k) :
    (C.J F hk d x).2 = C.read x.1.val x.2 := C.see_apply hk x

private theorem J_fredholm (hk : Range c k) (d : C.game.In)
    (h : Fredholm (1 - F.roll C.s.L k d) 0) :
    Fredholm (C.J F hk d) 0 := by
  have f := h.coprod (0 : X n →L[ℝ] Board c k)
  rw [← ContinuousLinearMap.comp_fst_add_comp_snd, ContinuousLinearMap.zero_comp, add_zero] at f
  rw [J, sub_eq_add_neg, ← add_sub_cancel_right (0 : ℤ) (Module.finrank ℝ (X n))]
  refine (f.add_compact ?_).prod _
  have hc : IsCompactOperator (C.sit hk) := by
    obtain ⟨_, hl, h₁⟩ := isCompactOperator_of_locallyCompactSpace_rng C.turn
    obtain ⟨_, hr, h₂⟩ := Leaf.compact_lower (level_proper c) (show base c < k by costs c [hk.1])
    exact ⟨_, hl.prod hr, mem_of_superset (prod_mem_nhds h₂ h₁) fun _ h => ⟨h.2, h.1⟩⟩
  exact (hc.clm_comp (F.slope C.s.L)).clm_comp (-Leaf.lower hk.2)

/-- Specification of the Jacobian at the center. -/
def JacSpec (p : Play c) (A : Seat c n k →L[ℝ] Seat c n k) :=
  ∀ x, (A x).1.val = x.1.val - p.stepR (C.control x.2) x.1.val ∧
    (A x).2 = C.read x.1.val x.2

/-- A single anchor test suffices: on moderate vectors with regularity to
spare, negligibility of the Jacobian output at work already gives
negligibility of the input at work. Used for both ordinary deformation
(including grid persistence) and the correction problem. -/
structure Setup (K : Scale) (p : ℋ (Play c)) (F : ℋ (C.game.IVP 0))
    : Prop extends C.game.Model K p 0 F where
  anchor {x : ℋ (Seat c n (workHi c))} : K.Modt x →
    K.Negl (C.J F atWork 0 (dropSeat atHigh.1 x)) → K.Negl (dropSeat atHigh.1 x)

theorem valid {K : Scale} {p : ℋ (Play c)} {C : Chair c n}
    (hp : Venue K C.s p C.move) (hb : Box C.B) :
    C.game.Valid K p 0 :=
  hp.fullGame hb

end Chair

open Chair
variable [c.Ready] {C : Chair c n} {K : Scale} {p : ℋ (Play c)}
    {F : ℋ (C.game.IVP 0)} {d : ℋ C.game.In}

namespace Game.Model

variable (h : C.game.Model K p 0 F)
include h

theorem formula (hd : K.Negl d) (hk : Range c k) :
    Ev (∀ x, (C.J F hk d x).1.val =
      x.1.val - F.prop C.s.L d x.1.val - (F.slope C.s.L (C.sit hk x)).val) := by
  evt [h.roll_val h.here hd hk.large] with e
  intro x
  rw [Chair.J_fst, Leaf.sub, Leaf.sub, e, Leaf.lower_val]

theorem compatible (hd : K.Negl d) (hj : Range c j) (hk : Range c k) (le : j ≤ k) :
    Ev (∀ x, dropSeat le (C.J F hk d x) = C.J F hj d (dropSeat le x)) := by
  evt [h.formula hd hj, h.formula hd hk] with e f
  intro x
  apply seat_ext
  · rw [seat_drop, f, e, seat_drop, Chair.sit_drop _ _ hk]
  · rw [Chair.J_snd]
    exact C.J_snd F hk d x

theorem fredholm (hd : K.Negl d) (hk : Range c k) : Ev (Fredholm (C.J F hk d) 0) :=
  let hc := h.contract (Ev.all rfl) hd hk.test
  (hc.real_fredholm (level_proper c) (h.prop h.here hd hk.large).2).mono fun h =>
    J_fredholm _ _ _ _ h

theorem jac (hk : Range c k) : Ev (C.JacSpec p (C.J F hk 0)) := by
  evt [h.formula Negl.zero hk, h.split (k := k) (by costs c [hk.1])] with hj hi
  intro x
  refine ⟨?_, C.J_snd ..⟩
  rw [hj, sub_sub, ← C.send]
  exact congrArg (x.1.val - ·) (hi (C.turn x.2, x.1)).symm

/-- Smoothness of the moving Jacobian, with loss. -/
theorem poly (hj : Range c j) (hk : Range c k) (le : j+18 ≤ k) :
    K.PolyAt 14 (fun d => (dropSeat (by omega : j ≤ k)).comp (C.J F hk d)) 0 := by
  refine poly_op fun x hx => ?_
  have hx : K.Modt x := (const_m _).mono_norm hx
  have jk : j ≤ k := by omega
  have hy := (h.slope h.here).at_modt (hx.fixL (C.sit hk))
  change K.PolyAt _ (fun d => (Leaf.lower jk (C.J F hk d x).1, C.see hk x)) 0
  simp only [J_fst, ContinuousLinearMap.map_sub]
  refine .prodMk (.sub (.sub ?_ ?_) ?_) (.const (hx.fixL (C.see hk)))
  · exact .const (hx.fst.fixL (Leaf.lower jk))
  · exact h.roll_test h.here hj.large le hx.fst
  · exact .const ((hy.fixL (Leaf.lower hk.2)).fixL (Leaf.lower jk))

end Game.Model

/-- With enough spare levels for comparison to the base, the moving
Jacobian is invertible with polynomial cost. -/
theorem Chair.Setup.strong (h : C.Setup K p F) (hd : K.Negl d)
    (hk : Range c k) (le : workHi c ≤ k) :
    Strong K (C.J F hk d) := by
  refine Strong.test (h.fredholm hd hk) fun x hx hg => ?_
  -- Compare back at the fixed work Jacobian.
  have low : K.Negl (dropSeat hk.1 x) := by
    have ha := h.anchor (hx.fixL (dropSeat le))
    simp only [drop_drop] at ha
    apply ha
    have cmp := ((h.poly atWork hk (by costs c [le])).negl (by decide)
      (negl_sub_origin.mpr hd)).at_modt hx
    apply ((hg.fixL (dropSeat hk.1)).sub cmp).congr
    evt [h.compatible Negl.zero atWork hk hk.1] with he
    simp only [sub_apply, ContinuousLinearMap.comp_apply, sub_sub_cancel, he]
  -- The smoothing piece is therefore negligible, and now the para
  -- contraction suffices.
  have sm : K.Negl (F.slope C.s.L (C.sit hk x)) :=
    (h.slope h.here).at_negl
      ((low.fixL (C.sit atWork)).congr (Ev.all (C.sit_drop _ hk _ _)))
  have hc := h.contract (Ev.all rfl) hd hk.test
  have low' : Tiny K (level c) 0 x.1.val :=
    (tiny_leaf.mpr low.fst).lower (Nat.zero_le _)
  have out : K.Negl x.1 := by
    refine tiny_leaf.mp (hc.rescue (Ev.all x.1.has) low' ?_)
    refine ((tiny_leaf.mpr hg.fst).add ((tiny_leaf.mpr sm).lower hk.2)).congr ?_
    evt [h.formula hd hk] with he
    rw [he, sub_add_cancel]
  exact out.prodMk low.snd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
