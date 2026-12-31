module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Syntax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory

/-!
# The mirror ground-grammar trick

Part of the implementation of **echo** for WKB calls.

In the station solve the effective answer should have *more* symmetry than
the activated geometry (which can have a tile pattern). With a discrete
symmetry one could just match rotations of all inputs. Here we can use two
different scenarios in an auxiliary call: they will match the left and right
calls respectively (up to rotation). To force agreement *between* the two
scenarios, we use the ground grammar.

This file proves that we can cut the ground coefficients by the condition
of being identical in those two scenarios. For stability under motion, use

* equality of the installed geometry coefficients;
* tracking of ruling continuations (`TwinDeck`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Mirror

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open DSL ZoomCalc ChirpPair Stave

variable [Zoom] {ρ : Type}

@[expose] public def EqSpike (z z' : ρ → K) (f : Ground Unit ρ) : Prop :=
  ∀ x, f () (z, x) = f () (z', x)

variable [ChartTheory]

private theorem bright {x : K} {n : ℕ} (h : flare n x ≠ 0) : Bright x :=
  visible_iff.mp ⟨_, h⟩

private theorem pos {x : K} (h : Bright x) : 0 < x :=
  (visible_iff.mpr h).pos

/-! ## The mirrored moves -/

structure Aligned (r r' : Ruling) (a b : Coord K) : Prop where
  left : Bright (r.chart.light a)
  right : Bright (r'.chart.light b)
  eq : r.chart.pos a = r'.chart.pos b

abbrev rule (p : Palette Unit ρ) (z : ρ → K) :=
  p.rule () z

structure Match (p : Palette Unit ρ) (z z' : ρ → K) : Prop where
  installed : ∃ W, p.Installed W (EqSpike z z')
  legal (v) : (rule p v).chart.Legal
  warp (v) : (rule p v).warp.Legal (rule p v).chart
  twin {a b} : Aligned (rule p z) (rule p z') a b →
    ∀ y,
      let a' := (rule p z).warp.unbend (a.1, y)
      let b' := (rule p z').warp.unbend (b.1, y)
      (Bright ((rule p z).chart.light a') ↔ Bright ((rule p z').chart.light b')) ∧
      (Bright ((rule p z).chart.light a') →
        (rule p z).chart.pos a' = (rule p z').chart.pos b')

namespace Match

variable {p : Palette Unit ρ} {z z' : ρ → K} {a b : Coord K}
local notation "r" => rule p z
local notation "r'" => rule p z'

omit [ChartTheory] in
theorem pad (h : Match p z z') (x n) :
    flare n ((r).chart.pad x) = flare n ((r').chart.pad x) :=
  h.installed.choose_spec.pad n x

theorem light (h : Match p z z') (e : Aligned r r' a b) (n) :
    flare n ((r).chart.light a) = flare n ((r').chart.light b) := by
  rw [← (h.legal z).pad_at (pos e.left), ← (h.legal z').pad_at (pos e.right), e.eq]
  exact h.pad ..

theorem allows (h : Match p z z') (e : Aligned r r' a b) {Y}
    (g : p.Allows (EqSpike z z') Y) :
    Y () (z, a) = Y () (z', b) := by
  obtain ⟨n, hn⟩ := visible_iff.mpr e.left
  have hn' := (h.light e n).symm.trans_ne hn
  obtain ⟨f, hf, hw⟩ := g n
  rw [hw _ _ _ hn, hw _ _ _ hn']
  exact (hf _).trans (congrArg (fun x => f () (z', x)) e.eq)

theorem slope (h : Match p z z') (e : Aligned r r' a b) :
    (r).warp.slope a = (r').warp.slope b :=
  KC.ofK_injective (h.allows e h.installed.choose_spec.slope.val)

theorem g (h : Match p z z') (e : Aligned r r' a b) :
    (r).warp.g ((r).warp.bend a) = (r').warp.g ((r').warp.bend b) :=
  KC.ofK_injective (h.allows e h.installed.choose_spec.g)

omit [ChartTheory] in
theorem unbend (h : Match p z z') (v c) :
    (rule p v).warp.unbend ((rule p v).warp.bend c) = c :=
  Prod.ext rfl ((h.warp v).aff_slope ..)

omit [ChartTheory] in
theorem bend (h : Match p z z') (v c) :
    (rule p v).warp.bend ((rule p v).warp.unbend c) = c :=
  Prod.ext rfl ((h.warp v).slope_aff ..)

theorem weight (h : Match p z z') (e : Aligned r r' a b) (side child guard) :
    (r).weight side child guard ((r).warp.bend a) =
    (r').weight side child guard ((r').warp.bend b) := by
  unfold Ruling.weight
  rw [h.unbend, h.unbend]
  exact congrArg₂ _ (h.light e child) (h.allows e (h.installed.choose_spec.limit side guard))

theorem dark {c} {u : Ruling} (h : ¬Bright (u.chart.light (u.warp.unbend c))) (side child guard) :
    u.weight side child guard c = 0 :=
  mul_eq_zero_of_left (not_ne_iff.mp fun hn => h (bright hn)) _

theorem move (h : Match p z z') (e : Aligned r r' a b) (m : Move) (f : K4 → KC) :
    m.onChart r f a = m.onChart r' f b := by
  unfold Move.onChart Move.slope edge
  apply integralZ_congr'
  intro y _
  dsimp only [Warp.bend, kernel, gap, sig]
  obtain ⟨hiff, hpos⟩ := h.twin e y
  by_cases lit : Bright ((r).chart.light ((r).warp.unbend (a.1, y)))
  · have hp := hpos lit
    have e' : Aligned r r' _ _ := ⟨lit, hiff.mp lit, hp⟩
    have wg := h.weight e' m.side m.child m.guard
    have ge := h.g e'
    rw [h.bend, h.bend] at wg ge
    have gs := h.g e
    unfold Warp.bend at gs
    rw [hp, wg, ge, gs, h.slope e]
  · rw [dark lit, dark (mt hiff.mpr lit)]
    simp

omit [ChartTheory] in
theorem bary {ι : Type} [Fintype ι] (w w' : ι → K) (f f' : ι → KC)
    (s : ∑ j, w j = 1) (s' : ∑ j, w' j = 1)
    (h : ∀ i j, w i ≠ 0 → w' j ≠ 0 → f i = f' j) :
    ∑ j, w j * f j = ∑ j, w' j * f' j := calc
  _ = (∑ i, w i * f i) * ∑ j, (w' j : KC) := by rw [← KC.ofK_sum, s', KC.ofK_one, mul_one]
  _ = (∑ i, (w i : KC)) * ∑ j, w' j * f' j := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    by_cases hj : w' j = 0
    · simp [hj]
    rw [mul_assoc, h i j hi hj, mul_comm (f' j)]
  _ = _ := by rw [← KC.ofK_sum, s, KC.ofK_one, one_mul]

theorem op (h : Match p z z') (m : Move) (f : K4 → KC) :
    m.op r f = m.op r' f := by
  funext x
  unfold Move.op Chart.push
  rw [← h.pad]
  by_cases dark : flare m.root ((r).chart.pad x) = 0
  · rw [dark, zero_mul, zero_mul]
  apply congrArg
  have bc := bright dark
  have bc' := bright ((h.pad x m.root).symm.trans_ne dark)
  refine bary _ _ _ _ ((h.legal z).sum_share (pos bc)) ((h.legal z').sum_share (pos bc'))
    (fun i j hi hj => h.move ?_ m f)
  have hi := ((h.legal z).share i x).1.lt_of_ne hi.symm
  have hj := ((h.legal z').share j x).1.lt_of_ne hj.symm
  exact {
    left := by rwa [(h.legal z).light_back (pos bc) hi]
    right := by rwa [(h.legal z').light_back (pos bc') hj]
    eq := by rw [(h.legal z).pos_back (pos bc) hi, (h.legal z').pos_back (pos bc') hj] }

theorem act (h : Match p z z') (m : Move) {f} (hf : EqSpike z z' f) :
    EqSpike z z' (p.act m f) := by
  have e : (fun x => f () (z, x)) = _ := funext hf
  intro x
  change m.op r _ x = m.op r' _ x
  rw [e, h.op]

end Match

/-! ## Cutting the grammar -/

variable [Finite ρ] [HullTheory]

omit [ChartTheory] in
theorem stable {P : Ground Unit ρ → Prop} (stable : Hull.Stable P) (z z') :
    Hull.Stable fun f => P f ∧ EqSpike z z' f :=
  (stable.and_forall fun x => Hull.stable_eqAt () (z, x) () (z', x)).congr fun _ =>
    ⟨fun ⟨hp, hx⟩ => ⟨hp, fun x => (hx x).2⟩,
      fun ⟨hp, hx⟩ => ⟨hp, fun x => ⟨stable.good hp, hx x⟩⟩⟩

theorem and_eqSpike {σ C : Type} [LinearOrder C] {N} {D}
    {p : C → Palette Unit ρ} {G : Ticket C N → GroundGrammar σ Unit ρ}
    (g : GroundTheory D p G) {z z'} (h : ∀ c, Match (p c) z z') :
    GroundTheory D p (fun t d f => G t d f ∧ EqSpike z z' f) where
  alg t := {
    down := (g.alg t).down
    stable hd := stable ((g.alg t).stable hd) _ _
    one := ⟨(g.alg t).one, fun _ => rfl⟩
    mul hd hf hg := ⟨(g.alg t).mul hd hf.1 hg.1, fun x => congrArg₂ (· * ·) (hf.2 x) (hg.2 x)⟩ }
  dx hd hf i := ⟨g.dx hd hf.1 i, fun x => congrArg (difZ · x _) (funext hf.2)⟩
  mono le hd hf := ⟨g.mono le hd hf.1, hf.2⟩
  edge a l hd hf := ⟨g.edge a l hd hf.1, (h _).act _ hf.2⟩

open Crown
variable [Request] [Design] [Forecast]

public theorem echo (r : Roster) {scene : Stand → Crown.Scene Unit ρ}
    {z z'} {A} (air : ∀ f, A f → EqSpike z z' f)
    (firm : (r.terrain scene).Firm r.m r.toll A)
    (twin : ∀ s, ∀ a ∈ r.cells s, ∀ e,
      TwinDeck ((((scene s).lobby ((), z)).stave a).wing e)
        ((((scene s).lobby ((), z')).stave a).wing e))
    {σ : Type} {N} {D} {G : Ticket r.plan.tune.Color N → GroundGrammar σ Unit ρ}
    (g : GroundTheory D ((r.terrain scene).palette r.toll) G) :
    GroundTheory D ((r.terrain scene).palette r.toll) (fun t d f => G t d f ∧ EqSpike z z' f) := by
  refine and_eqSpike g (fun c => ?_)
  cases c using r.plan.colorCases with
  | guest j => exact Fin.elim0 j
  | pen i e =>
    rw [Terrain.palette_pen]
    have h := firm.soil i
    exact {
      installed := ⟨r.toll.wide, { (h.installed e).mono air with }⟩
      legal := ((h.stave ()).wing e).chart.legal
      warp := ((h.stave ()).wing e).warp.legal
      twin := fun ha => twin _ _ (Cells.active i) e _ _ ha.left ha.right ha.eq }

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Mirror
