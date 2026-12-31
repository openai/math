module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP.Peel

/-!
# Passages from a cut into the box

The mixed problem with partial final coordinates (Hb4, Cj3). We
introduce error-calculus to essentially replace each end map with its
restriction to the wing. This also reduces mixed invertibility to
properties of the wings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Ultra CPU
open Param (YY)
open scoped ContDiff FastInstances FastInstances.Normed
open Hb hiding Phase
open CPU.Geo
open Param (Λ ι)
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix
open scoped Quick
open Bichar

variable [Scale] [Rig] [Span]

section
variable {E G H : Type} [NormedAddCommGroup E] [NormedAddCommGroup G] [NormedAddCommGroup H]
  [NormedSpace ℝ E] [NormedSpace ℝ G] [NormedSpace ℝ H]

/-- Exponentially small jet on the halo. -/
def Error (a : Hy E) (g : Hy (E → G)) :=
  ∀ x : Hy E, x ≈₀ a → JetAt poly 4 S g x

variable {a x : Hy E} {g g₀ : Hy (E → G)} {j j₀ : Hy (E → H)}
  {b : Hy G} {c : Hy H}

namespace Error

lemma jet (e : Error a g) (h : x ≈₀ a) : JetAt poly 4 S g x := e _ h

lemma congr (e : Error a g) (h : ∀ x : Hy E, x ≈₀ a → Ev (g₀ x = g x)) :
    Error a g₀ :=
  fun _ u => (e.jet u).congr (Gap.germ fun _ v => h _ (v.trans u))

lemma zero : Error a (fun _ => (0:G)) := fun _ _ => .zero

lemma sub (e : Error a g) (d : Error a g₀) : Error a (fun x => g x - g₀ x) :=
  fun _ u => (e.jet u).sub (d.jet u)

lemma map (L : G →L[ℝ] H) (e : Error a g) : Error a (fun x => L (g x)) :=
  fun _ u => (e.jet u).map L

lemma pre {f : Hy (H → E)} (e : Error a g) (p : Plot 4 c f a) :
    Error c (fun x => g (f x)) :=
  fun _ u => ((p.jet u).mono_budget pay).comp_left (e.jet (p.halo u)) (.const _)

end Error

/-- Model plot and approximation. -/
structure Model (a : Hy E) (g g₀ : Hy (E → G)) (b : Hy G) : Prop where
  ideal : Plot 4 a g₀ b
  err : Error a (fun x => g x - g₀ x)

lemma Plot.exact (p : Plot 4 a g b) : Model a g g b :=
  ⟨p, Error.zero.congr fun _ _ => .of_forall (sub_self _)⟩

namespace Model

lemma plot (m : Model a g g₀ b) : Plot 4 a g b :=
  m.ideal.perturb pay S_tiny m.err

lemma chart [CompleteSpace G] (m : Model a g g₀ b) (h : Chart 4 a g₀ b) :
    Chart 4 a g b :=
  h.perturb pay S_tiny m.err

lemma null (m : Model a g g₀ b) (h : ∀ x : Hy E, x ≈₀ a → Ev (g₀ x = 0)) :
    Error a g :=
  m.err.congr fun x hx => (h x hx).mono fun e => by rw [e,sub_zero]

lemma pair (m : Model a g g₀ b) (h : Model a j j₀ c) :
    Model a (fun x => (g x,j x)) (fun x => (g₀ x,j₀ x)) (b,c) :=
  ⟨m.ideal.pair h.ideal, fun _ u => (m.err.jet u).prodMk (h.err.jet u)⟩

lemma map (L : G →L[ℝ] H) (m : Model a g g₀ b) :
    Model a (fun x => L (g x)) (fun x => L (g₀ x)) (L b) :=
  ⟨m.ideal.map L, (m.err.map L).congr fun _ _ => .of_forall (map_sub ..).symm⟩

lemma pre {f : Hy (H → E)} (m : Model a g g₀ b) (p : Plot 4 c f a) :
    Model c (fun x => g (f x)) (fun x => g₀ (f x)) b :=
  ⟨p.andThen m.ideal, m.err.pre p⟩

lemma target {b' : Hy G} (m : Model a g g₀ b) (h : b ≈₀ b') :
    Model a g g₀ b' :=
  ⟨m.ideal.target h,m.err⟩

variable [CompleteSpace H] {f : Hy (G → H)}

lemma post (m : Model a g g₀ b) (h : ∀ y : Hy G, y ≈₀ b → JetAt poly 5 1 f y) :
    Error a (fun x => f (g x) - f (g₀ x)) := by
  intro x hx
  simpa only [one_mul] using (m.err.jet hx).comp_sub
    ((m.plot.jet hx).mono_budget pay) ((m.ideal.jet hx).mono_budget pay)
    (fun _ hz => h _ ((m.plot.halo hx).segment (m.ideal.halo hx) hz)) (.const _)

lemma andThen (m : Model a g g₀ b) (p : Plot 6 b f c) :
    Model a (fun x => f (g x)) (fun x => f (g₀ x)) c :=
  ⟨m.ideal.andThen (p.lower 4), m.post fun _ h => ((p.lower 5).jet h).mono_budget pay⟩

variable {k : ℕ} {f f₀ : Hy (E → V (k+1))} {y : Hy (V (k+1))}

lemma head (m : Model a f f₀ y) : Model a (fun x => f x 0) (fun x => f₀ x 0) (y 0) :=
  m.map (.proj 0)

protected lemma sp (m : Model a f f₀ y) :
    Model a (fun x => sp (f x)) (fun x => sp (f₀ x)) (sp y) :=
  m.map (spCLM k)

lemma tx0 {f f₀ : Hy (E → ℝ)} {g g₀ : Hy (E → V k)}
    (m : Model a f f₀ 0) (h : Model a g g₀ 0) :
    Model a (fun x => tx (f x) (g x)) (fun x => tx (f₀ x) (g₀ x)) 0 :=
  ((m.pair h).map (txCLE k).toContinuousLinearMap).target (.eq (.of_forall tx_zero_zero))

end Model
end

variable [Room]

def dock (p : Port .stable) (q : Hy Side) : Hy BP := (p.w,q)

structure Berth (p : Port .stable) (q : Hy Side) : Prop where
  board : ∃ b : Hy ℝ, Board p.α b
  size : In (1/4) q

variable {p : Port .stable} {q : Hy Side} {x : Hy BP}

namespace Berth

lemma inBox (h : Berth p q) : In (1/4) (dock p q) :=
  (p.w_in.widen _).pair h.size

lemma launch (h : Berth p q) (e : x ≈₀ dock p q) : Launch x :=
  let ⟨_,g⟩ := h.board
  g.launch (h.inBox.halo _ e) e.fst.fst

lemma entry (h : Berth p q) :
    Model (dock p q) (X 0) incoming p.u :=
  ⟨(Plot.id h.inBox.lim 4).map dropQ,
    fun _ u => (h.launch u).jet_entry.of_le (.of_forall (by intro; decide))⟩

end Berth

/-! ## Partial chart -/

abbrev Boundary := V 3 × Side

/-- A partial crossing with nontrivial terminal transverse point. -/
structure Halt where
  p : Port .stable
  q : Hy Side
  berth : Berth p q
  nz : ‖q‖ ≐[Y] 1

namespace Halt
open scoped FilterAll Ultra.Grow
variable (h : Halt)

def anchor : Hy BP := dock h.p h.q
def goal : Hy Boundary := (0,h.q)
def entry : Hy (BP → ℝ × BP) := fun x => (0, X 0 x)
def facsimile : BP → ℝ × BP := fun x => (0,incoming x)
def mix : Hy (BP → Boundary) := fun x => (h.p.Z (entry x), x.2)
def ideal : Hy (BP → Boundary) := fun x => (h.p.Z (facsimile x), x.2)
def key : Hy (Boundary → BP) := back h.anchor h.mix

lemma lim : Lim h.anchor := h.berth.inBox.lim
lemma model : Model h.anchor entry facsimile h.p.origin :=
  (Plot.zero (k := 4)).exact.pair h.berth.entry

variable [CellAPI]

lemma window : Model h.anchor (fun x => (h.mix x).1) (fun x => (h.ideal x).1) 0 :=
  h.model.andThen h.p.Z_plot

lemma stage : Model h.anchor h.mix h.ideal h.goal :=
  h.window.pair (Plot.id h.lim 4).snd.exact

lemma chart : Chart 4 h.anchor h.mix h.goal :=
  h.stage.chart {
    toPlot := h.stage.ideal
    enough := by decide
    limSource := h.lim
    dim := by simp [BP,Boundary,Side,V]
    reflect u v g := (h.p.wing_reflect .refl u.fst .refl v.fst .refl g.fst).pair g.snd }

lemma key_plot : Plot 4 h.goal h.key h.anchor :=
  h.chart.inverse.toPlot

lemma label (e : x ≈₀ h.anchor) : Ev ((h.ideal x).1 0 = h.p.φ x.1.1) :=
  h.p.wing_label .refl e.fst

/-! ## Fading -/

def offset : Hy (ℝ → ℝ) := back h.p.α h.p.φ
def scalar : Hy (ℝ → ℝ) := fun x => A n (h.offset x)

def flare : Hy Flare := {
  A := h.scalar
  δ := fun y => (X n (h.key y)).1.1 - h.scalar (y.1 0)
  p := fun y => (X n (h.key y)).1.2
  d := fun y => h.p.d (entry (h.key y))
}

variable {u : Hy ℝ}

omit [CellAPI] in
lemma offset_chart : Chart 6 0 h.offset h.p.α := h.p.φ_chart.inverse

omit [CellAPI] in
lemma anchored (e : u ≈₀ 0) : Anchored (h.offset u) :=
  let ⟨_,g⟩ := h.berth.board
  g.anchored (h.offset_chart.halo e)

omit [CellAPI] in
lemma scalar_jet (e : u ≈₀ 0) : JetAt poly 5 1 h.scalar u :=
  (((h.offset_chart.lower 5).jet e).mono_budget pay).comp_left
    (((h.anchored e).jet .last).of_le (.of_forall (by intro; decide))) (.const _)

omit [CellAPI] in
lemma slope (e : u ≈₀ 0) : deriv h.scalar u ≐[poly] 1 := by
  have a := h.anchored e
  have d : Ev (deriv h.scalar u = deriv (A n) (h.offset u) * deriv h.offset u) :=
    filter_all _ => deriv_comp u ¡(a.diff .last) ¡(h.offset_chart.dif e)
  have b : (fderiv ℝ h.offset u) 1 ≐[Y] 1 := by
    have j := h.offset_chart.unit e
    have q : Ev ((fderiv ℝ h.offset u).inverse ((fderiv ℝ h.offset u) 1) = 1) :=
      j.isInvertible.mono fun g => g.inverse_apply_self 1
    vgrow [q, j.bound, (h.offset_chart.diff_lim e).bound]
  have b' : deriv h.offset u ≐[poly] 1 := ⟨b.1.mono pay, b.2.mono pay⟩
  ugrow [d,b',a.derivative .last]

lemma δ_err : Error h.goal h.flare.δ := by
  have m : Error h.anchor (fun x => (X n x).1.1 - A n x.1.1) :=
    fun _ e => ((h.berth.launch e).jet_slip .last).of_le (.of_forall (by intro; decide))
  have j : Error h.anchor (fun x => h.scalar ((h.mix x).1 0) - A n x.1.1) :=
    (h.window.head.post (fun _ => h.scalar_jet)).congr fun x e => by
      have t : Ev (h.offset (h.p.φ x.1.1) = x.1.1) := h.p.φ_chart.left e.fst.fst
      filter_upwards [t,h.label e] with _ b g
      unfold scalar
      rw [g,b]
  refine ((m.sub j).pre h.key_plot).congr ?_
  intro y e
  have t : Ev (h.mix (h.key y) = y) := h.chart.right e
  exact t.mono fun t => by rw [t, sub_sub_sub_cancel_right]; rfl

lemma p_err : Error h.goal h.flare.p := by
  have j : Error h.anchor (fun x => (X n x).1.2) :=
    fun _ e => ((h.berth.launch e).jet_p .last).of_le (.of_forall (by intro; decide))
  exact j.pre h.key_plot

lemma d_err : Error h.goal h.flare.d :=
  ((h.model.andThen h.p.d_plot).null (fun _ e => h.p.wing_d .refl e.fst)).pre h.key_plot

variable {y : Hy Boundary}

lemma d_lo (e : y ≈₀ h.goal) : τ^n ≲[Y] ‖h.flare.d y‖ := by
  have v := h.key_plot.halo e
  refine Budget.Bound.trans ?_ (h.p.slope_lo (h.model.plot.halo v))
  have g := (h.berth.launch v).q_floor .zero
  simp only [Nat.sub_zero] at g
  have j : ‖(h.key y).2‖ ≐[Y] 1 := by
    have z : (h.key y).2 ≈₀ h.q := v.snd
    vgrow! [z.tiny,h.nz]
  change _ ≲[Y] ‖(X 0 (h.key y)).2‖
  have pos : Ev (0 < τ^n) := τ_clear.pos.mono fun p => pow_pos p _
  ugrow [g,j,pos]

lemma fades {b : Hy ℝ} (hb : Ev (b = fade)) : Fades b h.q h.flare where
  scalar u hu := by
    have e : u ≈₀ 0 := .of_tiny (by vgrow [hu])
    have a : Ev (b ^ (-haze) = fade ^ (-haze)) := hb.mono fun e => by rw [e]
    have c : Ev (b ^ haze = fade ^ haze) := hb.mono fun e => by rw [e]
    refine ⟨absorb (by ugrow [fade_big,a])
      ((h.scalar_jet e).of_le (.of_forall (by intro; decide))), ?_⟩
    change _ ≲[Y] deriv h.scalar u
    ugrow [h.slope e,fade_haze,c]
  chart z q hz hq := by
    have e : (z,q) ≈₀ h.goal := (Gap.of_tiny hz).pair hq
    have a : Ev (b ^ (1-haze) = fade ^ (1-haze)) := hb.mono fun e => by rw [e]
    have c : Ev (b ^ (1+haze) = fade ^ (1+haze)) := hb.mono fun e => by rw [e]
    have k : S ≺[poly] b ^ (1-haze) := by ugrow [a,S_slack]
    exact ⟨absorb k (lower (h.δ_err.jet e)), absorb k (lower (h.p_err.jet e)),
      absorb k (lower (h.d_err.jet e)), by ugrow [c,fade_floor,h.d_lo e]⟩

/-! ## Recovery from kicked data -/

variable [Cabin] {b : Hy ℝ} {j : Hy ℤ} {w : Hy Track}

lemma focus (hb : Std YY b) (pos : Ev (0 < b)) (g : Grid h.p.i j)
    (s : Snapshot r ρ b j h.p.x h.p.a h.q w) : Focused r b j h.p.x h.flare w := by
  have sp : Spree h.p.i j w := s.spell
  have t := sp.timed g
  have d : h.p.x.time ≈₀ h.p.time 0 := .eq (.of_forall (add_zero _).symm)
  have lo : Ev (h.p.x.time ≤ h.p.seam) := by
    simpa only [Port.time, add_zero] using h.p.earlier .refl
  have strip := g.strip lo (.of_forall le_rfl) (d.short.symm.trans (h.p.short .refl).symm) .refl
  obtain ⟨a,runs,cost⟩ := strip.fast t s.travels.follows hb pos s.fast
  let x : Hy (ℕ → BP) := samples h.p.i w
  have ride : Ride _ _ _ _ _ x := ⟨runs,sp.deck g⟩
  let v : Hy BP := r.sample w j
  have start : x 0 ≈₀ h.p.u := (Gap.eq first_sample).trans s.entry
  have last : Ev (x n = v) := g.last_sample
  have final : v ≈₀ bp 0 0 h.q := s.final
  let z : Hy BP := ((x 0).1,(x n).2)
  have ez : z ≈₀ h.anchor := start.fst.pair ((Gap.eq last).trans final).snd
  let y : Hy Boundary := (h.p.x.window w,v.2)
  obtain ⟨e₁,e₂⟩ := h.p.glimpse start (runs.beat (strip.first first_stop)) (ride.seat first_stop)
  have hs : (0,x 0) ≈₀ h.p.origin := .pair .refl start
  have ht : y ≈₀ h.goal := ((e₁.halo runs.tiny).trans (h.p.Z_plot.halo hs)).pair final.snd
  have k := h.key_plot.halo ht
  have m : Gap (loss a) y (h.mix z) :=
    (e₁.trans (h.p.Z_plot.gap hs (h.model.plot.halo ez)
      (.pair .refl (ride.shadow (h.berth.launch ez) .refl .zero)))).pair (Gap.eq last).snd.symm
  have mk := h.chart.reflect ez k ((Gap.eq (h.chart.right ht)).trans m).symm
  have green := fun {i : Hy ℕ} (e : Ix i) => ride.shadow (h.berth.launch k) mk e
  have slope := e₂.trans (h.p.d_plot.gap hs (h.model.plot.halo k) (.pair .refl (green .zero)))
  have final' := (Gap.eq last).symm.trans (green .last)
  refine ⟨⟨?_,(final'.fst.snd.bound.mono t.pay).trans cost⟩,(slope.bound.mono t.pay).trans cost⟩
  simp only [flare, add_sub_cancel]
  have u := (final'.fst.fst.bound.mono t.pay).trans cost
  change v.1.1 - (X n (h.key y)).1.1 ≲[sub] _
  vgrow [u]

end Halt

omit [Span]
variable [CellAPI] [Cabin]

lemma box : BoxLaw r ρ where
  basic := spell_law
  flare {b j x a q w} hb e _ peel hq nz s := by
    have sp : Spree a.i j w := s.spell
    obtain ⟨_,g⟩ := grid_of_long sp.long
    have start : samples a.i w 0 ≈₀ (a.x.2, (0:Side)) :=
      (Gap.eq first_sample).trans s.entry
    let p : Port .stable := ⟨x,a,peel,(sp.size g .zero).fst.halo _ start.fst.symm⟩
    have board := sp.board g start.fst.fst.symm p.far
    have final : samples a.i w n ≈₀ bp 0 0 q := (Gap.eq g.last_sample).trans s.final
    let h : Halt := {
      p := p
      q := q
      berth := ⟨⟨_,board⟩,(sp.size g .last).snd.halo _ final.snd.symm⟩
      nz := (Clear.std (hq.map (‖·‖)) (nz.mono norm_pos_iff.mpr)).unit
    }
    exact ⟨h.flare,h.fades g.fade,fun _ u => h.focus hb (by upar [e]) g u⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.BVP
