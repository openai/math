module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KHullTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Inflating the axial solve

We verify optical and vacuum grammar checks for the axial solver
in ADS (axial reduction; cf. F D). The key point is to satisfy all
checks in the presence of auxiliary parameters.

# The optical grammar of the inflated solve

Proof of the optical hypotheses (`Single`) needed for the axial solver
in ADS. We apply the general stack grammar theory with just one axis.
We also include the sky and all auxiliary parameters in the continuous
part of the panel.

For a single sheet we need microscope checks. By bringing along auxiliary
variables by simple tensors only, these checks are almost immediate from
the ones on our space. Thus we don't redo any microscope verification under
normal closure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VentProof

set_option autoImplicit false
noncomputable section

open scoped ZoomCalc.ZMove
namespace Uniaxial

open ZoomCalc

variable [Zoom] {i ρ : Type}

/-! ## Coordinates -/

abbrev Keys (i : Type) (_ : Fin 1) := i
abbrev Dial (i : Type) := Clocks (Keys i)
abbrev Slots (ρ : Type) := ρ ⊕ Fin 3
abbrev Rack (ρ : Type) := Slots ρ → K
abbrev Face (ρ : Type) := Lucid.Panel Unit (Slots ρ)

abbrev Base (i ρ : Type) := Dial i × Rack ρ × K4
abbrev All (i ρ : Type) := Dial i × Rack ρ × K4 × K4

def aux (u : Rack ρ) : Aux ρ := fun j => u (.inl j)
def air (u : Rack ρ) : Air := fun j => u (.inr j)
def split (b : Face ρ) := (aux b.2, air b.2)

def base (x : Base i ρ) : Aux ρ × Site i :=
  (aux x.2.1, air x.2.1, x.1 0, x.2.2)

def view (x : All i ρ) : Aux ρ × View i :=
  (aux x.2.1, air x.2.1, x.1 0, x.2.2)

def unview (x : Aux ρ × View i) : All i ρ :=
  (fun _ => x.2.2.1, Sum.elim x.1 x.2.1, x.2.2.2)

theorem onto : Function.Surjective (split (ρ := ρ)) :=
  fun x => ⟨((), Sum.elim x.1 x.2), rfl⟩

theorem view_lifts : Lifts (view (i := i) (ρ := ρ)) := by
  unfold view aux air
  zmove

theorem unview_lifts : Lifts (unview (i := i) (ρ := ρ)) := by
  have h : Lifts (fun x : Aux ρ × View i => Sum.elim x.1 x.2.1) := by
    apply LiftsOn.pi
    rintro (j | j)
    · change Lifts (fun x : Aux ρ × View i => x.1 j)
      zmove
    · change Lifts (fun x : Aux ρ × View i => x.2.1 j)
      zmove
  unfold unview
  exact .pair (by zmove) (.pair h (by zmove))

variable {w : ℝ}

theorem base_width {f : Aux ρ × Site i → KC} (h : UniformZ w f) :
    UniformZ w (fun x => f (base x)) := by
  apply h.comp
  · exact .pair (.pi fun _ => UniformZ.id.snd.fst.apply _)
      (.pair (.pi fun _ => UniformZ.id.snd.fst.apply _)
        (.pair (UniformZ.id.fst.apply _) UniformZ.id.snd.snd))
  · rintro x y ⟨q, hq, h⟩
    exact ⟨q, hq, ⟨fun _ => h.snd.fst _, fun _ => h.snd.fst _, h.fst _, h.snd.snd⟩⟩

/-! ## Angular factors -/

def angle (c : Air → OH) : Lucid.Backdrop Unit (Slots ρ) :=
  fun _ z => c (air z.1) z.2

def sky (A : Ether) : Lucid.Ether Unit (Slots ρ) :=
  fun d => ∃ c, A c ∧ d = angle c

variable {A : Ether} {Ω : Avg.Port}

theorem fluid (h : A.Fluid) : (sky (ρ := ρ) A).Fluid where
  one := ⟨_, h.one, rfl⟩
  momentum j := ⟨_, h.momentum j, rfl⟩
  mul := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨_, h.mul hc hd, rfl⟩
  dx := by
    rintro _ ⟨c, hc, rfl⟩ j
    exact ⟨_, h.dx hc j, rfl⟩
  dp := by
    rintro _ ⟨c, hc, rfl⟩ j
    exact ⟨_, h.dp hc j, rfl⟩
  width := by
    obtain ⟨v, hv⟩ := h.width
    use v
    rintro _ ⟨c, hc, rfl⟩ b
    exact (hv c hc).comp
      (.pair (.pi fun j => UniformZ.id.fst.apply (Sum.inr j)) UniformZ.id.snd)
      (fun _ _ ⟨q, hq, e⟩ => ⟨q, hq, fun _ => e.fst _, e.snd⟩)

theorem covers (h : A.Covers Ω w) : (sky (ρ := ρ) A).Covers (fun _ => Ω) w := by
  rintro _ ⟨c, hc, rfl⟩ b
  exact h _ hc (air b.2)

/-! ## Sheets -/

abbrev Sheet (i ρ : Type) := DSL.Sheet Unit (Keys i) (Slots ρ)

def pair (u : Aux ρ → KC) (f : Site i → KC) : Aux ρ × Site i → KC :=
  fun x => u x.1 * f x.2

def sheet (u : Aux ρ → KC) (f : Site i → KC) : Sheet i ρ :=
  fun _ x => pair u f (base x)

def sheets (R : Space (Aux ρ)) (P : Space (Site i)) : Sheet i ρ → Prop :=
  fun s => ∃ u f, R u ∧ P f ∧ s = sheet u f

variable {R : Space (Aux ρ)} {P : Space (Site i)}

section
variable (hR : R.Full w) (hP : P.Full w)
include hR hP

theorem one : sheets R P 1 :=
  ⟨_, _, hR.one, hP.one, funext fun _ => funext fun _ => (one_mul _).symm⟩

theorem mul : ∀ s t, sheets R P s → sheets R P t → sheets R P (s * t) := by
  rintro _ _ ⟨u, f, hu, hf, rfl⟩ ⟨v, g, hv, hg, rfl⟩
  exact ⟨_, _, hR.mul hu hv, hP.mul hf hg, funext fun _ => funext fun _ => mul_mul_mul_comm ..⟩

theorem pair_width {u f} (hu : R u) (hf : P f) : UniformZ w (pair u f) :=
  (hR.width hu).pre_fst.mul' (hP.width hf).pre_snd

theorem width : ∀ g, sheets R P g → ∀ b, UniformZ w (g b) := by
  rintro _ ⟨u, f, hu, hf, rfl⟩ b
  exact base_width (pair_width hR hP hu hf)

omit hR in
theorem dx [ArcTheory] (d : ∀ ⦃f⦄, P f → ∀ j, P (Site.dx j f)) :
    ∀ s, sheets R P s → ∀ j, sheets R P (DSL.Sheet.dx j s) := by
  rintro _ ⟨u, f, hu, hf, rfl⟩ j
  refine ⟨_, _, hu, d hf j, ?_⟩
  funext b ⟨θ, v, x⟩
  exact (((hP.width hf).fix_fst (air v)).fix_fst (θ 0)).holAt x |>.difZ_linear
    (LinearMap.mulLeft K (u (aux v))) _

end

/-! ## Profiles -/

abbrev Profiles (i ρ : Type) := Aux ρ × Air → OP i

def stack (f : Profiles i ρ) : Face ρ → GO (Keys i) :=
  fun b x => f (split b) (x.1 0, x.2)

/-! ## Focus -/

theorem focus (f : Profiles i ρ) (b : Face ρ) (θ : Dial i) :
    Clocks.focus 0 (stack f b) θ = f (split b) := by
  funext y
  simp only [Clocks.focus, stack, Function.update_self]

theorem stack_act (op : OP i → OP i) (f : Profiles i ρ) :
    stack (fun p => op (f p)) = fun b => Clocks.act 0 (fun _ => op) (stack f b) := by
  funext b ⟨θ, z⟩
  rw [Clocks.act, focus]
  rfl

theorem well {f : Profiles i ρ} (h : ∀ b, Avg.Well w (Avg.over Ω) (stack f b)) (p) :
    Avg.Well w (Avg.over Ω) (f p) := by
  obtain ⟨b, rfl⟩ := onto p
  let s (x : Clock i × K4 × K4) : Dial i × K4 × K4 := (fun _ => x.1, x.2)
  have u : UniformZ w s :=
    .pair (.pi fun _ => UniformZ.id.fst) UniformZ.id.snd
  exact ⟨(h b).lifts.comp (u.lifts.mono (Set.subset_univ _)) (fun _ hx => hx),
    fun x hx => ((h b).hol (s x) hx).comp (u.hol x)
      (fun _ ⟨q, hq, e⟩ => ⟨q, hq, fun _ => e.fst, e.snd⟩)⟩

theorem sheet_focus (u f) (p : Face ρ) (θ : Dial i) :
    Clocks.focus 0 ((sheet u f).slice p) θ =
      u (aux p.2) • (fun y => f (air p.2, y)) := by
  funext y
  simp only [Clocks.focus, sheet, DSL.Sheet.slice, pair, base, Function.update_self]
  rfl

variable [Finite i]

theorem stack_mean (f : Profiles i ρ) :
    stack (fun p => inert (Clock.mean (f p))) = fun b => Clocks.before {0} (stack f b) := by
  funext b ⟨θ, z⟩
  rw [Clocks.before_singleton]
  change Clock.mean (f (split b)) z = Clock.mean (Clocks.focus 0 (stack f b) θ) z
  rw [focus]

/-! ## Comparing the two optical grammars -/

-- The auxiliary tensor grammar in native coordinates (`Hue`) and the
-- one in the stack (`TintStack`). The former nominally has an extra
-- hull, in the scalar inputs to the optical grammar.

def Hue (R : Space (Aux ρ)) (P : Space (Site i)) (A : Ether) (Ω : Avg.Port)
    (f : Profiles i ρ) : Prop :=
  TintAux Ω A (R.tensor P) (fun z => f (z.1, z.2.1) z.2.2)

def TintStack (R : Space (Aux ρ)) (P : Space (Site i)) (A : Ether) (Ω : Avg.Port)
    (g : Face ρ → GO (Keys i)) : Prop :=
  Lucid.tint (sky A) (sheets R P) (fun _ => Ω) g

section
variable [HullTheory] [Finite ρ]

-- First collapse through the extra hull in the inflated scalar grammar.

theorem collapse (hA : A.Fluid) {s} (hs : (R.tensor P) s) {c} (hc : A c) :
    Lucid.weave (sky A) (sheets R P)
      ((angle c).showOn * (fun _ x => s (skySite (view x)))) := by
  have l : Lifts (fun x : All i ρ => skySite (view x)) := by
    unfold skySite View.site
    zmove [view_lifts]
  have a : sky (ρ := ρ) A (angle c) := ⟨_, hc, rfl⟩
  have good : Hull.Good (Lucid.Backdrop.showOn (ι := Keys i) (ρ := Slots ρ) (angle c)) :=
    fun b => ((fluid hA).good a b).comp LiftsOn.id.snd (Set.mapsTo_univ ..)
  have n := (Hull.normal_pull (fun _ : Unit => ()) (fun _ => l)).then (Hull.normal_mul good)
  apply Hull.map hs n
  rintro g ⟨u, f, hu, hf, eq⟩ hg
  apply Hull.mem _ (n.good hg)
  exact ⟨angle c, sheet u f, a, ⟨_, _, hu, hf, rfl⟩,
    congrArg (fun t => (angle c).showOn * fun _ x => t (skySite (view x))) eq⟩

theorem up (hA : A.Fluid) {f} (h : Hue R P A Ω f) :
    TintStack R P A Ω (stack f) where
  bound := (Lucid.Shade.bound h).imp fun _ hb b x => hb b (view x)
  approx p := by
    obtain ⟨g, hg, he⟩ := Lucid.Shade.approx h p
    refine ⟨fun _ x => g () (view x), ?_, fun _ x => he () (view x)⟩
    apply Hull.map hg (Hull.normal_pull (fun _ => ()) (fun _ => view_lifts))
    rintro k ⟨c, s, hc, hs, eq⟩ -
    change Lucid.weave (sky A) (sheets R P) (fun _ x => k () (view x))
    rw [eq]
    exact collapse hA hs hc

theorem down (hR : R.Full w) (hP : P.Full w)
    {f} (h : TintStack R P A Ω (stack f)) :
    Hue R P A Ω f where
  bound := (Lucid.Shade.bound h).imp fun _ hb b x => hb b (unview x)
  approx p := by
    obtain ⟨g, hg, he⟩ := Lucid.Shade.approx h p
    refine ⟨fun b x => g b (unview x), ?_, fun b x => he b (unview x)⟩
    have n := Hull.normal_pull id (fun _ : Unit => unview_lifts (i := i) (ρ := ρ))
    apply Hull.map hg n
    rintro _ ⟨_, _, ⟨c, hc, rfl⟩, ⟨u, s, hu, hs, rfl⟩, rfl⟩ good
    have pair_mem : (R.tensor P) (pair u s) :=
      Hull.mem ⟨_, _, hu, hs, rfl⟩ fun _ => (pair_width hR hP hu hs).lifts
    exact Hull.mem ⟨_, _, hc, pair_mem, rfl⟩ (n.good good)

end

/-! ## Recognition -/

variable {b : Beacon i}

theorem before
    (mean : ∀ ⦃f⦄, P f → P (fun z => Clock.mean (fun s => f (z.1, s)) z.2.2)) :
    ∀ g, sheets R P g → sheets R P (DSL.Sheet.before {0} g) := by
  rintro _ ⟨u, f, hu, hf, rfl⟩
  refine ⟨_, _, hu, mean hf, ?_⟩
  funext b ⟨θ, v, x⟩
  rw [DSL.Sheet.before, Clocks.before_singleton]
  change Clock.mean (Clocks.focus 0 ((sheet u f).slice (b, v)) θ) x = _
  rw [sheet_focus]
  exact Clock.mean_map (fun _ => LinearMap.mulLeft K (u (aux v))) (fun y => f (air v, y)) x

theorem clear (h : b.Clear Ω A) :
    Lucid.Scope.Clear (ι := Keys i) (sky (ρ := ρ) A) (fun _ => Ω) 0 (fun _ _ => b.scope) := by
  rintro d θ k z hit p hm hv _ ⟨c, hc, rfl⟩
  exact h.arc hit hm hv _ hc (air d.2)

theorem paint_sheet (h : b.Reads Ω P) :
    ∀ g, sheets R P g → sheets R P (Lucid.Scope.paintSheet 0 (fun _ _ => b.per) g) := by
  rintro _ ⟨u, f, hu, hf, rfl⟩
  refine ⟨_, _, hu, h.paint hf, ?_⟩
  funext d ⟨θ, v, x⟩
  change Lucid.Scope.paint _ (Clocks.focus 0 ((sheet u f).slice (d, v)) θ) (θ 0, x) = _
  rw [sheet_focus, Lucid.Scope.paint_smul]
  rfl

theorem lifted (hA : A.Fluid) (hc : b.Clear Ω A) (hp : Clock.LiftsSeq b.per) :
    Lucid.Scope.Lifted (ι := Keys i) 0 (fun (_ : Face ρ) _ => b.R) := by
  obtain ⟨v, hv⟩ := hA.width
  have hf : Lifts b.factor := ((hv _ hc.factor).fix_fst 0).lifts
  intro d
  exact (hf.comp LiftsOn.id.snd.snd.snd (Set.mapsTo_univ ..)).mul
    (hp.comp (LiftsOn.id.fst.pair LiftsOn.id.snd.snd.snd.fst) (fun _ h => h))

variable [Finite ρ] [Lucid.LucidTheory]

theorem paint (hA : A.Fluid) (hR : R.Full w) (hP : P.Full w)
    (hc : b.Clear Ω A) (hp : b.Reads Ω P) {g} (hg : sheets R P g) :
    Lucid.weave (sky A) (sheets R P) (Lucid.Scope.paintVista 0 (fun _ _ => b.R) (Lucid.record g)) :=
  Lucid.Scope.weave_paint_sum
    (I := fun _ : Unit => angle (fun _ => b.factor)) (U := fun _ _ _ => b.per)
    (fluid hA) (fun _ h d => (width hR hP _ h d).lifts)
    (fun _ => ⟨_, hc.factor, rfl⟩) (fun _ => paint_sheet hp g hg)
    (fun _ _ _ _ _ => by rw [Fintype.sum_unique]; rfl)

variable {r : Rig i} {l : Load}

theorem check (h : r.Room l A P) (hR : R.Full r.oracle.w) :
    ∀ g, sheets R P g →
      Lucid.Scope.Check (sky A) (sheets R P) (fun _ => r.oracle.Ω) 0
        (fun _ _ => r.beacon.scope) (fun _ _ => r.beacon.R) g := by
  rintro _ ⟨u, f, hu, hf, rfl⟩
  refine ⟨fun d θ => ?_, fun d θ => ?_, paint h.fluid hR h.full h.clear h.reads ⟨_, _, hu, hf, rfl⟩⟩
  · rw [sheet_focus]
    exact fun x t z hz =>
      congrArg (u (aux d.2) * ·) (h.periodic hf (air d.2) x t z hz)
  · simp only [sheet_focus, Clock.mode_smul]
    exact (h.reads.pass hf (air d.2)).smul (u (aux d.2))

/-! ## The device acts on our grammar -/

variable [HullTheory]

section
variable (h : r.Room l A P) (hR : R.Full r.oracle.w)
include h hR

theorem mean {f} (hf : Hue R P A r.oracle.Ω f) :
    Hue R P A r.oracle.Ω (fun p => inert (Clock.mean (f p))) := by
  apply down hR h.full
  rw [stack_mean]
  exact Lucid.before (up h.fluid hf) (before (fun ⦃_⦄ => h.mean))

variable {g : MF} (ready : r.beacon.Ready r.oracle.Ω r.oracle.w r.gain g)
include ready

theorem cutoff :
    Hue R P A r.oracle.Ω (fun _ => inert r.beacon.χ) :=
  down hR h.full
    (Lucid.tint.of_backdrop (fluid h.fluid) (one hR h.full)
      (c := angle (fun _ => r.beacon.χ)) ⟨_, h.clear.cutoff, rfl⟩
      (fun _ _ _ => rfl) (fun _ x hx => ready.χ_price x.2 hx))

theorem transfer [Lucid.ScopeTheory] (hr : r.Warm)
    {f} (hf : Hue R P A r.oracle.Ω f) :
    (∀ p, r.beacon.scope.Good r.oracle.Ω (f p)) ∧
      Hue R P A r.oracle.Ω (fun p => r.beacon.device.J (f p)) := by
  obtain ⟨good, j⟩ := Lucid.Scope.transfer (up h.fluid hf) (fluid h.fluid)
    (width hR h.full) (fun _ => hr.valid.wide) (fun _ _ => ready.toFees)
    (lifted h.fluid h.clear hr.per) (clear h.clear) (check h hR)
  constructor
  · rintro p
    obtain ⟨b, rfl⟩ := onto p
    rw [← focus f b 0]
    exact good ..
  · apply down hR h.full
    rw [stack_act]
    exact j

end

/-! ## Master and Single -/

variable [Lucid.ScopeTheory] [ArcTheory]

def frame (r : Rig i) (A : Ether) (P : Space (Site i)) (R : Space (Aux ρ)) :=
  Lucid.frame (σ := Unit) (sky A) Set.univ (fun _ => sheets R P)
    (fun _ => r.oracle.Ω) r.oracle.w r.gain

variable (hr : r.Warm) (h : r.Room l A P) (hR : R.Full r.oracle.w)
include hr h hR

omit [HullTheory] in
theorem stack_master : (frame r A P R).Master :=
  Lucid.ScopeTheory.master (fluid h.fluid)
    ⟨_, fun _ _ => width hR h.full⟩
    (covers h.covers)
    (Lucid.room_of (fun _ _ => width hR h.full))
    (fun _ => hr.valid.wide) hr.gain hr.le (by constructor <;> intros <;> trivial) (one hR h.full)
    (fun _ _ _ => mul hR h.full)
    (fun _ _ => dx h.full (fun ⦃_⦄ => h.dx))

theorem master {t} : ((r.hearth A P).frame (r.furnace t) R).Master := by
  have m := stack_master hr h hR
  have equiv (n) (f) :
      ((r.hearth A P).frame (r.furnace t) R).G n f ↔
        (frame r A P R).G n (stack f) :=
    ⟨fun hf => up h.fluid (f := f) hf, down hR h.full (f := f)⟩
  exact {
    ε_pos := hr.gain
    ε_le := hr.le
    down := m.down
    wide := fun _ => hr.valid.wide
    zero := fun hn => (equiv _ _).2 (m.zero hn)
    one := (equiv _ _).2 m.one
    add := fun hn hf hg => (equiv _ _).2 (m.add hn ((equiv _ _).1 hf) ((equiv _ _).1 hg))
    smul := fun hn hf c => (equiv _ _).2 (m.smul hn ((equiv _ _).1 hf) c)
    mul := fun hn hf hg => (equiv _ _).2 (m.mul hn ((equiv _ _).1 hf) ((equiv _ _).1 hg))
    deriv_x := fun hn hf i => (equiv _ _).2 (m.deriv_x hn ((equiv _ _).1 hf) i)
    deriv_p := fun hn hf i => (equiv _ _).2 (m.deriv_p hn ((equiv _ _).1 hf) i)
    limit := fun hn hf hp => (equiv _ _).2
      (m.limit hn (fun k => (equiv _ _).1 (hf k))
        (fun p => (hp p).mono (fun _ hk b x => hk (split b) (x.1 0, x.2))))
    bound := fun {n f} _ hf => (Lucid.Shade.bound hf).imp
      (fun _ hb b x => hb () (b.1, b.2, x))
    well := fun hn hf => well (m.well hn ((equiv _ _).1 hf))
  }

public theorem single {t} (g : Aux ρ → Air → MF)
    (hg : ∀ u a, r.oracle.Ready .bare a (g u a)) :
    ((r.hearth A P).frame (r.furnace t) R).Single
      (fun _ => r.beacon.device) (fun _ => r.beacon.guard r.oracle.Ω)
      (fun p => Score.Q (g p.1 p.2)) := by
  have ready := hr.ready (hg 0 0)
  have m := master hr h hR (t := t)
  exact {
    master := m
    secure := fun p => Lucid.Scope.secures (hr.ready (hg p.1 p.2))
    good := fun {_ f} _ hf => (transfer h hR ready hr (f := f) hf).1
    χ := cutoff h hR ready
    M := fun _ _ => m.zero m.down.zero
    J := fun {_ f} _ hf => (transfer h hR ready hr (f := f) hf).2
    mean := fun {_ f} _ hf => mean h hR (f := f) hf
  }

end Uniaxial

/-!
# Normality of the vacuum operators

We show that the vacuum operators in the ADS axial solve preserve
the inflated grammar. In brief:

* Represent them by paths to transfer through hulls.
* On tensors we only need preservation of the **final** operators,
  not the separate pieces.
* We use Fourier synthesis on bounded frequencies. Inside a path
  this might suggest we have to work on the lattice; extending the path
  to the whole frequency space is inconvenient. Instead we fuse the
  path integral and the synthesis into one normal operation.
-/

namespace Inflate
open scoped ZoomCalc.ZMove.Side

open ZoomCalc

variable [Zoom] {i ρ : Type}

abbrev Panel (i ρ : Type) := Aux ρ × Site i
abbrev Field (i ρ : Type) := Panel i ρ → KC

variable {P : Space (Site i)} {R : Space (Aux ρ)} {w : ℝ}

open Uniaxial (pair pair_width)

/-- The hull in the inflation definition. -/
abbrev Tensor (R : Space (Aux ρ)) (P : Space (Site i)) :=
  Hull (R.atom P).unit

theorem gen {f : Unit → Field i ρ} (h : (R.atom P).unit f) :
    ∃ u g, R u ∧ P g ∧ f = fun _ => pair u g :=
  let ⟨_, _, hu, hg, e⟩ := h
  ⟨_, _, hu, hg, funext fun _ => e⟩

theorem of_pair (hR : R.Full w) (hP : P.Full w)
    {u g} (hu : R u) (hg : P g)
    {f : Unit → Field i ρ} (e : ∀ t x, f t x = u x.1 * g x.2) : Tensor R P f := by
  rw [show f = fun _ => pair u g from funext fun _ => funext (e _)]
  exact Hull.mem ⟨_, _, hu, hg, rfl⟩ fun _ => (pair_width hR hP hu hg).lifts

/-! ## Matrix units -/

abbrev Pin := Fin 4 × Fin 4

def pick (p : Pin) : KM := Matrix.single p.1 p.2 1

theorem picks (A : KM) : ∑ p : Pin, A p.1 p.2 • pick p = A := by
  ext j k : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, pick]
  rw [Finset.sum_eq_single (j, k)]
  · simp
  · rintro ⟨m, n⟩ _ ne
    simp [Matrix.single, show ¬ (m = j ∧ n = k) from fun ⟨e, f⟩ => ne (Prod.ext e f)]
  · simp

theorem pick_matrix (p : Pin) (h : P.Stable)
    {f} (hf : P f) : P.Matrix (fun z => f z • pick p) := by
  intro a b
  have g : P (fun z => pick p a b * f z) :=
    Hull.Stable.smul h (f := fun _ => f) _ hf
  simp only [Matrix.smul_apply, smul_eq_mul, mul_comm _ (pick p a b)]
  exact g

variable [Finite i]

theorem mean_entry (f : MP i) (x : K4) (j k) :
    Clock.mean f x j k = Clock.mean (fun s => f s j k) x := by
  rw [← Clock.mode_DC, ← Clock.mode_DC, Clock.mode_entry]

variable {r : Rig i} {A : Ether} {l : Load}

variable {t : Ret}

theorem fine (h : r.Place l A P t) {f} (hf : P.Matrix f) (a) :
    r.dock.plan.FineM (Clock.osc (fun z => f (a, z))) := by
  intro j k
  convert h.fine (hf j k) a using 1
  funext z
  exact congrArg (f (a, z) j k - ·) (mean_entry (fun s => f (a, s)) z.2 j k)

/-! ## Inflation space -/

variable [Finite ρ] [HullTheory]

theorem full (hR : R.Full w) (hP : P.Full w) : (R.tensor P).Full w where
  stable := Hull.stable
  one := of_pair hR hP hR.one hP.one (fun _ _ => (one_mul _).symm)
  mul hf hg := Hull.mul hf hg fun _ _ hx hy _ _ => by
    obtain ⟨u, f, hu, hf, rfl⟩ := gen hx
    obtain ⟨v, g, hv, hg, rfl⟩ := gen hy
    exact of_pair hR hP (hR.mul hu hv) (hP.mul hf hg)
      (fun _ _ => mul_mul_mul_comm ..)
  width hf := Hull.elim hf (Hull.stable_uniform w)
    (fun _ hx _ => by
      obtain ⟨_, _, hu, hf, rfl⟩ := gen hx
      exact fun _ => pair_width hR hP hu hf) ()

theorem slice (stable : P.Stable)
    {f} (hf : Tensor R P f) (d : Unit) (t : Aux ρ) :
    P (fun x => f d (t, x)) := by
  suffices P.unit (fun _ x => f d (t, x)) from this
  exact hf.mapElim stable
    (Hull.normal_pull (fun _ => d) (fun _ => (.pair (.const t) .id)))
    (fun _ hg _ => by
      obtain ⟨u, g, _, hgp, rfl⟩ := gen hg
      exact Hull.Stable.smul stable (f := fun _ => g) (u t) hgp)

/-- Apply a scalar operation on each auxiliary fiber separately. -/
def each (op : (Site i → KC) → Site i → KC)
    (f : Unit → Field i ρ) : Unit → Field i ρ :=
  fun d z => op (fun x => f d (z.1, x)) z.2

-- The basic transfer principle: membership propagates by normality.
-- On tensor generators we commute the auxiliary factor out, pointwise,
-- using the scalar linearity part of normality.

theorem carry (hR : R.Full w) (hP : P.Full w)
    (op : (Site i → KC) → Site i → KC)
    (mem : ∀ f, P f → P (op f)) (normal : Hull.NormalOn (Tensor R P) (each op))
    {f} (hf : Tensor R P f) : Tensor R P (each op f) := by
  refine hf.mapOn normal fun _ h _ => ?_
  obtain ⟨u, g, hu, hg, rfl⟩ := gen h
  have t : Tensor R P (fun _ z => g z.2) :=
    of_pair hR hP hR.one hg (fun _ _ => (one_mul _).symm)
  exact of_pair hR hP hu (mem g hg) fun d x =>
    congrFun (congrFun (normal.map_smul (u x.1) t (t.smul _)) d) x

public theorem aura (hr : r.Warm) (h : r.Room l A P) (hR : R.Full r.oracle.w) :
    r.oracle.Aura l (R.tensor P) where
  toFull := full hR h.full
  signal hc := of_pair hR h.full hR.one (h.heard.signal hc)
    (fun _ _ => (one_mul _).symm)
  echo {E f} he hf :=
    carry hR h.full (fun g (a, θ, x) => E a (fun y => g (a, θ, y)) x)
      (fun _ hg => h.heard.echo he hg)
      ((hr.valid.normal he).on Hull.stable)
      (show Tensor R P (fun _ => f) from hf)
  translate := by
    obtain ⟨v, hv⟩ := h.translate
    use v
    intro f hf z hz
    let s (x : Site i) := (x.1, x.2.1, x.2.2 + z)
    have lifts : Lifts (fun x : Panel i ρ => (x.1, s x.2)) := by
      unfold s
      zmove
    exact carry hR h.full (fun g x => g (s x)) (fun _ hg => hv hg z hz)
      ((Hull.normal_pull id (fun _ => lifts)).on Hull.stable)
      (show Tensor R P (fun _ => f) from hf)

/-! ## Matrix operations on a scalar input -/

abbrev Scalar (i : Type) := Clock i × K4 → KC
abbrev Op (i : Type) := Scalar i → MP i

def entry (j k : Fin 4) (T : Op i) (f : Site i → KC) : Site i → KC :=
  fun z => T (fun s => f (z.1, s)) z.2 j k

def Normal (R : Space (Aux ρ)) (P : Space (Site i)) (T : Op i) : Prop :=
  ∀ j k, Hull.NormalOn (Tensor R P) (each (entry j k T))

def modes (y : MP i) : MP i := fun z => Clock.mode y z.1 z.2

variable {T : Op i}

theorem normal_zero : Normal R P (fun _ => 0) := by
  intro j k
  have h : Hull.NormalOn (Tensor R P) id :=
    (Hull.normal_pull id (fun _ => LiftsOn.id)).on Hull.stable
  exact (h.sub h).congr (fun _ _ => sub_self _)

theorem normal_sum {J : Type} {F : J → Op i} (h : ∀ j, Normal R P (F j)) (s : Finset J) :
    Normal R P (fun f => ∑ j ∈ s, F j f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact normal_zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact fun a b => (h j a b).add (ih a b)

def send (p : Pin) : Op i :=
  fun f z => f z • pick p

theorem normal_send (p : Pin) : Normal R P (send p) :=
  fun a b => (Hull.normal_mul' (fun _ => LiftsOn.const (pick p a b))).on Hull.stable

-- Matrix version: for normality test scalar input to single matrix units,
-- whereas for membership we can use the original matrix operation.

theorem preserve (hR : R.Full w) (hP : P.Full w)
    (L : MP i → MP i) (add : ∀ x y, L (x + y) = L x + L y)
    (mem : ∀ ⦃f⦄, P.Matrix f → P.Matrix (fun z => L (fun s => f (z.1, s)) z.2))
    (normal : ∀ p, Normal R P (fun f => L (send p f)))
    {y} (hy : (r.hearth A P).HasAux R y) :
    (r.hearth A P).HasAux R (fun t a => L (y t a)) := by
  intro j k
  let term (p : Pin) := each (entry j k (fun f => L (send p f)))
    (fun _ z => y z.1 z.2.1 z.2.2 p.1 p.2)
  have hterm : Tensor R P (∑ p, term p) :=
    Hull.sum fun p _ => carry hR hP _
      (fun _ hf => mem (pick_matrix p hP.stable hf) j k)
      (normal p j k)
      (f := fun _ z => y z.1 z.2.1 z.2.2 p.1 p.2) (hy ..)
  have zero : L 0 = 0 := by simpa using add 0 0
  let l : MP i →+ MP i := ⟨⟨L, zero⟩, add⟩
  change Tensor R P (fun _ z => L (y z.1 z.2.1) z.2.2 j k)
  convert hterm using 1
  funext d ⟨t, a, z⟩
  let ys (p : Pin) := send p (fun s => y t a s p.1 p.2)
  have e : ∑ p, ys p = y t a :=
    funext fun s => (Finset.sum_apply ..).trans (picks _)
  have e' : L (y t a) = ∑ p, L (ys p) :=
    (congrArg L e.symm).trans (map_sum l ys _)
  rw [e', Finset.sum_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

/-! ## Mode taking and mean -/

variable [IntegrationTheory]

def probe (k : Clock i → Clock i) (f : Site i → KC) : Site i → KC :=
  fun z => Clock.mode (fun s => f (z.1, s)) (k z.2.1) z.2.2

attribute [local zmove] LiftsOn.pairZ

theorem probe_normal {k : Clock i → Clock i} (h : Lifts k) :
    Hull.IsNormal (each (ρ := ρ) (probe k)) := by
  let amp (_ : Unit) (z : Panel i ρ) := waveZ (-(k z.2.2.1))
  let move (_ : Unit) (z : Panel i ρ) (θ : Clock i) := (z.1, z.2.1, θ, z.2.2.2)
  refine (Hull.normal_kernel unitZ id (k := amp) (u := move) ?_ ?_).congr fun _ _ =>
    funext fun _ => funext fun _ => (fourierCoeffZ_apply ..).symm
  · unfold amp waveZ
    zmove [h]
    zside
  · unfold move
    zmove

def mean (f : Site i → KC) : Site i → KC :=
  fun z => Clock.mean (fun s => f (z.1, s)) z.2.2

theorem mean_normal : Hull.IsNormal (each (ρ := ρ) (mean (i := i))) :=
  (probe_normal (.const 0)).congr
    fun _ _ => funext fun _ => funext fun _ => by rw [each, probe, Clock.mode_DC]; rfl

public theorem mean_mem (h : r.Room l A P) (hR : R.Full r.oracle.w)
    {y : Aux ρ → Air → MP i} (hy : (r.hearth A P).HasAux R y) :
    (r.hearth A P).MetAux R (fun t a => Clock.mean (y t a)) := by
  intro j k
  let f : Unit → Field i ρ := fun _ z => y z.1 z.2.1 z.2.2 j k
  have m := carry hR h.full mean (fun _ => h.mean) (mean_normal.on Hull.stable)
    (f := f) (hy j k)
  change Tensor R P (fun _ z => Clock.mean (y z.1 z.2.1) z.2.2.2 j k)
  exact (show each mean f = fun _ z => Clock.mean (y z.1 z.2.1) z.2.2.2 j k from
    funext fun _ => funext fun z => (mean_entry (y z.1 z.2.1) z.2.2.2 j k).symm) ▸ m

-- Continue a normal operation with mode taking, averaging or removing
-- the mean. Later we continue it instead with the kernel action.

theorem normal_modes (h : Normal R P T) :
    Normal R P (fun f => modes (T f)) :=
  fun j k =>
    ((h j k).then (probe_normal LiftsOn.id)).congr fun f _ =>
      funext fun d => funext fun z =>
        (Clock.mode_entry (T (fun s => f d (z.1, z.2.1, s))) _ _ j k).symm

theorem normal_mean (h : Normal R P T) :
    Normal R P (fun f => inert (Clock.mean (T f))) :=
  fun j k =>
    ((h j k).then mean_normal).congr fun f _ =>
      funext fun d => funext fun z =>
        (mean_entry (T (fun s => f d (z.1, z.2.1, s))) z.2.2.2 j k).symm

theorem normal_osc (h : Normal R P T) :
    Normal R P (fun f => Clock.osc (T f)) :=
  fun j k => (h j k).sub (normal_mean h j k)

open G.Lyre Axis

/-! ## Frequency and path integrals -/

section

variable (l₀ r₀ : Clock i) (p : Path i)

/-- Fuse synthesis (on a bounded frequency box) and a path integral. -/
def sweep (y : MP i) : MP i :=
  fun (θ, x) => ∫ᶻ t, (∫ᶻ k, waveZ k θ • p.b k x t (y (k, p.move k x t))
    ∂(gridBoxZ l₀ r₀)) ∂(boxZ 0 1)

def beam (u : Pin) (y : MP i) : MP i :=
  fun (θ, x) => ∫ᶻ t, (∫ᶻ k, y (k, p.move k x t) u.1 u.2 •
    (waveZ k θ • p.b k x t (pick u)) ∂(gridBoxZ l₀ r₀)) ∂(boxZ 0 1)

section
omit [HullTheory] [IntegrationTheory]

theorem sweep_eq (y : MP i) :
    sweep l₀ r₀ p y = ∑ u, beam l₀ r₀ p u y := by
  funext ⟨θ, x⟩
  simp only [sweep, beam, Finset.sum_apply, ← integralZ_sum]
  apply integralZ_congr
  intro t _
  apply integralZ_congr
  intro k hk
  let L := (p.lin k hk.1 x t).mk' _
  have h := congrArg (fun A => waveZ k θ • L A) (picks (y (k, p.move k x t))).symm
  simp only [map_sum, map_smul, Finset.smul_sum, smul_comm (waveZ k θ)
    (y (k, p.move k x t) _ _)] at h
  exact h

theorem integral_entry {X : Type} (μ : MeasureZ X) (f : X → KM) (j k) :
    integralZ μ f j k = ∫ᶻ x, f x j k ∂μ :=
  map_integralZ μ f (Matrix.entryLinearMap K KC j k)

end

-- The integral over frequencies is a normal operation from the
-- parameterized mode space to a slightly larger one (with an extra path
-- parameter), even though path properties are only on the lattice. Then
-- integrate out the path parameter.

theorem normal_beam (u : Pin) (h : Normal R P T) :
    Normal R P (fun f => beam l₀ r₀ p u (T f)) := by
  intro a b
  let amp (_ : Unit) (z : Panel i ρ × K) (k : Clock i) :=
    waveZ k z.1.2.2.1 * p.b k z.1.2.2.2 z.2 (pick u) a b
  let move (_ : Unit) (z : Panel i ρ × K) (k : Clock i) : Panel i ρ :=
    (z.1.1, z.1.2.1, k, p.move k z.1.2.2.2 z.2)
  refine (((h u.1 u.2).then (Hull.normal_kernel (gridBoxZ l₀ r₀) id
    (k := amp) (u := move) ?_ ?_)).then
    (Hull.normal_integral (boxZ 0 1))).congr ?_
  · intro d
    unfold amp waveZ
    zmove [p.field]
    exact fun _ h => h.2.1
  · unfold move
    zmove [p.lifts]
    exact fun _ _ h => h.2.1
  · intro f _
    funext d ⟨_, _, θ, x⟩
    simp only [each, entry, beam, integral_entry, Matrix.smul_apply, smul_eq_mul]
    apply integralZ_congr
    intro t _
    apply integralZ_congr
    intro k _
    exact mul_comm ..

theorem normal_sweep (h : Normal R P T) :
    Normal R P (fun f => sweep l₀ r₀ p (T f)) := by
  simp only [sweep_eq]
  exact normal_sum (F := fun u f => beam l₀ r₀ p u (T f)) (fun _ => normal_beam _ _ _ _ h) _

omit [HullTheory] in
theorem sweep_apply [GenericTheory] {f : Clock i → MF} (hf : Clock.LiftsSeq f) (θ x) :
    sweep l₀ r₀ p (Function.uncurry f) (θ, x) =
      ∫ᶻ k, waveZ k θ • p.op k (f k) x ∂(gridBoxZ l₀ r₀) := by
  rw [sweep, integralZ_swap_finite]
  · apply integralZ_congr
    intro k _
    exact (map_integralZ _ _
      ((LinearMap.lsmul KC KM (waveZ k θ)).restrictScalars K)).symm
  · unfold waveZ
    zmove [p.field, p.lifts, hf]
    all_goals exact fun _ h => h.2.1

end

omit [IntegrationTheory] [HullTheory] in
theorem box {s : Set (Clock i)} (h : Clock.Bounded s) :
    ∃ l₀ r₀, ∀ k ∈ s, CartInt k → k ∈ (gridBoxZ l₀ r₀).set := by
  obtain ⟨p, hp⟩ := h
  let d : Clock i := fun _ => mon (p - 1)
  refine ⟨-d, d, fun k hs hk => ?_⟩
  have e j := abs_le.mp ((((hp k hs hk).apply j).high
    (sub_lt_self p one_pos)).abs_lt_mon.le)
  exact ⟨hk, fun a => (e a.1).1, fun a => (e a.1).2⟩

variable [GenericTheory] [ClockTheory]

-- Continuing with a kernel action is normal. The spectrum condition
-- need only be verified on the original space, not after inflation:
-- individual slices through the tensor hull belong to the original space.

theorem normal_play {s : Set (Clock i)} (hs : Clock.Bounded s)
    {v : Kernel i} (hv : v.Good) (path : Pathed v)
    (h : Normal R P T)
    (stable : P.Stable)
    (band : ∀ g, P g → ∀ a, Clock.Band s (T (fun z => g (a, z)))) :
    Normal R P (fun f => v.play (T f)) := by
  obtain ⟨l₀, r₀, inc⟩ := box hs
  obtain ⟨J, _, p, hp⟩ := path
  have action (y : MP i) (hy : Clock.Band s y) :
      v.play y = ∑ j, sweep l₀ r₀ (p j) (modes y) := by
    have m := Clock.lifts_mode_seq hy.lifts
    funext ⟨θ, x⟩
    rw [Kernel.play, Clock.paint_apply, synthZ_apply,
      gridZ_eq_gridBoxZ (a := l₀) (b := r₀)]
    · rw [Finset.sum_apply]
      simp_rw [show modes y = Function.uncurry (Clock.mode y) from rfl,
        sweep_apply _ _ _ m, ← integralZ_sum]
      apply integralZ_congr
      intro k hk
      beta_reduce
      rw [hp hk.1 (Clock.lifts_seq m hk.1), Finset.sum_apply, Finset.smul_sum]
    · apply LiftsOn.smul
      · unfold waveZ
        zmove
      · exact (hv.lifts m).comp (LiftsOn.id.pair (.const x)) (fun _ e => e)
    · intro k hk hne
      apply inc k _ hk
      by_contra hm
      apply hne
      rw [hy.spectrum k hk hm, (hv.linear k hk).map_zero, Pi.zero_apply, smul_zero]
  have n : Normal R P (fun f => ∑ j, sweep l₀ r₀ (p j) (modes (T f))) :=
    normal_sum (F := fun j f => sweep l₀ r₀ (p j) (modes (T f)))
      (fun _ => normal_sweep _ _ _ (normal_modes h)) _
  intro a b
  refine (n a b).congr fun f hf => ?_
  funext d z
  unfold each entry
  beta_reduce
  rw [action _ (band _ (slice stable hf d z.1) z.2.1)]

/-! ## Certification -/

variable (hr : r.Sound) (h : r.Place l A P t)
variable [Axis.Theory]
include hr h

theorem normal_trimmed {v : Kernel i} (hv : Nylon v) (hp : Pathed v)
    (resp : ∀ y, r.dock.plan.Basic y → r.dock.plan.Basic (v.play y)) (p : Pin) :
    Normal R P (fun f => r.dock.trim t (v.play (Clock.osc (send p f)))) := by
  have b := hr.safe.calibrated.bounded
  have prop (g) (hg : P g) (a) :
      r.dock.plan.Basic (Clock.osc (send p (fun s => g (a, s)))) :=
    (fine h (pick_matrix p h.full.stable hg) a).fineM_basic
  have first := normal_play b hv.toGood hp
    (normal_osc (normal_send (R := R) (P := P) p)) h.full.stable
    (fun g hg a => (prop g hg a).toBand)
  have second := normal_play b (hr.safe.buzz t).toGood (hr.safe.paths_buzz t)
    first h.full.stable (fun g hg a => (resp _ (prop g hg a)).toBand)
  exact fun j k => (first j k).sub (second j k)

variable [ArcTheory] [Lucid.LucidTheory] [Lucid.ScopeTheory]

theorem amp (hR : R.Full r.oracle.w) : (r.hearth A P).Amp (r.furnace t) R l where
  aura := aura hr.toWarm h.toRoom hR
  aura_bare := aura hr.toWarm h.toRoom.bare hR
  mean := mean_mem h.toRoom hR
  single g hg := Uniaxial.single hr.toWarm h.toRoom hR g (fun t => (hg t).2)
  C hy :=
    preserve hR h.full (fun y => (r.dock.ops t).C (Clock.osc y))
      (fun _ _ => by rw [Clock.osc_add, (hr.safe.linearC t).map_add])
      (fun ⦃_⦄ => h.C)
      (normal_trimmed hr h hr.safe.C hr.safe.paths_C
        (fun _ hy => (hr.safe.calibrated.C_response hy).1))
      hy
  T hy :=
    preserve hR h.full (fun y => (r.dock.ops t).T (Clock.osc y))
      (fun _ _ => by rw [Clock.osc_add, (hr.safe.linearT t).map_add])
      (fun ⦃_⦄ => h.T)
      (normal_trimmed hr h hr.safe.T hr.safe.paths_T
        (fun _ hy => (hr.safe.calibrated.T_response hy).1))
      hy

public theorem lit [GraftTheory] : (r.hearth A P).Lit (r.furnace t) l where
  valid := hr.valid
  cap := hr.cap
  gain := hr.gain
  le := hr.le
  full := h.full
  angle hc := let ⟨_, v⟩ := h.fluid.width; (v _ hc).lifts
  ether := h.ether
  ether_bare := h.ether_bare
  amp := amp hr h
  dc _ := hr.safe.dc
  fine {y} := fine h (f := fun z => y z.1 z.2)
  symm _ := hr.safe.calibrated.sliced_symm
  background hg a := hr.background (hg.2 a)
  C _ := hr.safe.C_response t
  T _ := hr.safe.T_response t
  linearC _ := hr.safe.linearC t
  linearT _ := hr.safe.linearT t
  contracts _ := (hr.safe.contracts hr.solid t _ hr.lambda).weaken hr.cost le_rfl hr.gain

end Inflate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VentProof
